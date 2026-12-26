#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""
OBR (OpenWrt Backup & Restore) v1.0 (Windows / Python 3.8+)

Делает полный backup роутера на OpenWrt в папку "backups" рядом с программой:
  * настройки (sysupgrade -b: /etc/config, пароли, ключи, sysupgrade.conf и т.д.)
  * список ВСЕХ пакетов + список пакетов, установленных пользователем
    (opkg - OpenWrt <= 24.10, apk - OpenWrt 25.x и новее)
  * пользовательские файлы/скрипты (/root, /usr/local, /opt, /srv, /www)
  * отдельный полный архив /tmp и отдельное восстановление пользовательских пакетов
  * полный офлайн-снимок системных файлов и установленных пакетов (для той же платы и версии OpenWrt)
  * архивы пакетов IPK/APK как дополнительный резервный источник
  * произвольные доп. папки, дамп флеш-разделов (по желанию, сжимается gzip)
  * файл changes_from_previous.txt - чем этот backup отличается от предыдущего
И умеет восстанавливать всё это на роутер (пакеты доустанавливаются, настройки
накатываются, роутер перезагружается).

Имя backup'а задаётся шаблоном ({hostname} {ip} {model} {date} {n3} ... - полный список
в программе и по команде --templates). Backup'ы можно переименовывать и удалять из программы.
Автоматическое создание backup'ов по расписанию и автозапуск вместе с Windows -
вкладка "Автоматика". Настройки программы хранятся в settings.json рядом с программой.

Зависимость:  pip install paramiko
              для трея: pip install pystray pillow
GUI:          python OBR.py
CLI:          python OBR.py --backup [--name "{hostname}_{date}"]
              python OBR.py --rename СТАРОЕ_ИМЯ НОВОЕ_ИМЯ
              python OBR.py --delete ИМЯ
              python OBR.py --restore latest
              python OBR.py --daemon        (расписание без окна)
              python OBR.py --templates     (список шаблонов имени)
Сборка exe:   pip install pyinstaller
              pyinstaller --onefile --noconsole --icon router_app_icon.ico OBR.py
"""
import argparse
import base64
import collections
import datetime
import gzip
import hashlib
import json
import os
import queue
import re
import shlex
import shutil
import socket
import sys
import tarfile
import threading
import time

try:
    import paramiko
except ImportError:
    paramiko = None

try:    # значок в трее (необязательно): pip install pystray pillow
    import pystray
    from PIL import Image, ImageDraw
except Exception:
    pystray = None

# ----------------------------------------------------------------------------
# Пути и настройки программы
# ----------------------------------------------------------------------------
if getattr(sys, "frozen", False):
    APP_DIR = os.path.dirname(os.path.abspath(sys.executable))
else:
    APP_DIR = os.path.dirname(os.path.abspath(__file__))

BACKUP_ROOT = os.path.join(APP_DIR, "backups")
SETTINGS_FILE = os.path.join(APP_DIR, "settings.json")
# У каждого роутера свой файл known_hosts в каталоге known_hosts/.
KNOWN_HOSTS_DIR = os.path.join(APP_DIR, "known_hosts")
LEGACY_KNOWN_HOSTS_FILE = KNOWN_HOSTS_DIR + ".legacy"   # общий файл версии 1.10
APP_NAME = "OBR"
APP_TITLE = "OBR — OpenWrt Backup & Restore"
APP_VERSION = "1.0"
CHANGES_FILE = "changes_from_previous.txt"   # отчёт "что изменилось" внутри каждого backup'а
IO_TIMEOUT = 600          # секунд без вывода/прогресса до признания SSH-команды зависшей
STDERR_LIMIT = 64 * 1024  # сколько байт stderr хранить для сообщения об ошибке
LOAD_WARNINGS = []        # предупреждения последнего вызова load_settings (для GUI/CLI)

# Настройки ОДНОГО роутера (профиль). У каждого роутера свои параметры, расписание и папка архивов.
PROFILE_DEFAULTS = {
    "id": "", "name": "", "folder": "",   # служебные: код, отображаемое имя, подпапка в backups/
    "host": "192.168.1.1",
    "port": 22,
    "user": "root",
    "password": "",          # в файле хранится только в зашифрованном виде
    "key_file": "",
    "save_password": True,
    "extra_paths": "/etc /root /usr/local /opt /srv /www /mnt",  # полные настройки, пользовательские файлы и скрипты
    "dump_mtd": False,
    "backup_name": "{hostname}_{date}",  # шаблон имени папки backup'а
    "keep_last": 0,          # 0 = хранить все backup'ы
    "restore_flash": False,  # писать дампы разделов обратно (ОПАСНО)
    "restore_packages": True,
    "restore_config": True,
    "restore_services": True,   # вернуть состояние служб: включены/выключены, запущены
    "reboot_after": True,
    "write_changes": True,   # писать в backup отчёт об отличиях от предыдущего
    # --- автоматическое создание backup'ов (работает, пока запущена программа)
    "auto_enabled": False,
    "auto_mode": "daily",    # daily - каждый день в auto_time; interval - через равные промежутки
    "auto_time": "03:00",
    "auto_interval": 24,
    "auto_unit": "h",        # min / h / d
    "auto_last": "",         # когда последний раз делался backup (ISO), нужно для расписания
}
# Общие настройки программы
GLOBAL_DEFAULTS = {
    "theme": "Светлая",
    "autostart_min": True,   # при автозапуске с Windows прятаться (в трей)
    "close_to_tray": True,   # крестик окна сворачивает в трей, а не закрывает программу
    "current": "",           # id выбранного в окне роутера
}
# Что копируется из текущего роутера в нового при «Добавить роутер»
INHERIT_KEYS = ("port", "user", "password", "key_file", "save_password", "extra_paths", "dump_mtd",
                "backup_name", "keep_last", "restore_flash", "restore_packages", "restore_config",
                "restore_services", "reboot_after", "write_changes", "auto_mode", "auto_time", "auto_interval", "auto_unit")
# Плоский вид «общие + один роутер» - с ним работают do_backup / do_restore
DEFAULTS = dict(PROFILE_DEFAULTS, **GLOBAL_DEFAULTS)


# --- Шифрование пароля средствами Windows (DPAPI, привязано к учётке) -------
def _dpapi(data, encrypt=True):
    import ctypes
    from ctypes import wintypes

    class BLOB(ctypes.Structure):
        _fields_ = [("cbData", wintypes.DWORD),
                    ("pbData", ctypes.POINTER(ctypes.c_char))]

    buf = ctypes.create_string_buffer(data, len(data))
    inb = BLOB(len(data), ctypes.cast(buf, ctypes.POINTER(ctypes.c_char)))
    out = BLOB()
    fn = ctypes.windll.crypt32.CryptProtectData if encrypt else ctypes.windll.crypt32.CryptUnprotectData
    if not fn(ctypes.byref(inb), None, None, None, None, 0, ctypes.byref(out)):
        raise OSError("DPAPI error")
    try:
        return ctypes.string_at(out.pbData, out.cbData)
    finally:
        ctypes.windll.kernel32.LocalFree(out.pbData)


def enc_password(p):
    if not p:
        return ""
    raw = p.encode("utf-8")
    if os.name == "nt":
        # На Windows не подменяем шифрование base64: ошибка DPAPI должна быть видна.
        return "dpapi:" + base64.b64encode(_dpapi(raw, True)).decode()
    return "b64:" + base64.b64encode(raw).decode()  # не шифрование, только маскировка


def dec_password(s, strict=False):
    if not s:
        return ""
    try:
        if s.startswith("dpapi:"):
            if os.name != "nt":
                raise RuntimeError("шифртекст DPAPI можно расшифровать только в Windows")
            return _dpapi(base64.b64decode(s[6:]), False).decode("utf-8")
        if s.startswith("b64:"):
            return base64.b64decode(s[4:]).decode("utf-8")
        raise ValueError("неизвестный формат сохранённого пароля")
    except Exception as e:
        if strict:
            raise ValueError("не удалось расшифровать сохранённый пароль: %s" % e) from e
    return ""


def _preserve_bad_settings(reason):
    """Сохраняет повреждённый settings.json рядом с оригиналом и возвращает путь копии."""
    stamp = datetime.datetime.now().strftime("%Y%m%d_%H%M%S")
    backup = "%s.corrupt-%s.bak" % (SETTINGS_FILE, stamp)
    n = 2
    while os.path.exists(backup):
        backup = "%s.corrupt-%s-%d.bak" % (SETTINGS_FILE, stamp, n)
        n += 1
    shutil.copy2(SETTINGS_FILE, backup)
    msg = ("Файл настроек не удалось прочитать (%s). Он сохранён как резервная копия: %s. "
           "Используются настройки по умолчанию; при необходимости восстановите файл вручную."
           % (reason, backup))
    LOAD_WARNINGS.append(msg)
    print(msg)
    return backup


def _new_id():
    return os.urandom(4).hex()


def unique_folder(st, name, own=None):
    """Имя подпапки в backups/ для роутера: безопасное и не занятое другим роутером / чужой папкой."""
    base = sanitize_name(name) or "router"
    taken = set((x.get("folder") or "").lower() for x in st["routers"])
    if own:
        taken.discard(own.lower())
    folder, n = base, 2
    while folder.lower() in taken or (os.path.exists(os.path.join(BACKUP_ROOT, folder))
                                      and folder.lower() != (own or "").lower()):
        folder = "%s_%d" % (base, n)
        n += 1
    return folder


def new_profile(st, name, base=None):
    """Новый роутер. С base копирует его общие параметры (логин, шаблон имени, расписание...)."""
    p = dict(PROFILE_DEFAULTS)
    if base:
        for k in INHERIT_KEYS:
            p[k] = base.get(k, p[k])
        p["host"] = ""
    p["id"], p["name"] = _new_id(), name
    p["folder"] = unique_folder(st, name)
    return p


def profile_root(p):
    return os.path.join(BACKUP_ROOT, p["folder"])


def flat_cfg(st, p):
    """Плоские настройки для do_backup / do_restore: общие + роутер + служебные _root, _name."""
    c = dict(p)
    c.update(st["global"])
    c["_root"] = profile_root(p)
    c["_name"] = p["name"]
    return c


def find_profile(st, key):
    """Роутер по id, имени, папке или адресу (для командной строки)."""
    k = (key or "").strip().lower()
    for field in ("id", "name", "folder", "host"):
        for p in st["routers"]:
            if str(p.get(field, "")).lower() == k:
                return p
    return None


def current_profile(st):
    for p in st["routers"]:
        if p["id"] == st["global"].get("current"):
            return p
    return st["routers"][0]


def migrate_legacy_backups(st):
    """Архивы старых версий лежали прямо в backups/. Раскладываем по папкам роутеров (по адресу из
    manifest.json); для неизвестного адреса автоматически заводится новый роутер. Возвращает True, если что-то менялось."""
    if not os.path.isdir(BACKUP_ROOT):
        return False
    changed = False
    for d in sorted(os.listdir(BACKUP_ROOT)):
        path = os.path.join(BACKUP_ROOT, d)
        if not os.path.isfile(os.path.join(path, "manifest.json")):
            continue
        m = _read_manifest(d, BACKUP_ROOT) or {}
        host = m.get("host") or ""
        prof = next((x for x in st["routers"] if x["host"] == host), None)
        if prof is None:
            prof = new_profile(st, sanitize_name(m.get("hostname") or host) or "router", st["routers"][0])
            prof["host"] = host
            st["routers"].append(prof)
        root = profile_root(prof)
        os.makedirs(root, exist_ok=True)
        dst, n = os.path.join(root, d), 2
        while os.path.exists(dst):
            dst = os.path.join(root, "%s_%d" % (d, n))
            n += 1
        shutil.move(path, dst)
        changed = True
    return changed


def load_settings():
    """-> {"global": {...}, "routers": [профиль, ...]}. Понимает и старый settings.json (один роутер)."""
    global LOAD_WARNINGS
    LOAD_WARNINGS = []
    st = {"global": dict(GLOBAL_DEFAULTS), "routers": []}
    data = {}
    bad_reason = None
    try:
        with open(SETTINGS_FILE, "r", encoding="utf-8") as f:
            data = json.load(f)
        if not isinstance(data, dict):
            bad_reason = "ожидался JSON-объект"
    except FileNotFoundError:
        data = {}
    except Exception as e:
        bad_reason = str(e)

    if bad_reason:
        # Сначала обязательно сохраняем копию: если это не удалось, load_settings
        # завершится ошибкой и исходный файл не будет перезаписан.
        _preserve_bad_settings(bad_reason)
        data = {}

    parsed = []
    try:
        st["global"].update({k: v for k, v in data.items() if k in GLOBAL_DEFAULTS})
        rows = data.get("routers")
        if rows is None:        # старый формат: все параметры в корне = один роутер
            rows = [data] if data else []
        if not isinstance(rows, list):
            raise ValueError("поле routers должно быть списком")
        for i, rd in enumerate(rows, 1):
            if not isinstance(rd, dict):
                raise ValueError("описание роутера %d должно быть JSON-объектом" % i)
            p = dict(PROFILE_DEFAULTS)
            p.update({k: v for k, v in rd.items() if k in PROFILE_DEFAULTS})
            p["id"] = p["id"] or _new_id()
            p["name"] = p["name"] or "Роутер %d" % i
            p["folder"] = p["folder"] or unique_folder(st, p["name"])
            parsed.append((p, rd.get("password_enc", "")))
    except Exception as e:
        # Валидный JSON неверной структуры тоже сохраняем перед сбросом.
        if "routers" in data or data.get("routers") is not None:
            _preserve_bad_settings("неверная структура settings.json: %s" % e)
        data = {}
        parsed = []
        st["routers"] = []
        st["global"] = dict(GLOBAL_DEFAULTS)

    for p, enc in parsed:
        try:
            p["password"] = dec_password(enc, strict=True)
        except Exception as e:
            p["password"] = ""
            if enc:
                # Не даём последующему save_settings затереть нерасшифрованный шифртекст.
                p["_keep_password_enc"] = enc
                msg = ("Не удалось расшифровать пароль роутера «%s»: %s. "
                       "Сохранённый шифртекст оставлен без изменений; введите пароль заново."
                       % (p["name"], e))
                LOAD_WARNINGS.append(msg)
                print(msg)
        st["routers"].append(p)
    if not st["routers"]:
        st["routers"].append(new_profile(st, "Роутер 1"))
    if not any(x["id"] == st["global"]["current"] for x in st["routers"]):
        st["global"]["current"] = st["routers"][0]["id"]
    try:
        if migrate_legacy_backups(st) or "routers" not in data:
            save_settings(st)
    except Exception as e:
        print("Не удалось разложить старые backup'ы по папкам роутеров:", e)
    return st


def save_settings(st):
    data = {"version": 2}
    data.update({k: st["global"].get(k, v) for k, v in GLOBAL_DEFAULTS.items()})
    rows = []
    for p in st["routers"]:
        d = {k: p.get(k, v) for k, v in PROFILE_DEFAULTS.items() if k != "password"}
        if p.get("save_password"):
            if p.get("password"):
                d["password_enc"] = enc_password(p["password"])
            elif p.get("_keep_password_enc"):
                d["password_enc"] = p["_keep_password_enc"]
            else:
                d["password_enc"] = ""
        else:
            d["password_enc"] = ""
        rows.append(d)
    data["routers"] = rows
    tmp = SETTINGS_FILE + ".tmp"
    with open(tmp, "w", encoding="utf-8") as f:
        json.dump(data, f, ensure_ascii=False, indent=2)
    os.replace(tmp, SETTINGS_FILE)


# ----------------------------------------------------------------------------
# SSH-обвязка (без sftp/scp: передача файлов через cat, работает с dropbear)
# ----------------------------------------------------------------------------
_KNOWN_HOSTS_LOCK = threading.Lock()


def _ensure_known_hosts_dir():
    """Создаёт каталог known_hosts и переносит туда старый общий файл v1.10."""
    if os.path.isfile(KNOWN_HOSTS_DIR):
        os.replace(KNOWN_HOSTS_DIR, LEGACY_KNOWN_HOSTS_FILE)
    os.makedirs(KNOWN_HOSTS_DIR, exist_ok=True)


def profile_known_hosts_path(cfg):
    """Путь отдельного known_hosts для роутера: known_hosts/<папка роутера>.known_hosts."""
    folder = cfg.get("folder") or cfg.get("_name") or cfg.get("name") or cfg.get("host") or "router"
    base = sanitize_name(str(folder)) or "router"
    return os.path.join(KNOWN_HOSTS_DIR, base + ".known_hosts")


def _server_hostkey_name(host, port):
    """Имя хоста в формате known_hosts/Paramiko: host или [host]:port."""
    try:
        port = int(port)
    except (TypeError, ValueError):
        port = 22
    return str(host) if port == 22 else "[%s]:%s" % (host, port)


def _key_fingerprint(key):
    digest = hashlib.sha256(key.asbytes()).hexdigest()
    return ":".join(digest[i:i + 2] for i in range(0, len(digest), 2))


def _save_host_key(client, path, hostname, key, replace=False):
    """Атомарно сохраняет ключ в файл роутера; при replace заменяет записи этого хоста."""
    fingerprint = _key_fingerprint(key)
    with _KNOWN_HOSTS_LOCK:
        os.makedirs(os.path.dirname(path) or ".", exist_ok=True)
        host_keys = client.get_host_keys()
        if os.path.isfile(path):
            host_keys.load(path)
        if replace:
            host_keys.pop(hostname, None)
        host_keys.add(hostname, key.get_name(), key)
        tmp = "%s.%d.%d.tmp" % (path, os.getpid(), threading.get_ident())
        try:
            client.save_host_keys(tmp)
            os.replace(tmp, path)
        finally:
            try:
                if os.path.exists(tmp):
                    os.remove(tmp)
            except OSError:
                pass
    return fingerprint


def _known_hosts_corrupt_backup_path(path):
    stamp = datetime.datetime.now().strftime("%Y%m%d_%H%M%S")
    backup = "%s.corrupt-%s.bak" % (path, stamp)
    n = 2
    while os.path.exists(backup):
        backup = "%s.corrupt-%s-%d.bak" % (path, stamp, n)
        n += 1
    return backup


def _reset_corrupt_known_hosts(path, backup_path=None):
    """Сохраняет повреждённый файл как резервную копию и создаёт новый пустой."""
    with _KNOWN_HOSTS_LOCK:
        os.makedirs(os.path.dirname(path) or ".", exist_ok=True)
        actual_backup = None
        if os.path.exists(path):
            if not backup_path or os.path.exists(backup_path):
                backup_path = _known_hosts_corrupt_backup_path(path)
            os.replace(path, backup_path)
            actual_backup = backup_path
        with open(path, "wb"):
            pass
    return actual_backup


def _seed_router_host_keys_from_legacy(path, hostname):
    """При первом подключении переносит ключ этого хоста из общего known_hosts v1.10."""
    if os.path.isfile(path) or not os.path.isfile(LEGACY_KNOWN_HOSTS_FILE):
        return
    tmp = path + ".seed.tmp"
    try:
        legacy = paramiko.HostKeys(LEGACY_KNOWN_HOSTS_FILE)
        entries = legacy.lookup(hostname)
        if not entries:
            return
        host_keys = paramiko.HostKeys()
        for key_type, key in entries.items():
            host_keys.add(hostname, key_type, key)
        os.makedirs(os.path.dirname(path) or ".", exist_ok=True)
        host_keys.save(tmp)
        os.replace(tmp, path)
    except Exception:
        try:
            if os.path.exists(tmp):
                os.remove(tmp)
        except OSError:
            pass


class _SaveHostKeyPolicy:
    """Trust on first use: новый ключ хоста сохраняется, изменённый ключ отвергается Paramiko."""

    def __init__(self, log, path):
        self.log = log
        self.path = path

    def missing_host_key(self, client, hostname, key):
        try:
            fingerprint = _save_host_key(client, self.path, hostname, key, replace=False)
            self.log("ВНИМАНИЕ: SSH-ключ хоста %s сохранён при первом подключении "
                     "в %s (%s SHA256 %s). При следующем изменении ключа подключение будет отклонено."
                     % (hostname, self.path, key.get_name(), fingerprint))
        except Exception as e:
            raise RuntimeError("Не удалось сохранить SSH-ключ хоста в %s: %s" % (self.path, e)) from e


class _AcceptHostKeyPolicy:
    """Временная проверка пароля: принимает только что показанный ключ, но не пишет его на диск."""

    def __init__(self, expected_key):
        self.expected_key = expected_key

    def missing_host_key(self, client, hostname, key):
        if key.get_name() != self.expected_key.get_name() or key.asbytes() != self.expected_key.asbytes():
            raise RuntimeError("SSH-ключ хоста изменился повторно во время проверки пароля")
        client.get_host_keys().add(hostname, key.get_name(), key)


class Router:
    def __init__(self, cfg, log):
        self.cfg = cfg
        self.log = log
        self.cli = None
        self.key_prompt = cfg.get("_hostkey_prompt")
        self.known_hosts_prompt = cfg.get("_known_hosts_recreate_prompt")

    def _ask_recreate_known_hosts(self, hostkey_path, error, backup_path):
        info = {
            "router": self.cfg.get("_name") or self.cfg.get("name") or self.cfg.get("host"),
            "path": hostkey_path, "error": str(error), "backup_path": backup_path,
        }
        if not callable(self.known_hosts_prompt):
            return False
        return bool(self.known_hosts_prompt(info))

    def _connect_client(self, client, pwd, key):
        client.connect(self.cfg["host"], port=int(self.cfg["port"]), username=self.cfg["user"],
                       password=pwd, key_filename=key, timeout=15, banner_timeout=30,
                       auth_timeout=30, allow_agent=not pwd, look_for_keys=not pwd)

    def _check_new_host_key(self, new_key, pwd, key):
        """Проверяет пароль/ключ доступа по новому ключу хоста, не сохраняя его."""
        probe = paramiko.SSHClient()
        probe.set_missing_host_key_policy(_AcceptHostKeyPolicy(new_key))
        try:
            self._connect_client(probe, pwd, key)
            remote_key = probe.get_transport().get_remote_server_key()
            if (remote_key.get_name() != new_key.get_name()
                    or remote_key.asbytes() != new_key.asbytes()):
                raise RuntimeError("SSH-ключ хоста изменился повторно во время проверки пароля")
            return probe
        except Exception:
            probe.close()
            raise

    def _accept_new_host_key(self, exc, pwd, key, hostkey_path):
        host = self.cfg["host"]
        port = int(self.cfg["port"])
        hostname = _server_hostkey_name(host, port)
        old_key, new_key = exc.expected_key, exc.key
        old_type, new_type = old_key.get_name(), new_key.get_name()
        old_fp, new_fp = _key_fingerprint(old_key), _key_fingerprint(new_key)
        self.log("ВНИМАНИЕ: SSH-ключ хоста %s:%s не совпадает с сохранённым (%s -> %s, файл %s). "
                 "Проверяю пароль/ключ доступа..." % (host, port, old_type, new_type, hostkey_path))
        try:
            probe = self._check_new_host_key(new_key, pwd, key)
        except paramiko.AuthenticationException as e:
            raise RuntimeError(
                "SSH-ключ хоста %s:%s не совпадает с сохранённым, но пароль/ключ доступа не подошёл. "
                "Ключ хоста не изменён." % (host, port)) from e
        info = {
            "router": self.cfg.get("_name") or self.cfg.get("name") or host,
            "host": host, "port": port, "hostname": hostname,
            "old_type": old_type, "new_type": new_type,
            "old_fingerprint": old_fp, "new_fingerprint": new_fp,
            "known_hosts_path": hostkey_path,
        }
        if not callable(self.key_prompt):
            probe.close()
            raise RuntimeError(
                "SSH-ключ хоста %s:%s не совпадает с сохранённым. Пароль верный, но подтвердить новый ключ "
                "без окна нельзя. Запустите программу с окном (GUI), подключитесь к этому роутеру и примите "
                "новый ключ в диалоге. Файл known_hosts роутера: %s" % (host, port, hostkey_path))
        try:
            accepted = bool(self.key_prompt(info))
        except Exception:
            probe.close()
            raise
        if not accepted:
            probe.close()
            raise RuntimeError("Подключение отменено: SSH-ключ хоста %s:%s не изменён." % (host, port))
        try:
            _save_host_key(probe, hostkey_path, hostname, new_key, replace=True)
        except Exception:
            probe.close()
            raise
        probe.get_transport().set_keepalive(30)
        self.cli = probe
        self.log("SSH-ключ хоста %s обновлён пользователем (%s SHA256 %s) и сохранён в %s."
                 % (hostname, new_type, new_fp, hostkey_path))

    def connect(self):
        if paramiko is None:
            raise RuntimeError("Не установлен paramiko. Выполните: pip install paramiko")
        if not str(self.cfg.get("host", "")).strip():
            raise RuntimeError("Не указан адрес роутера (вкладка «Подключение»)")
        hostkey_path = profile_known_hosts_path(self.cfg)
        try:
            _ensure_known_hosts_dir()
            _seed_router_host_keys_from_legacy(
                hostkey_path, _server_hostkey_name(self.cfg["host"], self.cfg.get("port", 22)))
        except Exception as e:
            raise RuntimeError("Не удалось подготовить файл known_hosts роутера %s: %s"
                               % (hostkey_path, e)) from e
        c = paramiko.SSHClient()
        recreate_backup = None
        try:
            if os.path.isfile(hostkey_path):
                c.load_host_keys(hostkey_path)
        except Exception as e:
            c.close()
            backup_path = _known_hosts_corrupt_backup_path(hostkey_path)
            if not self._ask_recreate_known_hosts(hostkey_path, e, backup_path):
                raise RuntimeError(
                    "Не удалось прочитать файл известных SSH-ключей %s: %s. Файл не изменён. "
                    "Запустите программу с окном (GUI), чтобы создать новый файл."
                    % (hostkey_path, e)) from e
            recreate_backup = _reset_corrupt_known_hosts(hostkey_path, backup_path)
            self.log("ВНИМАНИЕ: файл known_hosts роутера был повреждён: %s. "
                     "Он сохранён как резервная копия: %s. Создан новый пустой файл %s; "
                     "ключ хоста будет сохранён в него при первом подключении."
                     % (e, recreate_backup or backup_path, hostkey_path))
            c = paramiko.SSHClient()
        c.set_missing_host_key_policy(_SaveHostKeyPolicy(self.log, hostkey_path))
        key = self.cfg.get("key_file") or None
        pwd = self.cfg.get("password") or None
        self.log("Подключение к %s@%s:%s ..." % (self.cfg["user"], self.cfg["host"], self.cfg["port"]))
        try:
            self._connect_client(c, pwd, key)
        except paramiko.BadHostKeyException as e:
            c.close()
            self._accept_new_host_key(e, pwd, key, hostkey_path)
            self.log("Подключено.")
            return
        except Exception:
            c.close()
            raise
        c.get_transport().set_keepalive(30)
        self.cli = c
        self.log("Подключено.")

    def close(self):
        if self.cli:
            self.cli.close()
            self.cli = None

    def _chan(self, cmd):
        ch = self.cli.get_transport().open_session()
        ch.exec_command(cmd)
        return ch

    def _wait_channel(self, ch, timeout=None, on_stdout=None, stderr_prefix=b""):
        """Читает stdout и stderr одновременно до завершения команды.

        Возвращает (код возврата, stdout, stderr). При отсутствии прогресса дольше
        timeout секунд канал закрывается и выбрасывается TimeoutError, поэтому
        зависшая команда или переполненный буфер stderr не блокируют программу навсегда.
        """
        timeout = IO_TIMEOUT if timeout is None else timeout
        out = bytearray()
        err = bytearray(stderr_prefix[-STDERR_LIMIT:])
        deadline = time.monotonic() + timeout
        try:
            while True:
                progressed = False
                while ch.recv_ready():
                    data = ch.recv(65536)
                    if not data:
                        break
                    if on_stdout is None:
                        out.extend(data)
                    else:
                        on_stdout(data)
                    progressed = True
                while ch.recv_stderr_ready():
                    data = ch.recv_stderr(65536)
                    if not data:
                        break
                    err.extend(data)
                    if len(err) > STDERR_LIMIT:
                        del err[:-STDERR_LIMIT]
                    progressed = True
                if ch.exit_status_ready() and not ch.recv_ready() and not ch.recv_stderr_ready():
                    break
                if ch.closed and not ch.recv_ready() and not ch.recv_stderr_ready():
                    break
                now = time.monotonic()
                if progressed:
                    deadline = now + timeout
                elif now >= deadline:
                    raise TimeoutError("роутер не отвечает дольше %d с: команда не завершилась" % timeout)
                else:
                    time.sleep(0.01)
            rc = ch.recv_exit_status() if ch.exit_status_ready() else -1
        finally:
            try:
                ch.close()
            except Exception:
                pass
        return rc, bytes(out), bytes(err)

    def run(self, cmd, timeout=None):
        """Короткая команда -> (код возврата, stdout, stderr)"""
        ch = self._chan(cmd)
        rc, out, err = self._wait_channel(ch, timeout=timeout)
        return rc, out.decode("utf-8", "replace"), err.decode("utf-8", "replace")

    def stream(self, cmd, timeout=None):
        """Команда с выводом в лог в реальном времени -> код возврата"""
        ch = self.cli.get_transport().open_session()
        ch.set_combine_stderr(True)
        ch.exec_command(cmd)
        buf = bytearray()

        def consume(data):
            buf.extend(data)
            while True:
                pos = buf.find(b"\n")
                if pos < 0:
                    break
                line = bytes(buf[:pos])
                del buf[:pos + 1]
                self.log("  " + line.decode("utf-8", "replace").rstrip())

        rc, _, _ = self._wait_channel(ch, timeout=timeout, on_stdout=consume)
        if buf.strip():
            self.log("  " + bytes(buf).decode("utf-8", "replace").rstrip())
        return rc

    def download(self, cmd, local_path, progress=None, compress=False, step=8 * 1024 * 1024, timeout=None):
        """Выполняет cmd на роутере и сохраняет stdout в файл (при compress - в .gz).
        Возвращает число принятых байт; sha256 данных - в self.last_sha256."""
        ch = self._chan(cmd)
        total, next_report = 0, step
        h = hashlib.sha256()
        f = gzip.open(local_path, "wb", compresslevel=3) if compress else open(local_path, "wb")

        def on_data(data):
            nonlocal total, next_report
            f.write(data)
            h.update(data)
            total += len(data)
            if progress and total >= next_report:
                progress(total)
                next_report += step

        with f:
            rc, _, raw_err = self._wait_channel(ch, timeout=timeout, on_stdout=on_data)
        err = raw_err.decode("utf-8", "replace").strip()
        if rc != 0:
            raise RuntimeError("код %s: %s %s" % (rc, cmd, err))
        self.last_sha256 = h.hexdigest()
        return total

    def upload_stream(self, cmd, reader, progress=None, step=8 * 1024 * 1024, timeout=None):
        """Отправляет данные из reader на stdin команды cmd. Возвращает число байт."""
        timeout = IO_TIMEOUT if timeout is None else timeout
        ch = self._chan(cmd)
        total, next_report = 0, step
        pre_err = bytearray()
        try:
            ch.settimeout(timeout)
            while True:
                chunk = reader.read(65536)
                if not chunk:
                    break
                # Вычитываем встречные потоки, чтобы канал не заблокировался на своём окне.
                while ch.recv_stderr_ready():
                    data = ch.recv_stderr(65536)
                    if not data:
                        break
                    pre_err.extend(data)
                    if len(pre_err) > STDERR_LIMIT:
                        del pre_err[:-STDERR_LIMIT]
                while ch.recv_ready():
                    if not ch.recv(65536):
                        break
                ch.sendall(chunk)
                total += len(chunk)
                if progress and total >= next_report:
                    progress(total)
                    next_report += step
            ch.shutdown_write()
            rc, _, raw_err = self._wait_channel(
                ch, timeout=timeout, on_stdout=lambda data: None, stderr_prefix=bytes(pre_err))
        except Exception as e:
            try:
                ch.close()
            except Exception:
                pass
            if isinstance(e, socket.timeout):
                raise TimeoutError("передача данных на роутер зависла дольше %d с: %s" % (timeout, cmd)) from e
            raise
        if rc != 0:
            err = raw_err.decode("utf-8", "replace").strip()
            raise RuntimeError("код %s: %s %s" % (rc, cmd, err))
        return total

    def upload(self, local_path, remote_path, timeout=None):
        expected = os.path.getsize(local_path)
        with open(local_path, "rb") as f:
            sent = self.upload_stream("cat > %s" % shlex.quote(remote_path), f, timeout=timeout)
        if sent != expected:
            raise RuntimeError("Файл изменился во время загрузки на роутер")
        rc, out, _ = self.run("wc -c < %s" % shlex.quote(remote_path), timeout=timeout)
        try:
            remote_size = int(out.strip() or 0)
        except ValueError:
            remote_size = -1
        if rc != 0 or remote_size != expected:
            raise RuntimeError("Размер файла на роутере не совпал, загрузка повреждена")


# ----------------------------------------------------------------------------
# Разбор списков пакетов
# ----------------------------------------------------------------------------
def parse_opkg_user_packages(status_text):
    """Пакеты, которые поставил пользователь (а не вошли в прошивку и не зависимости)."""
    pkgs = []
    for block in re.split(r"\n\s*\n", status_text):
        d = {}
        for line in block.splitlines():
            if ": " in line and not line.startswith((" ", "\t")):
                k, v = line.split(": ", 1)
                d[k] = v.strip()
        if "Package" in d:
            pkgs.append(d)
    times = collections.Counter(p.get("Installed-Time") for p in pkgs if p.get("Installed-Time"))
    base = next((p.get("Installed-Time") for p in pkgs if p["Package"] == "busybox"), None)
    if not base and times:
        base = times.most_common(1)[0][0]
    result = []
    for p in pkgs:
        status = p.get("Status", "").split()
        t = p.get("Installed-Time")
        if "user" in status and "installed" in status and t and t != base:
            result.append(p["Package"])
    return sorted(set(result))


def apk_entry(w):
    """Строка из /etc/apk/world -> (имя[@тег], имя, закреплён_ли_по_контрольной_сумме) или None.
    Примеры: 'luci-app-x' | 'pkg=1.2-r1' | 'pkg@testing' | 'pkg><Q1abc...=' (поставлен из файла .apk).
    Записи '!pkg' (конфликты) и '.virtual' (виртуальные пакеты) пропускаются."""
    w = (w or "").strip()
    if not w or w[0] in "!.-":
        return None
    m = re.match(r"^([A-Za-z0-9][A-Za-z0-9._+-]*)(@[A-Za-z0-9._-]+)?([<>=~].*)?$", w)
    if not m:
        return None
    return m.group(1) + (m.group(2) or ""), m.group(1), "><" in (m.group(3) or "")


def normalize_user_packages(manager, items):
    """Список «своих» пакетов без версий и контрольных сумм (для apk); для opkg - как есть."""
    if manager != "apk":
        return list(items)
    return sorted({e[0] for e in map(apk_entry, items) if e})


def match_archive_package(manager, filename, known_names):
    """Возвращает имя пакета-владельца файла .apk/.ipk или None.

    Из нескольких подходящих имён выбирается самое длинное, поэтому файл
    dnsmasq-full-*.apk никогда не будет приписан пакету dnsmasq.
    """
    base = os.path.basename(str(filename or ""))
    if manager == "apk":
        suffix, sep = ".apk", "-"
    elif manager == "opkg":
        suffix, sep = ".ipk", "_"
    else:
        return None
    if not base.endswith(suffix):
        return None
    stem = base[:-len(suffix)]
    best = None
    for name in known_names:
        name = str(name or "")
        if not name:
            continue
        prefix = name + sep
        if stem.startswith(prefix) and len(stem) > len(prefix):
            if best is None or len(name) > len(best):
                best = name
    return best


SERVICE_NAME_RE = re.compile(r"^[A-Za-z0-9][A-Za-z0-9._@+-]*$")
# Эти службы не включаем/выключаем и не перезапускаем: можно потерять связь с роутером или сломать загрузку
SERVICE_PROTECT = {"boot", "sysinit", "done", "network", "dropbear", "system", "log", "umount", "sysctl",
                   "urandom_seed", "led", "urngd"}


def collect_services(r):
    """Состояние служб роутера: какие init-скрипты включены (есть симлинк /etc/rc.d/S??имя) и какие запущены.
    Скрипты при этом НЕ выполняются: только чтение каталогов и `ubus call service list`."""
    _, out, _ = r.run('for f in /etc/init.d/*; do [ -f "$f" ] || continue; n=${f##*/}; '
                      'if ls /etc/rc.d/S[0-9][0-9]$n >/dev/null 2>&1; then echo "$n 1"; else echo "$n 0"; fi; done')
    enabled = {}
    for line in out.splitlines():
        parts = line.split()
        if len(parts) == 2 and parts[1] in ("0", "1") and SERVICE_NAME_RE.match(parts[0]):
            enabled[parts[0]] = parts[1] == "1"
    running = []
    try:
        data = json.loads(r.run("ubus call service list 2>/dev/null")[1] or "{}")
        for name, v in data.items():
            if any((i or {}).get("running") for i in ((v or {}).get("instances") or {}).values()):
                running.append(name)
    except Exception:
        pass
    return {"enabled": enabled, "running": sorted(running)}


def infer_services(r, pm, packages):
    """Для backup'ов старых версий (без сведений о службах): init-скрипты пакетов, установленных пользователем."""
    items = packages.get("user_installed", [])
    names = [e[1] for e in map(apk_entry, items) if e] if pm == "apk" else list(items)
    found = set()
    for pkg in dict.fromkeys(names):
        cmd = ("apk info -L %s" if pm == "apk" else "opkg files %s") % shlex.quote(pkg)
        _, out, _ = r.run(cmd + " 2>/dev/null")
        for line in out.splitlines():
            m = re.search(r"(?:^|/)etc/init\.d/([A-Za-z0-9][A-Za-z0-9._@+-]*)\s*$", line.strip())
            if m:
                found.add(m.group(1))
    return sorted(found)


def restore_services(r, src, pm, packages, log, restart):
    """Возвращает службам состояние из backup'а. restart=True - ещё и перезапустить запущенные (если роутер не перезагружается)."""
    path = os.path.join(src, "services.json")
    if os.path.isfile(path):
        with open(path, "r", encoding="utf-8") as f:
            data = json.load(f)
        enabled, running = data.get("enabled", {}), set(data.get("running", []))
    else:
        log("В этом backup'е нет сведений о службах (создан старой версией программы). "
            "Включаю службы пакетов, установленных пользователем.")
        enabled = {n: True for n in infer_services(r, pm, packages)}
        running = set(enabled)
    _, ls, _ = r.run("ls /etc/init.d 2>/dev/null")
    exist = set(ls.split())
    _, rd, _ = r.run("ls /etc/rc.d 2>/dev/null")
    now_on = set(m.group(1) for m in (re.match(r"^S\d+(.+)$", x) for x in rd.split()) if m)
    on, off, missing = [], [], []
    for name in sorted(enabled):
        want = enabled[name]
        if name in SERVICE_PROTECT or not SERVICE_NAME_RE.match(name):
            continue
        if name not in exist:
            if want:
                missing.append(name)
            continue
        if want and name not in now_on:
            if r.run("/etc/init.d/%s enable" % shlex.quote(name))[0] == 0:
                on.append(name)
        elif not want and name in now_on:
            if r.run("/etc/init.d/%s disable" % shlex.quote(name))[0] == 0:
                off.append(name)
    log("Службы: включено %d%s; выключено %d%s" % (
        len(on), " (%s)" % ", ".join(on) if on else "", len(off), " (%s)" % ", ".join(off) if off else ""))
    if restart:
        for name in sorted(running):
            if (name in exist and name not in SERVICE_PROTECT and SERVICE_NAME_RE.match(name)
                    and enabled.get(name, True)):
                log("Перезапускаю службу: " + name)
                r.run("/etc/init.d/%s restart >/dev/null 2>&1" % shlex.quote(name))
    if missing:
        log("ВНИМАНИЕ: службы из backup'а не найдены на роутере (не установлены их пакеты): %s. "
            "Установите пакеты и запустите восстановление ещё раз, оставив отмеченной только "
            "«Восстановить службы»." % ", ".join(missing))
    return on, off, missing


def detect_pm(r):
    if r.run("command -v apk >/dev/null 2>&1 && [ -f /etc/apk/world ]")[0] == 0:
        return "apk"
    if r.run("command -v opkg >/dev/null 2>&1")[0] == 0:
        return "opkg"
    return None


# ----------------------------------------------------------------------------
# BACKUP
# ----------------------------------------------------------------------------
_WINDOWS_RESERVED = ({"CON", "PRN", "AUX", "NUL"}
                     | {"COM%d" % i for i in range(1, 10)}
                     | {"LPT%d" % i for i in range(1, 10)})


def _is_reserved_windows_name(s):
    base = str(s or "").split(".", 1)[0].rstrip(" .").upper()
    return base in _WINDOWS_RESERVED


def safe_name(s):
    s = re.sub(r"[^A-Za-z0-9._-]", "_", s)
    return ("_" + s) if _is_reserved_windows_name(s) else s


def sanitize_name(s):
    """Имя папки для Windows: допускает кириллицу и пробелы, убирает запрещённые символы."""
    s = re.sub(r'[\\/:*?"<>|\x00-\x1f]', "_", s or "")
    s = s.strip(" .")
    if s and _is_reserved_windows_name(s):
        s = "_" + s
    return s


# --- шаблоны имени backup'а --------------------------------------------------
TEMPLATE_HELP = [
    ("{router}", "название роутера в программе"),
    ("{hostname}", "имя роутера (hostname)"),
    ("{ip}", "адрес роутера, как в настройках"),
    ("{model}", "модель устройства"),
    ("{board}", "кодовое имя платы (board_name)"),
    ("{version}", "версия OpenWrt, напр. 23.05.3"),
    ("{target}", "платформа прошивки, напр. ramips/mt7621"),
    ("{date}", "дата и время: 2026-11-22_14-30-05"),
    ("{ymd}", "дата: 2026-11-22"),
    ("{dmy}", "дата: 22-11-2026"),
    ("{time}", "время: 14-30-05"),
    ("{hm}", "часы-минуты: 14-30"),
    ("{year} {month} {day}", "год, месяц, день по отдельности"),
    ("{hour} {min} {sec}", "часы, минуты, секунды по отдельности"),
    ("{weekday}", "день недели: Пн, Вт ... Вс"),
    ("{week}", "номер недели в году"),
    ("{n}  {n3}", "порядковый номер backup'а этого роутера: 7 / 007"),
    ("{kind}", "auto - по расписанию, manual - вручную"),
    ("{pc}", "имя этого компьютера"),
    ("{user}", "пользователь SSH"),
]

TEMPLATE_PRESETS = [
    "{hostname}_{date}",
    "{hostname}_{ymd}",
    "{hostname}_{ymd}_{hm}",
    "{hostname}_{model}_{date}",
    "{hostname}_{version}_{ymd}",
    "{hostname}_{n3}_{ymd}",
    "{hostname}_{kind}_{date}",
    "{ymd}_{hostname}_{kind}",
    "{hostname}_{weekday}_{ymd}_{hm}",
    "backup_{hostname}_{dmy}_{hm}",
    "{ip}_{date}",
    "{pc}_{hostname}_{date}",
]

_WEEKDAYS = ("Пн", "Вт", "Ср", "Чт", "Пт", "Сб", "Вс")


def count_backups(root):
    return len(list_backups(root))


def template_context(now, hostname, ip, info=None, user="", kind="manual", n=1, router=""):
    """Значения всех подстановок шаблона имени."""
    info = info or {}

    def clean(v):
        return re.sub(r"\s+", "_", str(v or "").strip())

    return {
        "router": clean(router) or clean(hostname or ip),
        "hostname": clean(hostname or ip),
        "ip": ip,
        "model": clean(info.get("model")) or "model",
        "board": clean(info.get("board")) or "board",
        "version": clean(info.get("version")) or "ver",
        "target": clean(str(info.get("target") or "").replace("/", "-")) or "target",
        "date": now.strftime("%Y-%m-%d_%H-%M-%S"),
        "ymd": now.strftime("%Y-%m-%d"),
        "dmy": now.strftime("%d-%m-%Y"),
        "time": now.strftime("%H-%M-%S"),
        "hm": now.strftime("%H-%M"),
        "year": now.strftime("%Y"), "month": now.strftime("%m"), "day": now.strftime("%d"),
        "hour": now.strftime("%H"), "min": now.strftime("%M"), "sec": now.strftime("%S"),
        "weekday": _WEEKDAYS[now.weekday()],
        "week": now.strftime("%W"),
        "n": str(n), "n3": "%03d" % n,
        "kind": kind,
        "pc": clean(os.environ.get("COMPUTERNAME") or socket.gethostname()),
        "user": clean(user),
    }


def expand_template(template, ctx):
    """Подставляет {ключи}. Возвращает (имя, список неизвестных ключей)."""
    unknown = []

    def sub(m):
        k = m.group(1)
        if k in ctx:
            return ctx[k]
        unknown.append(m.group(0))
        return m.group(0)
    return re.sub(r"\{(\w+)\}", sub, template), unknown


def make_backup_dir(template, ctx, root):
    """Создаёт уникальную папку backup'а по шаблону."""
    template = (template or "").strip() or DEFAULTS["backup_name"]
    name, _ = expand_template(template, ctx)
    name = sanitize_name(name) or sanitize_name("%s_%s" % (ctx["hostname"], ctx["date"]))
    base, n = name, 2
    while os.path.exists(os.path.join(root, name)):
        name = "%s_%d" % (base, n)
        n += 1
    path = os.path.join(root, name)
    os.makedirs(path)
    return name, path


FLASH_LIMIT = 128 * 1024 ** 3      # раздел крупнее этого не дампится
PROTECTED_NAMES = (
    "u-boot", "uboot", "bootloader", "preloader", "bl2", "bl31", "fip", "spl",
    "boot", "boot0", "boot1", "boot2", "recovery", "art", "factory", "cal", "calibration",
    "frq", "radio", "modem", "modemst", "fsg", "nvram", "nvmem", "mac", "macaddr", "serial",
    "product", "persist", "persistdata", "misc", "dtbo", "vbmeta", "tee", "trust",
    "key", "keys", "keystore", "keymaster", "rpm", "hyp", "abl", "xbl", "aop", "devinfo",
    "prov", "provision", "fota", "ota", "env", "config", "rf", "wifi", "bt", "board",
)


def is_protected_partition(name, device=""):
    """True для загрузчиков, boot-разделов, калибровок и прочих опасных для записи разделов."""
    raw = ("%s %s" % (name or "", os.path.basename(str(device or "")))).lower()
    compact = re.sub(r"[^a-z0-9]+", "", raw)
    for word in PROTECTED_NAMES:
        token = re.sub(r"[^a-z0-9]+", "", word.lower())
        if token and token in compact:
            return True
    return False


def fmt_size(n):
    if n >= 1024 ** 3:
        return "%.2f ГБ" % (n / 1024.0 ** 3)
    if n < 1024 * 1024:
        return "%.1f КБ" % (n / 1024.0)
    return "%.1f МБ" % (n / 1048576.0)


def dump_flash(r, dest, log):
    """Дамп разделов в mtd/*.bin.gz. Возвращает (записи для manifest, список ошибок)."""
    out_dir = os.path.join(dest, "mtd")
    os.makedirs(out_dir, exist_ok=True)
    entries = []
    errors = []

    def fetch(label, size, candidates, kind, index, device, name):
        src = None
        for cand in candidates:
            if r.run("[ -r %s ]" % cand)[0] == 0:
                src = cand
                break
        if not src:
            log("  %s: нет доступного устройства (%s), пропускаю" % (label, ", ".join(candidates)))
            errors.append("%s: нет доступного устройства" % label)
            return
        fname = "%s.bin.gz" % safe_name(label)
        path = os.path.join(out_dir, fname)
        log("Дамп %s (%s) через %s, сжатие gzip ..." % (label, fmt_size(size), src))
        log("  свободно на диске ПК: %s" % fmt_size(shutil.disk_usage(out_dir).free))
        try:
            got = r.download("cat %s" % src, path, compress=True, step=max(8 * 1024 * 1024, size // 20),
                             progress=lambda n: log("  ... %s из %s" % (fmt_size(n), fmt_size(size))))
        except Exception as e:
            log("  не удалось: %s" % e)
            errors.append("%s: %s" % (label, e))
            if os.path.exists(path):
                os.remove(path)
            return
        csize = os.path.getsize(path)
        if size and got != size:
            log("  ОШИБКА: получено %d байт, ожидалось %d" % (got, size))
            errors.append("%s: получено %d байт из %d" % (label, got, size))
        log("  готово: %s (%s -> %s, x%.1f)" % (fname, fmt_size(got), fmt_size(csize),
                                                 got / float(csize or 1)))
        entries.append({"file": fname, "kind": kind, "index": index, "device": device,
                        "name": name, "size": got, "sha256": r.last_sha256})

    _, mtd, _ = r.run("cat /proc/mtd 2>/dev/null")
    parts = []
    for line in mtd.splitlines():
        m = re.match(r'\s*mtd(\d+):\s+([0-9a-fA-F]+)\s+([0-9a-fA-F]+)\s+"(.*)"', line)
        if m:
            parts.append((m.group(1), int(m.group(2), 16), m.group(4)))
    if parts:
        with open(os.path.join(out_dir, "proc_mtd.txt"), "w", encoding="utf-8") as f:
            f.write(mtd)
        log("Найдено MTD-разделов: %d" % len(parts))
        for n, size, name in parts:
            # mtdNro - защищённое от записи устройство, надёжнее остальных
            fetch("mtd%s_%s" % (n, name), size,
                  ["/dev/mtd%sro" % n, "/dev/mtdblock%s" % n, "/dev/mtd%s" % n],
                  "mtd", n, "/dev/mtd%s" % n, name)
        return entries, errors

    # MTD нет (eMMC / SD / x86): блочные разделы
    log("В /proc/mtd разделов нет (устройство не на MTD-флеш). Пробую блочные разделы...")
    _, pt, _ = r.run("cat /proc/partitions 2>/dev/null")
    found = False
    for line in pt.splitlines():
        m = re.match(r"\s*\d+\s+\d+\s+(\d+)\s+((?:mmcblk\d+(?:p\d+|boot\d+)|sd[a-z]+\d+|nvme\d+n\d+p\d+))\s*$", line)
        if not m:
            continue
        found = True
        size = int(m.group(1)) * 1024
        name = m.group(2)
        if size > FLASH_LIMIT:
            log("  %s: %s - слишком большой, пропускаю (лимит %s)" % (name, fmt_size(size), fmt_size(FLASH_LIMIT)))
            continue
        fetch(name, size, ["/dev/%s" % name], "block", "", "/dev/%s" % name, name)
    if not found:
        log("Подходящих разделов для дампа не найдено.")
    return entries, errors


def _busy_devices(r):
    """Возвращает (номера major:minor, имена устройств), занятые монтированием или swap."""
    _, mi, _ = r.run("cat /proc/self/mountinfo")
    nums, names = set(), set()
    for line in mi.splitlines():
        left, sep, right = line.partition(" - ")
        f = left.split()
        if len(f) > 2:
            nums.add(f[2])
        if sep:
            rf = right.split()
            if len(rf) > 1 and rf[1].startswith("/"):
                names.add(os.path.basename(rf[1]))
    _, swaps, _ = r.run("cat /proc/swaps 2>/dev/null")
    for line in swaps.splitlines()[1:]:
        parts = line.split()
        if parts and parts[0].startswith("/"):
            names.add(os.path.basename(parts[0]))
    return nums, names


def restore_flash(r, src, entries, log):
    """Пишет сохранённые дампы обратно. Занятые (смонтированные) и загрузчики пропускаются."""
    errors = []
    if not entries:
        log("В этом backup'е нет дампов разделов.")
        return errors
    mounted_nums, mounted_names = _busy_devices(r)
    _, mtd, _ = r.run("cat /proc/mtd 2>/dev/null")
    cur_mtd = {}
    for line in mtd.splitlines():
        m = re.match(r'\s*mtd(\d+):\s+([0-9a-fA-F]+)\s+([0-9a-fA-F]+)\s+"(.*)"', line)
        if m:
            cur_mtd[m.group(1)] = (m.group(4), int(m.group(2), 16))
    log("=== Восстановление разделов из дампов ===")
    for e in entries:
        label = str(e.get("file") or "")
        if not label or label != os.path.basename(label):
            log("Некорректное имя файла дампа в manifest, пропускаю: %r" % (label,))
            continue
        path = os.path.join(src, "mtd", label)
        if not os.path.isfile(path):
            log("%s: файла нет, пропускаю" % label)
            continue
        size = e.get("size")
        expected_sha = str(e.get("sha256") or "").lower()
        if (not isinstance(size, int) or isinstance(size, bool) or size <= 0
                or not re.fullmatch(r"[0-9a-f]{64}", expected_sha)):
            log("%s: некорректные размер или SHA-256 в manifest, пропускаю" % label)
            continue
        kind = e.get("kind")
        if kind == "mtd":
            idx = str(e.get("index") or "")
            name = str(e.get("name") or "")
            if not idx.isdigit():
                log("%s: некорректный номер MTD-раздела, пропускаю" % label)
                continue
            cur = cur_mtd.get(idx)
            if not cur or cur[0] != name or cur[1] != size:
                log("%s: раздел mtd%s на роутере другой, пропускаю" % (label, idx))
                continue
            if is_protected_partition(name, "/dev/mtd%s" % idx):
                log("%s: защищённый раздел (%s), не трогаю" % (label, name))
                continue
            if (("31:%s" % idx) in mounted_nums or ("mtdblock%s" % idx) in mounted_names
                    or ("mtd%s" % idx) in mounted_names):
                log("%s: раздел используется системой (смонтирован), пропускаю" % label)
                continue
            _, ubi, _ = r.run("ls -d /sys/class/mtd/mtd%s/ubi* 2>/dev/null" % idx)
            if ubi.strip():
                log("%s: раздел используется системой (UBI), пропускаю" % label)
                continue
            wcmd = "mtd write - /dev/mtd%s" % idx
            vdev = "/dev/mtd%sro" % idx
        elif kind == "block":
            dev = str(e.get("device") or "")
            base = os.path.basename(dev)
            if (not re.fullmatch(r"(?:mmcblk\d+p\d+|sd[a-z]+\d+|nvme\d+n\d+p\d+)", base)
                    or dev != "/dev/" + base):
                log("%s: некорректное блочное устройство %r, пропускаю" % (label, dev))
                continue
            if is_protected_partition(e.get("name") or base, base):
                log("%s: защищённый раздел (%s), не трогаю" % (label, e.get("name") or base))
                continue
            rc, mm, _ = r.run("cat /sys/class/block/%s/dev 2>/dev/null" % shlex.quote(base))
            if rc != 0 or not mm.strip():
                log("%s: устройство %s не найдено, пропускаю" % (label, dev))
                continue
            if mm.strip() in mounted_nums or base in mounted_names:
                log("%s: раздел %s смонтирован (используется системой), писать в него нельзя - пропускаю. "
                    "Его можно записать с ПК: «Распаковать дампы на ПК» + запись образа на карту/диск." % (label, dev))
                continue
            _, holders, _ = r.run("ls -A /sys/class/block/%s/holders 2>/dev/null" % shlex.quote(base))
            if holders.strip():
                log("%s: раздел %s занят device-mapper/md/loop, пропускаю" % (label, dev))
                continue
            wcmd = "cat > %s && sync" % shlex.quote(dev)
            vdev = dev
        else:
            log("%s: неизвестный тип раздела %r, пропускаю" % (label, kind))
            continue
        log("Пишу %s -> %s (%s) ..." % (label, e.get("name") or label, fmt_size(size)))
        try:
            with gzip.open(path, "rb") as g:
                r.upload_stream(wcmd, g, step=max(8 * 1024 * 1024, size // 20),
                                progress=lambda n, size=size: log(
                                    "  ... %s из %s" % (fmt_size(n), fmt_size(size))))
            r.run("sync")
            log("  проверяю контрольную сумму...")
            _, out, _ = r.run("head -c %d %s | sha256sum" % (size, shlex.quote(vdev)))
            if out.split()[:1] == [expected_sha]:
                log("  OK, данные совпали")
            else:
                log("  ОШИБКА: контрольная сумма не совпала после записи!")
                errors.append("%s: контрольная сумма не совпала после записи" % label)
        except Exception as ex:
            log("  не удалось: %s" % ex)
            errors.append("%s: %s" % (label, ex))
    return errors


def unpack_dumps(cfg, log, name):
    """Распаковывает mtd/*.bin.gz выбранного backup'а в .bin рядом (для записи с ПК)."""
    d = os.path.join(backup_path(name, cfg["_root"]), "mtd")
    if not os.path.isdir(d):
        raise RuntimeError("В backup'е нет папки с дампами")
    count = 0
    for fn in sorted(os.listdir(d)):
        if not fn.endswith(".gz"):
            continue
        out = os.path.join(d, fn[:-3])
        if os.path.exists(out):
            log("%s уже распакован" % fn)
            continue
        log("Распаковка %s ..." % fn)
        try:
            with gzip.open(os.path.join(d, fn), "rb") as fi, open(out, "wb") as fo:
                shutil.copyfileobj(fi, fo, 1024 * 1024)
            count += 1
        except Exception as e:
            log("  не удалось: %s" % e)
            if os.path.exists(out):
                os.remove(out)
    log("Распаковано файлов: %d (папка %s)" % (count, d))


def check_tar(path):
    with tarfile.open(path, "r:gz") as t:
        n = len(t.getnames())
    if n == 0:
        raise RuntimeError("Архив пустой: " + path)
    return n



def remote_tar_stream_command(paths, remote_archive, status_file):
    """Create a remote tar.gz and stream it to the local machine.
    BusyBox tar may return 1 for warnings about files changing during backup.
    Accept that only when gzip and the tar directory are still readable.
    """
    clean = []
    for item in paths:
        item = str(item).strip().lstrip("/")
        if not item or item == "." or ".." in item.split("/"):
            continue
        clean.append(item)
    if not clean:
        raise ValueError("Не указаны пути для архивации")
    checks = " ".join(
        '[ -e %s ] || [ -L %s ] && set -- "$@" %s;' %
        (shlex.quote("/" + x), shlex.quote("/" + x), shlex.quote(x))
        for x in clean
    )
    archive_q = shlex.quote(remote_archive)
    status_q = shlex.quote(status_file)
    return (
        'rm -f {a} {st}; set --; {checks} '
        '[ "$#" -gt 0 ] || exit 2; '
        'tar -czpf {a} -C / "$@" >/dev/null 2>&1; trc=$?; '
        '[ "$trc" -le 1 ] || exit "$trc"; '
        '[ -s {a} ] || exit 1; '
        'gzip -t {a} >/dev/null 2>&1 || exit 1; '
        'tar -tzf {a} >/dev/null 2>&1 || exit 1; '
        'printf "%s" "$trc" > {st}; '
        'cat {a}; rc=$?; rm -f {a}; exit "$rc"'
    ).format(a=archive_q, st=status_q, checks=checks)



def log_remote_tar_status(r, status_file, label, log):
    rc, value, _ = r.run("cat %s 2>/dev/null; rm -f %s" %
                         (shlex.quote(status_file), shlex.quote(status_file)))
    if rc == 0 and value.strip() not in ("", "0"):
        log("ПРЕДУПРЕЖДЕНИЕ: tar завершился с кодом %s для %s, но gzip и структура архива проверены." %
            (value.strip(), label))


def do_backup(cfg, log, trigger="manual"):
    dest = None
    manifest_written = False
    r = Router(cfg, log)
    r.connect()
    try:
        now = datetime.datetime.now()
        stamp = now.strftime("%Y-%m-%d_%H-%M-%S")

        # --- информация о системе (нужна заранее: имя роутера идёт в имя backup'а)
        _, board, _ = r.run("ubus call system board 2>/dev/null")
        _, release, _ = r.run("cat /etc/openwrt_release 2>/dev/null")
        hostname = ""
        info = {}
        try:
            b = json.loads(board)
            hostname = b.get("hostname", "")
            rel = b.get("release") or {}
            info = {"model": b.get("model"), "board": b.get("board_name"),
                    "version": rel.get("version"), "target": rel.get("target")}
        except Exception:
            pass
        if not hostname:
            hostname = r.run("uname -n")[1].strip()

        ctx = template_context(now, hostname, cfg["host"], info, cfg.get("user", ""), trigger,
                               count_backups(cfg["_root"]) + 1, cfg.get("_name", ""))
        name, dest = make_backup_dir(cfg.get("backup_name"), ctx, cfg["_root"])
        log("Папка backup'а: " + dest)

        manifest = {"name": name, "host": cfg["host"], "hostname": hostname,
                    "created": stamp, "trigger": trigger,
                    "router": cfg.get("_name", ""), "app_version": APP_VERSION, "files": []}
        backup_errors = []

        with open(os.path.join(dest, "system_board.json"), "w", encoding="utf-8") as f:
            f.write(board)
        with open(os.path.join(dest, "openwrt_release.txt"), "w", encoding="utf-8") as f:
            f.write(release)
        try:
            b = json.loads(board)
            manifest["board"] = b.get("board_name")
            manifest["model"] = b.get("model")
            manifest["release"] = (b.get("release") or {}).get("description")
            manifest["target"] = (b.get("release") or {}).get("target")
            log("Устройство: %s, %s" % (manifest["model"], manifest["release"]))
        except Exception:
            pass

        # --- настройки (sysupgrade -b)
        log("Создаю архив настроек (sysupgrade -b)...")
        tmp = "/tmp/_owrt_cfg_backup.tar.gz"
        rc, _, err = r.run("sysupgrade -b %s" % tmp)
        if rc != 0:
            raise RuntimeError("sysupgrade -b не сработал: " + err)
        local_cfg = os.path.join(dest, "config-backup.tar.gz")
        size = r.download("cat %s" % tmp, local_cfg)
        r.run("rm -f %s" % tmp)
        n = check_tar(local_cfg)
        log("Настройки: %d файлов, %d байт" % (n, size))
        manifest["files"].append("config-backup.tar.gz")

        # --- пакеты
        pm = detect_pm(r)
        manifest["package_manager"] = pm
        packages = {"manager": pm, "user_installed": [], "all_installed": []}
        if pm == "opkg":
            _, status, _ = r.run("cat /usr/lib/opkg/status")
            packages["user_installed"] = parse_opkg_user_packages(status)
            _, allp, _ = r.run("opkg list-installed")
            packages["all_installed"] = [l for l in allp.splitlines() if l.strip()]
            packages["installed_names"] = sorted(set(
                l.split()[0] for l in packages["all_installed"] if l.split()))
            with open(os.path.join(dest, "opkg_status.txt"), "w", encoding="utf-8") as f:
                f.write(status)
        elif pm == "apk":
            _, world, _ = r.run("cat /etc/apk/world")
            ents = [e for e in map(apk_entry, world.split()) if e]
            packages["user_installed"] = sorted(set(e[0] for e in ents))
            packages["local_pinned"] = sorted(set(e[1] for e in ents if e[2]))
            packages["world_raw"] = sorted(set(world.split()))
            if packages["local_pinned"]:
                log("ВНИМАНИЕ: %d пакетов поставлены из файлов .apk / сторонних источников и в обычных "
                    "репозиториях их, скорее всего, нет: %s. Сами пакеты в backup не входят - при "
                    "восстановлении их придётся ставить вручную." % (
                        len(packages["local_pinned"]), ", ".join(packages["local_pinned"])))
            _, allp, _ = r.run("apk list -I 2>/dev/null || apk info -v")
            packages["all_installed"] = [l for l in allp.splitlines() if l.strip()]
            _, inames, _ = r.run("apk info 2>/dev/null")
            packages["installed_names"] = sorted(set(
                x.strip() for x in inames.splitlines()
                if x.strip() and re.match(r"^[A-Za-z0-9][A-Za-z0-9._+:-]*$", x.strip())))
        else:
            log("ВНИМАНИЕ: opkg/apk не найден, пакеты не сохранены.")
            backup_errors.append("не найден менеджер пакетов opkg/apk")
        with open(os.path.join(dest, "packages.json"), "w", encoding="utf-8") as f:
            json.dump(packages, f, ensure_ascii=False, indent=2)
        with open(os.path.join(dest, "packages_user_installed.txt"), "w", encoding="utf-8") as f:
            f.write("\n".join(packages["user_installed"]) + "\n")
        # Простое имя файла для ручного просмотра списка пользовательских пакетов.
        with open(os.path.join(dest, "user_packages.txt"), "w", encoding="utf-8") as f:
            f.write("\n".join(packages["user_installed"]) + "\n")
        manifest["files"] += ["packages.json", "packages_user_installed.txt", "user_packages.txt"]
        log("Пакеты (%s): всего %d, установлено пользователем %d" % (
            pm, len(packages["all_installed"]), len(packages["user_installed"])))

        # --- автономный набор установочных файлов ВСЕХ установленных пакетов.
        # Пакеты, уже встроенные в образ прошивки, могут отсутствовать в репозиториях;
        # для них это будет явно отражено в offline_packages.json.
        if pm:
            pkg_tmp = "/tmp/_owrt_package_files"
            r.run("rm -rf %s; mkdir -p %s" % (shlex.quote(pkg_tmp), shlex.quote(pkg_tmp)))
            if pm == "opkg":
                package_names = []
                for line in packages.get("all_installed", []):
                    m = re.match(r"^([^ ]+)\s+-\s+(.+)$", line.strip())
                    if m:
                        package_names.append((m.group(1), m.group(2)))
                if not package_names:
                    package_names = [(x, "") for x in packages.get("user_installed", [])]
            else:
                # apk info возвращает имена всех реально установленных пакетов.
                package_names = [(x, "") for x in packages.get("installed_names", [])]
                if not package_names:
                    _, installed_names, _ = r.run("apk info 2>/dev/null")
                    package_names = [(x.strip(), "") for x in installed_names.splitlines() if x.strip()]
                    if not package_names:
                        package_names = [(x, "") for x in packages.get("user_installed", [])]

            saved, unavailable = [], []
            total = len(package_names)
            for idx, (pkg_name, pkg_version) in enumerate(package_names, 1):
                if not re.match(r"^[A-Za-z0-9][A-Za-z0-9._+:-]*$", pkg_name):
                    unavailable.append(pkg_name)
                    continue
                log("Сохраняю пакетный архив [%d/%d]: %s" % (idx, total, pkg_name))
                if pm == "apk":
                    # APK-репозитории выбирают подходящую для текущей системы сборку.
                    cmd = "apk fetch -o %s %s" % (shlex.quote(pkg_tmp), shlex.quote(pkg_name))
                else:
                    # opkg download сохраняет сам IPK; пакет уже установлен и его
                    # зависимости также перебираются в общем списке.
                    cmd = "cd %s && opkg download %s" % (shlex.quote(pkg_tmp), shlex.quote(pkg_name))
                if r.run(cmd)[0] == 0:
                    saved.append(pkg_name)
                else:
                    unavailable.append(pkg_name)

            # Фиксируем точное соответствие "пакет -> файл установщика": по имени
            # пакета с дефисом нельзя надёжно отличить dnsmasq от dnsmasq-full.
            _, files_out, _ = r.run(
                "for f in %s/*.apk %s/*.ipk; do [ -f \"$f\" ] && basename \"$f\"; done"
                % (shlex.quote(pkg_tmp), shlex.quote(pkg_tmp)))
            archive_files = sorted(set(x.strip() for x in files_out.splitlines() if x.strip()))
            known_names = (set(n for n, _ in package_names) | set(saved) | set(unavailable)
                           | set(packages.get("user_installed", [])))
            archived_files = {}
            for fn in archive_files:
                owner = match_archive_package(pm, fn, known_names)
                if owner:
                    archived_files.setdefault(owner, []).append(fn)
            archived_files = {k: sorted(set(v)) for k, v in sorted(archived_files.items())}
            unresolved = sorted(set(saved) - set(archived_files))
            if unresolved:
                log("ОШИБКА: не удалось сопоставить имена файлов для пакетов: %s"
                    % ", ".join(unresolved[:20]))
                backup_errors.append("не сопоставлены файлы пакетов: " + ", ".join(unresolved[:20]))

            # Сохраняем также сведения package manager для диагностики/ручного восстановления.
            r.run("mkdir -p %s/meta" % shlex.quote(pkg_tmp))
            r.run("cp -a /usr/lib/opkg/status %s/meta/opkg-status 2>/dev/null; "
                  "cp -a /etc/opkg %s/meta/opkg-config 2>/dev/null; "
                  "cp -a /etc/apk/world %s/meta/apk-world 2>/dev/null; "
                  "cp -a /lib/apk/db %s/meta/apk-db 2>/dev/null; "
                  "cp -a /etc/apk/repositories* %s/meta/ 2>/dev/null" %
                  tuple([shlex.quote(pkg_tmp)] * 5))
            local_pkgs = os.path.join(dest, "package-files.tar.gz")
            archive_created, pkg_archive_error = False, None
            try:
                rc, _, err = r.run("tar -C /tmp -czf /tmp/_owrt_package_files.tar.gz _owrt_package_files")
                if rc == 0:
                    size = r.download("cat /tmp/_owrt_package_files.tar.gz", local_pkgs)
                    manifest["files"].append("package-files.tar.gz")
                    archive_created = True
                    log("Отдельные APK/IPK сохранены: %d пакетов, архив %d байт" % (len(saved), size))
                else:
                    pkg_archive_error = "tar завершился с кодом %d: %s" % (rc, err.strip())
            except Exception as e:
                pkg_archive_error = str(e)
            if pkg_archive_error:
                log("ОШИБКА: не удалось получить архив пакетов: " + pkg_archive_error)
                backup_errors.append("архив пакетов: " + pkg_archive_error)
                try:
                    if os.path.exists(local_pkgs):
                        os.remove(local_pkgs)
                except OSError:
                    pass
            missing_archive = sorted(set(unavailable) | set(unresolved))
            offline_info = {"manager": pm, "installed_count": len(package_names),
                            "archived": sorted(set(saved)), "not_archived": sorted(set(unavailable)),
                            "unresolved": unresolved, "archive_created": archive_created,
                            "archive_files": archive_files, "archived_files": archived_files,
                            "offline_complete": bool(archive_created and not missing_archive
                                                     and not pkg_archive_error)}
            with open(os.path.join(dest, "offline_packages.json"), "w", encoding="utf-8") as f:
                json.dump(offline_info, f, ensure_ascii=False, indent=2)
            manifest["files"].append("offline_packages.json")
            if missing_archive:
                log("ВНИМАНИЕ: %d из %d пакетов не удалось включить в автономный архив." %
                    (len(missing_archive), len(package_names)))
                with open(os.path.join(dest, "packages_without_archive.txt"), "w", encoding="utf-8") as f:
                    f.write("\n".join(missing_archive) + "\n")
                manifest["files"].append("packages_without_archive.txt")
            try:
                r.run("rm -rf %s /tmp/_owrt_package_files.tar.gz" % shlex.quote(pkg_tmp))
            except Exception:
                pass

        # --- полный офлайн-снимок установленной пользовательской части rootfs.
        # В него входят бинарные файлы, библиотеки, данные пакетов и package DB.
        # Базовая прошивка (/rom), загрузчик, ядро и служебные FS не копируются.
        # Такой снимок предназначен для восстановления на ТОЧНО такой же плате
        # и той же версии/target OpenWrt.
        system_paths = ["etc", "bin", "sbin", "lib", "usr", "www", "opt", "srv",
                        "var", "home", "root", "mnt"]
        log("Создаю полный офлайн-снимок системных файлов и установленных пакетов...")
        system_archive = os.path.join(dest, "full-system-files.tar.gz")
        system_remote = "/tmp/_owrt_full_system_backup.tar.gz"
        system_status = "/tmp/_owrt_full_system_backup.tar.rc"
        system_cmd = remote_tar_stream_command(system_paths, system_remote, system_status)
        try:
            size = r.download(system_cmd, system_archive)
            check_tar(system_archive)
            log_remote_tar_status(r, system_status, "полного системного снимка", log)
            manifest["full_system_archive"] = "full-system-files.tar.gz"
            manifest["full_system_paths"] = system_paths
            manifest["files"].append("full-system-files.tar.gz")
            log("Полный офлайн-снимок создан: %d байт (%.1f МБ)" % (size, size / 1048576.0))
        except Exception as e:
            try:
                if os.path.exists(system_archive):
                    os.remove(system_archive)
            except Exception:
                pass
            manifest["full_system_archive_error"] = str(e)
            backup_errors.append("полный системный снимок: %s" % e)
            log("ОШИБКА создания полного снимка: %s" % e)
            log("Полный снимок не создан; backup будет помечен как неполный.")

        # --- полный снимок /tmp. Это архив для анализа/выборочного возврата данных;
        # автоматически распаковывать его поверх работающего /tmp нельзя (PID, сокеты, runtime).
        log("Сохраняю полное содержимое /tmp отдельным архивом...")
        tmp_archive = os.path.join(dest, "tmp-full.tar.gz")
        tmp_remote = "/root/_owrt_tmp_full_backup.tar.gz"
        tmp_status = "/root/_owrt_tmp_full_backup.tar.rc"
        try:
            size = r.download(remote_tar_stream_command(["tmp"], tmp_remote, tmp_status), tmp_archive)
            check_tar(tmp_archive)
            log_remote_tar_status(r, tmp_status, "полного содержимого /tmp", log)
            manifest["tmp_archive"] = "tmp-full.tar.gz"
            manifest["files"].append("tmp-full.tar.gz")
            log("/tmp сохранён: %s" % fmt_size(size))
        except Exception as e:
            try:
                if os.path.exists(tmp_archive):
                    os.remove(tmp_archive)
            except Exception:
                pass
            manifest["tmp_archive_error"] = str(e)
            backup_errors.append("архив /tmp: %s" % e)
            log("Не удалось полностью сохранить /tmp: %s" % e)

        # --- службы (включены / запущены)
        try:
            svc = collect_services(r)
            with open(os.path.join(dest, "services.json"), "w", encoding="utf-8") as f:
                json.dump(svc, f, ensure_ascii=False, indent=2)
            with open(os.path.join(dest, "services.txt"), "w", encoding="utf-8") as f:
                f.write("# имя  включена  запущена\n")
                for n in sorted(svc["enabled"]):
                    f.write("%s  %s  %s\n" % (n, "да" if svc["enabled"][n] else "нет",
                                               "да" if n in svc["running"] else "нет"))
            manifest["files"] += ["services.json", "services.txt"]
            log("Службы: всего %d, включено %d, запущено %d" % (
                len(svc["enabled"]), sum(svc["enabled"].values()), len(svc["running"])))
        except Exception as e:
            backup_errors.append("состояние служб: %s" % e)
            log("Не удалось сохранить состояние служб: %s" % e)

        # --- доп. папки
        extra = (cfg.get("extra_paths") or "/etc /root /usr/local /opt /srv /www /mnt").split()
        if extra:
            log("Архивирую доп. пути: " + " ".join(extra))
            local_extra = os.path.join(dest, "extra-files.tar.gz")
            extra_remote = "/tmp/_owrt_extra_backup.tar.gz"
            extra_status = "/tmp/_owrt_extra_backup.tar.rc"
            cmd = remote_tar_stream_command(extra, extra_remote, extra_status)
            try:
                size = r.download(cmd, local_extra)
                check_tar(local_extra)
                log_remote_tar_status(r, extra_status, "дополнительных файлов", log)
                log("Доп. файлы: %d байт" % size)
                manifest["files"].append("extra-files.tar.gz")
                manifest["extra_paths"] = extra
            except Exception as e:
                try:
                    if os.path.exists(local_extra):
                        os.remove(local_extra)
                except OSError:
                    pass
                manifest["extra_archive_error"] = str(e)
                backup_errors.append("доп. файлы: %s" % e)
                log("ОШИБКА: не удалось сохранить доп. файлы: %s" % e)

        # --- дамп флеш-разделов (на всякий случай, автоматически не восстанавливается)
        if cfg.get("dump_mtd"):
            try:
                files, dump_errors = dump_flash(r, dest, log)
            except Exception as e:
                log("Дамп разделов прерван: %s" % e)
                backup_errors.append("дампы разделов: %s" % e)
                files, dump_errors = [], []
            if dump_errors:
                log("ОШИБКА: не все разделы сохранены: " + "; ".join(dump_errors[:5]))
                backup_errors.append("дампы разделов: " + "; ".join(dump_errors[:5]))
            manifest["flash_dump"] = files
            if not files:
                log("ВНИМАНИЕ: ни один раздел не был сохранён (см. сообщения выше).")
                if not any(x.startswith("дампы разделов:") for x in backup_errors):
                    backup_errors.append("дампы разделов не сохранены")

        if cfg.get("write_changes", True):
            try:
                prev = write_changes_report(dest, manifest, packages, cfg["_root"])
                manifest["previous"] = prev
                manifest["files"].append(CHANGES_FILE)
                log("Отчёт об отличиях: %s (сравнение с: %s)" % (CHANGES_FILE, prev or "нет предыдущего"))
            except Exception as e:
                manifest["changes_report_error"] = str(e)
                log("Не удалось составить отчёт об отличиях: %s" % e)

        # Контрольные суммы всех файлов backup (кроме самого manifest).
        checksums = {}
        for root_dir, _, filenames in os.walk(dest):
            for filename in filenames:
                full = os.path.join(root_dir, filename)
                rel = os.path.relpath(full, dest).replace(os.sep, "/")
                if rel == "manifest.json":
                    continue
                h = hashlib.sha256()
                with open(full, "rb") as stream:
                    for chunk in iter(lambda: stream.read(1024 * 1024), b""):
                        h.update(chunk)
                checksums[rel] = h.hexdigest()
        manifest["sha256"] = checksums
        manifest["complete"] = not backup_errors
        manifest["errors"] = list(backup_errors)
        with open(os.path.join(dest, "manifest.json"), "w", encoding="utf-8") as f:
            json.dump(manifest, f, ensure_ascii=False, indent=2)
        manifest_written = True

        if backup_errors:
            log("=== BACKUP НЕПОЛНЫЙ: %s ===" % dest)
            raise RuntimeError("Backup создан не полностью: " + "; ".join(backup_errors))
        try:
            _rotate(cfg, log)
        except Exception as e:
            log("ВНИМАНИЕ: не удалось удалить старые backup'ы: %s" % e)
        log("=== BACKUP ГОТОВ: %s ===" % dest)
        return dest
    except Exception:
        if dest and not manifest_written:
            shutil.rmtree(dest, ignore_errors=True)
        raise
    finally:
        r.close()



def do_restore_user_packages(cfg, log, name):
    """Восстанавливает только пакеты из user_installed, не трогая конфигурацию/системные файлы."""
    src = backup_path(name, cfg["_root"])
    verify_backup_checksums(src, log)
    with open(os.path.join(src, "packages.json"), "r", encoding="utf-8") as f:
        packages = json.load(f)
    with open(os.path.join(src, "manifest.json"), "r", encoding="utf-8") as f:
        manifest = json.load(f)
    wanted = packages.get("user_installed", [])
    if not wanted:
        raise RuntimeError("В выбранном backup нет списка пользовательских пакетов.")
    local_archive = os.path.join(src, "package-files.tar.gz")
    if not os.path.isfile(local_archive):
        raise RuntimeError("В backup отсутствует package-files.tar.gz — офлайн-установка невозможна.")

    pm_saved = packages.get("manager")
    if pm_saved not in ("apk", "opkg"):
        raise RuntimeError("Неизвестный менеджер пакетов в backup: %r" % (pm_saved,))
    tmp_selected = os.path.join(src, "user-package-files.tmp.tar.gz")
    normalized = []
    for raw in wanted:
        if pm_saved == "apk":
            ent = apk_entry(raw)
            if ent:
                normalized.append(ent[1])
        else:
            if re.match(r"^[A-Za-z0-9][A-Za-z0-9._+:-]*$", str(raw)):
                normalized.append(str(raw))
    wanted_names = set(normalized)
    if not wanted_names:
        raise RuntimeError("Список пользовательских пакетов пуст или имеет неподдерживаемый формат.")

    offline_info = {}
    offline_path = os.path.join(src, "offline_packages.json")
    if os.path.isfile(offline_path):
        try:
            with open(offline_path, "r", encoding="utf-8") as f:
                loaded = json.load(f)
            if isinstance(loaded, dict):
                offline_info = loaded
        except Exception as e:
            log("Не удалось прочитать offline_packages.json: %s" % e)
    archived_files = offline_info.get("archived_files")
    if not isinstance(archived_files, dict):
        archived_files = {}
    known_names = set(wanted_names)
    for n in packages.get("installed_names", []) or []:
        known_names.add(str(n))
    for key in ("archived", "not_archived"):
        vals = offline_info.get(key, [])
        if isinstance(vals, list):
            for v in vals:
                if pm_saved == "apk":
                    ent = apk_entry(str(v))
                    if ent:
                        known_names.add(ent[1])
                elif str(v):
                    known_names.add(str(v))
    known_names.update(str(k) for k in archived_files.keys())

    # Отбираем только файлы установщиков нужных пакетов. Для новых backup используем
    # точную карту archived_files, для старых — сопоставление по самому длинному имени.
    selected = {}
    member_owner = {}
    with tarfile.open(local_archive, "r:gz") as src_tar, tarfile.open(tmp_selected, "w:gz") as dst_tar:
        for member in src_tar.getmembers():
            if not member.isfile():
                continue
            base = os.path.basename(member.name)
            owner = None
            for pkg in sorted(wanted_names, key=len, reverse=True):
                listed = archived_files.get(pkg)
                if isinstance(listed, list) and base in listed:
                    owner = pkg
                    break
            if owner is None:
                candidate = match_archive_package(pm_saved, base, known_names)
                if candidate in wanted_names:
                    owner = candidate
            if owner is None:
                continue
            stream = src_tar.extractfile(member)
            if not stream:
                continue
            dst_tar.addfile(member, stream)
            selected.setdefault(owner, set()).add(base)
            member_owner[base] = owner
    try:
        if not selected:
            raise RuntimeError("В offline-архиве не найдены установочные файлы пользовательских пакетов. Проверьте offline_packages.json.")

        r = Router(cfg, log)
        r.connect()
        try:
            pm = detect_pm(r)
            if not pm or pm != pm_saved:
                raise RuntimeError("Пакетный менеджер не совпадает: в backup %s, на роутере %s." % (pm_saved, pm))
            _, board, _ = r.run("ubus call system board 2>/dev/null")
            try:
                b = json.loads(board)
                if not isinstance(b, dict):
                    raise ValueError("ответ ubus не является JSON-объектом")
                rel = b.get("release") or {}
                if not isinstance(rel, dict):
                    rel = {}
                conflicts = []
                if manifest.get("board") and b.get("board_name") != manifest.get("board"):
                    conflicts.append("модель: backup %s, сейчас %s"
                                     % (manifest.get("board"), b.get("board_name")))
                if manifest.get("target") and manifest.get("target") != rel.get("target"):
                    conflicts.append("target: backup %s, сейчас %s"
                                     % (manifest.get("target"), rel.get("target")))
                if manifest.get("release") and manifest.get("release") != rel.get("description"):
                    conflicts.append("прошивка: backup %s, сейчас %s"
                                     % (manifest.get("release"), rel.get("description")))
                if conflicts:
                    raise RuntimeError("Совместимость роутера с backup не подтверждена (%s). Установка отменена."
                                       % "; ".join(conflicts))
                if not any(manifest.get(k) for k in ("board", "target", "release")):
                    log("ПРЕДУПРЕЖДЕНИЕ: в manifest нет данных о плате/прошивке; совместимость проверить нельзя.")
            except (ValueError, OSError) as e:
                raise RuntimeError("Не удалось проверить модель/target/версию роутера: %s. "
                                   "Установка отменена." % e) from e

            _, installed_out, _ = r.run("apk info 2>/dev/null" if pm == "apk" else "opkg list-installed 2>/dev/null")
            installed = set()
            for line in installed_out.splitlines():
                token = line.strip().split()[0] if line.strip() else ""
                if token:
                    installed.add(token)
            missing = [x for x in sorted(selected) if x not in installed]
            found_files = sum(len(v) for v in selected.values())
            log("Пользовательских пакетов в backup: %d; установочных файлов найдено: %d; уже установлено: %d; к установке: %d" %
                (len(wanted_names), found_files, len(selected) - len(missing), len(missing)))
            if not missing:
                log("Все найденные пользовательские пакеты уже установлены. Изменений не требуется.")
                return

            remote_archive = "/tmp/_owrt_user_packages.tar.gz"
            remote_dir = "/tmp/_owrt_user_packages"
            r.upload(tmp_selected, remote_archive)
            rc, _, err = r.run("rm -rf %s; mkdir -p %s; tar -xzf %s -C %s" %
                               tuple(map(shlex.quote, (remote_dir, remote_dir, remote_archive, remote_dir))))
            if rc:
                raise RuntimeError("Не удалось распаковать выбранные пакеты: " + err)
            _, listing, _ = r.run("find %s -type f \\( -name '*.apk' -o -name '*.ipk' \\) | sort" % shlex.quote(remote_dir))
            files = [x.strip() for x in listing.splitlines() if x.strip()]
            if not files:
                raise RuntimeError("На роутере не найдены файлы выбранных пакетов после распаковки.")
            missing_set = set(missing)
            missing_files = []
            for path in files:
                base = os.path.basename(path)
                owner = member_owner.get(base)
                if owner is None:
                    owner = match_archive_package(pm_saved, base, known_names)
                if owner in missing_set:
                    missing_files.append(path)
            if not missing_files:
                raise RuntimeError("В распакованном архиве не найдены файлы отсутствующих пакетов: "
                                   + ", ".join(missing))
            args = " ".join(shlex.quote(x) for x in missing_files)
            cmd = ("apk add --no-network --allow-untrusted " if pm == "apk" else "opkg install ") + args
            log("Устанавливаю только отсутствующие пользовательские пакеты из локальной копии: "
                "пакетов %d, файлов %d..." % (len(missing), len(missing_files)))
            try:
                rc = r.stream(cmd)
            finally:
                try:
                    r.run("rm -rf %s %s" % (shlex.quote(remote_dir), shlex.quote(remote_archive)))
                except Exception:
                    pass
            if rc:
                raise RuntimeError("Пакетный менеджер завершил установку с кодом %d. "
                                   "Некоторые зависимости или пакеты могли не установиться." % rc)
            log("Пакетный менеджер завершил установку выбранных пакетов.")
            log("Отчёт: запрошено %d; установочные файлы доступны для %d; отсутствуют в архиве %d." %
                (len(wanted_names), len(selected), len(wanted_names-set(selected))))
        finally:
            r.close()
    finally:
        try:
            os.remove(tmp_selected)
        except OSError:
            pass


def _read_manifest(name, root):
    try:
        with open(os.path.join(root, name, "manifest.json"), "r", encoding="utf-8") as f:
            return json.load(f)
    except Exception:
        return None


def list_backups(root):
    """Имена папок backup'ов в папке роутера, новые сверху (по дате создания из manifest.json)."""
    res = []
    if os.path.isdir(root):
        for name in os.listdir(root):
            m = _read_manifest(name, root)
            if m is not None:
                res.append((m.get("created", ""), name))
    res.sort(reverse=True)
    return [n for _, n in res]


def backup_path(name, root):
    """Полный путь папки backup'а; защита от выхода за пределы папки роутера."""
    if not name or name != os.path.basename(name) or name in (".", ".."):
        raise ValueError("Недопустимое имя backup'а: %r" % name)
    path = os.path.join(root, name)
    if not os.path.isfile(os.path.join(path, "manifest.json")):
        raise ValueError("Это не папка backup'а (нет manifest.json): %s" % name)
    return path


def rename_backup(old, new, root):
    """Переименовывает папку backup'а, возвращает итоговое имя."""
    new = sanitize_name(new)
    if not new:
        raise ValueError("Пустое или недопустимое имя")
    if new == old:
        return old
    src = backup_path(old, root)
    dst = os.path.join(root, new)
    if os.path.exists(dst):
        raise ValueError("Папка с именем «%s» уже существует" % new)
    os.rename(src, dst)
    m = _read_manifest(new, root)
    if m is not None:
        m["name"] = new
        with open(os.path.join(dst, "manifest.json"), "w", encoding="utf-8") as f:
            json.dump(m, f, ensure_ascii=False, indent=2)
    return new


def dir_size(path):
    total = 0
    for root, _, files in os.walk(path):
        for fn in files:
            try:
                total += os.path.getsize(os.path.join(root, fn))
            except OSError:
                pass
    return total


def delete_backup(name, root):
    """Удаляет папку выбранного backup'а целиком. Возвращает освобождённый размер в байтах."""
    path = backup_path(name, root)
    size = dir_size(path)
    shutil.rmtree(path)
    if os.path.exists(path):
        raise OSError("Не удалось удалить папку полностью (файл занят?): " + path)
    return size


# --- отчёт "чем отличается от предыдущего backup'а" ---------------------------
def tar_digest(path):
    """{имя файла в архиве: sha1 содержимого} для обычных файлов."""
    res = {}
    with tarfile.open(path, "r:gz") as t:
        for m in t.getmembers():
            if m.isfile():
                f = t.extractfile(m)
                res[m.name] = hashlib.sha1(f.read()).hexdigest() if f else ""
    return res


def find_previous(root, host):
    """Имя самого свежего существующего backup'а того же роутера (вызывать до записи manifest нового)."""
    for b in list_backups(root):
        if (_read_manifest(b, root) or {}).get("host") == host:
            return b
    return None


def _section(title, added, removed, changed=None, limit=40):
    lines = ["", "== %s ==" % title]
    changed = changed or []
    if not (added or removed or changed):
        lines.append("без изменений")
        return lines

    def block(sign, items):
        for x in items[:limit]:
            lines.append("  %s %s" % (sign, x))
        if len(items) > limit:
            lines.append("  ... и ещё %d" % (len(items) - limit))
    block("+", added)
    block("-", removed)
    block("~", changed)
    return lines


def write_changes_report(dest, manifest, packages, root):
    """Пишет в папку нового backup'а changes_from_previous.txt. Возвращает имя предыдущего backup'а."""
    prev = find_previous(root, manifest["host"])
    out = ["Отличия от предыдущего backup'а",
           "Текущий:    %s  (%s)" % (manifest["name"], manifest["created"])]
    if not prev:
        out += ["Предыдущий: нет - это первый backup этого роутера, сравнивать не с чем.", "",
                "Содержимое: пакетов, установленных пользователем: %d, всего пакетов: %d"
                % (len(packages.get("user_installed", [])), len(packages.get("all_installed", [])))]
    else:
        pm = _read_manifest(prev, root) or {}
        out.append("Предыдущий: %s  (%s)" % (prev, pm.get("created", "?")))
        out.append("(+ добавлено, - удалено, ~ изменено)")

        # система
        out += ["", "== Система =="]
        same = True
        for key, label in (("model", "Модель"), ("release", "Прошивка"), ("hostname", "Имя роутера")):
            a, b = pm.get(key), manifest.get(key)
            if a != b:
                same = False
                out.append("  %s: %s -> %s" % (label, a, b))
        if same:
            out.append("без изменений")

        # пакеты
        try:
            with open(os.path.join(root, prev, "packages.json"), "r", encoding="utf-8") as f:
                old_pk = json.load(f)
        except Exception:
            old_pk = {}
        o = set(normalize_user_packages(old_pk.get("manager"), old_pk.get("user_installed", [])))
        n = set(normalize_user_packages(packages.get("manager"), packages.get("user_installed", [])))
        out += _section("Пакеты, установленные пользователем", sorted(n - o), sorted(o - n))
        out.append("всего пакетов в системе: %d -> %d"
                   % (len(old_pk.get("all_installed", [])), len(packages.get("all_installed", []))))

        # настройки
        try:
            od = tar_digest(os.path.join(root, prev, "config-backup.tar.gz"))
            nd = tar_digest(os.path.join(dest, "config-backup.tar.gz"))
            out += _section("Файлы настроек (config-backup.tar.gz)",
                            sorted(set(nd) - set(od)), sorted(set(od) - set(nd)),
                            sorted(k for k in nd if k in od and nd[k] != od[k]))
        except Exception as e:
            out += ["", "== Файлы настроек ==", "не удалось сравнить: %s" % e]

        # службы
        try:
            with open(os.path.join(root, prev, "services.json"), "r", encoding="utf-8") as f:
                os_ = {k for k, v in json.load(f).get("enabled", {}).items() if v}
            with open(os.path.join(dest, "services.json"), "r", encoding="utf-8") as f:
                ns_ = {k for k, v in json.load(f).get("enabled", {}).items() if v}
            out += _section("Включённые службы", sorted(ns_ - os_), sorted(os_ - ns_))
        except Exception:
            pass

        # размеры
        out += ["", "== Размер backup'а =="]
        out.append("%s -> %s" % (fmt_size(dir_size(os.path.join(root, prev))), fmt_size(dir_size(dest))))
    with open(os.path.join(dest, CHANGES_FILE), "w", encoding="utf-8-sig") as f:
        f.write("\n".join(out) + "\n")
    return prev


# ----------------------------------------------------------------------------
# Автозапуск с Windows (реестр, текущий пользователь, права администратора не нужны)
# ----------------------------------------------------------------------------
RUN_KEY = r"Software\Microsoft\Windows\CurrentVersion\Run"
RUN_NAME = "OBR"
LEGACY_RUN_NAMES = ("OpenWrtBackup",)


def autostart_command(minimized=True):
    if getattr(sys, "frozen", False):
        cmd = '"%s"' % sys.executable
    else:
        exe = sys.executable
        pyw = os.path.join(os.path.dirname(exe), "pythonw.exe")   # без чёрного окна консоли
        cmd = '"%s" "%s"' % (pyw if os.path.isfile(pyw) else exe, os.path.abspath(__file__))
    return cmd + (" --minimized" if minimized else "")


def autostart_enabled():
    if os.name != "nt":
        return False
    import winreg
    try:
        with winreg.OpenKey(winreg.HKEY_CURRENT_USER, RUN_KEY) as k:
            for name in (RUN_NAME,) + LEGACY_RUN_NAMES:
                try:
                    winreg.QueryValueEx(k, name)
                    return True
                except FileNotFoundError:
                    continue
        return False
    except OSError:
        return False


def autostart_set(enable, minimized=True):
    if os.name != "nt":
        raise RuntimeError("Автозапуск поддерживается только в Windows")
    import winreg
    with winreg.OpenKey(winreg.HKEY_CURRENT_USER, RUN_KEY, 0, winreg.KEY_SET_VALUE) as k:
        if enable:
            winreg.SetValueEx(k, RUN_NAME, 0, winreg.REG_SZ, autostart_command(minimized))
            for old in LEGACY_RUN_NAMES:
                try:
                    winreg.DeleteValue(k, old)
                except FileNotFoundError:
                    pass
        else:
            for name in (RUN_NAME,) + LEGACY_RUN_NAMES:
                try:
                    winreg.DeleteValue(k, name)
                except FileNotFoundError:
                    pass


# ----------------------------------------------------------------------------
# Расписание автоматических backup'ов
# ----------------------------------------------------------------------------
UNITS = {"min": ("минут", 60), "h": ("часов", 3600), "d": ("суток", 86400)}


def parse_hhmm(s):
    m = re.match(r"^\s*(\d{1,2})[:.](\d{2})\s*$", s or "")
    if m and int(m.group(1)) < 24 and int(m.group(2)) < 60:
        return int(m.group(1)), int(m.group(2))
    return None


def _parse_dt(s):
    try:
        return datetime.datetime.fromisoformat(s) if s else None
    except ValueError:
        return None


def auto_interval(cfg):
    try:
        val = max(1, int(cfg.get("auto_interval") or 1))
    except (TypeError, ValueError):
        val = 24
    return datetime.timedelta(seconds=val * UNITS.get(cfg.get("auto_unit"), UNITS["h"])[1])


def auto_next(cfg, now):
    """Когда должен состояться ближайший автоматический backup (datetime) или None."""
    if not cfg.get("auto_enabled"):
        return None
    last = _parse_dt(cfg.get("auto_last"))
    if cfg.get("auto_mode") == "interval":
        return (last + auto_interval(cfg)) if last else now
    hm = parse_hhmm(cfg.get("auto_time")) or (3, 0)
    sched = now.replace(hour=hm[0], minute=hm[1], second=0, microsecond=0)
    day = datetime.timedelta(days=1)
    if last is not None and last < sched - day:
        return sched - day      # пропущен вчерашний запуск (программа была закрыта) - догоняем сразу
    if last is None or last < sched:
        return sched            # сегодняшнее время ещё не отработано
    return sched + day


def auto_due(cfg, now):
    nxt = auto_next(cfg, now)
    return nxt is not None and now >= nxt


def mark_auto_done(cfg, now):
    cfg["auto_last"] = now.isoformat(timespec="seconds")


def _rotate(cfg, log):
    keep = int(cfg.get("keep_last") or 0)
    if keep <= 0:
        return
    mine = list_backups(cfg["_root"])
    for old in mine[keep:]:
        log("Удаляю старый backup: " + old)
        shutil.rmtree(os.path.join(cfg["_root"], old), ignore_errors=True)


# ----------------------------------------------------------------------------
# RESTORE
# ----------------------------------------------------------------------------
def verify_backup_checksums(src, log):
    """Проверяет SHA-256 файлов backup, если манифест содержит контрольные суммы."""
    manifest_path = os.path.join(src, "manifest.json")
    with open(manifest_path, "r", encoding="utf-8") as f:
        manifest = json.load(f)
    checksums = manifest.get("sha256") or {}
    if not checksums:
        log("В этом backup нет SHA-256-манифеста (старый формат); проверка пропущена.")
        return
    errors = []
    root_real = os.path.realpath(src)
    for rel, expected in checksums.items():
        parts = [p for p in str(rel).replace("\\", "/").split("/") if p not in ("", ".")]
        if not parts or any(p == ".." or ":" in p for p in parts):
            errors.append(str(rel) + " (недопустимый путь в manifest)")
            continue
        path = os.path.abspath(os.path.join(src, *parts))
        try:
            inside = os.path.normcase(os.path.commonpath(
                [root_real, os.path.realpath(path)])) == os.path.normcase(root_real)
        except ValueError:
            inside = False
        if not inside:
            errors.append(str(rel) + " (путь за пределами папки backup)")
            continue
        if not os.path.isfile(path):
            errors.append(rel + " (файл отсутствует)")
            continue
        h = hashlib.sha256()
        with open(path, "rb") as stream:
            for chunk in iter(lambda: stream.read(1024 * 1024), b""):
                h.update(chunk)
        if h.hexdigest().lower() != str(expected).lower():
            errors.append(rel + " (SHA-256 не совпадает)")
    if errors:
        raise RuntimeError("Проверка целостности backup не пройдена: " + "; ".join(errors[:12]))
    log("SHA-256: проверены все %d файлов backup, ошибок нет." % len(checksums))


def do_restore(cfg, log, name):
    src = backup_path(name, cfg["_root"])
    verify_backup_checksums(src, log)
    with open(os.path.join(src, "manifest.json"), "r", encoding="utf-8") as f:
        manifest = json.load(f)
    if manifest.get("complete") is False:
        log("ВНИМАНИЕ: backup помечен как неполный: %s"
            % ("; ".join(str(x) for x in (manifest.get("errors") or [])) or "причина не указана"))
    with open(os.path.join(src, "packages.json"), "r", encoding="utf-8") as f:
        packages = json.load(f)

    r = Router(cfg, log)
    r.connect()
    try:
        # проверка версии прошивки
        _, board, _ = r.run("ubus call system board 2>/dev/null")
        board_ok = False
        system_compatible = False
        compat_conflicts = []
        compat_checked = False
        manifest_has_compat = any(manifest.get(k) for k in ("board", "target", "release"))
        restore_errors = []
        try:
            cur = json.loads(board)
            if not isinstance(cur, dict):
                raise ValueError("ответ ubus не является JSON-объектом")
            cur_release = cur.get("release") or {}
            if not isinstance(cur_release, dict):
                raise ValueError("поле release в ответе ubus имеет неверный формат")
            cur_board = cur.get("board_name")
            cur_rel = cur_release.get("description")
            cur_target = cur_release.get("target")
            compat_checked = True
            board_ok = bool(manifest.get("board")) and cur_board == manifest.get("board")
            target_ok = (not manifest.get("target") or manifest.get("target") == cur_target)
            system_compatible = bool(board_ok and manifest.get("release") and manifest.get("target") and
                                     manifest.get("target") == cur_target and
                                    manifest.get("release") == cur_rel and target_ok)
            if manifest.get("board") and cur_board != manifest.get("board"):
                compat_conflicts.append("модель: backup %s, сейчас %s"
                                        % (manifest.get("board"), cur_board))
                log("ВНИМАНИЕ: модель роутера отличается! backup: %s, сейчас: %s"
                    % (manifest.get("board"), cur_board))
            if manifest.get("release") and cur_rel != manifest.get("release"):
                compat_conflicts.append("прошивка: backup %s, сейчас %s"
                                        % (manifest.get("release"), cur_rel))
                log("ВНИМАНИЕ: версия прошивки отличается. backup: %s, сейчас: %s"
                    % (manifest.get("release"), cur_rel))
            if manifest.get("target") and cur_target != manifest.get("target"):
                compat_conflicts.append("target: backup %s, сейчас %s"
                                        % (manifest.get("target"), cur_target))
                log("ВНИМАНИЕ: target платформы отличается. backup: %s, сейчас: %s"
                    % (manifest.get("target"), cur_target))
        except Exception as e:
            log("ВНИМАНИЕ: не удалось определить модель/target/версию роутера: %s" % e)

        cfg_local = os.path.join(src, "config-backup.tar.gz")
        remote_cfg = "/tmp/_owrt_restore_cfg.tar.gz"
        if os.path.isfile(cfg_local):
            log("Загружаю архив настроек на роутер...")
            r.upload(cfg_local, remote_cfg)

        pm = detect_pm(r)

        # --- полный офлайн-перенос файлов установленных пакетов.
        # Не запускаем opkg/apk: все файлы пакетов и их база уже лежат в снимке.
        full_system_restored = False
        full_system_local = os.path.join(src, "full-system-files.tar.gz")
        if (cfg.get("restore_packages") and cfg.get("restore_config", True)
                and os.path.isfile(full_system_local)):
            if system_compatible:
                remote_system = "/tmp/_owrt_full_system_files.tar.gz"
                log("Совпадают плата, target и версия OpenWrt. Восстанавливаю системные файлы и пакеты ИЗ АРХИВА...")
                r.upload(full_system_local, remote_system)
                rc, _, err = r.run("tar -xzpf %s -C /" % shlex.quote(remote_system))
                r.run("rm -f %s" % shlex.quote(remote_system))
                if rc != 0:
                    raise RuntimeError("Не удалось восстановить полный системный архив: " + err)
                full_system_restored = True
                log("Файлы установленных пакетов, библиотеки и база пакетного менеджера восстановлены без интернета.")
            else:
                log("Полный системный архив НЕ распакован: плата, target или версия OpenWrt отличаются.")
                if compat_conflicts:
                    log("Причины: " + "; ".join(compat_conflicts))
                log("Полный снимок не применяется; установка пакетов дополнительно проверяется ниже.")

        # --- разделы флеш-памяти из дампов (только по явному включению)
        if cfg.get("restore_flash"):
            if not board_ok or compat_conflicts:
                reason = "; ".join(compat_conflicts) or "модель роутера не подтверждена"
                log("Восстановление разделов отменено: " + reason)
                restore_errors.append("разделы не восстановлены: " + reason)
            else:
                try:
                    flash_errors = restore_flash(r, src, manifest.get("flash_dump", []), log)
                    if flash_errors:
                        restore_errors.extend("разделы: " + x for x in flash_errors)
                except Exception as e:
                    log("Ошибка восстановления разделов: %s" % e)
                    restore_errors.append("ошибка восстановления разделов: %s" % e)

        # --- восстановление пакетов ИЗ АРХИВА. Интернет и opkg/apk update не используются.
        local_pkg_archive = os.path.join(src, "package-files.tar.gz")
        offline_info_path = os.path.join(src, "offline_packages.json")
        can_install_packages = (not compat_conflicts
                                and not (manifest_has_compat and not compat_checked))
        if cfg.get("restore_packages") and not full_system_restored:
            if not pm:
                msg = "на роутере не найден opkg/apk; пакеты не восстановлены"
                log("ОШИБКА: " + msg)
                restore_errors.append(msg)
            elif not can_install_packages:
                reason = "; ".join(compat_conflicts) or "не удалось проверить плату/target/версию"
                log("ОШИБКА: восстановление пакетов отменено: " + reason)
                restore_errors.append("пакеты не установлены: " + reason)
            elif os.path.isfile(local_pkg_archive):
                remote_pkg_archive = "/tmp/_owrt_package_files.tar.gz"
                remote_pkg_dir = "/tmp/_owrt_package_files"
                log("Восстанавливаю пакеты только из локального архива (без интернета)...")
                r.upload(local_pkg_archive, remote_pkg_archive)
                rc, _, err = r.run("rm -rf %s; mkdir -p %s; tar -C /tmp -xzf %s" %
                                   (shlex.quote(remote_pkg_dir), shlex.quote(remote_pkg_dir),
                                    shlex.quote(remote_pkg_archive)))
                if rc == 0:
                    pattern = "*.ipk" if pm == "opkg" else "*.apk"
                    _, listing, _ = r.run("find %s -type f -name %s | sort" %
                                          (shlex.quote(remote_pkg_dir), shlex.quote(pattern)))
                    local_files = [x.strip() for x in listing.splitlines() if x.strip()]
                    if local_files:
                        log("Найдено локальных установочных файлов: %d" % len(local_files))
                        # Передаём все архивы менеджеру пакетов одним вызовом, чтобы
                        # он мог разрешить зависимости между локальными файлами.
                        file_args = " ".join(shlex.quote(x) for x in local_files)
                        # Явно запрещаем сетевое разрешение зависимостей.
                        cmd = ("opkg install --force-depends " if pm == "opkg"
                               else "apk add --no-network --allow-untrusted ") + file_args
                        if r.stream(cmd) != 0:
                            msg = "менеджер пакетов сообщил об ошибке при локальной установке"
                            log("ОШИБКА: " + msg)
                            restore_errors.append(msg)
                    else:
                        msg = "в архиве нет IPK/APK для текущего менеджера пакетов (%s)" % pm
                        log("ОШИБКА: " + msg)
                        restore_errors.append(msg)
                else:
                    msg = "не удалось распаковать локальный архив пакетов: " + err
                    log("ОШИБКА: " + msg)
                    restore_errors.append(msg)
                r.run("rm -rf %s %s" % (shlex.quote(remote_pkg_dir), shlex.quote(remote_pkg_archive)))

                if os.path.isfile(offline_info_path):
                    try:
                        with open(offline_info_path, "r", encoding="utf-8") as f:
                            oi = json.load(f)
                        missing_offline = oi.get("not_archived", [])
                        if missing_offline:
                            log("ВНИМАНИЕ: в исходном архиве отсутствовали файлы %d пакетов: %s" %
                                (len(missing_offline), ", ".join(missing_offline[:30])))
                            log("Эти пакеты не могут быть скачаны без интернета. Обычно это компоненты, "
                                "уже встроенные в исходную прошивку, либо пакеты из недоступного источника.")
                        else:
                            log("По отчёту резервной копии все найденные пакеты включены в архив.")
                    except Exception as e:
                        log("Не удалось прочитать offline_packages.json: %s" % e)
            else:
                msg = "в backup нет package-files.tar.gz; пакеты не восстановлены"
                log("ОШИБКА: " + msg + ". Для старых backup'ов доступна только ручная установка пакетов.")
                restore_errors.append(msg)
        elif cfg.get("restore_packages") and full_system_restored:
            log("Установка отдельных IPK/APK пропущена: весь набор файлов и база пакетов уже восстановлены из полного снимка.")

        # --- настройки
        if cfg.get("restore_config") and os.path.isfile(cfg_local):
            log("Восстанавливаю настройки...")
            rc, _, err = r.run("tar -C / -xzf %s" % remote_cfg)
            if rc != 0:
                raise RuntimeError("Не удалось распаковать настройки: " + err)
            extra_local = os.path.join(src, "extra-files.tar.gz")
            if os.path.isfile(extra_local):
                log("Восстанавливаю доп. файлы...")
                r.upload(extra_local, "/tmp/_owrt_restore_extra.tar.gz")
                rc, _, err = r.run("tar -C / -xzf /tmp/_owrt_restore_extra.tar.gz")
                if rc != 0:
                    msg = "доп. файлы распакованы с ошибкой: " + err
                    log("ОШИБКА: " + msg)
                    restore_errors.append(msg)
                r.run("rm -f /tmp/_owrt_restore_extra.tar.gz")
            log("Настройки восстановлены.")
        r.run("rm -f %s; sync" % remote_cfg)

        # --- службы (после пакетов и настроек; работает и отдельно, без пакетов)
        if cfg.get("restore_services", True) and pm:
            try:
                restore_services(r, src, pm, packages, log, restart=not cfg.get("reboot_after"))
            except Exception as e:
                log("Ошибка восстановления служб: %s" % e)
                restore_errors.append("ошибка восстановления служб: %s" % e)

        if cfg.get("reboot_after"):
            log("Перезагружаю роутер...")
            r.run("sh -c 'sleep 2; reboot' >/dev/null 2>&1 &")
        else:
            log("Перезагрузка не выполнена: перезагрузите роутер вручную, чтобы настройки применились.")
        if restore_errors:
            log("=== ВОССТАНОВЛЕНИЕ ЗАВЕРШЕНО С ОШИБКАМИ ===")
            raise RuntimeError("Восстановление завершено с ошибками: " + "; ".join(restore_errors))
        log("=== ВОССТАНОВЛЕНИЕ ЗАВЕРШЕНО ===")
    finally:
        r.close()


def test_connection(cfg, log):
    r = Router(cfg, log)
    r.connect()
    try:
        _, out, _ = r.run("ubus call system board 2>/dev/null; echo; opkg --version 2>/dev/null || apk --version")
        log(out.strip())
        log("Соединение работает.")
    finally:
        r.close()




# ----------------------------------------------------------------------------
# Темы оформления (цвета): bg - фон окна, panel - поля ввода/списки, fg - текст,
# muted - вторичный текст, accent/accent_fg - главный цвет и текст на нём,
# sel/sel_fg - выделение в списке, border - рамки, log_bg/log_fg - окно журнала
# ----------------------------------------------------------------------------
def _T(bg, panel, fg, muted, accent, accent_fg, sel, sel_fg, border, log_bg, log_fg):
    return dict(bg=bg, panel=panel, fg=fg, muted=muted, accent=accent, accent_fg=accent_fg,
                sel=sel, sel_fg=sel_fg, border=border, log_bg=log_bg, log_fg=log_fg)


THEMES = collections.OrderedDict([
    ("Светлая",  _T("#f1f3f6", "#ffffff", "#1f2937", "#6b7280", "#2563eb", "#ffffff", "#dbeafe", "#1e3a8a", "#cbd2db", "#ffffff", "#111827")),
    ("Тёмная",   _T("#1e2227", "#2a2f36", "#e5e7eb", "#9ca3af", "#3b82f6", "#ffffff", "#3b4a63", "#ffffff", "#3a414a", "#15181c", "#d1d5db")),
    ("Полночь",  _T("#0f172a", "#1e293b", "#e2e8f0", "#94a3b8", "#38bdf8", "#0b1220", "#334155", "#ffffff", "#334155", "#0b1220", "#cbd5e1")),
    ("Океан",    _T("#e6f2f8", "#ffffff", "#0c3b52", "#4f7a8f", "#0284c7", "#ffffff", "#bae6fd", "#075985", "#a5cfe0", "#f5fbfe", "#0c3b52")),
    ("Лес",      _T("#e8f1ea", "#fbfdfb", "#1b3a26", "#5d7a66", "#2f855a", "#ffffff", "#c6e7d0", "#1b4332", "#b3cfba", "#f6fbf7", "#1b3a26")),
    ("Мята",     _T("#e3f6f1", "#fafffd", "#0f3d36", "#4f8a80", "#0d9488", "#ffffff", "#b6ece2", "#134e4a", "#a8dcd2", "#f7fffd", "#0f3d36")),
    ("Закат",    _T("#fdeee3", "#fffaf6", "#4a2411", "#9a6b4f", "#ea580c", "#ffffff", "#fed7aa", "#7c2d12", "#f0cdb4", "#fffaf6", "#4a2411")),
    ("Песок",    _T("#f5efd9", "#fffdf4", "#43391a", "#8f8250", "#ca8a04", "#ffffff", "#f3e2a0", "#5a4300", "#e0d5a6", "#fffdf4", "#43391a")),
    ("Лаванда",  _T("#efeafa", "#fdfcff", "#2e1f4d", "#7b6a9c", "#7c3aed", "#ffffff", "#ddd0f7", "#4c1d95", "#d1c4ee", "#fbf9ff", "#2e1f4d")),
    ("Роза",     _T("#fbe9ef", "#fffafc", "#4a1730", "#a0607b", "#db2777", "#ffffff", "#fbcfe0", "#831843", "#efc3d3", "#fffafc", "#4a1730")),
    ("Кофе",     _T("#efe6dd", "#fbf7f3", "#3b2a20", "#8a7261", "#8b5a2b", "#ffffff", "#e3d0bd", "#4a2f17", "#d6c4b2", "#fbf7f3", "#3b2a20")),
    ("Графит",   _T("#2b2b2b", "#363636", "#ececec", "#a3a3a3", "#f59e0b", "#1a1a1a", "#4a4a4a", "#ffffff", "#4a4a4a", "#1f1f1f", "#d6d6d6")),
    ("Неон",     _T("#0f0f1a", "#1a1a2e", "#e0e7ff", "#8b8fbf", "#00e5ff", "#001018", "#2d2b55", "#00e5ff", "#33336b", "#0a0a14", "#7cffb2")),
])


def _rgb(c):
    c = c.lstrip("#")
    return int(c[0:2], 16), int(c[2:4], 16), int(c[4:6], 16)


def mix(c1, c2, a):
    """Смесь двух цветов: a=0 -> c1, a=1 -> c2."""
    r1, r2 = _rgb(c1), _rgb(c2)
    return "#%02x%02x%02x" % tuple(int(round(x * (1 - a) + y * a)) for x, y in zip(r1, r2))


def shade(c, f):
    """f<1 - темнее, f>1 - светлее."""
    return mix(c, "#000000", 1 - f) if f <= 1 else mix(c, "#ffffff", f - 1)


# ----------------------------------------------------------------------------
# Роутеры (профили): переименование, удаление, уникальные имена
# ----------------------------------------------------------------------------
def unique_name(st, name, exclude=None):
    names = set(x["name"].lower() for x in st["routers"] if x is not exclude)
    base, n = name, 2
    while name.lower() in names:
        name = "%s (%d)" % (base, n)
        n += 1
    return name


def rename_profile(st, p, new_name):
    """Меняет название роутера и (если папка уже есть) переименовывает его папку с архивами."""
    new_name = (new_name or "").strip()
    if not new_name:
        raise ValueError("Пустое название")
    if any(x is not p and x["name"].lower() == new_name.lower() for x in st["routers"]):
        raise ValueError("Роутер с названием «%s» уже есть" % new_name)
    old_host_keys = profile_known_hosts_path(p)
    new_folder = unique_folder(st, new_name, own=p["folder"])
    if new_folder != p["folder"]:
        old_root = profile_root(p)
        if os.path.isdir(old_root):
            os.rename(old_root, os.path.join(BACKUP_ROOT, new_folder))
        p["folder"] = new_folder
    p["name"] = new_name
    new_host_keys = profile_known_hosts_path(p)
    if new_host_keys != old_host_keys:
        try:
            if os.path.isfile(old_host_keys):
                os.makedirs(os.path.dirname(new_host_keys), exist_ok=True)
                os.replace(old_host_keys, new_host_keys)
            elif os.path.isfile(new_host_keys):
                # Не наследуем ключ удалённого роутера с тем же именем.
                os.remove(new_host_keys)
        except OSError as e:
            print("ВНИМАНИЕ: не удалось переименовать known_hosts роутера: %s" % e)


def delete_profile(st, p, with_archives):
    """Убирает роутер из программы; с with_archives удаляет и его папку с архивами."""
    if len(st["routers"]) <= 1:
        raise ValueError("Нельзя удалить последний роутер")
    root = profile_root(p)
    host_keys = profile_known_hosts_path(p)
    if with_archives and os.path.isdir(root):
        shutil.rmtree(root)
    st["routers"].remove(p)
    if st["global"].get("current") == p["id"]:
        st["global"]["current"] = st["routers"][0]["id"]
    try:
        if os.path.isfile(host_keys):
            os.remove(host_keys)
    except OSError:
        pass


# ----------------------------------------------------------------------------
# Значок в трее и защита от второго экземпляра программы
# ----------------------------------------------------------------------------
SINGLE_PORT = 47615
_single_sock = []


def make_tray_image(color):
    img = Image.new("RGBA", (64, 64), (0, 0, 0, 0))
    d = ImageDraw.Draw(img)
    try:
        d.rounded_rectangle((2, 2, 62, 62), 14, fill=color)
    except AttributeError:
        d.rectangle((2, 2, 62, 62), fill=color)
    d.line((19, 36, 13, 15), fill="white", width=4)     # антенны
    d.line((45, 36, 51, 15), fill="white", width=4)
    d.rectangle((10, 36, 54, 50), fill="white")          # корпус
    for x in (17, 27, 37):
        d.ellipse((x, 40, x + 6, 46), fill=color)        # индикаторы
    return img


def single_instance(on_show, role="gui"):
    """Захватывает локальный порт. Возвращает (первый_экземпляр, роль_владельца).

    Роль 'gui' при повторном запуске просит уже открытое окно показаться.
    Роль 'daemon' не позволяет одновременно запустить второй daemon или GUI,
    чтобы два процесса не перезаписывали settings.json и не дублировали backup'ы.
    """
    srv = socket.socket()
    try:
        srv.bind(("127.0.0.1", SINGLE_PORT))
    except OSError:
        try:
            c = socket.create_connection(("127.0.0.1", SINGLE_PORT), timeout=2)
            c.settimeout(2)
            c.sendall(b"show" if role == "gui" else b"who")
            reply = c.recv(32)
            c.close()
            if role == "gui":
                if reply == b"owrt-backup":
                    return False, "gui"
                if reply == b"owrt-daemon":
                    return False, "daemon"
            else:
                if reply == b"owrt-gui":
                    return False, "gui"
                if reply == b"owrt-daemon":
                    return False, "daemon"
        except OSError:
            pass
        return True, None         # порт занят чужой программой - работаем без блокировки
    srv.listen(5)
    _single_sock.append(srv)

    def loop():
        while True:
            try:
                conn, _ = srv.accept()
            except OSError:
                return
            try:
                conn.settimeout(2)
                cmd = conn.recv(16).strip()
                if cmd == b"who":
                    conn.sendall(b"owrt-gui" if role == "gui" else b"owrt-daemon")
                elif cmd == b"show":
                    if role == "gui":
                        conn.sendall(b"owrt-backup")
                        on_show()
                    else:
                        conn.sendall(b"owrt-daemon")
            except Exception:
                pass
            finally:
                conn.close()
    threading.Thread(target=loop, daemon=True).start()
    return True, None


def show_message_box(title, text, error=False):
    """Показать сообщение до/вне главного окна (или напечатать его в консоль)."""
    try:
        import tkinter as tk
        from tkinter import messagebox
        root = tk.Tk()
        root.withdraw()
        try:
            fn = messagebox.showerror if error else messagebox.showinfo
            fn(title, text, parent=root)
        finally:
            root.destroy()
    except Exception:
        print("%s: %s" % (title, text))


def host_key_change_dialog(parent, info, theme, bold_font):
    """Модальное окно решения при несовпадении SSH-ключа (пароль уже проверен)."""
    import tkinter as tk
    from tkinter import ttk

    old_type = info.get("old_type") or "?"
    new_type = info.get("new_type") or "?"
    key_kind = " ssh-ed25519" if "ssh-ed25519" in (old_type, new_type) else ""
    text = (
        "Роутер «%s» (%s:%s)\n\n"
        "Пароль/ключ доступа проверен: аутентификация на роутере прошла успешно.\n\n"
        "Сохранённый SSH-ключ хоста%s не совпадает с ключом, который сейчас предлагает роутер.\n"
        "Если вы не перепрошивали роутер и не меняли его SSH-ключи, это может быть попытка перехвата.\n\n"
        "Было:\n  тип: %s\n  SHA256: %s\n\n"
        "Стало:\n  тип: %s\n  SHA256: %s\n\n"
        "Файл known_hosts этого роутера:\n%s\n\n"
        "Что сделать дальше?\n"
        "• «Принять новый ключ и подключиться» — заменить сохранённый ключ и продолжить.\n"
        "• «Отменить подключение» — оставить старый ключ и не подключаться."
    ) % (
        info.get("router") or "?", info.get("host") or "?", info.get("port") or "?",
        key_kind, old_type, info.get("old_fingerprint") or "?",
        new_type, info.get("new_fingerprint") or "?",
        info.get("known_hosts_path") or "?",
    )
    dlg = tk.Toplevel(parent)
    dlg.title("SSH-ключ роутера изменился")
    dlg.configure(bg=theme["bg"])
    dlg.transient(parent)
    dlg.resizable(False, False)
    result = {"accept": False}
    frm = ttk.Frame(dlg, padding=18)
    frm.pack(fill="both", expand=True)
    ttk.Label(frm, text="SSH-ключ роутера изменился", style="Danger.TLabel",
              font=bold_font).pack(anchor="w")
    ttk.Label(frm, text=text, justify="left", wraplength=700).pack(anchor="w", pady=(10, 16))
    row = ttk.Frame(frm)
    row.pack(fill="x")

    def accept():
        result["accept"] = True
        dlg.destroy()

    cancel_btn = ttk.Button(row, text="Отменить подключение", command=dlg.destroy)
    cancel_btn.pack(side="right")
    ttk.Button(row, text="Принять новый ключ и подключиться", style="Accent.TButton",
               command=accept).pack(side="right", padx=8)
    dlg.protocol("WM_DELETE_WINDOW", dlg.destroy)
    dlg.bind("<Escape>", lambda e: dlg.destroy())
    dlg.update_idletasks()
    w = max(dlg.winfo_reqwidth(), 780)
    h = dlg.winfo_reqheight()
    x = parent.winfo_rootx() + max(0, (parent.winfo_width() - w) // 2)
    y = parent.winfo_rooty() + max(0, (parent.winfo_height() - h) // 2)
    dlg.geometry("%dx%d+%d+%d" % (w, h, x, y))
    # Безопасный выбор по умолчанию — отмена (Enter/Escape на сфокусированной кнопке).
    cancel_btn.focus_set()
    dlg.grab_set()
    parent.wait_window(dlg)
    return bool(result["accept"])


def bad_known_hosts_dialog(parent, info, theme, bold_font):
    """Окно ошибки чтения known_hosts с предложением создать новый файл."""
    import tkinter as tk
    from tkinter import ttk

    path = info.get("path") or "?"
    error = info.get("error") or "?"
    backup_path = info.get("backup_path") or "?"
    router = info.get("router") or "?"
    text = (
        "Роутер «%s»\n\n"
        "Не удалось прочитать файл известных SSH-ключей:\n%s\n\n"
        "Ошибка:\n%s\n\n"
        "Файл повреждён или имеет неверную кодировку. Можно сохранить его как резервную копию "
        "и создать новый пустой файл known_hosts. При следующем подключении ключ роутера "
        "будет сохранён в новый файл заново.\n\n"
        "Повреждённый файл будет сохранён здесь:\n%s\n\n"
        "Создать новый файл?\n"
        "• «Создать новый файл» — сохранить повреждённый файл как резервную копию и продолжить.\n"
        "• «Отмена» — не изменять файл и прервать подключение."
    ) % (router, path, error, backup_path)
    dlg = tk.Toplevel(parent)
    dlg.title("Ошибка файла known_hosts")
    dlg.configure(bg=theme["bg"])
    dlg.transient(parent)
    dlg.resizable(False, False)
    result = {"create": False}
    frm = ttk.Frame(dlg, padding=18)
    frm.pack(fill="both", expand=True)
    ttk.Label(frm, text="Не удалось прочитать файл known_hosts", style="Danger.TLabel",
              font=bold_font).pack(anchor="w")
    ttk.Label(frm, text=text, justify="left", wraplength=700).pack(anchor="w", pady=(10, 16))
    row = ttk.Frame(frm)
    row.pack(fill="x")

    def create_new():
        result["create"] = True
        dlg.destroy()

    cancel_btn = ttk.Button(row, text="Отмена", command=dlg.destroy)
    cancel_btn.pack(side="right")
    ttk.Button(row, text="Создать новый файл", style="Accent.TButton",
               command=create_new).pack(side="right", padx=8)
    dlg.protocol("WM_DELETE_WINDOW", dlg.destroy)
    dlg.bind("<Escape>", lambda e: dlg.destroy())
    dlg.update_idletasks()
    w = max(dlg.winfo_reqwidth(), 780)
    h = dlg.winfo_reqheight()
    x = parent.winfo_rootx() + max(0, (parent.winfo_width() - w) // 2)
    y = parent.winfo_rooty() + max(0, (parent.winfo_height() - h) // 2)
    dlg.geometry("%dx%d+%d+%d" % (w, h, x, y))
    # Безопасный выбор по умолчанию — отмена (Enter/Escape на сфокусированной кнопке).
    cancel_btn.focus_set()
    dlg.grab_set()
    parent.wait_window(dlg)
    return bool(result["create"])


# ----------------------------------------------------------------------------
# GUI
# ----------------------------------------------------------------------------
# Какие настройки окна относятся к роутеру, а какие - ко всей программе
PVARS = ("host", "port", "user", "password", "key_file", "save_password", "extra_paths", "dump_mtd",
         "backup_name", "keep_last", "restore_flash", "restore_packages", "restore_config", "restore_services",
         "reboot_after", "write_changes", "auto_enabled", "auto_mode", "auto_time", "auto_interval", "auto_unit")
GVARS = ("theme", "autostart_min", "close_to_tray")


def run_gui(minimized=False):
    import tkinter as tk
    from tkinter import ttk, filedialog, messagebox
    from tkinter import font as tkfont

    if os.name == "nt":
        try:    # чёткий текст на мониторах с масштабированием
            import ctypes
            ctypes.windll.shcore.SetProcessDpiAwareness(1)
        except Exception:
            pass

    holder = {}

    def poke():
        app = holder.get("app")
        if app:
            app.q.put(("tray", "show"))
    acquired, owner = single_instance(poke, role="gui")
    if not acquired:
        if owner == "daemon":
            show_message_box(
                APP_NAME,
                "Сейчас уже работает фоновый режим расписания (--daemon).\n"
                "Закройте его (Ctrl+C в его окне) и запустите программу снова.")
        return

    class App(tk.Tk):
        def __init__(self):
            super().__init__()
            self.title(APP_TITLE + " v" + APP_VERSION)
            self.geometry("980x740")
            self.minsize(860, 640)
            try:
                self.st = load_settings()
            except Exception as e:
                messagebox.showerror("Файл настроек", str(e))
                self.destroy()
                raise SystemExit(1)
            self._load_warnings = list(LOAD_WARNINGS)
            self.cur = current_profile(self.st)
            self.q = queue.Queue()
            self.jobs = collections.deque()     # очередь операций (backup'ы нескольких роутеров идут по очереди)
            self.running = None
            self.busy = False
            self.v = {}
            self.buttons = []
            self.combos = []
            self.auto_block = {}                # id роутера -> time.time(), до которого не повторять автоbackup
            self._loading = False
            self.tray = None
            self._tray_notified = bool(minimized)
            self.theme = THEMES[DEFAULTS["theme"]]
            self.style = ttk.Style(self)
            self.style.theme_use("clam")
            base = tkfont.nametofont("TkDefaultFont")
            base.configure(family="Segoe UI", size=9)
            self.f_base = base
            self.f_bold = base.copy()
            self.f_bold.configure(weight="bold")
            self.f_title = base.copy()
            self.f_title.configure(size=13, weight="bold")
            self._build()
            self.load_vars()
            self.apply_theme(self.v["theme"].get())
            self.refresh_routers()
            self.refresh_list()
            self._init_tray()
            self.protocol("WM_DELETE_WINDOW", self.on_close)
            self.bind("<F5>", lambda e: self.refresh_list(select=self._selected()))
            self.after(100, self._poll)
            self.after(3000, self._sched_tick)
            if self._load_warnings:
                self.after(300, self._show_load_warnings)
            if minimized:
                if self.tray:
                    self.withdraw()
                else:
                    self.iconify()

        def _show_load_warnings(self):
            if not self._load_warnings:
                return
            text = "\n\n".join(self._load_warnings)
            self._load_warnings = []
            if self.state() == "withdrawn":
                self.show_window()
            messagebox.showwarning("Настройки", text, parent=self)

        # ------------------------------------------------------------------ UI
        def mkvar(self, key):
            d = PROFILE_DEFAULTS.get(key, GLOBAL_DEFAULTS.get(key))
            var = tk.BooleanVar() if isinstance(d, bool) else tk.StringVar()
            self.v[key] = var
            return var

        def _build(self):
            pad = {"padx": 4, "pady": 2}

            # --- шапка с выбором темы
            head = ttk.Frame(self, style="Header.TFrame")
            head.pack(fill="x")
            ttk.Label(head, text=APP_TITLE, style="Header.TLabel").pack(
                side="left", padx=(16, 6), pady=10)
            ttk.Label(head, text="v" + APP_VERSION, style="HeaderSub.TLabel").pack(side="left", pady=(10, 0))
            tcb = ttk.Combobox(head, textvariable=self.mkvar("theme"), values=list(THEMES),
                               state="readonly", width=12)
            tcb.pack(side="right", padx=16, pady=10)
            tcb.bind("<<ComboboxSelected>>", self.on_theme)
            self.combos.append(tcb)
            ttk.Label(head, text="Тема:", style="HeaderSub.TLabel").pack(side="right")

            # --- панель выбора роутера
            rb = ttk.Frame(self)
            rb.pack(fill="x", padx=12, pady=(12, 0))
            ttk.Label(rb, text="Роутер:", font=self.f_bold).pack(side="left")
            self.router_cb = ttk.Combobox(rb, state="readonly", width=32)
            self.router_cb.pack(side="left", padx=8)
            self.router_cb.bind("<<ComboboxSelected>>", self.on_router_select)
            self.combos.append(self.router_cb)
            for text, cmd, st in (("Добавить", self.on_add_router, "TButton"),
                                  ("Переименовать", self.on_rename_router, "TButton"),
                                  ("Удалить", self.on_delete_router, "TButton")):
                b = ttk.Button(rb, text=text, command=cmd, style=st)
                b.pack(side="left", padx=3)
                self.buttons.append(b)
            ball = ttk.Button(rb, text="Backup ВСЕХ роутеров", command=self.on_backup_all, style="Accent.TButton")
            ball.pack(side="right")
            self.buttons.append(ball)

            body = ttk.Frame(self)
            body.pack(fill="both", expand=True, padx=12, pady=(10, 4))
            body.columnconfigure(0, weight=3)
            body.columnconfigure(1, weight=2)
            body.rowconfigure(0, weight=1)

            self.nb = nb = ttk.Notebook(body)
            nb.grid(row=0, column=0, sticky="nsew", padx=(0, 10))

            def page(title):
                f = ttk.Frame(nb, padding=14)
                f.columnconfigure(1, weight=1)
                nb.add(f, text=title)
                return f

            def entry(parent, row, label, key, show=None, width=30):
                ttk.Label(parent, text=label).grid(row=row, column=0, sticky="e", **pad)
                e = ttk.Entry(parent, textvariable=self.mkvar(key), show=show, width=width)
                e.grid(row=row, column=1, sticky="we", **pad)
                return e

            def check(parent, row, key, text, span=3, command=None):
                cb = ttk.Checkbutton(parent, text=text, variable=self.mkvar(key), command=command)
                cb.grid(row=row, column=0, columnspan=span, sticky="w", **pad)
                return cb

            # --- вкладка "Подключение"
            c = page("Подключение")
            self.host_entry = entry(c, 0, "IP / хост:", "host")
            entry(c, 1, "Порт:", "port", width=8).grid_configure(sticky="w")
            entry(c, 2, "Пользователь:", "user")
            entry(c, 3, "Пароль:", "password", show="•")
            entry(c, 4, "Файл ключа SSH:", "key_file")
            ttk.Button(c, text="Обзор...", command=self.pick_key).grid(row=4, column=2, **pad)
            check(c, 5, "save_password", "Сохранять пароль (шифруется средствами Windows)")
            ttk.Label(c, text="Если указан файл ключа, пароль можно оставить пустым.",
                      style="Muted.TLabel").grid(row=6, column=1, sticky="w", padx=6)
            ttk.Label(c, style="Muted.TLabel", wraplength=480, justify="left",
                      text="Каждый роутер хранится отдельно: свои параметры, своё расписание и своя папка "
                           "архивов внутри backups/. Выбор роутера — в строке «Роутер» над вкладками."
                      ).grid(row=7, column=0, columnspan=3, sticky="w", padx=6, pady=(14, 0))

            # --- вкладка "Backup"
            b = page("Backup")
            ttk.Label(b, text="Имя backup'а:").grid(row=0, column=0, sticky="e", **pad)
            self.name_entry = ttk.Combobox(b, textvariable=self.mkvar("backup_name"),
                                           values=TEMPLATE_PRESETS, width=60)
            self.name_entry.grid(row=0, column=1, sticky="we", **pad)
            self.combos.append(self.name_entry)
            ttk.Button(b, text="Шаблоны...", command=self.show_templates).grid(row=0, column=2, **pad)
            self.preview = ttk.Label(b, text="", style="Muted.TLabel")
            self.preview.grid(row=1, column=1, columnspan=2, sticky="w", padx=6)
            entry(b, 2, "Доп. папки:", "extra_paths", width=60)
            ttk.Label(b, text="через пробел, например: /etc /root /srv",
                      style="Muted.TLabel").grid(row=3, column=1, sticky="w", padx=6)
            check(b, 4, "dump_mtd", "Дамп MTD-разделов (прошивка целиком, большие файлы)")
            check(b, 5, "write_changes", "Писать в backup файл «чем отличается от предыдущего» (%s)" % CHANGES_FILE)
            ttk.Label(b, text="Хранить последних backup'ов (0 = все):").grid(row=6, column=0, columnspan=2,
                                                                              sticky="e", **pad)
            ttk.Spinbox(b, from_=0, to=999, width=6, textvariable=self.mkvar("keep_last")).grid(
                row=6, column=2, sticky="w", **pad)
            self.v["backup_name"].trace_add("write", lambda *a: self.update_preview())
            self.v["host"].trace_add("write", lambda *a: self.update_preview())

            # --- вкладка "Автоматика"
            a = page("Автоматика")
            self.af = af = ttk.LabelFrame(a, text=" Автоматический backup этого роутера ", padding=10)
            af.grid(row=0, column=0, columnspan=3, sticky="we", pady=(0, 10))
            check(af, 0, "auto_enabled", "Создавать backup автоматически", command=self.on_auto_toggle)
            r1 = ttk.Frame(af)
            r1.grid(row=1, column=0, sticky="w", padx=22)
            ttk.Radiobutton(r1, text="Каждый день в", variable=self.mkvar("auto_mode"), value="daily").pack(side="left")
            ttk.Entry(r1, textvariable=self.mkvar("auto_time"), width=7, justify="center").pack(side="left", padx=6)
            ttk.Label(r1, text="(ЧЧ:ММ)", style="Muted.TLabel").pack(side="left")
            r2 = ttk.Frame(af)
            r2.grid(row=2, column=0, sticky="w", padx=22, pady=4)
            ttk.Radiobutton(r2, text="Каждые", variable=self.v["auto_mode"], value="interval").pack(side="left")
            ttk.Spinbox(r2, from_=1, to=9999, width=6, textvariable=self.mkvar("auto_interval")).pack(side="left", padx=6)
            ucb = ttk.Combobox(r2, textvariable=self.mkvar("auto_unit"), width=8, state="readonly",
                               values=[u[0] for u in UNITS.values()])
            ucb.pack(side="left")
            self.combos.append(ucb)
            self.next_lbl = ttk.Label(af, text="", style="Muted.TLabel")
            self.next_lbl.grid(row=3, column=0, sticky="w", padx=6, pady=(8, 0))
            ttk.Label(af, style="Muted.TLabel", wraplength=470, justify="left",
                      text="У каждого роутера своё расписание. Если время наступило у нескольких роутеров, "
                           "backup'ы делаются по очереди. Расписание работает, пока программа запущена "
                           "(окно можно закрыть в трей). Если в нужное время программа была выключена, "
                           "backup создастся сразу после её запуска."
                      ).grid(row=4, column=0, sticky="w", padx=6, pady=(4, 0))

            wf = ttk.LabelFrame(a, text=" Запуск с Windows и трей (для всей программы) ", padding=10)
            wf.grid(row=1, column=0, columnspan=3, sticky="we")
            self.v_autostart = tk.BooleanVar(value=autostart_enabled())
            self.cb_autostart = ttk.Checkbutton(wf, text="Запускать программу при входе в Windows",
                                                variable=self.v_autostart, command=self.on_autostart_toggle)
            self.cb_autostart.grid(row=0, column=0, sticky="w", padx=6, pady=3)
            self.cb_autostart_min = check(wf, 1, "autostart_min", "При автозапуске сразу прятаться в трей",
                                          command=self.on_autostart_toggle)
            check(wf, 2, "close_to_tray", "Кнопка закрытия окна сворачивает в трей (программа продолжает работать)")
            self.tray_note = ttk.Label(wf, style="Muted.TLabel", wraplength=470, justify="left", text="")
            self.tray_note.grid(row=3, column=0, sticky="w", padx=6)
            if os.name != "nt":
                self.cb_autostart.state(["disabled"])
                self.cb_autostart_min.state(["disabled"])
            for k in ("auto_enabled", "auto_mode", "auto_time", "auto_interval", "auto_unit"):
                self.v[k].trace_add("write", lambda *x: self._update_next())

            # --- правая часть: архивы выбранного роутера
            self.arc = arc = ttk.LabelFrame(body, text=" Архивы ", padding=8)
            arc.grid(row=0, column=1, sticky="nsew")
            lf = ttk.Frame(arc)
            lf.pack(fill="both", expand=True)
            self.listbox = tk.Listbox(lf, height=8, exportselection=False, activestyle="none", borderwidth=0)
            sb = ttk.Scrollbar(lf, orient="vertical", command=self.listbox.yview)
            self.listbox.configure(yscrollcommand=sb.set)
            self.listbox.pack(side="left", fill="both", expand=True)
            sb.pack(side="right", fill="y")
            self.listbox.bind("<<ListboxSelect>>", lambda e: self.update_info())
            self.listbox.bind("<Delete>", lambda e: self.on_delete())
            self.listbox.bind("<F2>", lambda e: self.on_rename())
            self.listbox.bind("<Double-Button-1>", lambda e: self.open_folder())

            self.info = ttk.Label(arc, style="Card.TLabel", justify="left", anchor="nw", wraplength=340)
            self.info.pack(fill="x", pady=6)

            bf = ttk.Frame(arc)
            bf.pack(fill="x")
            bf.columnconfigure(0, weight=1, uniform="b")
            bf.columnconfigure(1, weight=1, uniform="b")

            def abtn(r, col, text, cmd, style="TButton", span=1):
                btn = ttk.Button(bf, text=text, command=cmd, style=style)
                btn.grid(row=r, column=col, columnspan=span, sticky="we", padx=3, pady=3)
                self.buttons.append(btn)
                return btn
            abtn(0, 0, "Переименовать (F2)", self.on_rename)
            abtn(0, 1, "Удалить (Del)", self.on_delete, "Danger.TButton")
            abtn(1, 0, "Открыть папку", self.open_folder)
            abtn(1, 1, "Обновить (F5)", self.refresh_list)
            abtn(2, 0, "Распаковать дампы разделов на ПК", self.on_unpack, span=2)

            ro = ttk.LabelFrame(arc, text=" Параметры восстановления ", padding=6)
            ro.pack(fill="x", pady=(8, 0))
            for key, text in (("restore_packages", "Доустановить пакеты"),
                              ("restore_config", "Восстановить настройки"),
                              ("restore_services", "Восстановить службы (вкл/выкл, запуск)"),
                              ("reboot_after", "Перезагрузить роутер после восстановления"),
                              ("restore_flash", "Восстановить разделы из дампа (ОПАСНО)")):
                ttk.Checkbutton(ro, text=text, variable=self.mkvar(key)).pack(anchor="w", padx=4, pady=1)

            # --- главные кнопки
            bar = ttk.Frame(self)
            bar.pack(fill="x", padx=12, pady=8)
            for text, cmd, st in (("Проверить связь", self.on_test, "TButton"),
                                  ("Сделать BACKUP", self.on_backup, "Accent.TButton"),
                                  ("ВОССТАНОВИТЬ ВСЁ", self.on_restore, "Warn.TButton"),
                                  ("ТОЛЬКО МОИ ПАКЕТЫ", self.on_restore_user_packages, "TButton")):
                btn = ttk.Button(bar, text=text, command=cmd, style=st)
                btn.pack(side="left", padx=(0, 8))
                self.buttons.append(btn)
            sv = ttk.Button(bar, text="Сохранить настройки", command=self.on_save)
            sv.pack(side="right")
            self.buttons.append(sv)

            # --- журнал
            lg = ttk.Frame(self)
            lg.pack(fill="both", expand=True, padx=12, pady=(0, 6))
            self.logbox = tk.Text(lg, height=9, state="disabled", font=("Consolas", 9), relief="flat",
                                  borderwidth=0, padx=8, pady=6, wrap="word")
            lsb = ttk.Scrollbar(lg, orient="vertical", command=self.logbox.yview)
            self.logbox.configure(yscrollcommand=lsb.set)
            self.logbox.pack(side="left", fill="both", expand=True)
            lsb.pack(side="right", fill="y")
            self.status = ttk.Label(self, text="", style="Muted.TLabel")
            self.status.pack(fill="x", padx=14, pady=(0, 8))

        # --------------------------------------------------------------- темы
        def apply_theme(self, name):
            t = THEMES.get(name) or THEMES[DEFAULTS["theme"]]
            self.theme = t
            s = self.style
            bg, panel, fg, muted = t["bg"], t["panel"], t["fg"], t["muted"]
            acc, accfg, brd = t["accent"], t["accent_fg"], t["border"]
            btn = mix(bg, brd, 0.55)
            btn_act = mix(btn, acc, 0.28)
            self.configure(bg=bg)
            self.option_add("*TCombobox*Listbox.background", panel)
            self.option_add("*TCombobox*Listbox.foreground", fg)
            self.option_add("*TCombobox*Listbox.selectBackground", t["sel"])
            self.option_add("*TCombobox*Listbox.selectForeground", t["sel_fg"])

            s.configure(".", background=bg, foreground=fg, fieldbackground=panel, bordercolor=brd,
                        lightcolor=brd, darkcolor=brd, troughcolor=bg, focuscolor=bg, insertcolor=fg,
                        font=self.f_base)
            s.configure("TFrame", background=bg)
            s.configure("TLabel", background=bg, foreground=fg)
            s.configure("Muted.TLabel", foreground=muted)
            s.configure("Danger.TLabel", foreground="#e5484d")
            s.configure("Card.TLabel", background=panel, foreground=fg, padding=10, relief="flat")
            s.configure("Header.TFrame", background=acc)
            s.configure("Header.TLabel", background=acc, foreground=accfg, font=self.f_title)
            s.configure("HeaderSub.TLabel", background=acc, foreground=accfg)
            s.configure("TLabelframe", background=bg, bordercolor=brd, lightcolor=brd, darkcolor=brd)
            s.configure("TLabelframe.Label", background=bg, foreground=acc, font=self.f_bold)

            s.configure("TButton", background=btn, foreground=fg, bordercolor=brd, lightcolor=btn,
                        darkcolor=btn, padding=(12, 6), anchor="center")
            s.map("TButton", background=[("disabled", bg), ("pressed", btn_act), ("active", btn_act)],
                  foreground=[("disabled", muted)], bordercolor=[("focus", acc)])
            for nm, col, colfg in (("Accent", acc, accfg), ("Danger", "#dc2626", "#ffffff"),
                                   ("Warn", "#d97706", "#ffffff")):
                s.configure(nm + ".TButton", background=col, foreground=colfg, bordercolor=col,
                            lightcolor=col, darkcolor=col, font=self.f_bold, padding=(14, 7))
                s.map(nm + ".TButton",
                      background=[("disabled", btn), ("pressed", shade(col, 0.8)), ("active", shade(col, 0.9))],
                      foreground=[("disabled", muted)], bordercolor=[("disabled", btn)])

            # Галочка/точка в clam рисуется цветом indicatorforeground на фоне indicatorbackground.
            # Берём цвет текста на фоне поля ввода: контраст гарантирован в любой теме.
            for w in ("TCheckbutton", "TRadiobutton"):
                s.configure(w, background=bg, foreground=fg, indicatorbackground=panel,
                            indicatorforeground=fg, upperbordercolor=muted, lowerbordercolor=muted,
                            focuscolor=bg)
                s.map(w, background=[("active", bg)], foreground=[("disabled", muted)],
                      indicatorbackground=[("disabled", bg), ("pressed", panel)],
                      indicatorforeground=[("disabled", muted)],
                      upperbordercolor=[("focus", acc), ("selected", acc)],
                      lowerbordercolor=[("focus", acc), ("selected", acc)])

            s.configure("TEntry", fieldbackground=panel, foreground=fg, insertcolor=fg, bordercolor=brd,
                        padding=4)
            s.map("TEntry", bordercolor=[("focus", acc)], lightcolor=[("focus", acc)],
                  fieldbackground=[("disabled", bg)])
            s.configure("TCombobox", fieldbackground=panel, background=btn, foreground=fg, arrowcolor=fg,
                        bordercolor=brd, padding=4, selectbackground=panel, selectforeground=fg)
            s.map("TCombobox", fieldbackground=[("readonly", panel), ("disabled", bg)],
                  foreground=[("readonly", fg)], bordercolor=[("focus", acc)],
                  background=[("active", btn_act)], arrowcolor=[("disabled", muted)],
                  selectbackground=[("readonly", panel)], selectforeground=[("readonly", fg)])
            s.configure("TSpinbox", fieldbackground=panel, background=btn, foreground=fg, arrowcolor=fg,
                        bordercolor=brd, padding=4)
            s.map("TSpinbox", bordercolor=[("focus", acc)], background=[("active", btn_act)])

            s.configure("TNotebook", background=bg, bordercolor=brd, tabmargins=(0, 2, 0, 0))
            s.configure("TNotebook.Tab", background=btn, foreground=fg, padding=(18, 8), bordercolor=brd)
            s.map("TNotebook.Tab", background=[("selected", acc), ("active", btn_act)],
                  foreground=[("selected", accfg)])
            s.configure("Vertical.TScrollbar", background=btn, troughcolor=bg, bordercolor=bg,
                        arrowcolor=fg, lightcolor=btn, darkcolor=btn)
            s.map("Vertical.TScrollbar", background=[("active", btn_act)])

            # обычные tk-виджеты стилями ttk не управляются
            self.listbox.configure(bg=panel, fg=fg, selectbackground=t["sel"], selectforeground=t["sel_fg"],
                                   highlightthickness=1, highlightbackground=brd, highlightcolor=acc)
            self.logbox.configure(bg=t["log_bg"], fg=t["log_fg"], insertbackground=t["log_fg"],
                                  selectbackground=t["sel"], selectforeground=t["sel_fg"])
            self.logbox.tag_configure("err", foreground="#f0524f")
            self.logbox.tag_configure("warn", foreground="#e0a100")
            self.logbox.tag_configure("head", foreground=acc if t["log_bg"] == t["panel"] else "#2fa866",
                                      font=("Consolas", 9, "bold"))
            for cb in self.combos:      # выпадающие списки уже созданных комбобоксов
                try:
                    pop = self.tk.call("ttk::combobox::PopdownWindow", str(cb))
                    self.tk.call("%s.f.l" % pop, "configure", "-background", panel, "-foreground", fg,
                                 "-selectbackground", t["sel"], "-selectforeground", t["sel_fg"])
                except Exception:
                    pass
            if self.tray:
                try:
                    self.tray.icon = make_tray_image(acc)
                except Exception:
                    pass

        def on_theme(self, _e=None):
            self.apply_theme(self.v["theme"].get())
            self.on_save(quiet=True)

        # ------------------------------------------- настройки: окно <-> профиль
        def load_vars(self):
            """Показать в окне настройки выбранного роутера (и общие настройки)."""
            self._loading = True
            try:
                for k in PVARS:
                    val = self.cur.get(k, PROFILE_DEFAULTS[k])
                    if k == "auto_unit":
                        val = UNITS.get(val, UNITS["h"])[0]
                    elif not isinstance(PROFILE_DEFAULTS[k], bool):
                        val = str(val)
                    self.v[k].set(val)
                for k in GVARS:
                    self.v[k].set(self.st["global"].get(k, GLOBAL_DEFAULTS[k]))
            finally:
                self._loading = False
            self.arc.configure(text=" Архивы: %s " % self.cur["name"])
            self.update_preview()
            self._update_next()

        def collect(self):
            """Забрать настройки из окна в профиль выбранного роутера. Возвращает плоскую копию для задач."""
            if not self._loading:
                p = self.cur
                for k in PVARS:
                    p[k] = self.v[k].get()
                if p.get("password"):
                    p.pop("_keep_password_enc", None)
                for k, default in (("port", 22), ("keep_last", 0), ("auto_interval", 24)):
                    try:
                        p[k] = int(p[k])
                    except (TypeError, ValueError):
                        p[k] = default
                p["auto_interval"] = max(1, p["auto_interval"])
                labels = {lab: key for key, (lab, _) in UNITS.items()}
                p["auto_unit"] = labels.get(p.get("auto_unit"), "h")
                hm = parse_hhmm(p.get("auto_time"))
                p["auto_time"] = "%02d:%02d" % hm if hm else "03:00"
                for k in GVARS:
                    self.st["global"][k] = self.v[k].get()
                self.st["global"]["current"] = p["id"]
            return flat_cfg(self.st, self.cur)

        def _by_id(self, pid):
            return next((x for x in self.st["routers"] if x["id"] == pid), None)

        def root(self):
            return profile_root(self.cur)

        # ------------------------------------------------------------ роутеры
        def _label(self, p):
            return p["name"] + ("   [авто]" if p.get("auto_enabled") else "")

        def refresh_routers(self):
            self.router_cb.configure(values=[self._label(p) for p in self.st["routers"]])
            self.router_cb.current(self.st["routers"].index(self.cur))
            self.arc.configure(text=" Архивы: %s " % self.cur["name"])

        def switch_to(self, p):
            self.collect()
            self.cur = p
            self.st["global"]["current"] = p["id"]
            self.load_vars()
            self.refresh_routers()
            self.refresh_list()
            self.on_save(quiet=True)

        def on_router_select(self, _e=None):
            idx = self.router_cb.current()
            if 0 <= idx < len(self.st["routers"]) and self.st["routers"][idx] is not self.cur:
                self.switch_to(self.st["routers"][idx])

        def on_add_router(self):
            if self.busy:
                return
            name = self.ask_text("Новый роутер", "Название роутера:", "Роутер %d" % (len(self.st["routers"]) + 1),
                                 "Логин, шаблон имени и расписание копируются с текущего роутера, "
                                 "архивы хранятся в отдельной папке.")
            if not name or not name.strip():
                return
            self.collect()
            p = new_profile(self.st, unique_name(self.st, name.strip()), self.cur)
            self.st["routers"].append(p)
            self.switch_to(p)
            self.nb.select(0)
            self.host_entry.focus_set()
            self.log("Добавлен роутер «%s». Укажите его IP-адрес на вкладке «Подключение»." % p["name"])

        def on_rename_router(self):
            if self.busy:
                return
            new = self.ask_text("Переименовать роутер", "Новое название роутера:", self.cur["name"],
                                "Папка с архивами будет переименована вместе с роутером.")
            if not new or new.strip() == self.cur["name"]:
                return
            try:
                rename_profile(self.st, self.cur, new)
            except Exception as e:
                messagebox.showerror("Ошибка", str(e))
                return
            self.on_save(quiet=True)
            self.refresh_routers()
            self.refresh_list()

        def on_delete_router(self):
            if self.busy:
                return
            if len(self.st["routers"]) <= 1:
                messagebox.showinfo("Удаление роутера", "Нельзя удалить единственный роутер.")
                return
            p = self.cur
            root = profile_root(p)
            n = len(list_backups(root))
            ans = messagebox.askyesnocancel(
                "Удалить роутер «%s»" % p["name"],
                "Удалить роутер «%s» из программы?\n\nАрхивов в его папке: %d\nПапка: %s\n\n"
                "Да — удалить роутер ВМЕСТЕ с архивами (безвозвратно)\n"
                "Нет — удалить только роутер, архивы оставить на диске\n"
                "Отмена — ничего не делать" % (p["name"], n, root), icon="warning", default="cancel")
            if ans is None:
                return
            try:
                delete_profile(self.st, p, with_archives=bool(ans))
            except Exception as e:
                messagebox.showerror("Ошибка", str(e))
                return
            self.log("Роутер «%s» удалён%s." % (p["name"], " вместе с архивами" if ans else " (архивы оставлены на диске)"))
            self.cur = current_profile(self.st)
            self.load_vars()
            self.refresh_routers()
            self.refresh_list()
            self.on_save(quiet=True)

        def on_backup_all(self):
            self.collect()
            todo = [p for p in self.st["routers"] if str(p.get("host", "")).strip()]
            if not todo:
                messagebox.showinfo("Backup всех роутеров", "Ни у одного роутера не указан адрес.")
                return
            self.log("=== Backup всех роутеров: %d, по очереди ===" % len(todo))
            for p in todo:
                self.enqueue(do_backup, profile=p)

        # ------------------------------------------------------------ helpers
        def pick_key(self):
            p = filedialog.askopenfilename(title="Приватный ключ SSH")
            if p:
                self.v["key_file"].set(p)

        def log(self, msg):
            self.q.put(("log", msg))

        def _prompt_host_key_change(self, info):
            """Вызывается из рабочего потока: показывает диалог в Tk-потоке и ждёт ответ."""
            if threading.current_thread() is threading.main_thread():
                return self.ask_host_key_change(info)
            done = threading.Event()
            result = {}
            self.q.put(("hostkey", (info, done, result)))
            done.wait()
            return bool(result.get("accept", False))

        def _prompt_bad_known_hosts(self, info):
            """Вызывается из рабочего потока: окно ошибки known_hosts и предложение создать новый файл."""
            if threading.current_thread() is threading.main_thread():
                return self.ask_bad_known_hosts(info)
            done = threading.Event()
            result = {}
            self.q.put(("badhosts", (info, done, result)))
            done.wait()
            return bool(result.get("create", False))

        @staticmethod
        def _tag(msg):
            u = msg.upper()
            if "ОШИБКА" in u or "НЕ УДАЛОСЬ" in u:
                return "err"
            if "ВНИМАНИЕ" in u:
                return "warn"
            if re.match(r"^(\[[^\]]*\] )?===", msg):
                return "head"
            return None

        def _poll(self):
            try:
                while True:
                    kind, val = self.q.get_nowait()
                    if kind == "log":
                        self.logbox.configure(state="normal")
                        tag = self._tag(val)
                        self.logbox.insert("end", val + "\n", (tag,) if tag else ())
                        self.logbox.see("end")
                        self.logbox.configure(state="disabled")
                    elif kind == "done":
                        self._job_done(*val)
                    elif kind == "hostkey":
                        info, done, result = val
                        try:
                            if self.state() != "normal":
                                self.show_window()
                            result["accept"] = bool(self.ask_host_key_change(info))
                        except Exception as e:
                            self.log("ОШИБКА окна подтверждения SSH-ключа: %s" % e)
                            result["accept"] = False
                        finally:
                            done.set()
                    elif kind == "badhosts":
                        info, done, result = val
                        try:
                            if self.state() != "normal":
                                self.show_window()
                            result["create"] = bool(self.ask_bad_known_hosts(info))
                        except Exception as e:
                            self.log("ОШИБКА окна создания нового known_hosts: %s" % e)
                            result["create"] = False
                        finally:
                            done.set()
                    elif kind == "tray":
                        if val == "show":
                            self.show_window()
                        elif val == "all":
                            self.on_backup_all()
                        elif val == "quit":
                            self.quit_app()
            except queue.Empty:
                pass
            self.after(100, self._poll)

        # --------------------------------------------------- очередь операций
        def enqueue(self, fn, *args, profile=None):
            p = profile or self.cur
            cfg = self.collect() if p is self.cur else flat_cfg(self.st, p)
            try:
                save_settings(self.st)
            except Exception as e:
                self.log("Не удалось сохранить настройки: %s" % e)
            job_cfg = dict(cfg)
            job_cfg["_hostkey_prompt"] = self._prompt_host_key_change
            job_cfg["_known_hosts_recreate_prompt"] = self._prompt_bad_known_hosts
            self.jobs.append({"fn": fn, "args": args, "pid": p["id"], "name": p["name"], "cfg": job_cfg})
            if not self.running:
                self._start_next()

        def task(self, fn, *args):
            """Операция над выбранным роутером; пока идёт другая - игнорируется."""
            if self.busy:
                self.log("Дождитесь окончания текущей операции.")
                return
            self.enqueue(fn, *args)

        def _start_next(self):
            if not self.jobs:
                self.running = None
                self.busy = False
                for b in self.buttons:
                    b.state(["!disabled"])
                return
            job = self.jobs.popleft()
            self.running = job
            self.busy = True
            for b in self.buttons:
                b.state(["disabled"])
            many = len(self.st["routers"]) > 1
            prefix = "[%s] " % job["name"] if many else ""

            def log(m):
                self.log(prefix + m)

            def worker():
                ok, res = False, None
                try:
                    res = job["fn"](job["cfg"], log, *job["args"])
                    ok = True
                except Exception as e:
                    log("ОШИБКА: %s" % e)
                finally:
                    self.q.put(("done", (job, ok, res)))
            threading.Thread(target=worker, daemon=True).start()

        def _job_done(self, job, ok, res):
            p = self._by_id(job["pid"])
            keep = self._selected()
            if job["fn"] is do_backup:
                if ok and p:
                    self.auto_block.pop(p["id"], None)
                    mark_auto_done(p, datetime.datetime.now())     # удачный backup сдвигает расписание
                    self._auto_name(p, res)
                    keep = None                                    # выделить новый (самый свежий) архив
                    try:
                        save_settings(self.st)
                    except Exception:
                        pass
                elif not ok and p and job["args"][:1] == ("auto",):
                    self.auto_block[p["id"]] = time.time() + 600
                    self.log("[%s] Автоматический backup не удался, повторная попытка через 10 минут." % job["name"])
                self._tray_notify("%s: %s" % (job["name"], "backup создан" if ok else "backup НЕ удался"))
            self.running = None
            self._start_next()
            self.refresh_routers()
            if p is self.cur:
                self.refresh_list(select=keep)
            self._update_next()

        def _auto_name(self, p, dest):
            """Роутер с названием «Роутер N» после первого backup'а автоматически получает имя из hostname."""
            if not dest or not re.match(r"^Роутер \d+$", p["name"]):
                return
            host = (_read_manifest(os.path.basename(dest), profile_root(p)) or {}).get("hostname")
            if not host:
                return
            new = host
            if any(x is not p and x["name"].lower() == new.lower() for x in self.st["routers"]):
                new = "%s (%s)" % (host, p["host"])
            try:
                rename_profile(self.st, p, unique_name(self.st, new, p))
                self.log("Роутер автоматически назван по hostname: «%s»" % p["name"])
            except Exception as e:
                self.log("Не удалось переименовать роутер: %s" % e)

        # ------------------------------------------------------- список архивов
        def _selected(self):
            sel = self.listbox.curselection()
            return self.listbox.get(sel[0]) if sel else None

        def refresh_list(self, select=None, index=None):
            self.listbox.delete(0, "end")
            items = list_backups(self.root())
            for n in items:
                self.listbox.insert("end", n)
            if items:
                if select in items:
                    i = items.index(select)
                elif index is not None:
                    i = min(index, len(items) - 1)
                else:
                    i = 0
                self.listbox.selection_set(i)
                self.listbox.see(i)
            self.update_info()

        def update_info(self):
            name = self._selected()
            if not name:
                self.info.configure(text="У роутера «%s» архивов пока нет.\nНажмите «Сделать BACKUP»." % self.cur["name"])
                return
            root = self.root()
            m = _read_manifest(name, root) or {}
            try:
                size = fmt_size(dir_size(os.path.join(root, name)))
            except Exception:
                size = "?"
            how = {"auto": "по расписанию", "manual": "вручную"}.get(m.get("trigger"), "—")
            complete = m.get("complete", True)
            errors = m.get("errors") or []
            completeness = "полный"
            if not complete:
                completeness = "НЕПОЛНЫЙ"
                if errors:
                    completeness += ": " + "; ".join(str(x) for x in errors[:2])
            self.info.configure(text=(
                "Создан: %s (%s)\nРоутер: %s (%s)\nМодель: %s\nПрошивка: %s\n"
                "Пакеты: %s, своих: %s\nРазмер на диске: %s\nСравнен с: %s\nПолнота: %s") % (
                m.get("created", "?"), how, m.get("hostname", "?"), m.get("host", "?"),
                m.get("model", "?"), m.get("release", "?"), m.get("package_manager") or "нет",
                self._count_user_pkgs(name), size, m.get("previous") or "—", completeness))

        def _count_user_pkgs(self, name):
            try:
                with open(os.path.join(self.root(), name, "packages.json"), "r", encoding="utf-8") as f:
                    return len(json.load(f).get("user_installed", []))
            except Exception:
                return "?"

        def update_preview(self):
            if self._loading or not hasattr(self, "preview"):
                return
            host = self.v["host"].get() or "192.168.1.1"
            ctx = template_context(
                datetime.datetime.now(), "OpenWrt", host,
                {"model": "Router Model", "board": "board-name", "version": "23.05.3", "target": "ramips/mt7621"},
                self.v["user"].get(), "manual", 1, self.cur["name"])
            tpl = self.v["backup_name"].get().strip() or DEFAULTS["backup_name"]
            name, unknown = expand_template(tpl, ctx)
            if unknown:
                self.preview.configure(style="Danger.TLabel",
                                       text="Неизвестные подстановки: " + " ".join(sorted(set(unknown))))
            else:
                self.preview.configure(style="Muted.TLabel", text="Пример имени: " + sanitize_name(name))

        # ------------------------------------------------------------- диалоги
        def ask_text(self, title, prompt, initial="", hint=""):
            """Диалог ввода текста с широким полем."""
            dlg = tk.Toplevel(self)
            dlg.title(title)
            dlg.configure(bg=self.theme["bg"])
            dlg.transient(self)
            dlg.resizable(True, False)
            res = {"v": None}
            frm = ttk.Frame(dlg, padding=16)
            frm.pack(fill="both", expand=True)
            ttk.Label(frm, text=prompt).pack(anchor="w")
            var = tk.StringVar(value=initial)
            ent = ttk.Entry(frm, textvariable=var, width=80, font=("Segoe UI", 11))
            ent.pack(fill="x", pady=(8, 4), ipady=4)
            if hint:
                ttk.Label(frm, text=hint, style="Muted.TLabel", wraplength=720, justify="left").pack(anchor="w")
            row = ttk.Frame(frm)
            row.pack(fill="x", pady=(14, 0))

            def ok(_e=None):
                res["v"] = var.get()
                dlg.destroy()
            ttk.Button(row, text="Отмена", command=dlg.destroy).pack(side="right")
            ttk.Button(row, text="OK", style="Accent.TButton", command=ok).pack(side="right", padx=8)
            dlg.bind("<Return>", ok)
            dlg.bind("<Escape>", lambda e: dlg.destroy())
            dlg.update_idletasks()
            w = max(dlg.winfo_reqwidth(), 760)
            x = self.winfo_rootx() + max(0, (self.winfo_width() - w) // 2)
            y = self.winfo_rooty() + 120
            dlg.geometry("%dx%d+%d+%d" % (w, dlg.winfo_reqheight(), x, y))
            ent.focus_set()
            ent.selection_range(0, "end")
            dlg.grab_set()
            self.wait_window(dlg)
            return res["v"]

        def ask_host_key_change(self, info):
            """Окно решения при несовпадении SSH-ключа хоста (пароль уже проверен)."""
            return host_key_change_dialog(self, info, self.theme, self.f_bold)

        def ask_bad_known_hosts(self, info):
            """Окно ошибки файла known_hosts с предложением создать новый файл."""
            return bad_known_hosts_dialog(self, info, self.theme, self.f_bold)

        def show_templates(self):
            dlg = tk.Toplevel(self)
            dlg.title("Шаблоны имени backup'а")
            dlg.configure(bg=self.theme["bg"])
            dlg.transient(self)
            dlg.geometry("640x660")
            t = self.theme
            frm = ttk.Frame(dlg, padding=14)
            frm.pack(fill="both", expand=True)
            ttk.Label(frm, text="Подстановки (двойной щелчок - вставить в имя):",
                      style="Muted.TLabel").pack(anchor="w")
            lb1 = tk.Listbox(frm, height=13, activestyle="none", font=("Consolas", 10), bg=t["panel"],
                             fg=t["fg"], selectbackground=t["sel"], selectforeground=t["sel_fg"],
                             highlightthickness=1, highlightbackground=t["border"], borderwidth=0)
            lb1.pack(fill="both", expand=True, pady=(4, 10))
            for key, desc in TEMPLATE_HELP:
                lb1.insert("end", "%-22s %s" % (key, desc))
            ttk.Label(frm, text="Готовые шаблоны (двойной щелчок - применить):",
                      style="Muted.TLabel").pack(anchor="w")
            lb2 = tk.Listbox(frm, height=9, activestyle="none", font=("Consolas", 10), bg=t["panel"],
                             fg=t["fg"], selectbackground=t["sel"], selectforeground=t["sel_fg"],
                             highlightthickness=1, highlightbackground=t["border"], borderwidth=0)
            lb2.pack(fill="both", expand=True, pady=(4, 10))
            for tpl in TEMPLATE_PRESETS:
                lb2.insert("end", tpl)

            def insert_token(_e):
                sel = lb1.curselection()
                m = re.search(r"\{\w+\}", TEMPLATE_HELP[sel[0]][0]) if sel else None
                if m:
                    self.name_entry.insert("insert", m.group(0))
                    self.update_preview()

            def apply_preset(_e):
                sel = lb2.curselection()
                if sel:
                    self.v["backup_name"].set(TEMPLATE_PRESETS[sel[0]])
            lb1.bind("<Double-Button-1>", insert_token)
            lb2.bind("<Double-Button-1>", apply_preset)
            ttk.Button(frm, text="Закрыть", command=dlg.destroy).pack(anchor="e")
            dlg.bind("<Escape>", lambda e: dlg.destroy())

        # ------------------------------------------------------------- трей
        def _init_tray(self):
            if pystray is None:
                self.tray_note.configure(
                    text="Значок в трее недоступен: установите библиотеки командой  pip install pystray pillow  "
                         "и перезапустите программу. Пока кнопка закрытия сворачивает окно в панель задач.")
                return
            try:
                menu = pystray.Menu(
                    pystray.MenuItem("Открыть окно", lambda icon, item: self.q.put(("tray", "show")), default=True),
                    pystray.MenuItem("Backup всех роутеров сейчас", lambda icon, item: self.q.put(("tray", "all"))),
                    pystray.Menu.SEPARATOR,
                    pystray.MenuItem("Выход", lambda icon, item: self.q.put(("tray", "quit"))))
                self.tray = pystray.Icon(APP_NAME, make_tray_image(self.theme["accent"]),
                                         APP_TITLE, menu)
                self.tray.run_detached()
                self.tray_note.configure(text="Значок в трее включён: двойной щелчок - открыть окно, правая кнопка - меню.")
                self.after(1500, self._verify_tray)
            except Exception as e:
                self.tray = None
                self.tray_note.configure(text="Не удалось создать значок в трее: %s" % e)

        def _verify_tray(self):
            """pystray.run_detached запускается в фоне: проверяем, что значок реально появился."""
            if not self.tray or getattr(self.tray, "visible", True):
                return
            try:
                self.tray.stop()
            except Exception:
                pass
            self.tray = None
            self.tray_note.configure(
                text="Не удалось создать значок в трее. Программа работает без трея; "
                     "кнопка закрытия завершает её (или спрашивает подтверждение, если включено расписание).")
            if self.state() == "withdrawn":
                self.show_window()
                self.iconify()

        def _tray_notify(self, text):
            if self.tray and self.state() == "withdrawn":
                try:
                    self.tray.notify(text, APP_NAME)
                except Exception:
                    pass

        def hide_to_tray(self):
            self.withdraw()
            if not self._tray_notified:
                self._tray_notified = True
                self._tray_notify("Программа работает в трее. Backup'ы по расписанию продолжаются.")

        def show_window(self):
            self.deiconify()
            self.state("normal")
            self.lift()
            self.focus_force()

        # ------------------------------------------------------- расписание
        def _update_next(self):
            if self._loading or not hasattr(self, "status"):
                return
            self.collect()
            now = datetime.datetime.now()
            nxt = auto_next(flat_cfg(self.st, self.cur), now)
            self.next_lbl.configure(text=("Следующий автоматический backup этого роутера: " + nxt.strftime("%d.%m.%Y %H:%M"))
                                    if nxt else "Автоматическое создание для этого роутера выключено")
            cands = []
            for p in self.st["routers"]:
                n = auto_next(flat_cfg(self.st, p), now)
                if n:
                    cands.append((n, p["name"]))
            if cands:
                n, name = min(cands)
                text = "Ближайший автоbackup: %s — %s" % (name, n.strftime("%d.%m.%Y %H:%M"))
            else:
                text = "Автоматическое создание выключено"
            self.status.configure(text="Папка роутера: %s     |     %s" % (self.root(), text))
            if self.tray:
                try:
                    self.tray.title = APP_TITLE + "\n" + text
                except Exception:
                    pass

        def on_auto_toggle(self):
            if self.v["auto_enabled"].get():
                mark_auto_done(self.cur, datetime.datetime.now())   # отсчёт идёт с момента включения
                self.log("[%s] Автоматическое создание backup'ов включено." % self.cur["name"])
            else:
                self.log("[%s] Автоматическое создание backup'ов выключено." % self.cur["name"])
            self._update_next()
            self.refresh_routers()
            self.on_save(quiet=True)

        def on_autostart_toggle(self):
            want = self.v_autostart.get()
            minimized = self.v["autostart_min"].get()
            try:
                if want:
                    autostart_set(True, minimized)
                    self.log("Автозапуск включён: " + autostart_command(minimized))
                elif autostart_enabled():
                    autostart_set(False)
                    self.log("Автозапуск выключен.")
            except Exception as e:
                self.v_autostart.set(not want)
                messagebox.showerror("Автозапуск", str(e))

        def _sched_tick(self):
            try:
                self.collect()
                now = datetime.datetime.now()
                busy_ids = {j["pid"] for j in self.jobs}
                if self.running:
                    busy_ids.add(self.running["pid"])
                for p in self.st["routers"]:
                    if p["id"] in busy_ids or time.time() < self.auto_block.get(p["id"], 0):
                        continue
                    if not str(p.get("host", "")).strip():
                        continue
                    if auto_due(flat_cfg(self.st, p), now):
                        self.log("=== Автоматический backup по расписанию: %s ===" % p["name"])
                        self.enqueue(do_backup, "auto", profile=p)
                self._update_next()
            except Exception as e:
                self.log("ОШИБКА планировщика: %s" % e)
            self.after(20000, self._sched_tick)

        # ------------------------------------------------------------ действия
        def on_rename(self):
            if self.busy:
                return
            old = self._selected()
            if not old:
                messagebox.showinfo("Переименование", "Выберите backup в списке.")
                return
            new = self.ask_text("Переименовать backup", "Новое имя папки backup'а:", old,
                                "Символы  \\ / : * ? \" < > |  будут заменены на «_».")
            if not new or new.strip() == old:
                return
            try:
                final = rename_backup(old, new, self.root())
            except Exception as e:
                messagebox.showerror("Ошибка", str(e))
                return
            self.log("Backup переименован: %s -> %s" % (old, final))
            self.refresh_list(select=final)

        def on_delete(self):
            if self.busy:
                return
            name = self._selected()
            if not name:
                messagebox.showinfo("Удаление", "Выберите backup в списке.")
                return
            root = self.root()
            try:
                size = fmt_size(dir_size(backup_path(name, root)))
            except Exception as e:
                messagebox.showerror("Ошибка", str(e))
                return
            if not messagebox.askyesno(
                    "Удалить backup",
                    "Удалить backup безвозвратно?\n\nРоутер: %s\n%s\n(размер: %s)\n\n"
                    "Папка будет удалена целиком, в Корзину она не попадёт." % (self.cur["name"], name, size),
                    icon="warning", default="no"):
                return
            idx = self.listbox.curselection()[0]
            try:
                freed = delete_backup(name, root)
            except Exception as e:
                messagebox.showerror("Ошибка удаления", str(e))
                return
            self.log("Backup удалён: %s (освобождено %s)" % (name, fmt_size(freed)))
            self.refresh_list(index=idx)

        def on_test(self):
            self.task(test_connection)

        def on_backup(self):
            self.task(do_backup)

        def on_restore(self):
            name = self._selected()
            if not name:
                messagebox.showinfo("Восстановление", "Выберите backup в списке.")
                return
            msg = ("Восстановить роутер «%s» (%s) из:\n%s\n\nТекущие настройки на роутере будут перезаписаны. "
                   "Продолжить?") % (self.cur["name"], self.v["host"].get(), name)
            if self.v["restore_flash"].get():
                msg += ("\n\nВключено восстановление РАЗДЕЛОВ из дампа: запись во флеш-память может "
                        "сломать роутер при сбое питания или связи. Занятые разделы и загрузчики "
                        "пропускаются. Продолжить на свой риск?")
            if not messagebox.askyesno("Восстановление", msg):
                return
            self.task(do_restore, name)

        def on_restore_user_packages(self):
            name = self._selected()
            if not name:
                messagebox.showinfo("Пакеты", "Выберите backup в списке.")
                return
            if not messagebox.askyesno("Восстановить только мои пакеты",
                    "Будут установлены только пакеты из списка user_installed выбранного backup.\n"
                    "Настройки и системные файлы изменяться не будут.\n\nПродолжить?"):
                return
            self.task(do_restore_user_packages, name)

        def on_unpack(self):
            name = self._selected()
            if not name:
                messagebox.showinfo("Распаковка", "Выберите backup в списке.")
                return
            self.task(unpack_dumps, name)

        def on_save(self, quiet=False):
            try:
                self.collect()
                save_settings(self.st)
                if not quiet:
                    self.log("Настройки сохранены: " + SETTINGS_FILE)
            except Exception as e:
                messagebox.showerror("Ошибка", str(e))

        def open_folder(self):
            name = self._selected()
            root = self.root()
            path = os.path.join(root, name) if name else root
            os.makedirs(root, exist_ok=True)
            if not os.path.isdir(path):
                path = root
            if os.name == "nt":
                os.startfile(path)  # noqa
            else:
                import subprocess
                subprocess.Popen(["xdg-open", path])

        def on_close(self):
            self.on_save(quiet=True)
            if self.st["global"].get("close_to_tray") and self.tray:
                self.hide_to_tray()
                return
            if self.st["global"].get("close_to_tray") and any(p["auto_enabled"] for p in self.st["routers"]):
                # трей недоступен (нет pystray): не даём случайно остановить расписание
                if not messagebox.askyesno(
                        "Закрыть программу?",
                        "Автоматическое создание backup'ов работает только пока программа запущена.\n\n"
                        "Да - закрыть программу (расписание остановится)\n"
                        "Нет - свернуть окно и продолжить работу по расписанию"):
                    self.iconify()
                    return
            self.quit_app()

        def quit_app(self):
            if self.busy:
                self.show_window()
                if not messagebox.askyesno("Выход", "Сейчас выполняется операция с роутером. Всё равно выйти?",
                                           icon="warning", default="no"):
                    return
            self.on_save(quiet=True)
            if self.tray:
                try:
                    self.tray.stop()
                except Exception:
                    pass
            self.destroy()

    app = App()
    holder["app"] = app
    app.mainloop()


# ----------------------------------------------------------------------------
# Режим расписания без окна (для CLI / планировщика Windows)
# ----------------------------------------------------------------------------
def run_daemon(log=print):
    acquired, owner = single_instance(lambda: None, role="daemon")
    if not acquired:
        who = {"gui": "окно программы (GUI)", "daemon": "другой режим --daemon"}.get(owner, "другой экземпляр")
        log("Режим расписания не запущен: уже работает %s." % who)
        return False
    log("Режим расписания (без окна), все роутеры. Выход - Ctrl+C. Настройки: %s" % SETTINGS_FILE)
    block = {}
    while True:
        try:
            st = load_settings()
        except Exception as e:
            log("ОШИБКА чтения настроек: %s. Повтор через 20 секунд." % e)
            time.sleep(20)
            continue
        for p in st["routers"]:
            cfg = flat_cfg(st, p)
            if not (cfg["auto_enabled"] and str(cfg["host"]).strip()):
                continue
            if auto_due(cfg, datetime.datetime.now()) and time.time() >= block.get(p["id"], 0):
                log("=== Автоматический backup по расписанию: %s ===" % p["name"])
                try:
                    do_backup(cfg, lambda m, n=p["name"]: log("[%s] %s" % (n, m)), "auto")
                    mark_auto_done(p, datetime.datetime.now())
                    save_settings(st)
                except Exception as e:
                    log("[%s] ОШИБКА: %s. Повтор через 10 минут." % (p["name"], e))
                    block[p["id"]] = time.time() + 600
        time.sleep(20)


# ----------------------------------------------------------------------------
# CLI
# ----------------------------------------------------------------------------
def console_host_key_prompt(info):
    """Консольный вариант окна подтверждения нового SSH-ключа (только для интерактивного CLI)."""
    key_kind = ""
    if "ssh-ed25519" in (info.get("old_type"), info.get("new_type")):
        key_kind = " ssh-ed25519"
    print()
    print("ВНИМАНИЕ: SSH-ключ хоста%s не совпадает с сохранённым!" % key_kind)
    print("Роутер: %s (%s:%s)" % (info.get("router"), info.get("host"), info.get("port")))
    print("Пароль/ключ доступа проверен: аутентификация прошла успешно.")
    print("Было:  %s\n       SHA256 %s" % (info.get("old_type"), info.get("old_fingerprint")))
    print("Стало: %s\n       SHA256 %s" % (info.get("new_type"), info.get("new_fingerprint")))
    print("Файл known_hosts роутера: %s" % info.get("known_hosts_path"))
    print("Если вы не меняли прошивку/ключи роутера, это может быть попытка перехвата.")
    try:
        answer = input("Принять новый ключ и продолжить? [y/N] ").strip().lower()
    except (EOFError, OSError, RuntimeError, KeyboardInterrupt):
        return False
    return answer in ("y", "yes", "д", "да")


def console_bad_known_hosts_prompt(info):
    """Консольный вариант окна ошибки known_hosts с предложением создать новый файл."""
    print()
    print("ОШИБКА: не удалось прочитать файл известных SSH-ключей роутера «%s»:" % info.get("router"))
    print("  %s" % info.get("path"))
    print("Причина: %s" % info.get("error"))
    print("Файл повреждён или имеет неверную кодировку.")
    print("Можно сохранить его как резервную копию и создать новый пустой known_hosts:")
    print("  %s" % info.get("backup_path"))
    try:
        answer = input("Создать новый файл? [y/N] ").strip().lower()
    except (EOFError, OSError, RuntimeError, KeyboardInterrupt):
        return False
    return answer in ("y", "yes", "д", "да")


def _ensure_console_for_cli():
    """В frozen --noconsole exe подключает stdout/stderr/stdin к консоли родителя для CLI."""
    if os.name != "nt" or not getattr(sys, "frozen", False) or sys.stdout is not None:
        return
    try:
        import ctypes
        k32 = ctypes.windll.kernel32
        if not k32.AttachConsole(-1):
            return
        k32.SetConsoleOutputCP(65001)
        k32.SetConsoleCP(65001)
        sys.stdout = open("CONOUT$", "w", encoding="utf-8", errors="replace", buffering=1)
        sys.stderr = open("CONOUT$", "w", encoding="utf-8", errors="replace", buffering=1)
        try:
            sys.stdin = open("CONIN$", "r", encoding="utf-8", errors="replace")
        except OSError:
            pass
    except Exception:
        pass


def main():
    _ensure_console_for_cli()
    ap = argparse.ArgumentParser(description="%s (%s) v%s" % (APP_NAME, APP_TITLE.split(" — ", 1)[-1], APP_VERSION))
    ap.add_argument("--router", metavar="НАЗВАНИЕ|IP", help="с каким роутером работать (по умолчанию - выбранный в окне)")
    ap.add_argument("--routers", action="store_true", help="показать список роутеров")
    ap.add_argument("--add-router", nargs=2, metavar=("НАЗВАНИЕ", "IP"), help="добавить роутер")
    ap.add_argument("--all", action="store_true", help="с --backup: сделать backup всех роутеров по очереди")
    ap.add_argument("--backup", action="store_true", help="сделать backup (без GUI)")
    ap.add_argument("--restore", metavar="NAME|latest", help="полное восстановление из backup (без GUI)")
    ap.add_argument("--restore-user-packages", metavar="NAME|latest", help="восстановить только пользовательские пакеты")
    ap.add_argument("--list", action="store_true", help="показать список backup'ов роутера")
    ap.add_argument("--name", metavar="ШАБЛОН", help="имя backup'а (шаблоны: см. --templates)")
    ap.add_argument("--templates", action="store_true", help="показать все подстановки для имени backup'а")
    ap.add_argument("--restore-flash", action="store_true", help="при --restore писать и дампы разделов (ОПАСНО)")
    ap.add_argument("--unpack", metavar="NAME", help="распаковать дампы разделов backup'а на ПК")
    ap.add_argument("--rename", nargs=2, metavar=("СТАРОЕ", "НОВОЕ"), help="переименовать backup")
    ap.add_argument("--delete", metavar="NAME", help="удалить backup (спросит подтверждение)")
    ap.add_argument("--yes", action="store_true", help="не спрашивать подтверждение при --delete")
    ap.add_argument("--daemon", action="store_true", help="работать по расписанию без окна (все роутеры)")
    ap.add_argument("--minimized", action="store_true", help="запустить окно свёрнутым в трей (автозапуск)")
    args = ap.parse_args()

    cli = (args.backup or args.restore or args.restore_user_packages or args.list or args.rename or args.unpack or args.delete
           or args.daemon or args.templates or args.routers or args.add_router)
    if not cli:
        run_gui(minimized=args.minimized)
        return

    if args.templates:
        for key, desc in TEMPLATE_HELP:
            print("%-22s %s" % (key, desc))
        print("\nГотовые шаблоны:")
        print("\n".join("  " + t for t in TEMPLATE_PRESETS))
        return
    if args.daemon:
        try:
            if run_daemon() is False:
                raise SystemExit(1)
        except KeyboardInterrupt:
            print("Остановлено.")
        return

    st = load_settings()
    if args.add_router:
        name, host = args.add_router
        p = new_profile(st, unique_name(st, name), current_profile(st))
        p["host"] = host
        st["routers"].append(p)
        save_settings(st)
        print("Добавлен роутер «%s» (%s), папка: %s" % (p["name"], host, profile_root(p)))
    if args.routers:
        for p in st["routers"]:
            print("%-24s %-16s авто: %-4s папка: %s  (архивов: %d)" % (
                p["name"], p["host"], "да" if p["auto_enabled"] else "нет", p["folder"],
                len(list_backups(profile_root(p)))))
    if not (args.backup or args.restore or args.restore_user_packages or args.list or args.rename or args.unpack or args.delete):
        return

    prof = find_profile(st, args.router) if args.router else current_profile(st)
    if prof is None:
        sys.exit("Нет такого роутера: %s (список: --routers)" % args.router)
    cfg = flat_cfg(st, prof)
    if args.name:
        cfg["backup_name"] = args.name
    if args.restore_flash:
        cfg["restore_flash"] = True
    cfg["_hostkey_prompt"] = console_host_key_prompt
    cfg["_known_hosts_recreate_prompt"] = console_bad_known_hosts_prompt
    root = cfg["_root"]
    exit_code = 0
    print("Роутер: %s (%s), папка: %s" % (prof["name"], prof["host"], root))
    if args.unpack:
        unpack_dumps(cfg, print, args.unpack)
    if args.rename:
        print("Переименовано:", rename_backup(args.rename[0], args.rename[1], root))
    if args.delete:
        backup_path(args.delete, root)    # проверка, что такой backup существует
        if not args.yes and input("Удалить backup «%s» безвозвратно? [y/N] " % args.delete).strip().lower() not in ("y", "yes", "д", "да"):
            print("Отменено.")
        else:
            print("Удалено, освобождено:", fmt_size(delete_backup(args.delete, root)))
    if args.list:
        print("\n".join(list_backups(root)) or "(пусто)")
    if args.backup:
        targets = st["routers"] if args.all else [prof]
        for p in targets:
            c = flat_cfg(st, p)
            c["_hostkey_prompt"] = console_host_key_prompt
            c["_known_hosts_recreate_prompt"] = console_bad_known_hosts_prompt
            if args.name:
                c["backup_name"] = args.name
            if len(targets) > 1:
                print("\n=== %s (%s) ===" % (p["name"], p["host"]))
            try:
                do_backup(c, print)
            except Exception as e:
                print("ОШИБКА [%s]: %s" % (p["name"], e))
                exit_code = 1
    if args.restore:
        name = args.restore
        if name == "latest":
            items = list_backups(root)
            if not items:
                sys.exit("Нет backup'ов у роутера «%s»" % prof["name"])
            name = items[0]
        try:
            do_restore(cfg, print, name)
        except Exception as e:
            print("ОШИБКА восстановления: %s" % e)
            exit_code = 1
    if args.restore_user_packages:
        name = args.restore_user_packages
        if name == "latest":
            items = list_backups(root)
            if not items:
                sys.exit("Нет backup'ов у роутера «%s»" % prof["name"])
            name = items[0]
        try:
            do_restore_user_packages(cfg, print, name)
        except Exception as e:
            print("ОШИБКА восстановления пакетов: %s" % e)
            exit_code = 1
    if exit_code:
        raise SystemExit(exit_code)


if __name__ == "__main__":
    main()

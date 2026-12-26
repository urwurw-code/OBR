param(
    [switch]$NoClean
)

$ErrorActionPreference = "Stop"
$root = $PSScriptRoot
$build = Join-Path $root "build"
$dist = Join-Path $root "dist"

if (-not $NoClean) {
    Remove-Item -LiteralPath $build, $dist -Recurse -Force -ErrorAction SilentlyContinue
}
New-Item -ItemType Directory -Path $build, $dist -Force | Out-Null

python -m PyInstaller `
    --noconfirm `
    --clean `
    --onefile `
    --noconsole `
    --icon (Join-Path $root "router_app_icon.ico") `
    --version-file (Join-Path $root "version_info.txt") `
    --name "OBR" `
    --distpath $dist `
    --workpath (Join-Path $build "work") `
    --specpath $build `
    (Join-Path $root "OBR.py")

if ($LASTEXITCODE -ne 0) {
    throw "PyInstaller failed with exit code $LASTEXITCODE"
}
Write-Host "Built: $(Join-Path $dist 'OBR.exe')"

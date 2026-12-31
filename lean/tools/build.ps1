# Builds everything using at most 6 logical processors. Run from any folder: powershell -File tools/build.ps1 [targets]
$env:PATH = "$env:USERPROFILE\.elan\bin;$env:PATH"
$env:MATHLIB_CACHE_DIR = "$env:USERPROFILE\.cache\mathlib"
$env:LEAN_NUM_THREADS = '3'
[System.Diagnostics.Process]::GetCurrentProcess().ProcessorAffinity = 0x3F
Set-Location (Split-Path $PSScriptRoot)
$t = Get-Date
lake build @args
$code = $LASTEXITCODE
"exit $code, $([int]((Get-Date) - $t).TotalSeconds) s"
exit $code

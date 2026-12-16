<#
.SYNOPSIS
    Drop the executable-cache entries this run did not use.

.DESCRIPTION
    Blade stamps an entry's modification time when it stores it and again on
    every hit (Build.tryExeCacheHit), and the cache action's tar keeps the old
    times on restore, so an entry older than the start of the lane is a program
    whose emission has since changed. Left in, the saved cache would grow by
    every changed program of every commit until the repository's quota evicts
    the entries that are still useful.

    Never fails the job: an entry that cannot be deleted is only a larger cache.
#>
[CmdletBinding()]
param(
    # The executable cache (BLADE_EXE_CACHE).
    [Parameter(Mandatory)]
    [string] $Directory,

    # When the lane started, ISO 8601 UTC.
    [Parameter(Mandatory)]
    [string] $UsedSince
)

if (-not (Test-Path $Directory)) { Write-Host "no executable cache at $Directory"; exit 0 }

$since = [DateTime]::Parse($UsedSince, [Globalization.CultureInfo]::InvariantCulture,
                           [Globalization.DateTimeStyles]::RoundtripKind)
$entries = @(Get-ChildItem -Path $Directory -File)
$stale = @($entries | Where-Object { $_.LastWriteTimeUtc -lt $since })
$stale | Remove-Item -Force -ErrorAction SilentlyContinue
Write-Host "executable cache: $($entries.Count - $stale.Count) entries used by this run, $($stale.Count) dropped"
exit 0

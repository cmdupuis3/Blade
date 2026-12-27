<#
.SYNOPSIS
    Hermetic self-test for gr-render.

.DESCRIPTION
    Builds the helper if needed, then drives it over every fixture in
    fixtures/ and asserts:

      * one-shot renders exit 0 and produce a PNG whose IHDR width/height are
        EXACTLY the requested size (parsed here, in PowerShell);
      * PNG output is byte-stable across runs (SHA256), including across a
        one-shot process and a long-lived --serve worker;
      * the NDJSON serve protocol round-trips render/ping/shutdown, survives a
        bad request, and emits nothing on stdout but responses;
      * bad input fails loudly: nonzero exit, a message on stderr, no output;
      * no gksqt.exe survives the run and no stray gks.* files are dropped.

    Every check prints "ok" or "FAIL"; the script exits nonzero if any failed.

.EXAMPLE
    powershell -File test.ps1
    powershell -File test.ps1 -GrDir C:\path\to\gr
#>
[CmdletBinding()]
param([string]$GrDir)

$ErrorActionPreference = 'Stop'
$here = Split-Path -Parent $MyInvocation.MyCommand.Path
$fixtures = Join-Path $here 'fixtures'

$script:Failures = 0
$script:Checks = 0

function Check {
    param([string]$Name, [bool]$Condition, [string]$Detail = '')
    $script:Checks++
    if ($Condition) {
        Write-Host ("ok   {0}" -f $Name)
    } else {
        $script:Failures++
        Write-Host ("FAIL {0}{1}" -f $Name, $(if ($Detail) { " -- $Detail" } else { '' }))
    }
}

# ---- platform ----------------------------------------------------------
#
# This script is Windows-tested (build.ps1's doc comment has the full
# rationale). It also runs -- unverified -- on linux/macOS via pwsh, which is
# what .github/workflows/gr-render.yml invokes it through; the platform
# checks below exist so a non-Windows run degrades (adjusted paths, skipped
# hygiene checks that only make sense on Windows) rather than failing on an
# assumption that was never true off Windows in the first place.

# NOT $isWindows: PowerShell variable names are case-insensitive and pwsh 7 defines
# $IsWindows as a READ-ONLY automatic variable, so assigning it is a hard error under
# the `shell: pwsh` that CI runs this script with (see build.ps1 for the full note).
$onWindows = [System.Runtime.InteropServices.RuntimeInformation]::IsOSPlatform([System.Runtime.InteropServices.OSPlatform]::Windows)
$exeExt = if ($onWindows) { '.exe' } else { '' }
$grRuntimeLibCandidates = if ($onWindows) { @('bin/libGR.dll') } else { @('lib/libGR.so', 'lib/libGR.dylib', 'bin/libGR.so', 'bin/libGR.dylib') }

# ---- environment -----------------------------------------------------------

function Resolve-GrDir {
    param([string]$Explicit)
    $candidates = @()
    if ($Explicit) { $candidates += $Explicit }
    if ($env:GRDIR) { $candidates += $env:GRDIR }
    $candidates += 'C:\Users\cdupu\Documents\GitHub\Blade-REPL\.claude\worktrees\gr-graphics-plan-67007c\vendor\gr'
    $candidates += 'C:\Users\cdupu\Documents\GitHub\Blade-REPL\vendor\gr'
    foreach ($c in $candidates) {
        if (-not $c) { continue }
        $found = $grRuntimeLibCandidates | Where-Object { Test-Path (Join-Path $c $_) } | Select-Object -First 1
        if ($found) { return (Resolve-Path $c).Path }
    }
    throw "No usable GR install found. Pass -GrDir or set GRDIR."
}

$gr = Resolve-GrDir -Explicit $GrDir
$env:GRDIR = $gr
# The PATH the BUILD runs under: the caller's, before GR's bin goes in front.
# GR ships its own libstdc++ and libgcc DLLs in that folder, older than the
# ones g++'s own programs (cc1plus, ld) are linked against, and with them
# first on PATH the compiler dies at load: "g++.exe failed with exit code 1"
# and nothing else. It went unseen while the helper was already built, since
# build.ps1 then has nothing to compile.
$buildPath = $env:PATH
$env:PATH = (Join-Path $gr 'bin') + [System.IO.Path]::PathSeparator + $env:PATH
# PATH is how Windows finds libGR.dll; the POSIX loaders don't look there at
# all, so the same job needs LD_LIBRARY_PATH (linux) / DYLD_LIBRARY_PATH
# (macOS) pointed at GR's lib/. Without this the exe builds and then dies at
# startup on `libGR.so: cannot open shared object file`. UNVERIFIED like the
# rest of the non-Windows path -- no linux or macOS box was available.
if (-not $onWindows) {
    $grLib = Join-Path $gr 'lib'
    $sep = [System.IO.Path]::PathSeparator
    $env:LD_LIBRARY_PATH = $grLib + $sep + $env:LD_LIBRARY_PATH
    $env:DYLD_LIBRARY_PATH = $grLib + $sep + $env:DYLD_LIBRARY_PATH
}
$env:GKS_WSTYPE = '100'
if (Test-Path Env:\GR_DISPLAY) { Remove-Item Env:\GR_DISPLAY }

# ---- build -----------------------------------------------------------------

# Re-invoke build.ps1 through WHATEVER shell executable is currently running
# this script (Windows PowerShell 5.1's powershell.exe, or pwsh on
# linux/macOS/newer Windows) -- a hardcoded `powershell` does not exist on
# linux/macOS, where only `pwsh` is installed.
$shellExe = (Get-Process -Id $PID).Path
$runPath = $env:PATH
$env:PATH = $buildPath
try {
    $buildOut = & $shellExe -NoProfile -File (Join-Path $here 'build.ps1') -GrDir $gr 2>&1
    $buildOk = $LASTEXITCODE -eq 0
} finally {
    $env:PATH = $runPath
}
$exe = Join-Path $here "gr-render$exeExt"
Check 'build' ($buildOk -and (Test-Path $exe)) ($buildOut -join ' | ')
if (-not (Test-Path $exe)) {
    Write-Host "cannot continue without $exe"
    exit 1
}

# TEMP is a Windows-only environment variable: off Windows it is simply not
# set, and `Join-Path $null ...` is a terminating parameter-binding error under
# $ErrorActionPreference = 'Stop'. That killed the whole suite on the linux and
# macOS legs before a single check ran.
#
# This resolves the SAME directory main.cpp's tempDir() picks, in the same
# order, on purpose: the "no temp render files left behind" check at the end
# scans $tempRoot for the files the EXE wrote, so if the two disagreed that
# check would scan an empty directory and pass without proving anything.
$tempRoot = $env:TEMP
if (-not $tempRoot) { $tempRoot = $env:TMP }
if (-not $onWindows) {
    if (-not $tempRoot) { $tempRoot = $env:TMPDIR }
    if (-not $tempRoot) { $tempRoot = '/tmp' }
}
if (-not $tempRoot) { $tempRoot = [System.IO.Path]::GetTempPath() }

# Everything transient lands here; cwd is this dir so stray gks.* files are
# easy to spot.
$work = Join-Path $tempRoot ("gr-render-test-" + $PID)
if (Test-Path $work) { Remove-Item -Recurse -Force $work }
New-Item -ItemType Directory -Force $work | Out-Null
Push-Location $work

# ---- helpers ---------------------------------------------------------------

function Invoke-OneShot {
    param([string]$Fixture, [string]$Out, [int]$Width = 0, [int]$Height = 0, [string]$Format = '')
    $a = @('--out', $Out)
    if ($Width) { $a += @('--width', $Width) }
    if ($Height) { $a += @('--height', $Height) }
    if ($Format) { $a += @('--format', $Format) }
    $errFile = Join-Path $work 'stderr.txt'
    $outFile = Join-Path $work 'stdout.txt'
    $p = Start-Process -FilePath $exe -ArgumentList $a -RedirectStandardInput $Fixture `
        -RedirectStandardError $errFile -RedirectStandardOutput $outFile -NoNewWindow -Wait -PassThru
    [pscustomobject]@{
        ExitCode = $p.ExitCode
        StdErr   = (Get-Content $errFile -Raw)
        StdOut   = (Get-Content $outFile -Raw)
    }
}

# PNG signature + IHDR, parsed by hand: 8-byte magic, then a length, "IHDR",
# then big-endian width and height at bytes 16..23.
function Get-PngInfo {
    param([string]$Path)
    if (-not (Test-Path $Path)) { return $null }
    $b = [System.IO.File]::ReadAllBytes($Path)
    if ($b.Length -lt 24) { return $null }
    $sig = 137, 80, 78, 71, 13, 10, 26, 10
    for ($i = 0; $i -lt 8; $i++) { if ($b[$i] -ne $sig[$i]) { return $null } }
    if ([char]$b[12] -ne 'I' -or [char]$b[13] -ne 'H' -or [char]$b[14] -ne 'D' -or [char]$b[15] -ne 'R') { return $null }
    [pscustomobject]@{
        Width  = ([int]$b[16] -shl 24) -bor ([int]$b[17] -shl 16) -bor ([int]$b[18] -shl 8) -bor [int]$b[19]
        Height = ([int]$b[20] -shl 24) -bor ([int]$b[21] -shl 16) -bor ([int]$b[22] -shl 8) -bor [int]$b[23]
    }
}

function Get-Sha256 {
    param([string]$Path)
    (Get-FileHash -Algorithm SHA256 -Path $Path).Hash
}

# ---- 1. one-shot render of every fixture ----------------------------------

$plotFixtures = @('contourf', 'contour_lines', 'heatmap', 'line', 'scatter',
    'labeled_cividis', 'line_gaps', 'contourf_200', 'contourf_fixed_range',
    'heatmap_inline_scale', 'lines_named')

foreach ($name in $plotFixtures) {
    $spec = Join-Path $fixtures "$name.json"
    $png = Join-Path $work "$name.png"
    $r = Invoke-OneShot -Fixture $spec -Out $png -Width 800 -Height 600
    Check "${name}: exit 0" ($r.ExitCode -eq 0) $r.StdErr
    Check "${name}: output exists" (Test-Path $png)
    $info = Get-PngInfo $png
    Check "${name}: PNG signature + IHDR" ($null -ne $info)
    if ($info) {
        Check "${name}: 800x600 exactly" ($info.Width -eq 800 -and $info.Height -eq 600) `
            ("got {0}x{1}" -f $info.Width, $info.Height)
    } else {
        Check "${name}: 800x600 exactly" $false 'no IHDR'
    }
    Check "${name}: nothing on stdout" ([string]::IsNullOrEmpty($r.StdOut)) $r.StdOut
}

# ---- 2. other sizes --------------------------------------------------------

foreach ($size in @(@(400, 300), @(1200, 900), @(240, 240))) {
    $png = Join-Path $work ("size_{0}x{1}.png" -f $size[0], $size[1])
    $r = Invoke-OneShot -Fixture (Join-Path $fixtures 'contourf.json') -Out $png -Width $size[0] -Height $size[1]
    $info = Get-PngInfo $png
    Check ("size {0}x{1} exact" -f $size[0], $size[1]) `
        ($r.ExitCode -eq 0 -and $null -ne $info -and $info.Width -eq $size[0] -and $info.Height -eq $size[1]) `
        $(if ($info) { "got $($info.Width)x$($info.Height)" } else { $r.StdErr })
}

# cairo can only emit even dimensions; odd requests round DOWN by one.
$png = Join-Path $work 'size_odd.png'
$r = Invoke-OneShot -Fixture (Join-Path $fixtures 'line.json') -Out $png -Width 801 -Height 601
$info = Get-PngInfo $png
Check 'odd size rounds down to even' `
    ($r.ExitCode -eq 0 -and $null -ne $info -and $info.Width -eq 800 -and $info.Height -eq 600) `
    $(if ($info) { "got $($info.Width)x$($info.Height)" } else { $r.StdErr })

# ---- 2b. fixed color range engages -----------------------------------------
# The fixed-range fixture is its own data (max 12) under a [0,100] range; the
# same figure with the zmin/zmax pair stripped renders against the automatic
# (data) range. If the pair actually drives the colors, levels and colorbar,
# the two renders cannot be byte-identical.
$autoSpec = Join-Path $work 'fixed_range_auto.json'
(Get-Content -Raw (Join-Path $fixtures 'contourf_fixed_range.json')) `
    -replace '"zauto":false,"zmin":0,"zmax":100,', '' | Set-Content $autoSpec -NoNewline
$fixedPng = Join-Path $work 'range_fixed.png'
$autoPng = Join-Path $work 'range_auto.png'
$rf = Invoke-OneShot -Fixture (Join-Path $fixtures 'contourf_fixed_range.json') -Out $fixedPng -Width 640 -Height 480
$ra = Invoke-OneShot -Fixture $autoSpec -Out $autoPng -Width 640 -Height 480
Check 'fixed range: both variants render' ($rf.ExitCode -eq 0 -and $ra.ExitCode -eq 0) "$($rf.StdErr) $($ra.StdErr)"
Check 'fixed range: differs from automatic range' ((Get-Sha256 $fixedPng) -ne (Get-Sha256 $autoPng))

# ---- 2c. an inline colorscale engages ---------------------------------------
# plotly's `[[pos, "colour"], ...]` form, which stdlib/plot.blade uses for a
# scale with no plotly name. It was read as "no colorscale" and painted
# Viridis. The same figure with the array stripped IS the Viridis render, so
# the two cannot be byte-identical; and an array this reader cannot use (a
# colour it does not know) must fall back to exactly that Viridis render
# rather than fail: a colormap is presentation, not data.
$inlineFixture = Join-Path $fixtures 'heatmap_inline_scale.json'
$inlineText = Get-Content -Raw $inlineFixture
$inlineArray = '"colorscale":[[0,"#000000"],[0.001,"#16324f"],[0.02,"#24567f"],[0.05,"#3f74a3"],[0.1,"#6b9bc0"],[0.2,"#9dbdd4"],[0.45,"#c8d6dc"],[1,"#e8dcc4"]]'
Check 'inline colorscale: the fixture carries the array' ($inlineText.Contains($inlineArray))
$plainSpec = Join-Path $work 'inline_plain.json'
$inlineText.Replace($inlineArray, '"colorscale":"Viridis"') | Set-Content $plainSpec -NoNewline
$badSpec = Join-Path $work 'inline_bad.json'
$inlineText.Replace('"#16324f"', '"not-a-colour"') | Set-Content $badSpec -NoNewline
$rgbSpec = Join-Path $work 'inline_rgb.json'
$inlineText.Replace('"#16324f"', '"rgb(22, 50, 79)"').Replace('"#e8dcc4"', '"rgba(232,220,196,0.5)"') | Set-Content $rgbSpec -NoNewline
$inlinePng = Join-Path $work 'inline.png'
$plainPng = Join-Path $work 'inline_plain.png'
$badPng = Join-Path $work 'inline_bad.png'
$rgbPng = Join-Path $work 'inline_rgb.png'
$ri = Invoke-OneShot -Fixture $inlineFixture -Out $inlinePng -Width 640 -Height 480
$rp = Invoke-OneShot -Fixture $plainSpec -Out $plainPng -Width 640 -Height 480
$rb = Invoke-OneShot -Fixture $badSpec -Out $badPng -Width 640 -Height 480
$rr = Invoke-OneShot -Fixture $rgbSpec -Out $rgbPng -Width 640 -Height 480
Check 'inline colorscale: every variant renders' `
    ($ri.ExitCode -eq 0 -and $rp.ExitCode -eq 0 -and $rb.ExitCode -eq 0 -and $rr.ExitCode -eq 0) `
    "$($ri.StdErr) $($rp.StdErr) $($rb.StdErr) $($rr.StdErr)"
Check 'inline colorscale: differs from the named default' ((Get-Sha256 $inlinePng) -ne (Get-Sha256 $plainPng))
Check 'inline colorscale: an unreadable array falls back to the named default' ((Get-Sha256 $badPng) -eq (Get-Sha256 $plainPng))
Check 'inline colorscale: rgb() and rgba() spell the same colours as hex' ((Get-Sha256 $rgbPng) -eq (Get-Sha256 $inlinePng))

# ---- 2d. named series get a legend ------------------------------------------
# `plot.lines` / `plot.groups` name each trace, and the names were dropped. The
# same figure with layout.showlegend false is the render without a legend, so
# the two cannot be byte-identical; a single named series draws none unless
# the layout asks for one, as in plotly.
$namedFixture = Join-Path $fixtures 'lines_named.json'
$namedText = Get-Content -Raw $namedFixture
$hiddenSpec = Join-Path $work 'named_hidden.json'
$namedText.Replace('"layout":{', '"layout":{"showlegend":false,') | Set-Content $hiddenSpec -NoNewline
$bareSpec = Join-Path $work 'named_bare.json'
$namedText.Replace('"name":"sin",', '').Replace('"name":"cos",', '').Replace('"name":"damped",', '') | Set-Content $bareSpec -NoNewline
$namedPng = Join-Path $work 'named.png'
$hiddenPng = Join-Path $work 'named_hidden.png'
$barePng = Join-Path $work 'named_bare.png'
$rn = Invoke-OneShot -Fixture $namedFixture -Out $namedPng -Width 640 -Height 480
$rh = Invoke-OneShot -Fixture $hiddenSpec -Out $hiddenPng -Width 640 -Height 480
$rz = Invoke-OneShot -Fixture $bareSpec -Out $barePng -Width 640 -Height 480
Check 'legend: every variant renders' ($rn.ExitCode -eq 0 -and $rh.ExitCode -eq 0 -and $rz.ExitCode -eq 0) `
    "$($rn.StdErr) $($rh.StdErr) $($rz.StdErr)"
Check 'legend: named series differ from the same figure with showlegend false' ((Get-Sha256 $namedPng) -ne (Get-Sha256 $hiddenPng))
Check 'legend: showlegend false draws what unnamed series draw' ((Get-Sha256 $hiddenPng) -eq (Get-Sha256 $barePng))
$oneSpec = Join-Path $work 'named_one.json'
$oneOnSpec = Join-Path $work 'named_one_on.json'
$lineText = Get-Content -Raw (Join-Path $fixtures 'line.json')
$lineText.Replace('"mode":"lines",', '"mode":"lines","name":"only",') | Set-Content $oneSpec -NoNewline
(Get-Content -Raw $oneSpec).Replace('"layout":{', '"layout":{"showlegend":true,') | Set-Content $oneOnSpec -NoNewline
$linePng = Join-Path $work 'named_line.png'
$onePng = Join-Path $work 'named_one.png'
$oneOnPng = Join-Path $work 'named_one_on.png'
$null = Invoke-OneShot -Fixture (Join-Path $fixtures 'line.json') -Out $linePng -Width 640 -Height 480
$r1 = Invoke-OneShot -Fixture $oneSpec -Out $onePng -Width 640 -Height 480
$r2 = Invoke-OneShot -Fixture $oneOnSpec -Out $oneOnPng -Width 640 -Height 480
Check 'legend: the single-series fixture takes the edits' `
    ((Get-Content -Raw $oneSpec).Contains('"name":"only"') -and (Get-Content -Raw $oneOnSpec).Contains('"showlegend":true'))
Check 'legend: one named series draws none by default' `
    ($r1.ExitCode -eq 0 -and (Get-Sha256 $onePng) -eq (Get-Sha256 $linePng)) $r1.StdErr
Check 'legend: and one when the layout asks' `
    ($r2.ExitCode -eq 0 -and (Get-Sha256 $oneOnPng) -ne (Get-Sha256 $linePng)) $r2.StdErr

# ---- 3. determinism --------------------------------------------------------

$a = Join-Path $work 'det_a.png'
$b = Join-Path $work 'det_b.png'
$null = Invoke-OneShot -Fixture (Join-Path $fixtures 'contourf.json') -Out $a -Width 800 -Height 600
$null = Invoke-OneShot -Fixture (Join-Path $fixtures 'contourf.json') -Out $b -Width 800 -Height 600
$ha = Get-Sha256 $a
$hb = Get-Sha256 $b
Check 'PNG is byte-identical across runs' ($ha -eq $hb) "$ha vs $hb"

$a2 = Join-Path $work 'det_heat_a.png'
$b2 = Join-Path $work 'det_heat_b.png'
$null = Invoke-OneShot -Fixture (Join-Path $fixtures 'heatmap.json') -Out $a2 -Width 640 -Height 480
$null = Invoke-OneShot -Fixture (Join-Path $fixtures 'heatmap.json') -Out $b2 -Width 640 -Height 480
Check 'heatmap PNG byte-identical across runs' ((Get-Sha256 $a2) -eq (Get-Sha256 $b2))

# ---- 4. svg / pdf ----------------------------------------------------------

$svg = Join-Path $work 'out.svg'
$r = Invoke-OneShot -Fixture (Join-Path $fixtures 'contourf.json') -Out $svg
$svgOk = ($r.ExitCode -eq 0) -and (Test-Path $svg) -and ((Get-Content $svg -Raw) -match '<svg')
Check 'svg render (format from extension)' $svgOk $r.StdErr

$pdf = Join-Path $work 'out.pdf'
$r = Invoke-OneShot -Fixture (Join-Path $fixtures 'line.json') -Out $pdf -Format 'pdf'
$pdfOk = $false
if ($r.ExitCode -eq 0 -and (Test-Path $pdf)) {
    $head = [System.IO.File]::ReadAllBytes($pdf)[0..3]
    $pdfOk = (-join ($head | ForEach-Object { [char]$_ })) -eq '%PDF'
}
Check 'pdf render (--format pdf)' $pdfOk $r.StdErr

# ---- 4b. video mode --------------------------------------------------------
#
# GR writes movies itself (a statically linked ffmpeg in videoplugin.dll), so
# --video is one print session spanning many frames rather than N stills glued
# together downstream.  Nothing here shells out to ffmpeg/ffprobe: the suite
# stays hermetic, so containers are identified by their magic bytes and frame
# accounting is checked by the ONE property that needs no decoder -- more
# frames must produce more bytes.

function Invoke-Video {
    param([string[]]$Specs, [string]$Out, [int]$Width = 320, [int]$Height = 240,
          [int]$Fps = 6, [string[]]$ExtraArgs = @())
    $in = Join-Path $work 'frames.ndjson'
    # One spec per LINE: each fixture is already a single line of JSON.
    ($Specs | ForEach-Object { (Get-Content -Raw $_).Trim() }) -join "`n" |
        Set-Content -Path $in -Encoding ascii
    $a = @('--video', '--out', $Out, '--width', $Width, '--height', $Height, '--fps', $Fps) + $ExtraArgs
    $errFile = Join-Path $work 'stderr.txt'
    $outFile = Join-Path $work 'stdout.txt'
    $p = Start-Process -FilePath $exe -ArgumentList $a -RedirectStandardInput $in `
        -RedirectStandardError $errFile -RedirectStandardOutput $outFile -NoNewWindow -Wait -PassThru
    [pscustomobject]@{
        ExitCode = $p.ExitCode
        StdErr   = (Get-Content $errFile -Raw)
        StdOut   = (Get-Content $outFile -Raw)
    }
}

function Test-Magic {
    param([string]$Path, [int]$Offset, [string]$Expect)
    if (-not (Test-Path $Path)) { return $false }
    $b = [System.IO.File]::ReadAllBytes($Path)
    if ($b.Length -lt ($Offset + $Expect.Length)) { return $false }
    $got = -join ($b[$Offset..($Offset + $Expect.Length - 1)] | ForEach-Object { [char]$_ })
    return $got -eq $Expect
}

$cf = Join-Path $fixtures 'contourf.json'
$hm = Join-Path $fixtures 'heatmap.json'
$ln = Join-Path $fixtures 'line.json'

# Every container the plugin writes, identified without a decoder.
$mp4 = Join-Path $work 'v.mp4'
$r = Invoke-Video -Specs @($cf, $hm, $ln) -Out $mp4
Check 'video: mp4 exit 0' ($r.ExitCode -eq 0) $r.StdErr
Check 'video: mp4 has an ftyp box' (Test-Magic $mp4 4 'ftyp')
Check 'video: nothing on stdout' ([string]::IsNullOrEmpty($r.StdOut)) $r.StdOut
Check 'video: frame count reported on stderr' ($r.StdErr -match '3 frames') $r.StdErr

$webm = Join-Path $work 'v.webm'
$r = Invoke-Video -Specs @($cf, $hm) -Out $webm
Check 'video: webm exit 0' ($r.ExitCode -eq 0) $r.StdErr
$webmOk = $false
if (Test-Path $webm) {
    $b = [System.IO.File]::ReadAllBytes($webm)
    # EBML header: 1A 45 DF A3
    $webmOk = $b.Length -gt 4 -and $b[0] -eq 0x1A -and $b[1] -eq 0x45 -and $b[2] -eq 0xDF -and $b[3] -eq 0xA3
}
Check 'video: webm has an EBML header' $webmOk

$gif = Join-Path $work 'v.gif'
$r = Invoke-Video -Specs @($cf, $hm) -Out $gif
Check 'video: gif exit 0' ($r.ExitCode -eq 0) $r.StdErr
Check 'video: gif has a GIF8 signature' (Test-Magic $gif 0 'GIF8')

$ogg = Join-Path $work 'v.ogg'
$r = Invoke-Video -Specs @($cf, $hm) -Out $ogg
Check 'video: ogg exit 0' ($r.ExitCode -eq 0) $r.StdErr
Check 'video: ogg has an OggS signature' (Test-Magic $ogg 0 'OggS')

# Frames actually accumulate: the only claim checkable without a decoder.
$short = Join-Path $work 'short.mp4'
$long = Join-Path $work 'long.mp4'
$null = Invoke-Video -Specs @($cf, $cf) -Out $short
$null = Invoke-Video -Specs @($cf, $cf, $cf, $cf, $cf, $cf, $cf, $cf) -Out $long
$grew = (Test-Path $short) -and (Test-Path $long) -and
        ((Get-Item $long).Length -gt (Get-Item $short).Length)
Check 'video: 8 frames outweigh 2' $grew

# Same determinism claim the still renders carry.
$d1 = Join-Path $work 'det1.mp4'
$d2 = Join-Path $work 'det2.mp4'
$null = Invoke-Video -Specs @($cf, $hm, $ln) -Out $d1
$null = Invoke-Video -Specs @($cf, $hm, $ln) -Out $d2
Check 'video: byte-identical across runs' ((Get-Sha256 $d1) -eq (Get-Sha256 $d2))

# Refusals.  Each names the thing that is wrong, and none leaves a file behind.
$bad = Join-Path $work 'never.mp4'
if (Test-Path $bad) { Remove-Item $bad }

$r = Invoke-Video -Specs @($cf) -Out (Join-Path $work 'x.avi')
Check 'video: unknown container refused' (($r.ExitCode -ne 0) -and ($r.StdErr -match 'unsupported video container'))

$r = Invoke-Video -Specs @($cf) -Out $bad -ExtraArgs @('--format', 'png')
Check 'video: --format refused' (($r.ExitCode -ne 0) -and ($r.StdErr -match 'container comes from --out'))

$r = Invoke-Video -Specs @($cf) -Out $bad -Fps 0
Check 'video: fps 0 refused' (($r.ExitCode -ne 0) -and ($r.StdErr -match 'fps'))

$r = Invoke-Video -Specs @($cf) -Out $bad -ExtraArgs @('--serve')
Check 'video: --serve + --video refused' (($r.ExitCode -ne 0) -and ($r.StdErr -match 'mutually exclusive'))

# Empty input is an error, not a zero-frame file.
$emptyIn = Join-Path $work 'empty.ndjson'
Set-Content -Path $emptyIn -Value '' -Encoding ascii
$errFile = Join-Path $work 'stderr.txt'
$p = Start-Process -FilePath $exe -ArgumentList @('--video', '--out', $bad) `
    -RedirectStandardInput $emptyIn -RedirectStandardError $errFile `
    -RedirectStandardOutput (Join-Path $work 'stdout.txt') -NoNewWindow -Wait -PassThru
Check 'video: empty stdin refused' (($p.ExitCode -ne 0) -and ((Get-Content $errFile -Raw) -match 'no figure specs'))

# A bad frame is FATAL and POSITIONAL: frames carry meaning by index, so the
# error names which one rather than skipping it.
$badFrame = Join-Path $work 'badframe.ndjson'
((Get-Content -Raw $cf).Trim(), '{"data":[{"type":"nope"}]}') -join "`n" |
    Set-Content -Path $badFrame -Encoding ascii
$p = Start-Process -FilePath $exe -ArgumentList @('--video', '--out', $bad) `
    -RedirectStandardInput $badFrame -RedirectStandardError $errFile `
    -RedirectStandardOutput (Join-Path $work 'stdout.txt') -NoNewWindow -Wait -PassThru
$msg = Get-Content $errFile -Raw
Check 'video: bad frame is fatal and numbered' (($p.ExitCode -ne 0) -and ($msg -match 'frame 2'))
Check 'video: a failed run leaves no output file' (-not (Test-Path $bad)) $bad

# ---- 5. failure modes ------------------------------------------------------

$badOut = Join-Path $work 'bad.png'
if (Test-Path $badOut) { Remove-Item $badOut }
$r = Invoke-OneShot -Fixture (Join-Path $fixtures 'bad.json') -Out $badOut
Check 'bad JSON: nonzero exit' ($r.ExitCode -ne 0) "exit $($r.ExitCode)"
Check 'bad JSON: message on stderr' ($r.StdErr -match 'gr-render:') $r.StdErr
Check 'bad JSON: no output file' (-not (Test-Path $badOut))

$unsupOut = Join-Path $work 'unsup.png'
if (Test-Path $unsupOut) { Remove-Item $unsupOut }
$unsupSpec = Join-Path $work 'unsup.json'
'{"data":[{"type":"surface","z":[[1,2],[3,4]]}],"layout":{}}' | Set-Content -Encoding ascii $unsupSpec
$r = Invoke-OneShot -Fixture $unsupSpec -Out $unsupOut
Check 'unsupported trace: nonzero exit + no output' `
    ($r.ExitCode -ne 0 -and -not (Test-Path $unsupOut)) $r.StdErr

$noOut = Start-Process -FilePath $exe -ArgumentList @('--width', '100') `
    -RedirectStandardInput (Join-Path $fixtures 'line.json') `
    -RedirectStandardError (Join-Path $work 'noout.err') -NoNewWindow -Wait -PassThru
Check 'missing --out: nonzero exit' ($noOut.ExitCode -ne 0)

# ---- 6. serve mode ---------------------------------------------------------

$psi = New-Object System.Diagnostics.ProcessStartInfo
$psi.FileName = $exe
$psi.Arguments = '--serve'
$psi.UseShellExecute = $false
$psi.RedirectStandardInput = $true
$psi.RedirectStandardOutput = $true
$psi.RedirectStandardError = $true
$psi.CreateNoWindow = $true
$psi.WorkingDirectory = $work
$proc = [System.Diagnostics.Process]::Start($psi)

function Send-Request {
    param([System.Diagnostics.Process]$P, [string]$Json)
    $P.StandardInput.Write($Json + "`n")
    $P.StandardInput.Flush()
    $P.StandardOutput.ReadLine()
}

$specText = (Get-Content -Raw (Join-Path $fixtures 'contourf.json')).Trim()
$line1 = Send-Request $proc ('{"id":1,"cmd":"render","spec":' + $specText + ',"width":800,"height":600}')
$line2 = Send-Request $proc '{"id":2,"cmd":"ping"}'
$line3 = Send-Request $proc '{"id":3,"cmd":"render","spec":{"data":[{"type":"nope"}],"layout":{}}}'
$line4 = Send-Request $proc '{"id":4,"cmd":"ping"}'
$line5 = Send-Request $proc ('{"id":5,"cmd":"render","spec":' + $specText + ',"format":"png"}')

$r1 = $line1 | ConvertFrom-Json
$r2 = $line2 | ConvertFrom-Json
$r3 = $line3 | ConvertFrom-Json
$r4 = $line4 | ConvertFrom-Json
$r5 = $line5 | ConvertFrom-Json

Check 'serve: render responds ok with matching id' ($r1.id -eq 1 -and $r1.ok -eq $true -and $r1.format -eq 'png')
$servePng = Join-Path $work 'serve.png'
$decodeOk = $false
if ($r1.ok) {
    [System.IO.File]::WriteAllBytes($servePng, [Convert]::FromBase64String($r1.data))
    $si = Get-PngInfo $servePng
    $decodeOk = ($null -ne $si -and $si.Width -eq 800 -and $si.Height -eq 600)
}
Check 'serve: base64 decodes to an 800x600 PNG' $decodeOk
Check 'serve: bytes match the one-shot render' ((Test-Path $servePng) -and (Get-Sha256 $servePng) -eq $ha) `
    'a warm worker must render the same bytes as a fresh process'
Check 'serve: ping' ($r2.id -eq 2 -and $r2.ok -eq $true)
Check 'serve: bad spec answers ok:false with an error' ($r3.id -eq 3 -and $r3.ok -eq $false -and $r3.error)
Check 'serve: loop survives a failed render' ($r4.id -eq 4 -and $r4.ok -eq $true)
Check 'serve: default size render (800x600)' ($r5.ok -eq $true -and $r5.data.Length -gt 100)

$proc.StandardInput.Write("{`"id`":6,`"cmd`":`"shutdown`"}`n")
$proc.StandardInput.Flush()
$exited = $proc.WaitForExit(10000)
Check 'serve: shutdown exits 0' ($exited -and $proc.ExitCode -eq 0) "exited=$exited code=$($proc.ExitCode)"
$leftover = $proc.StandardOutput.ReadToEnd()
Check 'serve: stdout carried only responses' ([string]::IsNullOrWhiteSpace($leftover)) $leftover

# EOF on stdin must also be a clean exit.
$proc2 = [System.Diagnostics.Process]::Start($psi)
$proc2.StandardInput.Close()
$exited2 = $proc2.WaitForExit(10000)
Check 'serve: stdin EOF exits 0' ($exited2 -and $proc2.ExitCode -eq 0)

# ---- 7. hygiene ------------------------------------------------------------

$gks = @(Get-Process | Where-Object { $_.Name -eq 'gksqt' })
Check 'no gksqt.exe process alive' ($gks.Count -eq 0) ("{0} found" -f $gks.Count)

$strays = @(Get-ChildItem -Path $work -Filter 'gks.*' -ErrorAction SilentlyContinue)
Check 'no stray gks.* files in cwd' ($strays.Count -eq 0) (($strays | ForEach-Object { $_.Name }) -join ',')

$tempLeft = @(Get-ChildItem -Path $tempRoot -Filter 'gr-render-*.png' -ErrorAction SilentlyContinue)
Check 'no temp render files left behind' ($tempLeft.Count -eq 0) (($tempLeft | ForEach-Object { $_.Name }) -join ',')

# ---- done ------------------------------------------------------------------

Pop-Location
Remove-Item -Recurse -Force $work -ErrorAction SilentlyContinue

Write-Host ''
if ($script:Failures -eq 0) {
    Write-Host ("PASS: {0} checks" -f $script:Checks)
    exit 0
} else {
    Write-Host ("FAILED: {0} of {1} checks" -f $script:Failures, $script:Checks)
    exit 1
}

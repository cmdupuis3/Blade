// The command lines and tool identities of Build.fs that no value test can
// see. Pure in-process checks: no device compile, no GPU is needed, never
// skipped.
//   - BLADE_FP_CONTRACT reaches nvcc: every command line that compiles device
//     code passes `-fmad=false` exactly when the build does not contract (nvcc
//     fuses `a*b + c` by default, so the knob was ignored on the device);
//   - the clang stamp in the LLVM lane's cache keys identifies the FILE a bare
//     name launches, so a clang upgrade changes the key (it was always
//     `clang:missing`, and programs built by the old clang were served).
// `blade test build-lines`; part of the default suite.
module Blade.Tests.BuildLineTests

open System
open System.IO
open Blade
open Blade.Tests.TestHarness

let private pinEnv (name: string) (value: string | null) =
    let prior = Environment.GetEnvironmentVariable(name)
    Environment.SetEnvironmentVariable(name, value)
    { new IDisposable with
        member _.Dispose() = Environment.SetEnvironmentVariable(name, prior) }

let runBuildLineTests () : BlockResult =
    let blockName = "Build Lines"
    printHeader "Build command lines and tool stamps"
    let mutable passed = 0
    let mutable failed = 0
    let mutable names = []
    let check (name: string) (ok: bool) (detail: string) =
        if ok then
            passed <- passed + 1
            resultLine Pass name ""
        else
            failed <- failed + 1
            names <- names @ [ name ]
            resultLine Fail name detail

    // ---- the device contraction flag ----
    let deviceLines (onWindows: bool) =
        [ "cuBLAS shim", Build.cublasDeviceArgs onWindows "out.dll" "in.cu"
          "whole program", Build.cudaProgramArgs onWindows "out.exe" "in.cu"
          "split object", Build.cudaObjectArgs onWindows "out.obj" "in.cu"
          "hybrid library", Build.cudaSharedArgs onWindows "out.dll" "in.cu" ]
    // (BLADE_FP_CONTRACT, contracts). Every spelling `Knobs.fpContracting` reads.
    let settings : ((string | null) * bool) list =
        [ null, true; "", true; "fast", true; "on", true; "1", true
          "off", false; " OFF ", false; "0", false; "garbage", false ]
    for (value, contracts) in settings do
        use _contract = pinEnv Knobs.fpContract.Name value
        let shown = match value with null -> "unset" | v -> $"'{v}'"
        let wrong =
            [ for onWindows in [ true; false ] do
                  for (line, args) in deviceLines onWindows do
                      if (args.Split(' ') |> Array.contains "-fmad=false") = contracts then
                          yield $"{line} (Windows={onWindows}): {args}" ]
        let expected = if contracts then "no -fmad flag" else "-fmad=false"
        check $"BLADE_FP_CONTRACT {shown}: {expected} on every device compile" wrong.IsEmpty (String.concat " | " wrong)
    // The lines are otherwise what they were.
    (use _contract = pinEnv Knobs.fpContract.Name null
     let expected =
         [ "-std=c++17 -O2 -shared -Xcompiler /Zc:preprocessor -o \"out.dll\" \"in.cu\" -lcublas"
           "-std=c++17 -O2 -Xcompiler /Zc:preprocessor -o \"out.exe\" \"in.cu\""
           "-std=c++17 -O2 -Xcompiler /Zc:preprocessor -c -o \"out.obj\" \"in.cu\""
           "-std=c++17 -O2 -shared -Xcompiler /Zc:preprocessor -o \"out.dll\" \"in.cu\"" ]
     let actual = deviceLines true |> List.map snd
     check "the contracting build's Windows device lines are unchanged" (actual = expected) (String.concat " | " actual))

    // ---- the clang stamp ----
    let work = Path.Combine(Path.GetTempPath(), "blade-build-lines-" + Guid.NewGuid().ToString("N"))
    let first = Path.Combine(work, "first")
    let second = Path.Combine(work, "second")
    Directory.CreateDirectory first |> ignore
    Directory.CreateDirectory second |> ignore
    try
        let tool = "blade_fake_clang"
        let fileName = if Platforms.os = Platforms.Windows then tool + ".exe" else tool
        let file = Path.Combine(second, fileName)
        let dirs = [ first; second ]
        let missing = Build.clangStampIn dirs tool
        check "a tool in no directory stamps as missing" (missing = tool + ":missing") missing
        File.WriteAllText(file, "version 1")
        let v1 = Build.clangStampIn dirs tool
        check "a bare name stamps the file it launches" (v1.StartsWith(file + ":", StringComparison.Ordinal)) v1
        check "the same file given by full path has the same stamp" (Build.clangStampIn [] file = v1) (Build.clangStampIn [] file)
        // An upgrade in place: another size, and (same size) another time.
        File.WriteAllText(file, "version 10")
        let v2 = Build.clangStampIn dirs tool
        check "an upgrade that changes the size changes the stamp" (v2 <> v1) v2
        File.SetLastWriteTimeUtc(file, DateTime(2001, 2, 3, 4, 5, 6, DateTimeKind.Utc))
        let v3 = Build.clangStampIn dirs tool
        check "an upgrade that changes only the time changes the stamp" (v3 <> v2) v3
        // The first directory wins, as it does for a launch.
        File.WriteAllText(Path.Combine(first, fileName), "version 1")
        let shadowed = Build.clangStampIn dirs tool
        check "a tool earlier on the path is the one stamped"
            (shadowed.StartsWith(Path.Combine(first, fileName) + ":", StringComparison.Ordinal)) shadowed
    finally
        try Directory.Delete(work, true) with _ -> ()
    // The clang this machine would use, when it has one. The override is
    // cleared: it is used verbatim, so it need not name a file.
    (use _clang = pinEnv Knobs.llvmClang.Name null
     match Build.resolveClang () with
     | None -> check "no clang on this machine: nothing to resolve" true ""
     | Some clang -> check "the resolved clang is a full path to a file" (Path.IsPathRooted clang && File.Exists clang) clang)
    // G802: a clang older than 19 is not trusted with its SLP vectorizer, nor is
    // one that does not say its version.
    for (text, major, flagged) in
            [ "Ubuntu clang version 18.1.3 (1ubuntu1)\nTarget: x86_64-pc-linux-gnu", Some 18, true
              "clang version 19.1.1", Some 19, false
              "clang version 20.1.2 (https://github.com/llvm/llvm-project)", Some 20, false
              "clang version 9.0.0", Some 9, true
              "clang: error: no input files", None, true ] do
        let read = Build.clangMajorIn text
        let said = text.Split('\n')[0]
        check $"the clang version in '{said}'" (read = major) (Blade.StableKey.text read)
        check $"SLP off for '{said}': {flagged}" ((Build.clangSlpFlagFor read = " -fno-slp-vectorize") = flagged) (Build.clangSlpFlagFor read)
    // The clang here: the flag says what its own version says.
    (match Build.resolveClang () with
     | None -> ()
     | Some clang ->
         let said = (match Blade.Doctor.toolFirstLine clang "--version" with Some t -> Build.clangMajorIn t | None -> None)
         check "the lane's flag follows this clang's version" (Build.clangSlpFlag clang = Build.clangSlpFlagFor said) (Build.clangSlpFlag clang))
    (use _clang = pinEnv Knobs.llvmClang.Name " clang-of-mine "
     let resolved = Build.resolveClang ()
     check "BLADE_LLVM_CLANG is used verbatim (trimmed)" (resolved = Some "clang-of-mine") (Option.defaultValue "none" resolved))

    // ---- the tile store's eviction: one tile over the cap leaves 3/4 of it, the newest ----
    let tiles = Directory.CreateTempSubdirectory("blade-tiles-").FullName
    try
        for i in 0 .. Build.tileCacheMaxEntries do
            let file = Path.Combine(tiles, $"{i}.tile")
            File.WriteAllBytes(file, [||])
            // only the first is dated: it is the oldest
            if i = 0 then File.SetLastWriteTimeUtc(file, DateTime(2001, 2, 3, 4, 5, 6, DateTimeKind.Utc))
        Build.evictTileCache tiles
        let left = Directory.GetFiles(tiles, "*.tile").Length
        check "an overfull tile store keeps three quarters of its cap" (left = Build.tileCacheMaxEntries * 3 / 4) $"{left} tiles left"
        check "the oldest tile is evicted" (not (File.Exists(Path.Combine(tiles, "0.tile")))) "still there"
        Build.evictTileCache tiles
        check "a tile store under its cap is left alone" (Directory.GetFiles(tiles, "*.tile").Length = left) $"{left} before"
    finally
        try Directory.Delete(tiles, true) with :? IOException | :? UnauthorizedAccessException -> ()

    printFooter blockName [ $"{passed} passed"; $"{failed} failed" ]
    { Block = blockName; Passed = passed; Failed = failed; Skipped = 0; FailedNames = names }

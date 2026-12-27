// Diagnostics-core tests: renderer golden shapes (no color, deterministic),
// SourceMap file resolution, and the BLxxxx registry contract (well-formed,
// banded, unique). The corpus-driven diagnostics block (pinning codes/spans
// against real .blade sources) lives with the runner; this file covers the
// Diagnostics.fs machinery itself.
//
// Plus one RUNTIME-diagnostic tripwire at the end: the source-tree invariant
// that keeps the Blade call stack in a runtime panic complete. See the section
// comment there — it guards a codegen optimization, not the renderer.
module Blade.Tests.DiagnosticsCore

open System
open System.IO
open Blade.Ast
open Blade.Diagnostics
open Blade.Tests.TestHarness

let runDiagnosticsCoreTests () : BlockResult =
    printHeader "Diagnostics Core Tests"
    let mutable passed = 0
    let mutable failed = 0
    let mutable failedNames : string list = []
    let check name ok detail =
        if ok then
            passed <- passed + 1
            resultLine Pass name detail
        else
            failed <- failed + 1
            failedNames <- failedNames @ [name]
            resultLine Fail name detail

    let span file sl sc el ec =
        { StartLine = sl; StartCol = sc; EndLine = el; EndCol = ec; File = file }

    // -- build-output provenance -------------------------------------------
    // A diagnostic landing in the stdlib copy deployed beside the binary is
    // almost never a defect in the user's program: it means that copy and the
    // compiler are out of step. The raw message gives no hint of that -- it
    // names a path the user never wrote and cannot fix by editing -- so the
    // renderer synthesizes a note from the span.
    //
    // The SCOPE is the delicate half, which is what the negative cases are for.
    // "Anywhere under AppContext.BaseDirectory" is the obvious predicate and is
    // wrong: tests/corpus is deployed there too, so a suite run from the output
    // directory would decorate every golden diagnostic with an irrelevant note.
    let deployed rel = Path.Combine(AppContext.BaseDirectory, rel)
    check "buildOutputNote fires inside the deployed stdlib copy"
        ((buildOutputNote (span (Some (deployed (Path.Combine("stdlib", "units", "SI.blade")))) 3 1 3 4)).IsSome)
        "the case that produced a bogus error pointing into bin/"
    check "buildOutputNote is silent on the deployed corpus"
        ((buildOutputNote (span (Some (deployed (Path.Combine("tests", "corpus", "units", "077.blade")))) 3 1 3 4)).IsNone)
        "goldens must not acquire a note when the suite runs from bin/"
    check "buildOutputNote is silent on a user's own file"
        ((buildOutputNote (span (Some (Path.Combine("C:", "work", "prog.blade"))) 1 1 1 2)).IsNone
         && (buildOutputNote (span None 1 1 1 2)).IsNone)
        "ordinary diagnostics are untouched, spanless ones too"

    // -- registry contract ------------------------------------------------
    // Read the source LIST, not the Map: Map.ofList keeps the last entry for a
    // repeated key, so a double-booked code is already invisible by the time
    // it reaches Codes.registry (BL4007 carried two unrelated titles this way).
    let codes = Codes.registryEntries |> List.map fst
    check "registry codes are well-formed BLxxxx"
        (codes |> List.forall (fun c ->
            c.Length = 6 && c.StartsWith "BL" && c.Substring 2 |> Seq.forall System.Char.IsDigit))
        ($"{codes.Length} codes")
    check "registry titles are non-empty"
        (Codes.registryEntries |> List.forall (fun (_, t) -> t <> ""))
        ""
    let dupCodes =
        codes
        |> List.countBy id
        |> List.filter (fun (_, n) -> n > 1)
        |> List.map fst
    check "registry codes are unique (no code claimed twice)"
        (List.isEmpty dupCodes)
        (if List.isEmpty dupCodes then $"{codes.Length} codes"
         else $"""duplicated: {(String.concat ", " dupCodes)}""")
    check "every registry entry survives into the lookup Map"
        (codes.Length = Map.count Codes.registry)
        ($"{codes.Length} entries, {(Map.count Codes.registry)} map keys")

    // -- banding ------------------------------------------------------------
    // The band digit IS the phase: BL0xxx lex, BL1xxx parse, ... BL9xxx
    // internal. The expected mapping is written out HERE rather than read back
    // from Diagnostics.fs, so this is a real cross-check of phaseOfCode (and
    // of every code's placement) rather than a restatement of the source.
    let expectedPhase (code: string) : Phase option =
        match code[2] with
        | '0' -> Some PhLex
        | '1' -> Some PhParse
        | '2' -> Some PhResolve
        | '3' -> Some PhTypes
        | '4' -> Some PhConstraints
        | '5' ->
            // The elaborator band carries a per-code stage name.
            match code with
            | "BL5000" -> Some (PhElaborate "ml")
            | "BL5100" -> Some (PhElaborate "ppl")
            | "BL5200" -> Some (PhElaborate "math")
            | "BL5300" -> Some (PhElaborate "rand")
            | "BL5400" -> Some (PhElaborate "spectra")
            | "BL5500" -> Some (PhElaborate "grad")
            | "BL5501" -> Some (PhElaborate "grad")   // jvp runs inside the grad pass
            | "BL5502" -> Some (PhElaborate "grad")   // the pack unroller runs there too
            | "BL5600" -> Some (PhElaborate "sgs")
            | "BL5700" -> Some (PhElaborate "display")
            | _ -> None      // an unlisted BL5xxx is a banding gap, not a pass
        | '6' -> Some PhIRValidate
        | '7' -> Some PhBackend
        | '8' -> Some PhRuntime
        | '9' -> Some PhInternal
        | _ -> None
    let bandMisfits =
        codes |> List.filter (fun c ->
            match expectedPhase c with
            | Some want -> Codes.phaseOfCode c <> want
            | None -> true)
    check "registry codes are banded (phaseOfCode agrees with the band digit for every code)"
        (List.isEmpty bandMisfits)
        (if List.isEmpty bandMisfits then $"{codes.Length} codes across 10 bands"
         else bandMisfits
              |> List.map (fun c -> sprintf "%s -> %A" c (Codes.phaseOfCode c))
              |> String.concat ", ")
    // Bands stay CONTIGUOUS in the source list: all codes are 6 chars, so
    // ascending string order is ascending numeric order. A new code appended at
    // the end of the file instead of inside its band breaks this.
    check "registry entries are listed in ascending code order (bands contiguous)"
        (codes = List.sort codes)
        (let firstBreak =
            codes |> List.pairwise |> List.tryFind (fun (a, b) -> a >= b)
         match firstBreak with
         | Some (a, b) -> $"out of order at {a} -> {b}"
         | None -> "ascending")
    check "elaborator codes registered"
        ([ "ml"; "ppl"; "math"; "rand"; "spectra"; "grad" ]
         |> List.forall (fun s -> Codes.isRegistered (Codes.elaboratorCode s)))
        ""
    check "constructor helpers emit registered codes"
        ([ (Codes.ice "x").Code; (Codes.iceCodegen "x").Code
           (Codes.backendLimit noSpan "x").Code ]
         |> List.forall Codes.isRegistered)
        ""

    // -- renderShort mirrors the legacy formatCompileError shape ----------
    let d1 =
        mkError "BL2001" PhResolve (span None 3 5 3 12) "Unbound variable: zz"
        |> withContext [ "in function 'f'" ]
    check "renderShort: line:col prefix, message, indented context"
        (Render.renderShort d1 = "3:5: Unbound variable: zz\n  in function 'f'")
        ($"got: {(Render.renderShort d1)}")
    let d2 = mkError "BL9001" PhInternal noSpan "boom"
    check "renderShort: noSpan drops the location entirely"
        (Render.renderShort d2 = "boom")
        ($"got: {(Render.renderShort d2)}")
    let d3 = mkError "BL2001" PhResolve (span (Some "a.blade") 2 1 2 3) "msg"
    check "renderShort: file-qualified location"
        (Render.renderShort d3 = "a.blade:2:1: msg")
        ($"got: {(Render.renderShort d3)}")

    // -- render: header, arrow line, snippet, underline -------------------
    let sm = SourceMap.ofSources [ ("a.blade", "let a: Int64 = 1\nlet b = zz + 1\nlet c: Int64 = 2") ]
    let d4 = mkError "BL2001" PhResolve (span (Some "a.blade") 2 9 2 11) "Unbound variable: zz"
    let rendered = Render.render false (Some sm) d4
    let lines = rendered.Split '\n'
    check "render: header line is error[CODE]: message"
        (lines[0] = "error[BL2001]: Unbound variable: zz")
        ($"got: {lines[0]}")
    check "render: arrow line carries file:line:col"
        (lines[1].Trim() = "--> a.blade:2:9")
        ($"got: {lines[1]}")
    check "render: snippet shows the offending source line"
        (rendered.Contains "2 | let b = zz + 1")
        ($"got:\n{rendered}")
    check "render: underline covers the span (2 carets at col 9)"
        (lines |> Array.exists (fun l -> l.EndsWith "        ^^"))
        ($"got:\n{rendered}")

    // -- render: File=None span resolves against a single-file map --------
    let d5 = mkError "BL2001" PhResolve (span None 2 9 2 11) "Unbound variable: zz"
    check "render: File=None finds the sole file in the SourceMap"
        ((Render.render false (Some sm) d5).Contains "let b = zz")
        ""
    let sm2 = SourceMap.addFile "b.blade" "other" sm
    check "render: File=None with a multi-file map degrades to no snippet"
        (not ((Render.render false (Some sm2) d5).Contains "let b = zz"))
        ""

    // -- render: degradation ----------------------------------------------
    check "render: no SourceMap still shows header + location"
        (let r = Render.render false None d4 in
         r.Contains "error[BL2001]" && r.Contains "a.blade:2:9" && not (r.Contains "let b"))
        ""
    check "render: noSpan renders header only"
        (Render.render false None d2 = "error[BL9001]: boom")
        ($"got: {(Render.render false None d2)}")
    let d6 = d4 |> withNote "did you mean 'z'?"
    check "render: notes appear as '= note:' lines"
        ((Render.render false (Some sm) d6).Contains "= note: did you mean 'z'?")
        ""
    // Stale span past the end of the line must clamp, not throw.
    let d7 = mkError "BL2001" PhResolve (span (Some "a.blade") 2 40 2 60) "clamped"
    check "render: out-of-range columns clamp without throwing"
        ((Render.render false (Some sm) d7).Contains "let b")
        ""
    // Multi-line span underlines from start col to end of the first line.
    // Line 2 is `let b = zz + 1` (14 cols) and the span starts at col 9, so the
    // underline is cols 9..14 = EXACTLY 6 carets. The anchored form (8 leading
    // spaces, matching the col-9 start, then the carets) is what pins that:
    // a bare `.Contains "^^^^^^"` passes for any run of 6 or more, i.e. for an
    // off-by-one or an unclamped span that ran past the line.
    let d8 = mkError "BL2001" PhResolve (span (Some "a.blade") 2 9 3 4) "multi"
    let rendered8 = Render.render false (Some sm) d8
    check "render: multi-line span underlines to end of first line (exactly 6 carets at col 9)"
        (rendered8.Split '\n' |> Array.exists (fun l -> l.EndsWith "        ^^^^^^"))
        ($"got:\n{rendered8}")

    // -- severities --------------------------------------------------------
    let dw = { d4 with Severity = SevWarning }
    check "render: warning severity label"
        ((Render.render false (Some sm) dw).StartsWith "warning[BL2001]:")
        ""

    // -- color mode: ANSI present when enabled, absent when not -----------
    check "render: color mode emits ANSI escapes"
        ((Render.render true (Some sm) d4).Contains "[")
        ""
    check "render: plain mode emits no ANSI escapes"
        (not ((Render.render false (Some sm) d4).Contains "["))
        ""

    // -- panic containment (shadow-frame elision tripwire) ------------------
    // `blade_rt::panic` is the ONLY reader of the BLADE_FRAME shadow stack, and
    // `blade_rt::Scope` its only writer on the way in (`panic_in` pushes the
    // frame of a body that fails only at its own sites, at the site), so codegen
    // is free to omit the frame from an emitted body it can prove never panics
    // (CodeGen's resolveShadowFrames). That proof is TEXTUAL: it inspects the calls the
    // emitted body makes, and is blind to the inline and template runtime code
    // a call-free body still executes anyway — Array::operator[] in
    // nested_array_types.hpp, the nested-array and orbit/wreath utilities, the
    // linalg/lapack shims, rand_runtime.hpp. If any of those ever gained a
    // panic, kernels compiled without a frame would panic FRAMELESS: every
    // BL-panic trace through such a kernel silently loses a link in its call
    // chain, and no value test can see it (the values are unchanged; only the
    // stack print degrades). So the invariant is: panic is defined in
    // blade_runtime.hpp and called only from generated code.
    //
    // The check is the grep the invariant is written as — no src/cpp file but
    // blade_runtime.hpp contains `blade_rt::panic`. It is stated at both ends
    // already (the header comment above the panic definition, and the doc
    // comment on codegen's frame-elision helper); this is what enforces it.
    let cppRoots =
        [ Path.Combine(".", "src", "cpp")               // source tree, from the repo root
          Path.Combine(AppContext.BaseDirectory, "cpp") ]  // copy deployed next to the binary
    match cppRoots |> List.tryFind Directory.Exists with
    | None ->
        check "runtime C++ sources located for the panic-containment scan" false
            ($"""no cpp directory found; looked in {(cppRoots |> List.map Path.GetFullPath |> String.concat " ; ")}""")
    | Some root ->
        let sources =
            Directory.GetFiles root
            |> Array.filter (fun p ->
                match (match Path.GetExtension p with null -> "" | e -> e.ToLowerInvariant()) with
                | ".hpp" | ".h" | ".cpp" | ".cu" | ".cuh" -> true
                | _ -> false)
            |> Array.sort
            |> Array.toList
        // Anti-vacuity: a scan that found nothing — wrong root, renamed or
        // un-deployed headers — would "pass" by looking at zero files. Pin the
        // headers whose inline code a frameless kernel body actually runs, so
        // the grep below has to have covered them.
        let mustScan =
            [ "blade_runtime.hpp"; "nested_array_types.hpp"; "nested_array_utilities.hpp"
              "orbit_wreath_utilities.hpp"; "blade_linalg.hpp"; "blade_linalg_views.hpp"
              "blade_lapack.hpp"; "linearized_storage.hpp"; "rand_runtime.hpp"
              "index_types.h" ]
        let scanned = sources |> List.map Path.GetFileName |> Set.ofList
        let unscanned = mustScan |> List.filter (fun f -> not (scanned.Contains f))
        check "panic-containment scan covers every runtime header an emitted body can reach"
            (List.isEmpty unscanned)
            (if List.isEmpty unscanned then $"{sources.Length} files under {root}"
             else $"""not found under {root}: {(String.concat ", " unscanned)} (the scan below would pass vacuously)""")
        let offenders =
            sources
            |> List.filter (fun p -> Path.GetFileName p <> "blade_runtime.hpp")
            |> List.choose (fun p ->
                let hits =
                    File.ReadAllLines p
                    |> Array.indexed
                    |> Array.filter (fun (_, line) -> line.Contains "blade_rt::panic")
                    |> Array.map (fun (i, _) -> string (i + 1))
                if hits.Length = 0 then None
                else Some ($"""{(Path.GetFileName p)}:{(String.concat "," hits)}"""))
        check "blade_rt::panic is reached only from generated code (no runtime header but blade_runtime.hpp)"
            (List.isEmpty offenders)
            (if List.isEmpty offenders then
                $"{sources.Length} file(s) scanned under {root}"
             else
                sprintf "panic now reachable from %s. This BREAKS SHADOW-FRAME ELISION: codegen omits BLADE_FRAME from emitted bodies it proves cannot reach a panic, and that proof only looks at the calls the body makes — inline/template runtime code is invisible to it. Those kernels would now panic with no frame pushed, so every BL-panic trace through one drops a link in its Blade call stack (values unchanged, diagnostics silently degraded). Fix: keep the panic in blade_runtime.hpp behind a call the generated body makes textually, or teach codegen to stop eliding the frame."
                    (String.concat "; " offenders))
        // The same invariant INSIDE blade_runtime.hpp: codegen lists
        // `blade_arith::` and `blade_libm::` in panicFreeNamespaces, so a
        // kernel calling only those keeps its frame elided. Both namespaces
        // sit ahead of `namespace blade_rt {` (where panic is defined), so
        // that prefix of the header must name no panic at all.
        let rt = File.ReadAllText(Path.Combine(root, "blade_runtime.hpp"))
        let cut = rt.IndexOf "namespace blade_rt {"
        let prefix = if cut < 0 then "" else rt.Substring(0, cut)
        check "blade_arith / blade_libm (panic-free namespaces) precede blade_rt and name no panic"
            (cut >= 0 && prefix.Contains "namespace blade_arith {" && prefix.Contains "namespace blade_libm {"
             && not (prefix.Contains "panic("))
            (if cut < 0 then "no `namespace blade_rt {` in blade_runtime.hpp"
             else "the namespaces codegen treats as panic-free must stay above blade_rt and panic-free (CodeGen.panicFreeNamespaces)")
        // The headers' OWN transcendentals (lgamma, digamma, the rand
        // samplers) go through the no-fold barrier like every user-visible
        // intrinsic: a std::log/exp/cos/pow inlined with a literal operand is
        // folded by g++ through MPFR, while the interpreter calls the run-time
        // libm (§2.4). Scanned with `//` comments stripped; blade_runtime.hpp
        // from `namespace blade_rt {` on (above it sit the barrier itself and
        // the MSVC forwarding fallback, which name std:: by design).
        let codeLines (text: string) =
            text.Split('\n') |> Array.map (fun l -> match l.IndexOf "//" with -1 -> l | i -> l.Substring(0, i))
        let foldable = System.Text.RegularExpressions.Regex @"std::(log|log10|exp|sin|cos|tan|sinh|cosh|tanh|asin|acos|atan|atan2|pow)\s*\("
        let unbarriered =
            [ "rand_runtime.hpp", File.ReadAllText(Path.Combine(root, "rand_runtime.hpp"))
              "blade_runtime.hpp (blade_rt)", (if cut < 0 then "" else rt.Substring cut) ]
            |> List.collect (fun (file, text) ->
                codeLines text |> Array.indexed
                |> Array.filter (fun (_, l) -> foldable.IsMatch l)
                |> Array.map (fun (i, l) -> $"{file}:+{i + 1}: {l.Trim()}") |> List.ofArray)
        check "runtime-header transcendentals call the blade_libm_* barrier, not foldable std:: builtins"
            unbarriered.IsEmpty (String.concat "; " unbarriered)
        // The DLL-side failure messages are formatted BEFORE the host panic's
        // once-flag picks the exiting thread, so a shared function-static
        // buffer let two threads failing together garble the winner's line:
        // every such buffer is thread_local.
        let sharedMsgBuffers =
            [ "blade_dll_panic.hpp"; "blade_linalg_cuda.hpp" ]
            |> List.collect (fun f ->
                codeLines (File.ReadAllText(Path.Combine(root, f))) |> Array.indexed
                |> Array.filter (fun (_, l) ->
                    System.Text.RegularExpressions.Regex.IsMatch(l, @"\bstatic\s+char\s+\w+\s*\["))
                |> Array.map (fun (i, l) -> $"{f}:{i + 1}: {l.Trim()}") |> List.ofArray)
        check "DLL failure-message buffers are thread_local (no shared static char buffer)"
            sharedMsgBuffers.IsEmpty (String.concat "; " sharedMsgBuffers)

    // -- integer overflow wraps on every g++ host pass (§2.4) ----------------
    // The g++ lane carries -fwrapv (optFlags); the CUDA builds' g++ host
    // passes (Linux nvcc -Xcompiler, the shared DLL builds) did not, so signed
    // overflow there was UB. MSVC hosts have no such flag (documented in §2.4).
    check "CUDA g++ host passes carry -fwrapv (shared DLL, whole-program .cu)"
        ((Blade.Build.cudaSharedHostFlags false).Contains "-fwrapv"
         && (Blade.Build.cudaProgramHostFlags false).Contains "-fwrapv"
         && (Blade.Build.optFlags ()).Contains "-fwrapv")
        $"{Blade.Build.cudaSharedHostFlags false} | {Blade.Build.cudaProgramHostFlags false}"

    // -- the g++ permutation guard (Build.permutationGuardFlags, gap G780) ---
    // The version is read past the vendor's note in parentheses.
    let guardOf (line: string) = Blade.Build.permutationGuardFlagsFor "" (Blade.Build.gppMajorOf line)
    check "g++ 15 and later compile without forwprop, 14 and a clang as before"
        (guardOf "g++.exe (Rev2, Built by MSYS2 project) 16.2.0" = " -fno-tree-forwprop -DBLADE_KEEP_FORWPROP"
         && guardOf "g++ (GCC) 15.3.1 20261001 (Red Hat 15.3.1-1)" = " -fno-tree-forwprop -DBLADE_KEEP_FORWPROP"
         && guardOf "g++ (Ubuntu 14.2.0-4ubuntu2~24.04) 14.2.0" = ""
         && guardOf "Apple clang version 17.0.0 (clang-1700.0.13.3)" = ""
         && guardOf "" = "")
        (guardOf "g++.exe (Rev2, Built by MSYS2 project) 16.2.0")
    check "BLADE_GCC_PERM_GUARD=off drops the flag and the runtime header's pragma"
        (Blade.Build.permutationGuardFlagsFor "off" (Some 16) = " -DBLADE_KEEP_FORWPROP")
        (Blade.Build.permutationGuardFlagsFor "off" (Some 16))
    // the second fault, g++ 15.0 to 15.2 (Build.contractGuardFlagsFor, gap G1066)
    let contractOf (mode: string) (line: string) = Blade.Build.contractGuardFlagsFor "" mode (Blade.Build.gppVersionOf line)
    check "g++ 15.2 contracts inside one expression only, 15.3, 16 and 14 as before"
        (contractOf "fast" "g++ (Ubuntu 15.2.0-5ubuntu1) 15.2.0" = " -ffp-contract=on -DBLADE_KEEP_FP_CONTRACT"
         && contractOf "fast" "g++ (GCC) 15.3.1 20261001 (Red Hat 15.3.1-1)" = ""
         && contractOf "fast" "g++.exe (Rev2, Built by MSYS2 project) 16.2.0" = ""
         && contractOf "fast" "g++ (Ubuntu 14.2.0-4ubuntu2~24.04) 14.2.0" = "")
        (contractOf "fast" "g++ (Ubuntu 15.2.0-5ubuntu1) 15.2.0")
    check "g++ 15.2 keeps an asked-for contraction mode, and BLADE_GCC_PERM_GUARD=off keeps fast"
        (contractOf "off" "g++ (GCC) 15.2.0" = " -DBLADE_KEEP_FP_CONTRACT"
         && Blade.Build.contractGuardFlagsFor "off" "fast" (Some (15, 2)) = " -DBLADE_KEEP_FP_CONTRACT")
        (contractOf "off" "g++ (GCC) 15.2.0")

    // -- `blade run` names an OS-level crash (Build.describeCrashExit) -------
    // A panic exits 1 with its own error line and is NOT a crash; an ordinary
    // exit is silent; the NTSTATUS / signal codes are named.
    let crashLine = Blade.Build.describeCrashExit
    let isWin = Blade.Platforms.os = Blade.Platforms.Windows
    check "describeCrashExit: exit 0 and a panic's exit 1 are not crashes"
        (crashLine 0 = None && crashLine 1 = None) ""
    if isWin then
        check "describeCrashExit: STATUS_INTEGER_DIVIDE_BY_ZERO is named with its hex"
            (crashLine (int 0xC0000094u) = Some "program crashed: STATUS_INTEGER_DIVIDE_BY_ZERO (0xC0000094)")
            (sprintf "%A" (crashLine (int 0xC0000094u)))
        check "describeCrashExit: STATUS_STACK_OVERFLOW is the coded BL8017 report (TAILCALLS-OFF round)"
            (crashLine (int 0xC00000FDu) |> Option.exists (fun s ->
                s.StartsWith "error[BL8017]: the program overflowed its stack" && s.Contains "0xC00000FD"))
            (sprintf "%A" (crashLine (int 0xC00000FDu)))
        check "describeCrashExit: STATUS_ILLEGAL_INSTRUCTION carries the -march hint"
            (crashLine (int 0xC000001Du) |> Option.exists (fun s -> s.Contains "STATUS_ILLEGAL_INSTRUCTION" && s.Contains "-march"))
            (sprintf "%A" (crashLine (int 0xC000001Du)))
    else
        check "describeCrashExit: SIGSEGV (128 + 11) is named"
            (crashLine 139 |> Option.exists (fun s -> s.Contains "SIGSEGV")) ""

    // -- an `internal:` line on stderr fails the test that printed it -----------
    // (TestHarness.InternalLines: from any thread the compile starts, whatever
    // else is printed around it; another line is no failure)
    let (watched, internalLines) =
        InternalLines.watching (fun () ->
            InternalLines.during (fun () ->
                let t = System.Threading.Thread(fun () -> eprintfn "internal: unit '%s' resolved in one phase only" "m")
                t.Start()
                t.Join()
                7))
    check "harness: an `internal:` line printed during a test's compile is caught and belongs to that test"
        (watched = 7 && internalLines = [ "internal: unit 'm' resolved in one phase only" ])
        (String.concat " | " internalLines)

    // -- the failure channel (K17, src/Failure.fs) ------------------------------
    // Three kinds, one reader (Codes.kindOf), one carrier (BladeDiagnosticException,
    // whose Message is the diagnostic's). An internal failure is BL9001 and is
    // recorded in the stack guard's ledger, so a catch-all that swallows it cannot
    // let a compile unit succeed; an environment failure (BL2011) is not recorded.
    let internalD =
        Codes.internalFailure { Component = "test"; Message = "m"; Subject = Some ("value", "[1, 2]"); Span = noSpan }
    check "failure channel: an internal failure is BL9001, kind internal, names its component and invites a report"
        (internalD.Code = "BL9001" && Codes.kindOf internalD = InternalFailure
         && internalD.Message = "internal compiler error (test): m"
         && internalD.Notes |> List.exists (fun (_, n) -> n.Contains "please report it")
         && internalD.Notes |> List.exists (fun (_, n) -> n = "the offending value: [1, 2]"))
        internalD.Message
    let envD =
        Codes.environmentFailure { Resource = ResourceStore ("zarr", "s.zarr"); Message = "chunk '0' is missing"; Span = noSpan }
    check "failure channel: an environment failure is BL2011, kind environment, keeps its message and names the store"
        (envD.Code = "BL2011" && Codes.isRegistered "BL2011" && Codes.kindOf envD = EnvironmentFailure
         && envD.Message = "chunk '0' is missing"
         && envD.Notes |> List.exists (fun (_, n) -> n.Contains "the zarr store 's.zarr'"))
        envD.Message
    check "failure channel: a user diagnostic is kind user; BL2008 (the load site) is kind environment"
        (Codes.kindOf (mkError "BL3001" PhTypes noSpan "x") = UserFailure
         && Codes.kindOf (mkError "BL2008" PhResolve noSpan "x") = EnvironmentFailure) ""
    check "failure channel: the carrier's Message is the diagnostic's message (no F# record dump)"
        ((BladeDiagnosticException envD).Message = "chunk '0' is missing") ""
    let swallowed =
        Blade.StackGuard.compileUnit
            (fun () -> (try Blade.Failure.internalError "test" "swallowed" with _ -> ()); Ok ())
            Error
    check "failure channel: an internal failure swallowed by a catch-all inside a compile unit is the unit's failure"
        (match swallowed with Error d -> d.Code = "BL9001" && d.Message.Contains "swallowed" | Ok () -> false)
        (match swallowed with Error d -> d.Message | Ok () -> "the unit succeeded")
    let abstained =
        Blade.StackGuard.compileUnit
            (fun () -> Blade.StackGuard.abstainOnInternal (fun () -> (Blade.Failure.internalError "test" "probe" : int)) (fun _ -> 7))
            (fun _ -> -1)
    check "failure channel: a listed abstention (abstainOnInternal) answers the internal failure it abstains on"
        (abstained = 7) (string abstained)
    let envSwallowed =
        Blade.StackGuard.compileUnit
            (fun () -> (try Blade.Failure.environment (ResourceFile "f.csv") "gone" with _ -> ()); Ok ())
            Error
    check "failure channel: an environment failure is not ledgered (a fallback may handle it)"
        (envSwallowed = Ok ()) ""
    let userEx = try Blade.Failure.unsupported "not yet" with ex -> ex
    check "failure channel: mustSurface lets internal failures through and not environment or user ones; unsupported is BL7001"
        (Blade.Failure.mustSurface (BladeDiagnosticException internalD)
         && not (Blade.Failure.mustSurface (BladeDiagnosticException envD))
         && not (Blade.Failure.mustSurface userEx)
         && Blade.Failure.kindOfExn userEx = Some UserFailure
         && (match userEx with BladeDiagnosticException d -> d.Code = "BL7001" | _ -> false)) ""
    // The cache-key printer that replaced `%A` (MLElaborate / ElabShapes
    // `fingerprint`): injective where `%A` truncated (a list past 100 elements)
    // or could not tell strings apart.
    let key = Blade.StableKey.text
    check "failure channel: StableKey.text tells apart values percent-A conflated"
        (key (box [ 1 .. 101 ]) <> key (box ([ 1 .. 100 ] @ [ 999 ]))
         && key (box ("a, b", "c")) <> key (box ("a", "b, c"))
         && key (box ()) = "()" && key (box (1, [ 2; 3 ])) = "(1, [2; 3])"
         && key (box (Some 2L)) = "Some(2)" && key (box [| "x" |]) = "[\"x\"]")
        (key (box (1, [ 2; 3 ])))
    // FAIL CLOSED (K17, second half): a Map's pairs are keyed by their own
    // text (a KeyValuePair's ToString printed the string "a, b" => "c" and
    // "a" => "b, c" alike), a class keys through IStableKey (SrcLoc: its
    // location), and any other object is an internal failure, never its
    // ToString.
    check "failure channel: StableKey.text keys a Map's pairs, bigints and an IStableKey class by their own text"
        (key (box (Map.ofList [ ("a, b", "c") ])) <> key (box (Map.ofList [ ("a", "b, c") ]))
         && key (box (Map.ofList [ ("x", 1) ])) = "[(\"x\" => 1)]"
         && key (box (set [ 2; 1 ])) = "[1; 2]"
         && key (box 12I) = "12I"
         && key (box (Blade.IR.SrcLoc.Nowhere)) = "@\"<no location>\"")
        (key (box (Map.ofList [ ("x", 1) ])))
    let unknownKey =
        Blade.StackGuard.abstainOnInternal
            (fun () -> key (box (System.Collections.Generic.List<int>([ 1 ]))))
            (fun d -> $"{d.Code}: {d.Message}")
    check "failure channel: StableKey.text refuses an object it has no structural text for (internal, BL9001), never its ToString"
        (unknownKey.StartsWith "BL9001: internal compiler error (stable key)") unknownKey

    // -- the failure-channel ratchet (K17) ----------------------------------------
    // A source scan of src: no bare `failwith` / `failwithf` / `invalidOp` /
    // `invalidArg` / `nullArg` and no percent-A format (an F# debugging print,
    // unstable and truncating) in code -- every failure goes through
    // Blade.Failure (internal / environment / unsupported) and every message or
    // key through a project printer. The table below holds the two rows that
    // stay, each for a stated reason: CliSelfTests' percent-A lines are test-failure
    // details (the text reaches only a failing check's report, never a user, a
    // message or a key), and Grad's is the BLADE_GRAD_DUMP debug dump (stderr,
    // behind its knob: the structural view IS the purpose). It is EXACT: a file
    // whose count changes fails until its row is lowered (or removed), so it only
    // shrinks.
    let failureChannelAllowance : (string * int * int) list =
      [ "CliSelfTests.fs", 0, 73
        "Grad.fs", 0, 1 ]
    let checkoutRoot =
        [ Directory.GetCurrentDirectory(); AppContext.BaseDirectory ]
        |> List.tryPick (fun start ->
            let rec up (d: DirectoryInfo | null) =
                match d with
                | null -> None
                | d ->
                if File.Exists(Path.Combine(d.FullName, "src", "Failure.fs")) && File.Exists(Path.Combine(d.FullName, "Blade.fsproj")) then Some d.FullName
                else up d.Parent
            up (DirectoryInfo start))
    let mutable skipped = 0
    match checkoutRoot with
    | None ->
        skipped <- skipped + 1
        resultLine Skip "failure channel: the src ratchet" "no checkout (src/Failure.fs beside Blade.fsproj) above the working directory or the binary"
    | Some root ->
        let srcDir = Path.Combine(root, "src")
        let bareRaise = Text.RegularExpressions.Regex @"\b(failwith|failwithf|invalidOp|invalidArg|nullArg)\b"
        let percentA = "%" + "A"
        let counts =
            Directory.GetFiles(srcDir, "*.fs", SearchOption.AllDirectories)
            |> Array.sortWith (fun a b -> String.CompareOrdinal(a, b))
            |> Array.map (fun p ->
                let code = File.ReadAllLines p |> Array.filter (fun l -> not (l.TrimStart().StartsWith "//"))
                Path.GetRelativePath(srcDir, p).Replace('\\', '/'),
                (code |> Array.filter bareRaise.IsMatch).Length,
                (code |> Array.filter (fun l -> l.Contains percentA)).Length)
            |> Array.filter (fun (_, b, a) -> b + a > 0)
            |> List.ofArray
        let allowed = Map.ofList [ for (f, b, a) in failureChannelAllowance -> f, (b, a) ]
        let problems =
            [ for (f, b, a) in counts do
                  match Map.tryFind f allowed with
                  | None ->
                      yield $"src/{f}: {b} bare raise line(s), {a} percent-A line(s) -- raise through Blade.Failure (internalError / environment / unsupported) and print with a project printer"
                  | Some (ab, aa) when (b, a) <> (ab, aa) ->
                      yield $"src/{f}: {b} bare raise line(s), {a} percent-A line(s), the table says {ab}, {aa} -- lower the row (it only shrinks)"
                  | Some _ -> ()
              for (f, _, _) in failureChannelAllowance do
                  if not (counts |> List.exists (fun (g, _, _) -> g = f)) then
                      yield $"src/{f}: clean -- remove its row from the table" ]
        check "failure channel: src has no bare failwith / invalidOp / invalidArg and no percent-A beyond the shrinking table"
            problems.IsEmpty
            (if problems.IsEmpty then $"{counts.Length} file(s) still in the table" else String.concat "; " problems)

    printFooter "Diagnostics Core" [$"{passed} passed"; $"{failed} failure(s)"]
    { Block = "Diagnostics Core"; Passed = passed; Failed = failed; Skipped = skipped; FailedNames = failedNames }

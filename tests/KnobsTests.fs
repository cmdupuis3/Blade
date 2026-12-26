// `blade test knobs`: the knob registry (src/Knobs.fs, deep review 2 K16).
//
//   1. THE OLD-VERSUS-NEW TABLES. Every knob read the K16 change moved onto the
//      registry has a table: raw values (unset, empty, the switch spellings,
//      blanks, garbage, the knob's own special values) and the result the OLD
//      reader gave, RECORDED BY RUNNING THE OLD CODE (the master 0c39e4a9
//      Blade.dll, through reflection for its private functions; an inline
//      expression the change extracted was run as copied from the old source).
//      The new reader must give the same row. Each row runs with
//      BLADE_TOOLCHAIN_FILE pointed at a private temp file (holding the row's
//      file keys, or absent), so no ambient toolchain file can leak in.
//      The SECOND part of K16 (every other reader in src/) has the K16b tables:
//      one spelling list, the old results recorded from master f3aca872, and
//      the intended changes of review row T12 listed apart (`k16bT12Groups`,
//      `tablesT12`), each of which must differ from the old result.
//   2. THE REGISTRY AGAINST ITS WITNESSES: the hand-written notes (docs/reference/knob-notes.md),
//      `Optimize.optimizerGates` / `optimizerGateMirrors`, the suite's cleared
//      and pinned lists, and `Setup.persistedToolchainKeys`.
//   3. NO RAW READ LEFT in src/: no `GetEnvironmentVariable` outside
//      src/Knobs.fs but of PATH and INCLUDE (and in src/CliSelfTests.fs, which
//      saves and restores what its blocks set), and no knob name spelled as a
//      literal to `Toolchain.envFlag` / `envSwitch` / `get` / `getWithOrigin` or
//      `OptimizeGates.gateOn`.
//   4. docs/reference/knobs.md is the registry's rendering (`--write`
//      regenerates it).
//
// The default suite runs everything but the PrintForm rows as "Knobs Sync"
// (`runKnobsSyncTests`), so a knob added to the notes or to optimizerGates
// without its registry entry fails the suite. The PrintForm rows read or record
// PrintForm's process state (`describe` / `applyCliDefault`), so they run only
// under the standalone `blade test knobs`, last.
module Blade.Tests.KnobsTests

open System
open System.IO
open System.Reflection
open System.Text.RegularExpressions
open Microsoft.FSharp.Reflection
open Blade
open Blade.Tests.TestHarness

// ---------------------------------------------------------------------------
// Formatting: the SAME text as the recorder script that produced the tables.
// ---------------------------------------------------------------------------

let private fmtStr (s: string | null) =
    match s with null -> "null" | s -> "\"" + s.Replace("\\", "\\\\").Replace("\"", "\\\"") + "\""
let private fmtOpt (o: string option) = match o with None -> "None" | Some s -> "Some " + fmtStr s
let private fmtBool (b: bool) = if b then "true" else "false"
let private fmtSwitch (s: Toolchain.Switch) =
    match s with
    | Toolchain.SwitchOn -> "SwitchOn"
    | Toolchain.SwitchOff -> "SwitchOff"
    | Toolchain.SwitchUnset -> "SwitchUnset"
    | Toolchain.SwitchOther t -> "SwitchOther " + fmtStr t
let private fmtPool (p: Toolchain.PoolRetention) =
    String.concat "|" [ p.Arm; p.Setting; string p.MaxBlockMB; string p.BudgetMB; p.Source; fmtOpt p.Malformed ]
let private fmtOrigin (o: (string * Toolchain.Origin) option) =
    match o with
    | None -> "None"
    | Some (v, Toolchain.FromEnv) -> "Env " + fmtStr v
    | Some (v, Toolchain.FromFile) -> "File " + fmtStr v
let private normalize (s: string) =
    let stores = Platforms.cacheRoot () |> Option.defaultValue "<no cache root>"
    s.Replace(AppContext.BaseDirectory.Replace("\\", "\\\\"), (if OperatingSystem.IsWindows() then "<base>\\\\" else "<base>/"))
     .Replace(stores.Replace("\\", "\\\\"), (if OperatingSystem.IsWindows() then "<localappdata>\\\\Blade" else "<localappdata>/Blade"))

/// The recorded texts of `Build.optFlags`, here and in the K16b tables, come from a g++ that needs no permutation
/// guard; the reader's text on a g++ 15 or later carries its flag (gap G1044).
let private withoutPermutationGuard (flags: string) : string =
    match Build.permutationGuardFlags () with
    | "" -> flags
    | guard -> flags.Replace(guard, "")

/// The tables were recorded on Windows. Elsewhere a row's paths, in its setting
/// and in the recorded text, are read as this system's: `C:\bt\cache` is
/// `/bt/cache`. (Not a `\` before a quote: that one escapes the quote.)
let private hostPaths (s: string) : string =
    if OperatingSystem.IsWindows() then s
    else
        let noDrive = Text.RegularExpressions.Regex.Replace(s, @"[cC]:(?=\\)", "")
        Text.RegularExpressions.Regex.Replace(noDrive, @"\\+(?!"")", "/")

/// hostPaths for the readers of a path LIST, whose separator is `;` on Windows
/// and `:` elsewhere: the two swap, in the setting and in the recorded text.
let private hostPathList (s: string) : string =
    if OperatingSystem.IsWindows() then s
    else hostPaths s |> String.map (fun c -> if c = ';' then ':' elif c = ':' then ';' else c)

let private hostTextOf (reader: string) : string -> string =
    match reader with
    | "LinAlgPatterns.blasCompileLink" | "LinAlgPatterns.lapackCompileLink" -> hostPathList
    | _ -> hostPaths

// ---------------------------------------------------------------------------
// One row's environment.
// ---------------------------------------------------------------------------

let private withRow (env: (string * string option) list) (file: (string * string) list option) (f: unit -> string) : string =
    let tcFile = Path.Combine(Path.GetTempPath(), $"blade_knobs_test_{System.Diagnostics.Process.GetCurrentProcess().Id}.json")
    let names = (Knobs.toolchainFile.Name :: List.map fst env) |> List.distinct
    let saved = names |> List.map (fun k -> k, Environment.GetEnvironmentVariable k)
    (try File.Delete tcFile with _ -> ())
    match file with
    | Some kvs ->
        let body = kvs |> List.map (fun (k, v) -> fmtStr k + ": " + fmtStr v) |> String.concat ", "
        File.WriteAllText(tcFile, "{" + body + "}")
    | None -> ()
    Environment.SetEnvironmentVariable(Knobs.toolchainFile.Name, tcFile)
    for (k, v) in env do Environment.SetEnvironmentVariable(k, (Option.toObj v))
    Toolchain.refresh ()
    try
        try f () with e -> "THROWS " + e.GetType().Name
    finally
        for (k, v) in saved do Environment.SetEnvironmentVariable(k, v)
        (try File.Delete tcFile with _ -> ())
        Toolchain.refresh ()

let private firstValue (env: (string * string option) list) = match env with (_, v) :: _ -> v | [] -> None

/// The NEW readers, by the names the tables use.
let private readers : (string * ((string * string option) list -> unit -> string)) list =
    let applyCli (fromFlag: bool) () =
        let r = match PrintForm.applyCliDefault fromFlag with Ok f -> "Ok " + PrintForm.name f | Error e -> "Error " + e
        r + " env=" + fmtStr (Environment.GetEnvironmentVariable Knobs.printForm.Name)
        + (if r.StartsWith "Ok" then " describe=" + PrintForm.describe () else "")
    [ "Toolchain.parseSwitch", (fun env () -> fmtSwitch (Toolchain.parseSwitch (firstValue env)))
      "Toolchain.envSwitch", (fun _ () -> fmtSwitch (Toolchain.envSwitch Knobs.joinThreads))
      "Toolchain.envFlag.off", (fun _ () -> fmtBool (Toolchain.envFlag Knobs.llvm false))
      "Toolchain.envFlag.on", (fun _ () -> fmtBool (Toolchain.envFlag Knobs.joinThreads true))
      "Toolchain.fpReproEnabled", (fun _ () -> fmtBool (Toolchain.fpReproEnabled ()))
      "Toolchain.tileTune.syrk_g", (fun _ () -> string (Toolchain.tileTune "syrk_g" 4L))
      "Toolchain.tileTune.sel_cap", (fun _ () -> string (Toolchain.tileTune "sel_cap" 262144L))
      "Toolchain.joinThreadsEnabled", (fun _ () -> fmtBool (Toolchain.joinThreadsEnabled ()))
      "Toolchain.ompThreadEmissionEnabled", (fun _ () -> fmtBool (Toolchain.ompThreadEmissionEnabled ()))
      "Toolchain.activePath", (fun _ () -> normalize (fmtStr (Toolchain.activePath ())))
      "Toolchain.poolRetention", (fun _ () -> fmtPool (Toolchain.poolRetention ()))
      "Toolchain.getWithOrigin", (fun _ () -> fmtOrigin (Toolchain.getWithOrigin Knobs.blasPrefer.Name))
      "Build.optFlags", (fun _ () -> withoutPermutationGuard (fmtStr (Build.optFlags ())))
      "Build.llvmOptFlags", (fun _ () -> fmtStr (Build.llvmOptFlags ()))
      "Build.llvmEnabled", (fun _ () -> fmtBool (Build.llvmEnabled ()))
      "Build.resolveClang", (fun _ () -> fmtOpt (Build.resolveClang ()))
      "Build.exeCacheDir", (fun _ () -> normalize (fmtOpt (Build.exeCacheDir ())))
      "Build.exeCacheVerbose", (fun _ () -> fmtBool (Build.exeCacheVerbose ()))
      "Build.tileCacheDir", (fun _ () -> normalize (fmtOpt (Build.tileCacheDir ())))
      "Build.pchCacheDir", (fun _ () -> normalize (fmtOpt (Build.pchCacheDir ())))
      "Build.memcheckCxx", (fun _ () -> fmtOpt (Build.memcheckCxxOverride ()))
      "PrintForm.current", (fun _ () -> PrintForm.name (PrintForm.current ()))
      "PrintForm.describe", (fun _ () -> PrintForm.describe ())
      "Doctor.llvmClangOrigin", (fun _ () -> Doctor.llvmRowOrigin ())
      "Doctor.stdlibOrigin", (fun _ () -> Doctor.stdlibRowOrigin ())
      "Grad.gradDump", (fun _ () -> fmtBool (Grad.gradDumpEnabled ()))
      "GrRender.explicitPath", (fun _ () -> fmtOpt (Blade.Display.GrRender.explicitHelperPath ()))
      "Setup.priorFileVar", (fun _ () -> fmtStr (Knobs.raw Knobs.toolchainFile))
      "PrintForm.applyCliDefault.flag", (fun _ -> applyCli true)
      "PrintForm.applyCliDefault.env", (fun _ -> applyCli false) ]

/// The tables: (reader, environment, toolchain-file keys, the OLD result).
/// Produced by C:\bt_cleanup\ke_scratch\rec\record.fsx against master
/// 0c39e4a9's Blade.dll; regenerate only from an old build, never from this one.
let private tables : (string * (string * string option) list * (string * string) list option * string) list =
    [
      ("Toolchain.parseSwitch", [ ("V", None) ], None, "SwitchUnset")
      ("Toolchain.parseSwitch", [ ("V", Some "") ], None, "SwitchUnset")
      ("Toolchain.parseSwitch", [ ("V", Some "1") ], None, "SwitchOn")
      ("Toolchain.parseSwitch", [ ("V", Some "0") ], None, "SwitchOff")
      ("Toolchain.parseSwitch", [ ("V", Some "on") ], None, "SwitchOn")
      ("Toolchain.parseSwitch", [ ("V", Some "OFF") ], None, "SwitchOff")
      ("Toolchain.parseSwitch", [ ("V", Some " true ") ], None, "SwitchOn")
      ("Toolchain.parseSwitch", [ ("V", Some "yes") ], None, "SwitchOther \"yes\"")
      ("Toolchain.parseSwitch", [ ("V", Some "2") ], None, "SwitchOther \"2\"")
      ("Toolchain.parseSwitch", [ ("V", Some "garbage") ], None, "SwitchOther \"garbage\"")
      ("Toolchain.parseSwitch", [ ("V", Some " ") ], None, "SwitchUnset")
      ("Toolchain.parseSwitch", [ ("V", Some "False") ], None, "SwitchOff")
      ("Toolchain.parseSwitch", [ ("V", Some "ON") ], None, "SwitchOn")
      ("Toolchain.parseSwitch", [ ("V", Some " 0 ") ], None, "SwitchOff")
      ("Toolchain.parseSwitch", [ ("V", Some "tRuE") ], None, "SwitchOn")
      ("Toolchain.parseSwitch", [ ("V", Some "	1	") ], None, "SwitchOn")
      ("Toolchain.envSwitch", [ ("BLADE_JOIN_THREADS", None) ], None, "SwitchUnset")
      ("Toolchain.envSwitch", [ ("BLADE_JOIN_THREADS", Some "") ], None, "SwitchUnset")
      ("Toolchain.envSwitch", [ ("BLADE_JOIN_THREADS", Some "1") ], None, "SwitchOn")
      ("Toolchain.envSwitch", [ ("BLADE_JOIN_THREADS", Some "0") ], None, "SwitchOff")
      ("Toolchain.envSwitch", [ ("BLADE_JOIN_THREADS", Some "on") ], None, "SwitchOn")
      ("Toolchain.envSwitch", [ ("BLADE_JOIN_THREADS", Some "OFF") ], None, "SwitchOff")
      ("Toolchain.envSwitch", [ ("BLADE_JOIN_THREADS", Some " true ") ], None, "SwitchOn")
      ("Toolchain.envSwitch", [ ("BLADE_JOIN_THREADS", Some "yes") ], None, "SwitchOther \"yes\"")
      ("Toolchain.envSwitch", [ ("BLADE_JOIN_THREADS", Some "2") ], None, "SwitchOther \"2\"")
      ("Toolchain.envSwitch", [ ("BLADE_JOIN_THREADS", Some "garbage") ], None, "SwitchOther \"garbage\"")
      ("Toolchain.envSwitch", [ ("BLADE_JOIN_THREADS", Some " ") ], None, "SwitchUnset")
      ("Toolchain.envSwitch", [ ("BLADE_JOIN_THREADS", Some "False") ], None, "SwitchOff")
      ("Toolchain.envSwitch", [ ("BLADE_JOIN_THREADS", Some " Other Text ") ], None, "SwitchOther \"Other Text\"")
      ("Toolchain.envFlag.off", [ ("BLADE_LLVM", None) ], None, "false")
      ("Toolchain.envFlag.off", [ ("BLADE_LLVM", Some "") ], None, "false")
      ("Toolchain.envFlag.off", [ ("BLADE_LLVM", Some "1") ], None, "true")
      ("Toolchain.envFlag.off", [ ("BLADE_LLVM", Some "0") ], None, "false")
      ("Toolchain.envFlag.off", [ ("BLADE_LLVM", Some "on") ], None, "true")
      ("Toolchain.envFlag.off", [ ("BLADE_LLVM", Some "OFF") ], None, "false")
      ("Toolchain.envFlag.off", [ ("BLADE_LLVM", Some " true ") ], None, "true")
      ("Toolchain.envFlag.off", [ ("BLADE_LLVM", Some "yes") ], None, "false")
      ("Toolchain.envFlag.off", [ ("BLADE_LLVM", Some "2") ], None, "false")
      ("Toolchain.envFlag.off", [ ("BLADE_LLVM", Some "garbage") ], None, "false")
      ("Toolchain.envFlag.off", [ ("BLADE_LLVM", Some " ") ], None, "false")
      ("Toolchain.envFlag.off", [ ("BLADE_LLVM", Some "False") ], None, "false")
      ("Toolchain.envFlag.on", [ ("BLADE_JOIN_THREADS", None) ], None, "true")
      ("Toolchain.envFlag.on", [ ("BLADE_JOIN_THREADS", Some "") ], None, "true")
      ("Toolchain.envFlag.on", [ ("BLADE_JOIN_THREADS", Some "1") ], None, "true")
      ("Toolchain.envFlag.on", [ ("BLADE_JOIN_THREADS", Some "0") ], None, "false")
      ("Toolchain.envFlag.on", [ ("BLADE_JOIN_THREADS", Some "on") ], None, "true")
      ("Toolchain.envFlag.on", [ ("BLADE_JOIN_THREADS", Some "OFF") ], None, "false")
      ("Toolchain.envFlag.on", [ ("BLADE_JOIN_THREADS", Some " true ") ], None, "true")
      ("Toolchain.envFlag.on", [ ("BLADE_JOIN_THREADS", Some "yes") ], None, "true")
      ("Toolchain.envFlag.on", [ ("BLADE_JOIN_THREADS", Some "2") ], None, "true")
      ("Toolchain.envFlag.on", [ ("BLADE_JOIN_THREADS", Some "garbage") ], None, "true")
      ("Toolchain.envFlag.on", [ ("BLADE_JOIN_THREADS", Some " ") ], None, "true")
      ("Toolchain.envFlag.on", [ ("BLADE_JOIN_THREADS", Some "False") ], None, "false")
      ("Toolchain.fpReproEnabled", [ ("BLADE_FP_REPRO", None); ("BLADE_FP_REASSOC", None) ], None, "false")
      ("Toolchain.fpReproEnabled", [ ("BLADE_FP_REPRO", None); ("BLADE_FP_REASSOC", Some "0") ], None, "true")
      ("Toolchain.fpReproEnabled", [ ("BLADE_FP_REPRO", None); ("BLADE_FP_REASSOC", Some "off") ], None, "true")
      ("Toolchain.fpReproEnabled", [ ("BLADE_FP_REPRO", None); ("BLADE_FP_REASSOC", Some "1") ], None, "false")
      ("Toolchain.fpReproEnabled", [ ("BLADE_FP_REPRO", None); ("BLADE_FP_REASSOC", Some "on") ], None, "false")
      ("Toolchain.fpReproEnabled", [ ("BLADE_FP_REPRO", None); ("BLADE_FP_REASSOC", Some "x") ], None, "false")
      ("Toolchain.fpReproEnabled", [ ("BLADE_FP_REPRO", None); ("BLADE_FP_REASSOC", Some " OFF ") ], None, "true")
      ("Toolchain.fpReproEnabled", [ ("BLADE_FP_REPRO", Some "1"); ("BLADE_FP_REASSOC", None) ], None, "true")
      ("Toolchain.fpReproEnabled", [ ("BLADE_FP_REPRO", Some "1"); ("BLADE_FP_REASSOC", Some "0") ], None, "true")
      ("Toolchain.fpReproEnabled", [ ("BLADE_FP_REPRO", Some "1"); ("BLADE_FP_REASSOC", Some "off") ], None, "true")
      ("Toolchain.fpReproEnabled", [ ("BLADE_FP_REPRO", Some "1"); ("BLADE_FP_REASSOC", Some "1") ], None, "true")
      ("Toolchain.fpReproEnabled", [ ("BLADE_FP_REPRO", Some "1"); ("BLADE_FP_REASSOC", Some "on") ], None, "true")
      ("Toolchain.fpReproEnabled", [ ("BLADE_FP_REPRO", Some "1"); ("BLADE_FP_REASSOC", Some "x") ], None, "true")
      ("Toolchain.fpReproEnabled", [ ("BLADE_FP_REPRO", Some "1"); ("BLADE_FP_REASSOC", Some " OFF ") ], None, "true")
      ("Toolchain.fpReproEnabled", [ ("BLADE_FP_REPRO", Some "0"); ("BLADE_FP_REASSOC", None) ], None, "false")
      ("Toolchain.fpReproEnabled", [ ("BLADE_FP_REPRO", Some "0"); ("BLADE_FP_REASSOC", Some "0") ], None, "true")
      ("Toolchain.fpReproEnabled", [ ("BLADE_FP_REPRO", Some "0"); ("BLADE_FP_REASSOC", Some "off") ], None, "true")
      ("Toolchain.fpReproEnabled", [ ("BLADE_FP_REPRO", Some "0"); ("BLADE_FP_REASSOC", Some "1") ], None, "false")
      ("Toolchain.fpReproEnabled", [ ("BLADE_FP_REPRO", Some "0"); ("BLADE_FP_REASSOC", Some "on") ], None, "false")
      ("Toolchain.fpReproEnabled", [ ("BLADE_FP_REPRO", Some "0"); ("BLADE_FP_REASSOC", Some "x") ], None, "false")
      ("Toolchain.fpReproEnabled", [ ("BLADE_FP_REPRO", Some "0"); ("BLADE_FP_REASSOC", Some " OFF ") ], None, "true")
      ("Toolchain.fpReproEnabled", [ ("BLADE_FP_REPRO", Some "on"); ("BLADE_FP_REASSOC", None) ], None, "true")
      ("Toolchain.fpReproEnabled", [ ("BLADE_FP_REPRO", Some "on"); ("BLADE_FP_REASSOC", Some "0") ], None, "true")
      ("Toolchain.fpReproEnabled", [ ("BLADE_FP_REPRO", Some "on"); ("BLADE_FP_REASSOC", Some "off") ], None, "true")
      ("Toolchain.fpReproEnabled", [ ("BLADE_FP_REPRO", Some "on"); ("BLADE_FP_REASSOC", Some "1") ], None, "true")
      ("Toolchain.fpReproEnabled", [ ("BLADE_FP_REPRO", Some "on"); ("BLADE_FP_REASSOC", Some "on") ], None, "true")
      ("Toolchain.fpReproEnabled", [ ("BLADE_FP_REPRO", Some "on"); ("BLADE_FP_REASSOC", Some "x") ], None, "true")
      ("Toolchain.fpReproEnabled", [ ("BLADE_FP_REPRO", Some "on"); ("BLADE_FP_REASSOC", Some " OFF ") ], None, "true")
      ("Toolchain.fpReproEnabled", [ ("BLADE_FP_REPRO", Some " TRUE "); ("BLADE_FP_REASSOC", None) ], None, "true")
      ("Toolchain.fpReproEnabled", [ ("BLADE_FP_REPRO", Some " TRUE "); ("BLADE_FP_REASSOC", Some "0") ], None, "true")
      ("Toolchain.fpReproEnabled", [ ("BLADE_FP_REPRO", Some " TRUE "); ("BLADE_FP_REASSOC", Some "off") ], None, "true")
      ("Toolchain.fpReproEnabled", [ ("BLADE_FP_REPRO", Some " TRUE "); ("BLADE_FP_REASSOC", Some "1") ], None, "true")
      ("Toolchain.fpReproEnabled", [ ("BLADE_FP_REPRO", Some " TRUE "); ("BLADE_FP_REASSOC", Some "on") ], None, "true")
      ("Toolchain.fpReproEnabled", [ ("BLADE_FP_REPRO", Some " TRUE "); ("BLADE_FP_REASSOC", Some "x") ], None, "true")
      ("Toolchain.fpReproEnabled", [ ("BLADE_FP_REPRO", Some " TRUE "); ("BLADE_FP_REASSOC", Some " OFF ") ], None, "true")
      ("Toolchain.fpReproEnabled", [ ("BLADE_FP_REPRO", Some "garbage"); ("BLADE_FP_REASSOC", None) ], None, "false")
      ("Toolchain.fpReproEnabled", [ ("BLADE_FP_REPRO", Some "garbage"); ("BLADE_FP_REASSOC", Some "0") ], None, "true")
      ("Toolchain.fpReproEnabled", [ ("BLADE_FP_REPRO", Some "garbage"); ("BLADE_FP_REASSOC", Some "off") ], None, "true")
      ("Toolchain.fpReproEnabled", [ ("BLADE_FP_REPRO", Some "garbage"); ("BLADE_FP_REASSOC", Some "1") ], None, "false")
      ("Toolchain.fpReproEnabled", [ ("BLADE_FP_REPRO", Some "garbage"); ("BLADE_FP_REASSOC", Some "on") ], None, "false")
      ("Toolchain.fpReproEnabled", [ ("BLADE_FP_REPRO", Some "garbage"); ("BLADE_FP_REASSOC", Some "x") ], None, "false")
      ("Toolchain.fpReproEnabled", [ ("BLADE_FP_REPRO", Some "garbage"); ("BLADE_FP_REASSOC", Some " OFF ") ], None, "true")
      ("Toolchain.fpReproEnabled", [ ("BLADE_FP_REPRO", Some ""); ("BLADE_FP_REASSOC", None) ], None, "false")
      ("Toolchain.fpReproEnabled", [ ("BLADE_FP_REPRO", Some ""); ("BLADE_FP_REASSOC", Some "0") ], None, "true")
      ("Toolchain.fpReproEnabled", [ ("BLADE_FP_REPRO", Some ""); ("BLADE_FP_REASSOC", Some "off") ], None, "true")
      ("Toolchain.fpReproEnabled", [ ("BLADE_FP_REPRO", Some ""); ("BLADE_FP_REASSOC", Some "1") ], None, "false")
      ("Toolchain.fpReproEnabled", [ ("BLADE_FP_REPRO", Some ""); ("BLADE_FP_REASSOC", Some "on") ], None, "false")
      ("Toolchain.fpReproEnabled", [ ("BLADE_FP_REPRO", Some ""); ("BLADE_FP_REASSOC", Some "x") ], None, "false")
      ("Toolchain.fpReproEnabled", [ ("BLADE_FP_REPRO", Some ""); ("BLADE_FP_REASSOC", Some " OFF ") ], None, "true")
      ("Toolchain.tileTune.syrk_g", [ ("BLADE_TILE_TUNE", None) ], None, "4")
      ("Toolchain.tileTune.syrk_g", [ ("BLADE_TILE_TUNE", Some "") ], None, "4")
      ("Toolchain.tileTune.syrk_g", [ ("BLADE_TILE_TUNE", Some "1") ], None, "4")
      ("Toolchain.tileTune.syrk_g", [ ("BLADE_TILE_TUNE", Some "0") ], None, "4")
      ("Toolchain.tileTune.syrk_g", [ ("BLADE_TILE_TUNE", Some "on") ], None, "4")
      ("Toolchain.tileTune.syrk_g", [ ("BLADE_TILE_TUNE", Some "OFF") ], None, "4")
      ("Toolchain.tileTune.syrk_g", [ ("BLADE_TILE_TUNE", Some " true ") ], None, "4")
      ("Toolchain.tileTune.syrk_g", [ ("BLADE_TILE_TUNE", Some "yes") ], None, "4")
      ("Toolchain.tileTune.syrk_g", [ ("BLADE_TILE_TUNE", Some "2") ], None, "4")
      ("Toolchain.tileTune.syrk_g", [ ("BLADE_TILE_TUNE", Some "garbage") ], None, "4")
      ("Toolchain.tileTune.syrk_g", [ ("BLADE_TILE_TUNE", Some " ") ], None, "4")
      ("Toolchain.tileTune.syrk_g", [ ("BLADE_TILE_TUNE", Some "False") ], None, "4")
      ("Toolchain.tileTune.syrk_g", [ ("BLADE_TILE_TUNE", Some "syrk_g=2") ], None, "2")
      ("Toolchain.tileTune.syrk_g", [ ("BLADE_TILE_TUNE", Some "SYRK_G = 3") ], None, "4")
      ("Toolchain.tileTune.syrk_g", [ ("BLADE_TILE_TUNE", Some "syrk_g=x") ], None, "4")
      ("Toolchain.tileTune.syrk_g", [ ("BLADE_TILE_TUNE", Some "a=1,syrk_g=5;b=2") ], None, "5")
      ("Toolchain.tileTune.syrk_g", [ ("BLADE_TILE_TUNE", Some "syrk_g=1 syrk_g=2") ], None, "1")
      ("Toolchain.tileTune.syrk_g", [ ("BLADE_TILE_TUNE", Some "syrk_g") ], None, "4")
      ("Toolchain.tileTune.syrk_g", [ ("BLADE_TILE_TUNE", Some "syrk_g=1=2") ], None, "4")
      ("Toolchain.tileTune.syrk_g", [ ("BLADE_TILE_TUNE", Some "anti_kc=7") ], None, "4")
      ("Toolchain.tileTune.syrk_g", [ ("BLADE_TILE_TUNE", Some "syrk_g=-3") ], None, "-3")
      ("Toolchain.tileTune.syrk_g", [ ("BLADE_TILE_TUNE", Some " syrk_g=8 ") ], None, "8")
      ("Toolchain.tileTune.syrk_g", [ ("BLADE_TILE_TUNE", Some "syrk_g=9999999999") ], None, "9999999999")
      ("Toolchain.tileTune.syrk_g", [ ("BLADE_TILE_TUNE", Some "syrk_g=x,syrk_g=6") ], None, "6")
      ("Toolchain.tileTune.sel_cap", [ ("BLADE_TILE_TUNE", None) ], None, "262144")
      ("Toolchain.tileTune.sel_cap", [ ("BLADE_TILE_TUNE", Some "") ], None, "262144")
      ("Toolchain.tileTune.sel_cap", [ ("BLADE_TILE_TUNE", Some "1") ], None, "262144")
      ("Toolchain.tileTune.sel_cap", [ ("BLADE_TILE_TUNE", Some "0") ], None, "262144")
      ("Toolchain.tileTune.sel_cap", [ ("BLADE_TILE_TUNE", Some "on") ], None, "262144")
      ("Toolchain.tileTune.sel_cap", [ ("BLADE_TILE_TUNE", Some "OFF") ], None, "262144")
      ("Toolchain.tileTune.sel_cap", [ ("BLADE_TILE_TUNE", Some " true ") ], None, "262144")
      ("Toolchain.tileTune.sel_cap", [ ("BLADE_TILE_TUNE", Some "yes") ], None, "262144")
      ("Toolchain.tileTune.sel_cap", [ ("BLADE_TILE_TUNE", Some "2") ], None, "262144")
      ("Toolchain.tileTune.sel_cap", [ ("BLADE_TILE_TUNE", Some "garbage") ], None, "262144")
      ("Toolchain.tileTune.sel_cap", [ ("BLADE_TILE_TUNE", Some " ") ], None, "262144")
      ("Toolchain.tileTune.sel_cap", [ ("BLADE_TILE_TUNE", Some "False") ], None, "262144")
      ("Toolchain.tileTune.sel_cap", [ ("BLADE_TILE_TUNE", Some "sel_cap=1024") ], None, "1024")
      ("Toolchain.tileTune.sel_cap", [ ("BLADE_TILE_TUNE", Some "sel_cap=0") ], None, "0")
      ("Toolchain.tileTune.sel_cap", [ ("BLADE_TILE_TUNE", Some "sel_cap=+12") ], None, "12")
      ("Toolchain.joinThreadsEnabled", [ ("BLADE_JOIN_THREADS", None) ], None, "true")
      ("Toolchain.joinThreadsEnabled", [ ("BLADE_JOIN_THREADS", Some "") ], None, "true")
      ("Toolchain.joinThreadsEnabled", [ ("BLADE_JOIN_THREADS", Some "1") ], None, "true")
      ("Toolchain.joinThreadsEnabled", [ ("BLADE_JOIN_THREADS", Some "0") ], None, "false")
      ("Toolchain.joinThreadsEnabled", [ ("BLADE_JOIN_THREADS", Some "on") ], None, "true")
      ("Toolchain.joinThreadsEnabled", [ ("BLADE_JOIN_THREADS", Some "OFF") ], None, "false")
      ("Toolchain.joinThreadsEnabled", [ ("BLADE_JOIN_THREADS", Some " true ") ], None, "true")
      ("Toolchain.joinThreadsEnabled", [ ("BLADE_JOIN_THREADS", Some "yes") ], None, "true")
      ("Toolchain.joinThreadsEnabled", [ ("BLADE_JOIN_THREADS", Some "2") ], None, "true")
      ("Toolchain.joinThreadsEnabled", [ ("BLADE_JOIN_THREADS", Some "garbage") ], None, "true")
      ("Toolchain.joinThreadsEnabled", [ ("BLADE_JOIN_THREADS", Some " ") ], None, "true")
      ("Toolchain.joinThreadsEnabled", [ ("BLADE_JOIN_THREADS", Some "False") ], None, "false")
      ("Toolchain.ompThreadEmissionEnabled", [ ("BLADE_OMP_THREADS", None) ], None, "true")
      ("Toolchain.ompThreadEmissionEnabled", [ ("BLADE_OMP_THREADS", Some "") ], None, "true")
      ("Toolchain.ompThreadEmissionEnabled", [ ("BLADE_OMP_THREADS", Some "1") ], None, "false")
      ("Toolchain.ompThreadEmissionEnabled", [ ("BLADE_OMP_THREADS", Some "0") ], None, "false")
      ("Toolchain.ompThreadEmissionEnabled", [ ("BLADE_OMP_THREADS", Some "on") ], None, "true")
      ("Toolchain.ompThreadEmissionEnabled", [ ("BLADE_OMP_THREADS", Some "OFF") ], None, "false")
      ("Toolchain.ompThreadEmissionEnabled", [ ("BLADE_OMP_THREADS", Some " true ") ], None, "true")
      ("Toolchain.ompThreadEmissionEnabled", [ ("BLADE_OMP_THREADS", Some "yes") ], None, "true")
      ("Toolchain.ompThreadEmissionEnabled", [ ("BLADE_OMP_THREADS", Some "2") ], None, "true")
      ("Toolchain.ompThreadEmissionEnabled", [ ("BLADE_OMP_THREADS", Some "garbage") ], None, "true")
      ("Toolchain.ompThreadEmissionEnabled", [ ("BLADE_OMP_THREADS", Some " ") ], None, "true")
      ("Toolchain.ompThreadEmissionEnabled", [ ("BLADE_OMP_THREADS", Some "False") ], None, "false")
      ("Toolchain.ompThreadEmissionEnabled", [ ("BLADE_OMP_THREADS", Some " 1 ") ], None, "false")
      ("Toolchain.ompThreadEmissionEnabled", [ ("BLADE_OMP_THREADS", Some "01") ], None, "true")
      ("Toolchain.ompThreadEmissionEnabled", [ ("BLADE_OMP_THREADS", Some "4") ], None, "true")
      ("Toolchain.ompThreadEmissionEnabled", [ ("BLADE_OMP_THREADS", Some "off") ], None, "false")
      ("Toolchain.ompThreadEmissionEnabled", [ ("BLADE_OMP_THREADS", Some "true") ], None, "true")
      ("Toolchain.ompThreadEmissionEnabled", [ ("BLADE_OMP_THREADS", Some "ON") ], None, "true")
      ("Toolchain.activePath", [ ("BLADE_TOOLCHAIN_FILE", None) ], None, "\"<base>\\\\blade.toolchain.json\"")
      ("Toolchain.activePath", [ ("BLADE_TOOLCHAIN_FILE", Some "") ], None, "\"<base>\\\\blade.toolchain.json\"")
      ("Toolchain.activePath", [ ("BLADE_TOOLCHAIN_FILE", Some "1") ], None, "\"1\"")
      ("Toolchain.activePath", [ ("BLADE_TOOLCHAIN_FILE", Some "0") ], None, "\"0\"")
      ("Toolchain.activePath", [ ("BLADE_TOOLCHAIN_FILE", Some "on") ], None, "\"on\"")
      ("Toolchain.activePath", [ ("BLADE_TOOLCHAIN_FILE", Some "OFF") ], None, "\"OFF\"")
      ("Toolchain.activePath", [ ("BLADE_TOOLCHAIN_FILE", Some " true ") ], None, "\" true \"")
      ("Toolchain.activePath", [ ("BLADE_TOOLCHAIN_FILE", Some "yes") ], None, "\"yes\"")
      ("Toolchain.activePath", [ ("BLADE_TOOLCHAIN_FILE", Some "2") ], None, "\"2\"")
      ("Toolchain.activePath", [ ("BLADE_TOOLCHAIN_FILE", Some "garbage") ], None, "\"garbage\"")
      ("Toolchain.activePath", [ ("BLADE_TOOLCHAIN_FILE", Some " ") ], None, "\" \"")
      ("Toolchain.activePath", [ ("BLADE_TOOLCHAIN_FILE", Some "False") ], None, "\"False\"")
      ("Toolchain.activePath", [ ("BLADE_TOOLCHAIN_FILE", Some "C:\\t\\a.json") ], None, "\"C:\\\\t\\\\a.json\"")
      ("Toolchain.activePath", [ ("BLADE_TOOLCHAIN_FILE", Some " x ") ], None, "\" x \"")
      ("Toolchain.poolRetention", [ ("BLADE_POOL_RETAIN", None) ], None, "default|default|32|64|default|None")
      ("Toolchain.poolRetention", [ ("BLADE_POOL_RETAIN", Some "") ], None, "default|default|32|64|default|None")
      ("Toolchain.poolRetention", [ ("BLADE_POOL_RETAIN", Some "1") ], None, "retain|1|64|96|env BLADE_POOL_RETAIN|None")
      ("Toolchain.poolRetention", [ ("BLADE_POOL_RETAIN", Some "0") ], None, "off|0|4|8|env BLADE_POOL_RETAIN|None")
      ("Toolchain.poolRetention", [ ("BLADE_POOL_RETAIN", Some "on") ], None, "retain|1|64|96|env BLADE_POOL_RETAIN|None")
      ("Toolchain.poolRetention", [ ("BLADE_POOL_RETAIN", Some "OFF") ], None, "off|0|4|8|env BLADE_POOL_RETAIN|None")
      ("Toolchain.poolRetention", [ ("BLADE_POOL_RETAIN", Some " true ") ], None, "retain|1|64|96|env BLADE_POOL_RETAIN|None")
      ("Toolchain.poolRetention", [ ("BLADE_POOL_RETAIN", Some "yes") ], None, "default|default|32|64|env BLADE_POOL_RETAIN|Some \"yes\"")
      ("Toolchain.poolRetention", [ ("BLADE_POOL_RETAIN", Some "2") ], None, "default|default|32|64|env BLADE_POOL_RETAIN|Some \"2\"")
      ("Toolchain.poolRetention", [ ("BLADE_POOL_RETAIN", Some "garbage") ], None, "default|default|32|64|env BLADE_POOL_RETAIN|Some \"garbage\"")
      ("Toolchain.poolRetention", [ ("BLADE_POOL_RETAIN", Some " ") ], None, "default|default|32|64|env BLADE_POOL_RETAIN|None")
      ("Toolchain.poolRetention", [ ("BLADE_POOL_RETAIN", Some "False") ], None, "off|0|4|8|env BLADE_POOL_RETAIN|None")
      ("Toolchain.poolRetention", [ ("BLADE_POOL_RETAIN", Some "default") ], None, "default|default|32|64|env BLADE_POOL_RETAIN|None")
      ("Toolchain.poolRetention", [ ("BLADE_POOL_RETAIN", Some "DEFAULT") ], None, "default|default|32|64|env BLADE_POOL_RETAIN|None")
      ("Toolchain.poolRetention", [ ("BLADE_POOL_RETAIN", Some "4:8") ], None, "pair|4:8|4|8|env BLADE_POOL_RETAIN|None")
      ("Toolchain.poolRetention", [ ("BLADE_POOL_RETAIN", Some " 64 : 96 ") ], None, "pair|64:96|64|96|env BLADE_POOL_RETAIN|None")
      ("Toolchain.poolRetention", [ ("BLADE_POOL_RETAIN", Some "8:4") ], None, "default|default|32|64|env BLADE_POOL_RETAIN|Some \"8:4\"")
      ("Toolchain.poolRetention", [ ("BLADE_POOL_RETAIN", Some "0:4") ], None, "default|default|32|64|env BLADE_POOL_RETAIN|Some \"0:4\"")
      ("Toolchain.poolRetention", [ ("BLADE_POOL_RETAIN", Some "1048577:1048577") ], None, "default|default|32|64|env BLADE_POOL_RETAIN|Some \"1048577:1048577\"")
      ("Toolchain.poolRetention", [ ("BLADE_POOL_RETAIN", Some "1048576:1048576") ], None, "pair|1048576:1048576|1048576|1048576|env BLADE_POOL_RETAIN|None")
      ("Toolchain.poolRetention", [ ("BLADE_POOL_RETAIN", Some "a:b") ], None, "default|default|32|64|env BLADE_POOL_RETAIN|Some \"a:b\"")
      ("Toolchain.poolRetention", [ ("BLADE_POOL_RETAIN", Some "1:2:3") ], None, "default|default|32|64|env BLADE_POOL_RETAIN|Some \"1:2:3\"")
      ("Toolchain.poolRetention", [ ("BLADE_POOL_RETAIN", Some "-1:4") ], None, "default|default|32|64|env BLADE_POOL_RETAIN|Some \"-1:4\"")
      ("Toolchain.poolRetention", [ ("BLADE_POOL_RETAIN", Some "off") ], None, "off|0|4|8|env BLADE_POOL_RETAIN|None")
      ("Toolchain.poolRetention", [ ("BLADE_POOL_RETAIN", Some "small") ], None, "small|small|32|64|env BLADE_POOL_RETAIN|None")
      ("Toolchain.poolRetention", [ ("BLADE_POOL_RETAIN", Some " Default + SMALL ") ], None, "default|default|32|64|env BLADE_POOL_RETAIN|Some \"Default + SMALL\"")
      ("Toolchain.poolRetention", [ ("BLADE_POOL_RETAIN", Some "default+small") ], None, "small|small|32|64|env BLADE_POOL_RETAIN|None")
      ("Toolchain.poolRetention", [ ("BLADE_POOL_RETAIN", Some "ON+small") ], None, "retain|1+small|64|96|env BLADE_POOL_RETAIN|None")
      ("Toolchain.poolRetention", [ ("BLADE_POOL_RETAIN", Some "4:8+small") ], None, "pair|4:8+small|4|8|env BLADE_POOL_RETAIN|None")
      ("Toolchain.poolRetention", [ ("BLADE_POOL_RETAIN", Some "+small") ], None, "default|default|32|64|env BLADE_POOL_RETAIN|Some \"+small\"")
      ("Toolchain.poolRetention", [ ("BLADE_POOL_RETAIN", Some "small+small") ], None, "default|default|32|64|env BLADE_POOL_RETAIN|Some \"small+small\"")
      ("Toolchain.poolRetention", [ ("BLADE_POOL_RETAIN", Some "8:4+small") ], None, "default|default|32|64|env BLADE_POOL_RETAIN|Some \"8:4+small\"")
      ("Toolchain.poolRetention", [ ("BLADE_POOL_RETAIN", None) ], Some [ ("BLADE_POOL_RETAIN", "1") ], "retain|1|64|96|blade.toolchain.json|None")
      ("Toolchain.poolRetention", [ ("BLADE_POOL_RETAIN", Some "") ], Some [ ("BLADE_POOL_RETAIN", "off") ], "off|0|4|8|blade.toolchain.json|None")
      ("Toolchain.poolRetention", [ ("BLADE_POOL_RETAIN", Some "2:4") ], Some [ ("BLADE_POOL_RETAIN", "1") ], "pair|2:4|2|4|env BLADE_POOL_RETAIN|None")
      ("Toolchain.poolRetention", [ ("BLADE_POOL_RETAIN", None) ], Some [ ("BLADE_POOL_RETAIN", "") ], "default|default|32|64|default|None")
      ("Toolchain.poolRetention", [ ("BLADE_POOL_RETAIN", None) ], Some [ ("BLADE_POOL_RETAIN", "junk") ], "default|default|32|64|blade.toolchain.json|Some \"junk\"")
      ("Toolchain.poolRetention", [ ("BLADE_POOL_RETAIN", None) ], Some [ ("BLADE_POOL_RETAIN", " 8:16 ") ], "pair|8:16|8|16|blade.toolchain.json|None")
      ("Toolchain.getWithOrigin", [ ("BLADE_BLAS_PREFER", None) ], None, "None")
      ("Toolchain.getWithOrigin", [ ("BLADE_BLAS_PREFER", None) ], Some [ ("BLADE_BLAS_PREFER", "") ], "None")
      ("Toolchain.getWithOrigin", [ ("BLADE_BLAS_PREFER", None) ], Some [ ("BLADE_BLAS_PREFER", "native") ], "File \"native\"")
      ("Toolchain.getWithOrigin", [ ("BLADE_BLAS_PREFER", Some "") ], None, "None")
      ("Toolchain.getWithOrigin", [ ("BLADE_BLAS_PREFER", Some "") ], Some [ ("BLADE_BLAS_PREFER", "") ], "None")
      ("Toolchain.getWithOrigin", [ ("BLADE_BLAS_PREFER", Some "") ], Some [ ("BLADE_BLAS_PREFER", "native") ], "File \"native\"")
      ("Toolchain.getWithOrigin", [ ("BLADE_BLAS_PREFER", Some "library") ], None, "Env \"library\"")
      ("Toolchain.getWithOrigin", [ ("BLADE_BLAS_PREFER", Some "library") ], Some [ ("BLADE_BLAS_PREFER", "") ], "Env \"library\"")
      ("Toolchain.getWithOrigin", [ ("BLADE_BLAS_PREFER", Some "library") ], Some [ ("BLADE_BLAS_PREFER", "native") ], "Env \"library\"")
      ("Toolchain.getWithOrigin", [ ("BLADE_BLAS_PREFER", Some " ") ], None, "Env \" \"")
      ("Toolchain.getWithOrigin", [ ("BLADE_BLAS_PREFER", Some " ") ], Some [ ("BLADE_BLAS_PREFER", "") ], "Env \" \"")
      ("Toolchain.getWithOrigin", [ ("BLADE_BLAS_PREFER", Some " ") ], Some [ ("BLADE_BLAS_PREFER", "native") ], "Env \" \"")
      ("Build.optFlags", [ ("BLADE_MARCH", None); ("BLADE_FP_CONTRACT", None) ], None, "\"-O3 -march=native -ffp-contract=fast -fno-math-errno -fno-trapping-math -fwrapv\"")
      ("Build.optFlags", [ ("BLADE_MARCH", None); ("BLADE_FP_CONTRACT", Some "") ], None, "\"-O3 -march=native -ffp-contract=fast -fno-math-errno -fno-trapping-math -fwrapv\"")
      ("Build.optFlags", [ ("BLADE_MARCH", None); ("BLADE_FP_CONTRACT", Some "off") ], None, "\"-O3 -march=native -ffp-contract=off -fno-math-errno -fno-trapping-math -fwrapv\"")
      ("Build.optFlags", [ ("BLADE_MARCH", None); ("BLADE_FP_CONTRACT", Some "fast") ], None, "\"-O3 -march=native -ffp-contract=fast -fno-math-errno -fno-trapping-math -fwrapv\"")
      ("Build.optFlags", [ ("BLADE_MARCH", None); ("BLADE_FP_CONTRACT", Some " on ") ], None, "\"-O3 -march=native -ffp-contract=on -fno-math-errno -fno-trapping-math -fwrapv\"")
      ("Build.optFlags", [ ("BLADE_MARCH", None); ("BLADE_FP_CONTRACT", Some "Off") ], None, "\"-O3 -march=native -ffp-contract=Off -fno-math-errno -fno-trapping-math -fwrapv\"")
      ("Build.optFlags", [ ("BLADE_MARCH", None); ("BLADE_FP_CONTRACT", Some "0") ], None, "\"-O3 -march=native -ffp-contract=0 -fno-math-errno -fno-trapping-math -fwrapv\"")
      ("Build.optFlags", [ ("BLADE_MARCH", Some ""); ("BLADE_FP_CONTRACT", None) ], None, "\"-O3 -march=native -ffp-contract=fast -fno-math-errno -fno-trapping-math -fwrapv\"")
      ("Build.optFlags", [ ("BLADE_MARCH", Some ""); ("BLADE_FP_CONTRACT", Some "") ], None, "\"-O3 -march=native -ffp-contract=fast -fno-math-errno -fno-trapping-math -fwrapv\"")
      ("Build.optFlags", [ ("BLADE_MARCH", Some ""); ("BLADE_FP_CONTRACT", Some "off") ], None, "\"-O3 -march=native -ffp-contract=off -fno-math-errno -fno-trapping-math -fwrapv\"")
      ("Build.optFlags", [ ("BLADE_MARCH", Some ""); ("BLADE_FP_CONTRACT", Some "fast") ], None, "\"-O3 -march=native -ffp-contract=fast -fno-math-errno -fno-trapping-math -fwrapv\"")
      ("Build.optFlags", [ ("BLADE_MARCH", Some ""); ("BLADE_FP_CONTRACT", Some " on ") ], None, "\"-O3 -march=native -ffp-contract=on -fno-math-errno -fno-trapping-math -fwrapv\"")
      ("Build.optFlags", [ ("BLADE_MARCH", Some ""); ("BLADE_FP_CONTRACT", Some "Off") ], None, "\"-O3 -march=native -ffp-contract=Off -fno-math-errno -fno-trapping-math -fwrapv\"")
      ("Build.optFlags", [ ("BLADE_MARCH", Some ""); ("BLADE_FP_CONTRACT", Some "0") ], None, "\"-O3 -march=native -ffp-contract=0 -fno-math-errno -fno-trapping-math -fwrapv\"")
      ("Build.optFlags", [ ("BLADE_MARCH", Some "off"); ("BLADE_FP_CONTRACT", None) ], None, "\"-O3 -ffp-contract=fast -fno-math-errno -fno-trapping-math -fwrapv\"")
      ("Build.optFlags", [ ("BLADE_MARCH", Some "off"); ("BLADE_FP_CONTRACT", Some "") ], None, "\"-O3 -ffp-contract=fast -fno-math-errno -fno-trapping-math -fwrapv\"")
      ("Build.optFlags", [ ("BLADE_MARCH", Some "off"); ("BLADE_FP_CONTRACT", Some "off") ], None, "\"-O3 -ffp-contract=off -fno-math-errno -fno-trapping-math -fwrapv\"")
      ("Build.optFlags", [ ("BLADE_MARCH", Some "off"); ("BLADE_FP_CONTRACT", Some "fast") ], None, "\"-O3 -ffp-contract=fast -fno-math-errno -fno-trapping-math -fwrapv\"")
      ("Build.optFlags", [ ("BLADE_MARCH", Some "off"); ("BLADE_FP_CONTRACT", Some " on ") ], None, "\"-O3 -ffp-contract=on -fno-math-errno -fno-trapping-math -fwrapv\"")
      ("Build.optFlags", [ ("BLADE_MARCH", Some "off"); ("BLADE_FP_CONTRACT", Some "Off") ], None, "\"-O3 -ffp-contract=Off -fno-math-errno -fno-trapping-math -fwrapv\"")
      ("Build.optFlags", [ ("BLADE_MARCH", Some "off"); ("BLADE_FP_CONTRACT", Some "0") ], None, "\"-O3 -ffp-contract=0 -fno-math-errno -fno-trapping-math -fwrapv\"")
      ("Build.optFlags", [ ("BLADE_MARCH", Some " Off "); ("BLADE_FP_CONTRACT", None) ], None, "\"-O3 -ffp-contract=fast -fno-math-errno -fno-trapping-math -fwrapv\"")
      ("Build.optFlags", [ ("BLADE_MARCH", Some " Off "); ("BLADE_FP_CONTRACT", Some "") ], None, "\"-O3 -ffp-contract=fast -fno-math-errno -fno-trapping-math -fwrapv\"")
      ("Build.optFlags", [ ("BLADE_MARCH", Some " Off "); ("BLADE_FP_CONTRACT", Some "off") ], None, "\"-O3 -ffp-contract=off -fno-math-errno -fno-trapping-math -fwrapv\"")
      ("Build.optFlags", [ ("BLADE_MARCH", Some " Off "); ("BLADE_FP_CONTRACT", Some "fast") ], None, "\"-O3 -ffp-contract=fast -fno-math-errno -fno-trapping-math -fwrapv\"")
      ("Build.optFlags", [ ("BLADE_MARCH", Some " Off "); ("BLADE_FP_CONTRACT", Some " on ") ], None, "\"-O3 -ffp-contract=on -fno-math-errno -fno-trapping-math -fwrapv\"")
      ("Build.optFlags", [ ("BLADE_MARCH", Some " Off "); ("BLADE_FP_CONTRACT", Some "Off") ], None, "\"-O3 -ffp-contract=Off -fno-math-errno -fno-trapping-math -fwrapv\"")
      ("Build.optFlags", [ ("BLADE_MARCH", Some " Off "); ("BLADE_FP_CONTRACT", Some "0") ], None, "\"-O3 -ffp-contract=0 -fno-math-errno -fno-trapping-math -fwrapv\"")
      ("Build.optFlags", [ ("BLADE_MARCH", Some "znver3"); ("BLADE_FP_CONTRACT", None) ], None, "\"-O3 -march=znver3 -ffp-contract=fast -fno-math-errno -fno-trapping-math -fwrapv\"")
      ("Build.optFlags", [ ("BLADE_MARCH", Some "znver3"); ("BLADE_FP_CONTRACT", Some "") ], None, "\"-O3 -march=znver3 -ffp-contract=fast -fno-math-errno -fno-trapping-math -fwrapv\"")
      ("Build.optFlags", [ ("BLADE_MARCH", Some "znver3"); ("BLADE_FP_CONTRACT", Some "off") ], None, "\"-O3 -march=znver3 -ffp-contract=off -fno-math-errno -fno-trapping-math -fwrapv\"")
      ("Build.optFlags", [ ("BLADE_MARCH", Some "znver3"); ("BLADE_FP_CONTRACT", Some "fast") ], None, "\"-O3 -march=znver3 -ffp-contract=fast -fno-math-errno -fno-trapping-math -fwrapv\"")
      ("Build.optFlags", [ ("BLADE_MARCH", Some "znver3"); ("BLADE_FP_CONTRACT", Some " on ") ], None, "\"-O3 -march=znver3 -ffp-contract=on -fno-math-errno -fno-trapping-math -fwrapv\"")
      ("Build.optFlags", [ ("BLADE_MARCH", Some "znver3"); ("BLADE_FP_CONTRACT", Some "Off") ], None, "\"-O3 -march=znver3 -ffp-contract=Off -fno-math-errno -fno-trapping-math -fwrapv\"")
      ("Build.optFlags", [ ("BLADE_MARCH", Some "znver3"); ("BLADE_FP_CONTRACT", Some "0") ], None, "\"-O3 -march=znver3 -ffp-contract=0 -fno-math-errno -fno-trapping-math -fwrapv\"")
      ("Build.optFlags", [ ("BLADE_MARCH", Some " haswell "); ("BLADE_FP_CONTRACT", None) ], None, "\"-O3 -march=haswell -ffp-contract=fast -fno-math-errno -fno-trapping-math -fwrapv\"")
      ("Build.optFlags", [ ("BLADE_MARCH", Some " haswell "); ("BLADE_FP_CONTRACT", Some "") ], None, "\"-O3 -march=haswell -ffp-contract=fast -fno-math-errno -fno-trapping-math -fwrapv\"")
      ("Build.optFlags", [ ("BLADE_MARCH", Some " haswell "); ("BLADE_FP_CONTRACT", Some "off") ], None, "\"-O3 -march=haswell -ffp-contract=off -fno-math-errno -fno-trapping-math -fwrapv\"")
      ("Build.optFlags", [ ("BLADE_MARCH", Some " haswell "); ("BLADE_FP_CONTRACT", Some "fast") ], None, "\"-O3 -march=haswell -ffp-contract=fast -fno-math-errno -fno-trapping-math -fwrapv\"")
      ("Build.optFlags", [ ("BLADE_MARCH", Some " haswell "); ("BLADE_FP_CONTRACT", Some " on ") ], None, "\"-O3 -march=haswell -ffp-contract=on -fno-math-errno -fno-trapping-math -fwrapv\"")
      ("Build.optFlags", [ ("BLADE_MARCH", Some " haswell "); ("BLADE_FP_CONTRACT", Some "Off") ], None, "\"-O3 -march=haswell -ffp-contract=Off -fno-math-errno -fno-trapping-math -fwrapv\"")
      ("Build.optFlags", [ ("BLADE_MARCH", Some " haswell "); ("BLADE_FP_CONTRACT", Some "0") ], None, "\"-O3 -march=haswell -ffp-contract=0 -fno-math-errno -fno-trapping-math -fwrapv\"")
      ("Build.optFlags", [ ("BLADE_MARCH", Some " "); ("BLADE_FP_CONTRACT", None) ], None, "\"-O3 -march= -ffp-contract=fast -fno-math-errno -fno-trapping-math -fwrapv\"")
      ("Build.optFlags", [ ("BLADE_MARCH", Some " "); ("BLADE_FP_CONTRACT", Some "") ], None, "\"-O3 -march= -ffp-contract=fast -fno-math-errno -fno-trapping-math -fwrapv\"")
      ("Build.optFlags", [ ("BLADE_MARCH", Some " "); ("BLADE_FP_CONTRACT", Some "off") ], None, "\"-O3 -march= -ffp-contract=off -fno-math-errno -fno-trapping-math -fwrapv\"")
      ("Build.optFlags", [ ("BLADE_MARCH", Some " "); ("BLADE_FP_CONTRACT", Some "fast") ], None, "\"-O3 -march= -ffp-contract=fast -fno-math-errno -fno-trapping-math -fwrapv\"")
      ("Build.optFlags", [ ("BLADE_MARCH", Some " "); ("BLADE_FP_CONTRACT", Some " on ") ], None, "\"-O3 -march= -ffp-contract=on -fno-math-errno -fno-trapping-math -fwrapv\"")
      ("Build.optFlags", [ ("BLADE_MARCH", Some " "); ("BLADE_FP_CONTRACT", Some "Off") ], None, "\"-O3 -march= -ffp-contract=Off -fno-math-errno -fno-trapping-math -fwrapv\"")
      ("Build.optFlags", [ ("BLADE_MARCH", Some " "); ("BLADE_FP_CONTRACT", Some "0") ], None, "\"-O3 -march= -ffp-contract=0 -fno-math-errno -fno-trapping-math -fwrapv\"")
      ("Build.llvmOptFlags", [ ("BLADE_MARCH", None) ], None, "\"-O3 -march=native -fno-math-errno -fwrapv\"")
      ("Build.llvmOptFlags", [ ("BLADE_MARCH", Some "") ], None, "\"-O3 -march=native -fno-math-errno -fwrapv\"")
      ("Build.llvmOptFlags", [ ("BLADE_MARCH", Some "1") ], None, "\"-O3 -march=1 -fno-math-errno -fwrapv\"")
      ("Build.llvmOptFlags", [ ("BLADE_MARCH", Some "0") ], None, "\"-O3 -march=0 -fno-math-errno -fwrapv\"")
      ("Build.llvmOptFlags", [ ("BLADE_MARCH", Some "on") ], None, "\"-O3 -march=on -fno-math-errno -fwrapv\"")
      ("Build.llvmOptFlags", [ ("BLADE_MARCH", Some "OFF") ], None, "\"-O3 -fno-math-errno -fwrapv\"")
      ("Build.llvmOptFlags", [ ("BLADE_MARCH", Some " true ") ], None, "\"-O3 -march=true -fno-math-errno -fwrapv\"")
      ("Build.llvmOptFlags", [ ("BLADE_MARCH", Some "yes") ], None, "\"-O3 -march=yes -fno-math-errno -fwrapv\"")
      ("Build.llvmOptFlags", [ ("BLADE_MARCH", Some "2") ], None, "\"-O3 -march=2 -fno-math-errno -fwrapv\"")
      ("Build.llvmOptFlags", [ ("BLADE_MARCH", Some "garbage") ], None, "\"-O3 -march=garbage -fno-math-errno -fwrapv\"")
      ("Build.llvmOptFlags", [ ("BLADE_MARCH", Some " ") ], None, "\"-O3 -march= -fno-math-errno -fwrapv\"")
      ("Build.llvmOptFlags", [ ("BLADE_MARCH", Some "False") ], None, "\"-O3 -march=False -fno-math-errno -fwrapv\"")
      ("Build.llvmOptFlags", [ ("BLADE_MARCH", Some "off") ], None, "\"-O3 -fno-math-errno -fwrapv\"")
      ("Build.llvmOptFlags", [ ("BLADE_MARCH", Some " Off ") ], None, "\"-O3 -fno-math-errno -fwrapv\"")
      ("Build.llvmOptFlags", [ ("BLADE_MARCH", Some "znver3") ], None, "\"-O3 -march=znver3 -fno-math-errno -fwrapv\"")
      ("Build.llvmOptFlags", [ ("BLADE_MARCH", Some " haswell ") ], None, "\"-O3 -march=haswell -fno-math-errno -fwrapv\"")
      ("Build.llvmEnabled", [ ("BLADE_LLVM", None) ], None, "false")
      ("Build.llvmEnabled", [ ("BLADE_LLVM", Some "") ], None, "false")
      ("Build.llvmEnabled", [ ("BLADE_LLVM", Some "1") ], None, "true")
      ("Build.llvmEnabled", [ ("BLADE_LLVM", Some "0") ], None, "false")
      ("Build.llvmEnabled", [ ("BLADE_LLVM", Some "on") ], None, "true")
      ("Build.llvmEnabled", [ ("BLADE_LLVM", Some "OFF") ], None, "false")
      ("Build.llvmEnabled", [ ("BLADE_LLVM", Some " true ") ], None, "true")
      ("Build.llvmEnabled", [ ("BLADE_LLVM", Some "yes") ], None, "false")
      ("Build.llvmEnabled", [ ("BLADE_LLVM", Some "2") ], None, "false")
      ("Build.llvmEnabled", [ ("BLADE_LLVM", Some "garbage") ], None, "false")
      ("Build.llvmEnabled", [ ("BLADE_LLVM", Some " ") ], None, "false")
      ("Build.llvmEnabled", [ ("BLADE_LLVM", Some "False") ], None, "false")
      ("Build.resolveClang", [ ("BLADE_LLVM_CLANG", Some "C:\\c\\clang.exe") ], None, "Some \"C:\\\\c\\\\clang.exe\"")
      ("Build.resolveClang", [ ("BLADE_LLVM_CLANG", Some " clang ") ], None, "Some \"clang\"")
      ("Build.resolveClang", [ ("BLADE_LLVM_CLANG", Some " ") ], None, "Some \"\"")
      ("Build.resolveClang", [ ("BLADE_LLVM_CLANG", Some "0") ], None, "Some \"0\"")
      ("Build.resolveClang", [ ("BLADE_LLVM_CLANG", Some "off") ], None, "Some \"off\"")
      ("Build.exeCacheDir", [ ("BLADE_EXE_CACHE", None) ], None, "Some \"<localappdata>\\\\Blade\\\\exe-cache\"")
      ("Build.exeCacheDir", [ ("BLADE_EXE_CACHE", Some "") ], None, "Some \"<localappdata>\\\\Blade\\\\exe-cache\"")
      ("Build.exeCacheDir", [ ("BLADE_EXE_CACHE", Some "1") ], None, "Some \"<localappdata>\\\\Blade\\\\exe-cache\"")
      ("Build.exeCacheDir", [ ("BLADE_EXE_CACHE", Some "0") ], None, "None")
      ("Build.exeCacheDir", [ ("BLADE_EXE_CACHE", Some "on") ], None, "Some \"<localappdata>\\\\Blade\\\\exe-cache\"")
      ("Build.exeCacheDir", [ ("BLADE_EXE_CACHE", Some "OFF") ], None, "None")
      ("Build.exeCacheDir", [ ("BLADE_EXE_CACHE", Some " true ") ], None, "Some \"<localappdata>\\\\Blade\\\\exe-cache\"")
      ("Build.exeCacheDir", [ ("BLADE_EXE_CACHE", Some "yes") ], None, "None")
      ("Build.exeCacheDir", [ ("BLADE_EXE_CACHE", Some "2") ], None, "None")
      ("Build.exeCacheDir", [ ("BLADE_EXE_CACHE", Some "garbage") ], None, "None")
      ("Build.exeCacheDir", [ ("BLADE_EXE_CACHE", Some " ") ], None, "Some \"<localappdata>\\\\Blade\\\\exe-cache\"")
      ("Build.exeCacheDir", [ ("BLADE_EXE_CACHE", Some "False") ], None, "None")
      ("Build.exeCacheDir", [ ("BLADE_EXE_CACHE", Some "C:\\bt\\cache") ], None, "Some \"C:\\\\bt\\\\cache\"")
      ("Build.exeCacheDir", [ ("BLADE_EXE_CACHE", Some "rel\\dir") ], None, "None")
      ("Build.exeCacheDir", [ ("BLADE_EXE_CACHE", Some " C:\\x ") ], None, "Some \"C:\\\\x\"")
      ("Build.exeCacheDir", [ ("BLADE_EXE_CACHE", Some "/abs") ], None, "Some \"/abs\"")
      ("Build.exeCacheDir", [ ("BLADE_EXE_CACHE", Some "\\\\srv\\share") ], None, "Some \"\\\\\\\\srv\\\\share\"")
      ("Build.exeCacheVerbose", [ ("BLADE_EXE_CACHE_VERBOSE", None) ], None, "false")
      ("Build.exeCacheVerbose", [ ("BLADE_EXE_CACHE_VERBOSE", Some "") ], None, "false")
      ("Build.exeCacheVerbose", [ ("BLADE_EXE_CACHE_VERBOSE", Some "1") ], None, "true")
      ("Build.exeCacheVerbose", [ ("BLADE_EXE_CACHE_VERBOSE", Some "0") ], None, "false")
      ("Build.exeCacheVerbose", [ ("BLADE_EXE_CACHE_VERBOSE", Some "on") ], None, "true")
      ("Build.exeCacheVerbose", [ ("BLADE_EXE_CACHE_VERBOSE", Some "OFF") ], None, "false")
      ("Build.exeCacheVerbose", [ ("BLADE_EXE_CACHE_VERBOSE", Some " true ") ], None, "true")
      ("Build.exeCacheVerbose", [ ("BLADE_EXE_CACHE_VERBOSE", Some "yes") ], None, "false")
      ("Build.exeCacheVerbose", [ ("BLADE_EXE_CACHE_VERBOSE", Some "2") ], None, "false")
      ("Build.exeCacheVerbose", [ ("BLADE_EXE_CACHE_VERBOSE", Some "garbage") ], None, "false")
      ("Build.exeCacheVerbose", [ ("BLADE_EXE_CACHE_VERBOSE", Some " ") ], None, "false")
      ("Build.exeCacheVerbose", [ ("BLADE_EXE_CACHE_VERBOSE", Some "False") ], None, "false")
      ("Build.tileCacheDir", [ ("BLADE_TILE_CACHE", None) ], None, "None")
      ("Build.tileCacheDir", [ ("BLADE_TILE_CACHE", Some "") ], None, "None")
      ("Build.tileCacheDir", [ ("BLADE_TILE_CACHE", Some "1") ], None, "Some \"<localappdata>\\\\Blade\\\\tile-cache\"")
      ("Build.tileCacheDir", [ ("BLADE_TILE_CACHE", Some "0") ], None, "None")
      ("Build.tileCacheDir", [ ("BLADE_TILE_CACHE", Some "on") ], None, "Some \"<localappdata>\\\\Blade\\\\tile-cache\"")
      ("Build.tileCacheDir", [ ("BLADE_TILE_CACHE", Some "OFF") ], None, "None")
      ("Build.tileCacheDir", [ ("BLADE_TILE_CACHE", Some " true ") ], None, "Some \"<localappdata>\\\\Blade\\\\tile-cache\"")
      ("Build.tileCacheDir", [ ("BLADE_TILE_CACHE", Some "yes") ], None, "None")
      ("Build.tileCacheDir", [ ("BLADE_TILE_CACHE", Some "2") ], None, "None")
      ("Build.tileCacheDir", [ ("BLADE_TILE_CACHE", Some "garbage") ], None, "None")
      ("Build.tileCacheDir", [ ("BLADE_TILE_CACHE", Some " ") ], None, "None")
      ("Build.tileCacheDir", [ ("BLADE_TILE_CACHE", Some "False") ], None, "None")
      ("Build.tileCacheDir", [ ("BLADE_TILE_CACHE", Some "C:\\bt\\cache") ], None, "Some \"C:\\\\bt\\\\cache\"")
      ("Build.tileCacheDir", [ ("BLADE_TILE_CACHE", Some "rel\\dir") ], None, "None")
      ("Build.tileCacheDir", [ ("BLADE_TILE_CACHE", Some " C:\\x ") ], None, "Some \"C:\\\\x\"")
      ("Build.tileCacheDir", [ ("BLADE_TILE_CACHE", Some "/abs") ], None, "Some \"/abs\"")
      ("Build.tileCacheDir", [ ("BLADE_TILE_CACHE", Some "\\\\srv\\share") ], None, "Some \"\\\\\\\\srv\\\\share\"")
      ("Build.pchCacheDir", [ ("BLADE_PCH", None) ], None, "Some \"<localappdata>\\\\Blade\\\\pch-cache\"")
      ("Build.pchCacheDir", [ ("BLADE_PCH", Some "") ], None, "Some \"<localappdata>\\\\Blade\\\\pch-cache\"")
      ("Build.pchCacheDir", [ ("BLADE_PCH", Some "1") ], None, "Some \"<localappdata>\\\\Blade\\\\pch-cache\"")
      ("Build.pchCacheDir", [ ("BLADE_PCH", Some "0") ], None, "None")
      ("Build.pchCacheDir", [ ("BLADE_PCH", Some "on") ], None, "Some \"<localappdata>\\\\Blade\\\\pch-cache\"")
      ("Build.pchCacheDir", [ ("BLADE_PCH", Some "OFF") ], None, "None")
      ("Build.pchCacheDir", [ ("BLADE_PCH", Some " true ") ], None, "Some \"<localappdata>\\\\Blade\\\\pch-cache\"")
      ("Build.pchCacheDir", [ ("BLADE_PCH", Some "yes") ], None, "None")
      ("Build.pchCacheDir", [ ("BLADE_PCH", Some "2") ], None, "None")
      ("Build.pchCacheDir", [ ("BLADE_PCH", Some "garbage") ], None, "None")
      ("Build.pchCacheDir", [ ("BLADE_PCH", Some " ") ], None, "Some \"<localappdata>\\\\Blade\\\\pch-cache\"")
      ("Build.pchCacheDir", [ ("BLADE_PCH", Some "False") ], None, "None")
      ("Build.pchCacheDir", [ ("BLADE_PCH", Some "C:\\bt\\cache") ], None, "Some \"C:\\\\bt\\\\cache\"")
      ("Build.pchCacheDir", [ ("BLADE_PCH", Some "rel\\dir") ], None, "None")
      ("Build.pchCacheDir", [ ("BLADE_PCH", Some " C:\\x ") ], None, "Some \"C:\\\\x\"")
      ("Build.pchCacheDir", [ ("BLADE_PCH", Some "/abs") ], None, "Some \"/abs\"")
      ("Build.pchCacheDir", [ ("BLADE_PCH", Some "\\\\srv\\share") ], None, "Some \"\\\\\\\\srv\\\\share\"")
      ("Build.memcheckCxx", [ ("BLADE_MEMCHECK_CXX", None) ], None, "None")
      ("Build.memcheckCxx", [ ("BLADE_MEMCHECK_CXX", Some "") ], None, "None")
      ("Build.memcheckCxx", [ ("BLADE_MEMCHECK_CXX", Some "1") ], None, "Some \"1\"")
      ("Build.memcheckCxx", [ ("BLADE_MEMCHECK_CXX", Some "0") ], None, "Some \"0\"")
      ("Build.memcheckCxx", [ ("BLADE_MEMCHECK_CXX", Some "on") ], None, "Some \"on\"")
      ("Build.memcheckCxx", [ ("BLADE_MEMCHECK_CXX", Some "OFF") ], None, "Some \"OFF\"")
      ("Build.memcheckCxx", [ ("BLADE_MEMCHECK_CXX", Some " true ") ], None, "Some \" true \"")
      ("Build.memcheckCxx", [ ("BLADE_MEMCHECK_CXX", Some "yes") ], None, "Some \"yes\"")
      ("Build.memcheckCxx", [ ("BLADE_MEMCHECK_CXX", Some "2") ], None, "Some \"2\"")
      ("Build.memcheckCxx", [ ("BLADE_MEMCHECK_CXX", Some "garbage") ], None, "Some \"garbage\"")
      ("Build.memcheckCxx", [ ("BLADE_MEMCHECK_CXX", Some " ") ], None, "Some \" \"")
      ("Build.memcheckCxx", [ ("BLADE_MEMCHECK_CXX", Some "False") ], None, "Some \"False\"")
      ("Build.memcheckCxx", [ ("BLADE_MEMCHECK_CXX", Some "C:\\x\\clang++.exe") ], None, "Some \"C:\\\\x\\\\clang++.exe\"")
      ("Build.memcheckCxx", [ ("BLADE_MEMCHECK_CXX", Some " y ") ], None, "Some \" y \"")
      ("PrintForm.current", [ ("BLADE_PRINT_FORM", None) ], None, "test")
      ("PrintForm.current", [ ("BLADE_PRINT_FORM", Some "") ], None, "test")
      ("PrintForm.current", [ ("BLADE_PRINT_FORM", Some "1") ], None, "test")
      ("PrintForm.current", [ ("BLADE_PRINT_FORM", Some "0") ], None, "test")
      ("PrintForm.current", [ ("BLADE_PRINT_FORM", Some "on") ], None, "test")
      ("PrintForm.current", [ ("BLADE_PRINT_FORM", Some "OFF") ], None, "test")
      ("PrintForm.current", [ ("BLADE_PRINT_FORM", Some " true ") ], None, "test")
      ("PrintForm.current", [ ("BLADE_PRINT_FORM", Some "yes") ], None, "test")
      ("PrintForm.current", [ ("BLADE_PRINT_FORM", Some "2") ], None, "test")
      ("PrintForm.current", [ ("BLADE_PRINT_FORM", Some "garbage") ], None, "test")
      ("PrintForm.current", [ ("BLADE_PRINT_FORM", Some " ") ], None, "test")
      ("PrintForm.current", [ ("BLADE_PRINT_FORM", Some "False") ], None, "test")
      ("PrintForm.current", [ ("BLADE_PRINT_FORM", Some "test") ], None, "test")
      ("PrintForm.current", [ ("BLADE_PRINT_FORM", Some " Display ") ], None, "display")
      ("PrintForm.current", [ ("BLADE_PRINT_FORM", Some "DISPLAY") ], None, "display")
      ("PrintForm.current", [ ("BLADE_PRINT_FORM", Some "tes") ], None, "test")
      ("PrintForm.describe", [ ("BLADE_PRINT_FORM", None) ], None, "test (unset: the in-process default)")
      ("PrintForm.describe", [ ("BLADE_PRINT_FORM", Some "") ], None, "test (unset: the in-process default)")
      ("PrintForm.describe", [ ("BLADE_PRINT_FORM", Some "1") ], None, "test (BLADE_PRINT_FORM)")
      ("PrintForm.describe", [ ("BLADE_PRINT_FORM", Some "0") ], None, "test (BLADE_PRINT_FORM)")
      ("PrintForm.describe", [ ("BLADE_PRINT_FORM", Some "on") ], None, "test (BLADE_PRINT_FORM)")
      ("PrintForm.describe", [ ("BLADE_PRINT_FORM", Some "OFF") ], None, "test (BLADE_PRINT_FORM)")
      ("PrintForm.describe", [ ("BLADE_PRINT_FORM", Some " true ") ], None, "test (BLADE_PRINT_FORM)")
      ("PrintForm.describe", [ ("BLADE_PRINT_FORM", Some "yes") ], None, "test (BLADE_PRINT_FORM)")
      ("PrintForm.describe", [ ("BLADE_PRINT_FORM", Some "2") ], None, "test (BLADE_PRINT_FORM)")
      ("PrintForm.describe", [ ("BLADE_PRINT_FORM", Some "garbage") ], None, "test (BLADE_PRINT_FORM)")
      ("PrintForm.describe", [ ("BLADE_PRINT_FORM", Some " ") ], None, "test (BLADE_PRINT_FORM)")
      ("PrintForm.describe", [ ("BLADE_PRINT_FORM", Some "False") ], None, "test (BLADE_PRINT_FORM)")
      ("PrintForm.describe", [ ("BLADE_PRINT_FORM", Some "test") ], None, "test (BLADE_PRINT_FORM)")
      ("PrintForm.describe", [ ("BLADE_PRINT_FORM", Some " Display ") ], None, "display (BLADE_PRINT_FORM)")
      ("PrintForm.describe", [ ("BLADE_PRINT_FORM", Some "tes") ], None, "test (BLADE_PRINT_FORM)")
      ("Doctor.llvmClangOrigin", [ ("BLADE_LLVM_CLANG", None) ], None, "")
      ("Doctor.llvmClangOrigin", [ ("BLADE_LLVM_CLANG", Some "") ], None, "")
      ("Doctor.llvmClangOrigin", [ ("BLADE_LLVM_CLANG", Some "1") ], None, "BLADE_LLVM_CLANG [env]")
      ("Doctor.llvmClangOrigin", [ ("BLADE_LLVM_CLANG", Some "0") ], None, "BLADE_LLVM_CLANG [env]")
      ("Doctor.llvmClangOrigin", [ ("BLADE_LLVM_CLANG", Some "on") ], None, "BLADE_LLVM_CLANG [env]")
      ("Doctor.llvmClangOrigin", [ ("BLADE_LLVM_CLANG", Some "OFF") ], None, "BLADE_LLVM_CLANG [env]")
      ("Doctor.llvmClangOrigin", [ ("BLADE_LLVM_CLANG", Some " true ") ], None, "BLADE_LLVM_CLANG [env]")
      ("Doctor.llvmClangOrigin", [ ("BLADE_LLVM_CLANG", Some "yes") ], None, "BLADE_LLVM_CLANG [env]")
      ("Doctor.llvmClangOrigin", [ ("BLADE_LLVM_CLANG", Some "2") ], None, "BLADE_LLVM_CLANG [env]")
      ("Doctor.llvmClangOrigin", [ ("BLADE_LLVM_CLANG", Some "garbage") ], None, "BLADE_LLVM_CLANG [env]")
      ("Doctor.llvmClangOrigin", [ ("BLADE_LLVM_CLANG", Some " ") ], None, "BLADE_LLVM_CLANG [env]")
      ("Doctor.llvmClangOrigin", [ ("BLADE_LLVM_CLANG", Some "False") ], None, "BLADE_LLVM_CLANG [env]")
      ("Doctor.llvmClangOrigin", [ ("BLADE_LLVM_CLANG", None); ("BLADE_LLVM", Some "1") ], None, "BLADE_LLVM [env]")
      ("Doctor.llvmClangOrigin", [ ("BLADE_LLVM_CLANG", Some ""); ("BLADE_LLVM", None) ], Some [ ("BLADE_LLVM", "on") ], "BLADE_LLVM [toolchain.json]")
      ("Doctor.llvmClangOrigin", [ ("BLADE_LLVM_CLANG", Some "x"); ("BLADE_LLVM", Some "1") ], None, "BLADE_LLVM_CLANG [env]")
      ("Doctor.stdlibOrigin", [ ("BLADE_STDLIB", None) ], None, "")
      ("Doctor.stdlibOrigin", [ ("BLADE_STDLIB", Some "") ], None, "")
      ("Doctor.stdlibOrigin", [ ("BLADE_STDLIB", Some "1") ], None, "BLADE_STDLIB [env]")
      ("Doctor.stdlibOrigin", [ ("BLADE_STDLIB", Some "0") ], None, "BLADE_STDLIB [env]")
      ("Doctor.stdlibOrigin", [ ("BLADE_STDLIB", Some "on") ], None, "BLADE_STDLIB [env]")
      ("Doctor.stdlibOrigin", [ ("BLADE_STDLIB", Some "OFF") ], None, "BLADE_STDLIB [env]")
      ("Doctor.stdlibOrigin", [ ("BLADE_STDLIB", Some " true ") ], None, "BLADE_STDLIB [env]")
      ("Doctor.stdlibOrigin", [ ("BLADE_STDLIB", Some "yes") ], None, "BLADE_STDLIB [env]")
      ("Doctor.stdlibOrigin", [ ("BLADE_STDLIB", Some "2") ], None, "BLADE_STDLIB [env]")
      ("Doctor.stdlibOrigin", [ ("BLADE_STDLIB", Some "garbage") ], None, "BLADE_STDLIB [env]")
      ("Doctor.stdlibOrigin", [ ("BLADE_STDLIB", Some " ") ], None, "BLADE_STDLIB [env]")
      ("Doctor.stdlibOrigin", [ ("BLADE_STDLIB", Some "False") ], None, "BLADE_STDLIB [env]")
      ("Doctor.stdlibOrigin", [ ("BLADE_STDLIB", Some "C:\\std") ], None, "BLADE_STDLIB [env]")
      ("Grad.gradDump", [ ("BLADE_GRAD_DUMP", None) ], None, "false")
      ("Grad.gradDump", [ ("BLADE_GRAD_DUMP", Some "") ], None, "false")
      ("Grad.gradDump", [ ("BLADE_GRAD_DUMP", Some "1") ], None, "true")
      ("Grad.gradDump", [ ("BLADE_GRAD_DUMP", Some "0") ], None, "false")
      ("Grad.gradDump", [ ("BLADE_GRAD_DUMP", Some "on") ], None, "true")
      ("Grad.gradDump", [ ("BLADE_GRAD_DUMP", Some "OFF") ], None, "true")
      ("Grad.gradDump", [ ("BLADE_GRAD_DUMP", Some " true ") ], None, "true")
      ("Grad.gradDump", [ ("BLADE_GRAD_DUMP", Some "yes") ], None, "true")
      ("Grad.gradDump", [ ("BLADE_GRAD_DUMP", Some "2") ], None, "true")
      ("Grad.gradDump", [ ("BLADE_GRAD_DUMP", Some "garbage") ], None, "true")
      ("Grad.gradDump", [ ("BLADE_GRAD_DUMP", Some " ") ], None, "true")
      ("Grad.gradDump", [ ("BLADE_GRAD_DUMP", Some "False") ], None, "true")
      ("Grad.gradDump", [ ("BLADE_GRAD_DUMP", Some " 0 ") ], None, "true")
      ("GrRender.explicitPath", [ ("BLADE_GR_RENDER", None) ], None, "None")
      ("GrRender.explicitPath", [ ("BLADE_GR_RENDER", Some "") ], None, "None")
      ("GrRender.explicitPath", [ ("BLADE_GR_RENDER", Some "1") ], None, "Some \"1\"")
      ("GrRender.explicitPath", [ ("BLADE_GR_RENDER", Some "0") ], None, "Some \"0\"")
      ("GrRender.explicitPath", [ ("BLADE_GR_RENDER", Some "on") ], None, "Some \"on\"")
      ("GrRender.explicitPath", [ ("BLADE_GR_RENDER", Some "OFF") ], None, "Some \"OFF\"")
      ("GrRender.explicitPath", [ ("BLADE_GR_RENDER", Some " true ") ], None, "Some \"true\"")
      ("GrRender.explicitPath", [ ("BLADE_GR_RENDER", Some "yes") ], None, "Some \"yes\"")
      ("GrRender.explicitPath", [ ("BLADE_GR_RENDER", Some "2") ], None, "Some \"2\"")
      ("GrRender.explicitPath", [ ("BLADE_GR_RENDER", Some "garbage") ], None, "Some \"garbage\"")
      ("GrRender.explicitPath", [ ("BLADE_GR_RENDER", Some " ") ], None, "None")
      ("GrRender.explicitPath", [ ("BLADE_GR_RENDER", Some "False") ], None, "Some \"False\"")
      ("GrRender.explicitPath", [ ("BLADE_GR_RENDER", Some " C:\\g\\gr-render.exe ") ], None, "Some \"C:\\\\g\\\\gr-render.exe\"")
      ("GrRender.explicitPath", [ ("BLADE_GR_RENDER", Some "	") ], None, "None")
      ("Setup.priorFileVar", [ ("BLADE_TOOLCHAIN_FILE", None) ], None, "null")
      ("Setup.priorFileVar", [ ("BLADE_TOOLCHAIN_FILE", Some "") ], None, "\"\"")
      ("Setup.priorFileVar", [ ("BLADE_TOOLCHAIN_FILE", Some "1") ], None, "\"1\"")
      ("Setup.priorFileVar", [ ("BLADE_TOOLCHAIN_FILE", Some "0") ], None, "\"0\"")
      ("Setup.priorFileVar", [ ("BLADE_TOOLCHAIN_FILE", Some "on") ], None, "\"on\"")
      ("Setup.priorFileVar", [ ("BLADE_TOOLCHAIN_FILE", Some "OFF") ], None, "\"OFF\"")
      ("Setup.priorFileVar", [ ("BLADE_TOOLCHAIN_FILE", Some " true ") ], None, "\" true \"")
      ("Setup.priorFileVar", [ ("BLADE_TOOLCHAIN_FILE", Some "yes") ], None, "\"yes\"")
      ("Setup.priorFileVar", [ ("BLADE_TOOLCHAIN_FILE", Some "2") ], None, "\"2\"")
      ("Setup.priorFileVar", [ ("BLADE_TOOLCHAIN_FILE", Some "garbage") ], None, "\"garbage\"")
      ("Setup.priorFileVar", [ ("BLADE_TOOLCHAIN_FILE", Some " ") ], None, "\" \"")
      ("Setup.priorFileVar", [ ("BLADE_TOOLCHAIN_FILE", Some "False") ], None, "\"False\"")
      ("Setup.priorFileVar", [ ("BLADE_TOOLCHAIN_FILE", Some "C:\\t\\a.json") ], None, "\"C:\\\\t\\\\a.json\"")
      ("PrintForm.applyCliDefault.flag", [ ("BLADE_PRINT_FORM", None) ], None, "Ok display env=\"display\" describe=display (the default of the run / compile / emit / plan verbs)")
      ("PrintForm.applyCliDefault.flag", [ ("BLADE_PRINT_FORM", None) ], Some [ ("BLADE_PRINT_FORM", "display") ], "Ok display env=\"display\" describe=display (blade.toolchain.json)")
      ("PrintForm.applyCliDefault.flag", [ ("BLADE_PRINT_FORM", None) ], Some [ ("BLADE_PRINT_FORM", "nope") ], "Error BLADE_PRINT_FORM in blade.toolchain.json: 'nope' is not a print form (expected test or display) env=null")
      ("PrintForm.applyCliDefault.flag", [ ("BLADE_PRINT_FORM", Some "") ], None, "Ok display env=\"display\" describe=display (the default of the run / compile / emit / plan verbs)")
      ("PrintForm.applyCliDefault.flag", [ ("BLADE_PRINT_FORM", Some "") ], Some [ ("BLADE_PRINT_FORM", "display") ], "Ok display env=\"display\" describe=display (blade.toolchain.json)")
      ("PrintForm.applyCliDefault.flag", [ ("BLADE_PRINT_FORM", Some "") ], Some [ ("BLADE_PRINT_FORM", "nope") ], "Error BLADE_PRINT_FORM in blade.toolchain.json: 'nope' is not a print form (expected test or display) env=\"\"")
      ("PrintForm.applyCliDefault.flag", [ ("BLADE_PRINT_FORM", Some "display") ], None, "Ok display env=\"display\" describe=display (--print-form)")
      ("PrintForm.applyCliDefault.flag", [ ("BLADE_PRINT_FORM", Some "display") ], Some [ ("BLADE_PRINT_FORM", "display") ], "Ok display env=\"display\" describe=display (--print-form)")
      ("PrintForm.applyCliDefault.flag", [ ("BLADE_PRINT_FORM", Some "display") ], Some [ ("BLADE_PRINT_FORM", "nope") ], "Ok display env=\"display\" describe=display (--print-form)")
      ("PrintForm.applyCliDefault.flag", [ ("BLADE_PRINT_FORM", Some " TEST ") ], None, "Ok test env=\" TEST \" describe=test (--print-form)")
      ("PrintForm.applyCliDefault.flag", [ ("BLADE_PRINT_FORM", Some " TEST ") ], Some [ ("BLADE_PRINT_FORM", "display") ], "Ok test env=\" TEST \" describe=test (--print-form)")
      ("PrintForm.applyCliDefault.flag", [ ("BLADE_PRINT_FORM", Some " TEST ") ], Some [ ("BLADE_PRINT_FORM", "nope") ], "Ok test env=\" TEST \" describe=test (--print-form)")
      ("PrintForm.applyCliDefault.flag", [ ("BLADE_PRINT_FORM", Some "bogus") ], None, "Error --print-form: 'bogus' is not a print form (expected test or display) env=\"bogus\"")
      ("PrintForm.applyCliDefault.flag", [ ("BLADE_PRINT_FORM", Some "bogus") ], Some [ ("BLADE_PRINT_FORM", "display") ], "Error --print-form: 'bogus' is not a print form (expected test or display) env=\"bogus\"")
      ("PrintForm.applyCliDefault.flag", [ ("BLADE_PRINT_FORM", Some "bogus") ], Some [ ("BLADE_PRINT_FORM", "nope") ], "Error --print-form: 'bogus' is not a print form (expected test or display) env=\"bogus\"")
      ("PrintForm.applyCliDefault.env", [ ("BLADE_PRINT_FORM", None) ], None, "Ok display env=\"display\" describe=display (the default of the run / compile / emit / plan verbs)")
      ("PrintForm.applyCliDefault.env", [ ("BLADE_PRINT_FORM", None) ], Some [ ("BLADE_PRINT_FORM", "test") ], "Ok test env=\"test\" describe=test (blade.toolchain.json)")
      ("PrintForm.applyCliDefault.env", [ ("BLADE_PRINT_FORM", None) ], Some [ ("BLADE_PRINT_FORM", "nope") ], "Error BLADE_PRINT_FORM in blade.toolchain.json: 'nope' is not a print form (expected test or display) env=null")
      ("PrintForm.applyCliDefault.env", [ ("BLADE_PRINT_FORM", Some "display") ], None, "Ok display env=\"display\" describe=display (BLADE_PRINT_FORM)")
      ("PrintForm.applyCliDefault.env", [ ("BLADE_PRINT_FORM", Some "display") ], Some [ ("BLADE_PRINT_FORM", "test") ], "Ok display env=\"display\" describe=display (BLADE_PRINT_FORM)")
      ("PrintForm.applyCliDefault.env", [ ("BLADE_PRINT_FORM", Some "display") ], Some [ ("BLADE_PRINT_FORM", "nope") ], "Ok display env=\"display\" describe=display (BLADE_PRINT_FORM)")
      ("PrintForm.applyCliDefault.env", [ ("BLADE_PRINT_FORM", Some "bogus") ], None, "Error BLADE_PRINT_FORM: 'bogus' is not a print form (expected test or display) env=\"bogus\"")
      ("PrintForm.applyCliDefault.env", [ ("BLADE_PRINT_FORM", Some "bogus") ], Some [ ("BLADE_PRINT_FORM", "test") ], "Error BLADE_PRINT_FORM: 'bogus' is not a print form (expected test or display) env=\"bogus\"")
      ("PrintForm.applyCliDefault.env", [ ("BLADE_PRINT_FORM", Some "bogus") ], Some [ ("BLADE_PRINT_FORM", "nope") ], "Error BLADE_PRINT_FORM: 'bogus' is not a print form (expected test or display) env=\"bogus\"")
    ]

/// The INTENDED changes of the first tables (review row T12): BLADE_FP_CONTRACT
/// reaches g++ lower-cased (`Off` was `-ffp-contract=Off`, which g++ rejects).
/// Reader, environment, the NEW result; every other row equals the old reader's.
let private tablesT12 : (string * (string * string option) list * string) list =
    [ for march, flag in [ (None, " -march=native"); (Some "", " -march=native"); (Some "off", ""); (Some " Off ", "")
                           (Some "znver3", " -march=znver3"); (Some " haswell ", " -march=haswell"); (Some " ", " -march=") ] ->
        ("Build.optFlags", [ ("BLADE_MARCH", march); ("BLADE_FP_CONTRACT", Some "Off") ],
         "\"-O3" + flag + " -ffp-contract=off -fno-math-errno -fno-trapping-math -fwrapv\"") ]

// ---------------------------------------------------------------------------
// K16, second part: the readers the rest of src/ held (Optimize*, CodeGen*,
// EmitLlvm, IRMono, Grad*, LinAlgPatterns, ...). ONE spelling list for all of
// them; per reader the knob it varies, the knobs it holds fixed (every other
// registered knob cleared, no toolchain file), and the OLD reader's result at
// each spelling, RECORDED from the reference build of master f3aca872 by
// C:\bt_k\k16_scratch\rec\record.fsx: its distinct results, and one character
// per spelling indexing them. A named function is invoked by reflection in both
// builds (`K16bFn`); an inline read the change replaced was run as copied from
// the old source and runs here as the new source spells it (`K16bInline`,
// `k16bInlineNew`). Regenerate only from an old build, never from this one.
// ---------------------------------------------------------------------------

type private K16bReader =
    /// A module function, by its compiled type and method name, with string arguments.
    | K16bFn of typeName: string * methodName: string * args: string list
    /// An inline read the change replaced (see `k16bInlineNew`).
    | K16bInline of string

// GENERATED by C:\bt_k\k16_scratch\rec\record.fsx from the reference build of master f3aca872.
let private k16bSpellings : string option list =
    [ None; Some ""; Some " "; Some "1"; Some "0"; Some "on"; Some "OFF"; Some "Off"; Some " off "; Some " true "; Some "False"; Some "yes"; Some "no"; Some " NO "; Some "2"; Some "3"; Some "4"; Some "8"; Some "16"; Some "64"; Some "65"; Some "-1"; Some " 5 "; Some "garbage"; Some "lanes"; Some " 4x4 "; Some "paired"; Some "6x8"; Some "strict"; Some " TOP "; Some "top"; Some "nostream"; Some "streamed"; Some "chain"; Some "literal"; Some "stencil"; Some "always"; Some "b4"; Some "gather"; Some "unshared"; Some "licensed"; Some "linear"; Some "bitmap"; Some "hash"; Some "auto"; Some "prefer"; Some "fast"; Some "FAST"; Some "body"; Some "none"; Some "native"; Some "library"; Some "mkl"; Some "C:\\abs"; Some "rel\\dir"; Some "/abs"; Some "fmf:off"; Some "-fmf"; Some "a, b;c"; Some "root=C:\\k16spool,mem=1M,disk=2M" ]

let private k16bTables : (string * K16bReader * string * (string * string option) list * string list * string) list =
    [
      ("OptimizeGates.freezeIdiomEnabled", K16bFn ("Blade.OptimizeGates", "freezeIdiomEnabled", [  ]), "BLADE_FREEZE_IDIOM", [  ],
       [ "true"; "false" ], "000010111010000000000000000000000000000000000000000000000000")
      ("OptimizeGates.cseEnabled", K16bFn ("Blade.OptimizeGates", "cseEnabled", [  ]), "BLADE_CSE", [  ],
       [ "true"; "false" ], "000010111010000000000000000000000000000000000000000000000000")
      ("OptimizeGates.poolReuseEnabled", K16bFn ("Blade.OptimizeGates", "poolReuseEnabled", [  ]), "BLADE_POOL_REUSE", [  ],
       [ "true"; "false" ], "000010111010000000000000000000000000000000000000000000000000")
      ("OptimizeGates.earlyPoolReleaseEnabled", K16bFn ("Blade.OptimizeGates", "earlyPoolReleaseEnabled", [  ]), "BLADE_POOL_EARLY_RELEASE", [  ],
       [ "true"; "false" ], "000010111010000000000000000000000000000000000000000000000000")
      ("OptimizeGates.signFreeDivisionEnabled", K16bFn ("Blade.OptimizeGates", "signFreeDivisionEnabled", [  ]), "BLADE_SIGN_FREE_DIVISION", [  ],
       [ "true"; "false" ], "000010111010000000000000000000000000000000000000000000000000")
      ("OptimizeGates.collapseRowsEnabled", K16bFn ("Blade.OptimizeGates", "collapseRowsEnabled", [  ]), "BLADE_COLLAPSE_ROWS", [  ],
       [ "true"; "false" ], "000010111010000000000000000000000000000000000000000000000000")
      ("OptimizeGates.rangeProofEnabled", K16bFn ("Blade.OptimizeGates", "rangeProofEnabled", [  ]), "BLADE_RANGE_PROOF", [  ],
       [ "true"; "false" ], "000010111010000000000000000000000000000000000000000000000000")
      ("OptimizeGates.hoistEnabled", K16bFn ("Blade.OptimizeGates", "hoistEnabled", [  ]), "BLADE_HOIST", [  ],
       [ "true"; "false" ], "000010111010000000000000000000000000000000000000000000000000")
      ("OptimizeGates.hotRowEnabled", K16bFn ("Blade.OptimizeGates", "hotRowEnabled", [  ]), "BLADE_HOT_ROW", [  ],
       [ "true"; "false" ], "000010111010000000000000000000000000000000000000000000000000")
      ("OptimizeGates.checkReplayEnabled", K16bFn ("Blade.OptimizeGates", "checkReplayEnabled", [  ]), "BLADE_CHECK_REPLAY", [  ],
       [ "true"; "false" ], "000010111010000000000000000000000000000000000000000000000000")
      ("OptimizeGates.cellEpilogueMode", K16bFn ("Blade.OptimizeGates", "cellEpilogueMode", [  ]), "BLADE_CELL_EPILOGUE", [  ],
       [ "CellEpilogueOn"; "CellEpilogueOff"; "CellEpilogueLanes" ], "000010111010110000000000200000000000000000000000000000000000")
      ("OptimizeGates.cellEpilogueEnabled", K16bFn ("Blade.OptimizeGates", "cellEpilogueEnabled", [  ]), "BLADE_CELL_EPILOGUE", [  ],
       [ "true"; "false" ], "000010111010110000000000000000000000000000000000000000000000")
      ("OptimizeGates.compactionFusionMode", K16bFn ("Blade.OptimizeGates", "compactionFusionMode", [  ]), "BLADE_COMPACTION_FUSION", [  ],
       [ "CompactionFusionT4"; "CompactionFusionOff"; "CompactionFusionB4"; "CompactionFusionGather"; "CompactionFusionUnshared" ], "000010111010000000000000000000000000023400000000000000000000")
      ("OptimizeGates.compactRowClassesEnabled", K16bFn ("Blade.OptimizeGates", "compactRowClassesEnabled", [  ]), "BLADE_COMPACT_ROW_CLASSES", [  ],
       [ "true"; "false" ], "000010111010000000000000000000000000000000000000000000000000")
      ("OptimizeGates.siblingFoldsEnabled", K16bFn ("Blade.OptimizeGates", "siblingFoldsEnabled", [  ]), "BLADE_SIBLING_FOLDS", [  ],
       [ "true"; "false" ], "000010111010000000000000000000000000000000000000000000000000")
      ("OptimizeGates.siblingFoldsLicenceArm", K16bFn ("Blade.OptimizeGates", "siblingFoldsLicenceArm", [  ]), "BLADE_SIBLING_FOLDS", [  ],
       [ "\"split\""; "\"strict\"" ], "000000000000000000000000000010000000000000000000000000000000")
      ("OptimizeGates.siblingFoldsTopEnabled", K16bFn ("Blade.OptimizeGates", "siblingFoldsTopEnabled", [  ]), "BLADE_SIBLING_FOLDS", [  ],
       [ "false"; "true" ], "000000000000000000000000000001100000000000000000000000000000")
      ("OptimizeGates.recStepOmpEnabled", K16bFn ("Blade.OptimizeGates", "recStepOmpEnabled", [  ]), "BLADE_REC_STEP_OMP", [  ],
       [ "true"; "false" ], "000010111010000000000000000000000000000000000000000000000000")
      ("OptimizeGates.epilogueLegsEnabled", K16bFn ("Blade.OptimizeGates", "epilogueLegsEnabled", [  ]), "BLADE_EPILOGUE_LEGS", [  ],
       [ "true"; "false" ], "000010111010000000000000000000000000000000000000000000000000")
      ("OptimizeGates.epilogueLegsInlineOptIn", K16bFn ("Blade.OptimizeGates", "epilogueLegsInlineOptIn", [  ]), "BLADE_EPILOGUE_LEGS", [  ],
       [ "false"; "true" ], "000101000100000000000000000000000000000000000000000000000000")
      ("OptimizeGates.hashJoinEnabled", K16bFn ("Blade.OptimizeGates", "hashJoinEnabled", [  ]), "BLADE_HASH_JOIN", [  ],
       [ "true"; "false" ], "000010111010000000000000000000000000000000000000000000000000")
      ("OptimizeGates.joinReportEnabled", K16bFn ("Blade.OptimizeGates", "joinReportEnabled", [  ]), "BLADE_JOIN_REPORT", [  ],
       [ "false"; "true" ], "000101000100000000000000000000000000000000000000000000000000")
      ("OptimizeGates.joinSelectionEnabled", K16bFn ("Blade.OptimizeGates", "joinSelectionEnabled", [  ]), "BLADE_JOIN_SELECTION", [  ],
       [ "true"; "false" ], "000010111010000000000000000000000000000000000000000000000000")
      ("OptimizeGates.computeElideEnabled", K16bFn ("Blade.OptimizeGates", "computeElideEnabled", [  ]), "BLADE_COMPUTE_ELIDE", [  ],
       [ "true"; "false" ], "000010111010000000000000000000000000000000000000000000000000")
      ("OptimizeGates.gatherElideEnabled", K16bFn ("Blade.OptimizeGates", "gatherElideEnabled", [  ]), "BLADE_GATHER_ELIDE", [  ],
       [ "true"; "false" ], "000010111010000000000000000000000000000000000000000000000000")
      ("OptimizeGates.foldMapElideEnabled", K16bFn ("Blade.OptimizeGates", "foldMapElideEnabled", [  ]), "BLADE_FOLD_MAP_ELIDE", [  ],
       [ "true"; "false" ], "000010111010000000000000000000000000000000000000000000000000")
      ("OptimizeGates.siblingMapsEnabled", K16bFn ("Blade.OptimizeGates", "siblingMapsEnabled", [  ]), "BLADE_SIBLING_MAPS", [  ],
       [ "true"; "false" ], "000010111010000000000000000000000000000000000000000000000000")
      ("OptimizeGates.siblingMapsStreamedEnabled", K16bFn ("Blade.OptimizeGates", "siblingMapsStreamedEnabled", [  ]), "BLADE_SIBLING_MAPS", [  ],
       [ "true"; "false" ], "000000000000000000000000000000010000000000000000000000000000")
      ("OptimizeGates.callElideEnabled", K16bFn ("Blade.OptimizeGates", "callElideEnabled", [  ]), "BLADE_CALL_ELIDE", [  ],
       [ "true"; "false" ], "000010111010000000000000000000000000000000000000000000000000")
      ("OptimizeGates.recFrontEnabled", K16bFn ("Blade.OptimizeGates", "recFrontEnabled", [  ]), "BLADE_REC_FRONT", [  ],
       [ "true"; "false" ], "000010111010000000000000000000000000000000000000000000000000")
      ("OptimizeGates.recWindowEnabled", K16bFn ("Blade.OptimizeGates", "recWindowEnabled", [  ]), "BLADE_REC_WINDOW", [  ],
       [ "true"; "false" ], "000010111010000000000000000000000000000000000000000000000000")
      ("OptimizeGates.recReplayEnabled", K16bFn ("Blade.OptimizeGates", "recReplayEnabled", [  ]), "BLADE_REC_REPLAY", [  ],
       [ "true"; "false" ], "000010111010000000000000000000000000000000000000000000000000")
      ("OptimizeGates.foldStateEnabled", K16bFn ("Blade.OptimizeGates", "foldStateEnabled", [  ]), "BLADE_FOLD_STATE", [  ],
       [ "true"; "false" ], "000010111010000000000000000000000000000000000000000000000000")
      ("OptimizeGates.recFoldRingEnabled", K16bFn ("Blade.OptimizeGates", "recFoldRingEnabled", [  ]), "BLADE_REC_FOLD", [  ],
       [ "true"; "false" ], "000010111010000000000000000000000000000000000000000000000000")
      ("OptimizeGates.foldLanesSwitchedOff", K16bFn ("Blade.OptimizeGates", "foldLanesSwitchedOff", [  ]), "BLADE_FOLD_LANES", [  ],
       [ "false"; "true" ], "000010111010110000000000000000000000000000000000000000000000")
      ("OptimizeAssemblyDest.assemblyDestEnabled", K16bFn ("Blade.OptimizeAssemblyDest", "assemblyDestEnabled", [  ]), "BLADE_ASSEMBLY_DEST", [  ],
       [ "true"; "false" ], "000010111010000000000000000000000000000000000000000000000000")
      ("OptimizeDecompact.decompactFoldEnabled", K16bFn ("Blade.OptimizeDecompact", "decompactFoldEnabled", [  ]), "BLADE_DECOMPACT_FOLD", [  ],
       [ "true"; "false" ], "000010111010000000000000000000000000000000000000000000000000")
      ("OptimizeDecompact.decompactFoldBodyEnabled", K16bFn ("Blade.OptimizeDecompact", "decompactFoldBodyEnabled", [  ]), "BLADE_DECOMPACT_FOLD", [  ],
       [ "true"; "false" ], "000000000000000000000000000001100000000000000000000000000000")
      ("OptimizeInPlace.luCompanionEnabled", K16bFn ("Blade.OptimizeInPlace", "luCompanionEnabled", [  ]), "BLADE_LU_COMPANION", [  ],
       [ "true"; "false" ], "000010111010000000000000000000000000000000000000000000000000")
      ("OptimizeInPlace.sinkAliasEnabled", K16bFn ("Blade.OptimizeInPlace", "sinkAliasEnabled", [  ]), "BLADE_SINK_ALIAS", [  ],
       [ "true"; "false" ], "000010111010000000000000000000000000000000000000000000000000")
      ("OptimizeInPlace.groupViewEnabled", K16bFn ("Blade.OptimizeInPlace", "groupViewEnabled", [  ]), "BLADE_GROUP_VIEW", [  ],
       [ "true"; "false" ], "000010111010000000000000000000000000000000000000000000000000")
      ("OptimizeInPlace.groupRowMapEnabled", K16bFn ("Blade.OptimizeInPlace", "groupRowMapEnabled", [  ]), "BLADE_GROUP_ROWMAP", [  ],
       [ "true"; "false" ], "000010111010000000000000000000000000000000000000000000000000")
      ("OptimizeLateRewrites.blockFloatEnabled", K16bFn ("Blade.OptimizeLateRewrites", "blockFloatEnabled", [  ]), "BLADE_BLOCK_FLOAT", [  ],
       [ "true"; "false" ], "000010111010000000000000000000000000000000000000000000000000")
      ("OptimizeLateRewrites.deferredChainEnabled", K16bFn ("Blade.OptimizeLateRewrites", "deferredChainEnabled", [  ]), "BLADE_COMPUTE_ELIDE", [  ],
       [ "false"; "true" ], "000000000000000000000000000000000100000000000000000000000000")
      ("OptimizeLateRewrites.joinProducerEnabled", K16bFn ("Blade.OptimizeLateRewrites", "joinProducerEnabled", [  ]), "BLADE_JOIN_PRODUCER", [  ],
       [ "true"; "false" ], "000010111010000000000000000000000000000000000000000000000000")
      ("OptimizeRecompute.recomputeEnabled", K16bFn ("Blade.OptimizeRecompute", "recomputeEnabled", [  ]), "BLADE_RECOMPUTE", [  ],
       [ "true"; "false" ], "000010111010000000000000000000000000000000000000000000000000")
      ("OptimizeStreaming.streamGroupFoldEnabled", K16bFn ("Blade.OptimizeStreaming", "streamGroupFoldEnabled", [  ]), "BLADE_STREAM_GROUP_FOLD", [  ],
       [ "true"; "false" ], "000010111010000000000000000000000000000000000000000000000000")
      ("OptimizeStreaming.streamFoldFuseEnabled", K16bFn ("Blade.OptimizeStreaming", "streamFoldFuseEnabled", [  ]), "BLADE_STREAM_FOLD_FUSE", [  ],
       [ "true"; "false" ], "000010111010000000000000000000000000000000000000000000000000")
      ("OptimizeStreaming.streamMaskReplayEnabled", K16bFn ("Blade.OptimizeStreaming", "streamMaskReplayEnabled", [  ]), "BLADE_STREAM_MASK_REPLAY", [  ],
       [ "true"; "false" ], "000010111010000000000000000000000000000000000000000000000000")
      ("OptimizeStreaming.keyedProjectionEnabled", K16bFn ("Blade.OptimizeStreaming", "keyedProjectionEnabled", [  ]), "BLADE_KEYED_PROJECTION", [  ],
       [ "true"; "false" ], "000010111010000000000000000000000000000000000000000000000000")
      ("OptimizeStreaming.haloCacheEnabled", K16bFn ("Blade.OptimizeStreaming", "haloCacheEnabled", [  ]), "BLADE_HALO_CACHE", [  ],
       [ "true"; "false" ], "000010111010000000000000000000000000000000000000000000000000")
      ("OptimizeStreaming.haloCacheElementwiseEnabled", K16bFn ("Blade.OptimizeStreaming", "haloCacheElementwiseEnabled", [  ]), "BLADE_HALO_CACHE", [  ],
       [ "true"; "false" ], "000010111010000000000000000000000001000000000000000000000000")
      ("OptimizeStreaming.sinkStreamMode", K16bFn ("Blade.OptimizeStreaming", "sinkStreamMode", [  ]), "BLADE_SINK_STREAM", [  ],
       [ "SinkStreamCost"; "SinkStreamOff"; "SinkStreamAlways" ], "000010111010000000000000000000000000200000000000000000000000")
      ("OptimizeTranspose.transposeElideEnabled", K16bFn ("Blade.OptimizeTranspose", "transposeElideEnabled", [  ]), "BLADE_TRANSPOSE_ELIDE", [  ],
       [ "true"; "false" ], "000010111010000000000000000000000000000000000000000000000000")
      ("OptimizeGroupAgg.groupAggMode", K16bFn ("Blade.OptimizeGroupAgg", "groupAggMode", [  ]), "BLADE_GROUP_AGG", [  ],
       [ "GroupAggStrict"; "GroupAggOff"; "GroupAggLicensed" ], "000010111010000000000000000000000000000020000000000000000000")
      ("OptimizeMemberHoist.memberHoistMode", K16bFn ("Blade.OptimizeMemberHoist", "memberHoistMode", [  ]), "BLADE_MEMBER_HOIST", [  ],
       [ "MemberHoistAuto"; "MemberHoistOff"; "MemberHoistForce(1)"; "MemberHoistForce(2)"; "MemberHoistForce(3)" ], "000010111010000000000000000000000000000002340000000000000000")
      ("OptimizeJoinAgg.joinAggEnabled", K16bFn ("Blade.OptimizeJoinAgg", "joinAggEnabled", [  ]), "BLADE_JOIN_AGG", [  ],
       [ "true"; "false" ], "000010111010000000000000000000000000000000000000000000000000")
      ("OptimizeSort.sortFormEnabled", K16bFn ("Blade.OptimizeSort", "sortFormEnabled", [  ]), "BLADE_SORT_FORM", [  ],
       [ "true"; "false" ], "000010111010000000000000000000000000000000000000000000000000")
      ("OptimizeSort.sortTerminalEnabled", K16bFn ("Blade.OptimizeSort", "sortTerminalEnabled", [  ]), "BLADE_SORT_TERMINAL", [  ],
       [ "true"; "false" ], "000010111010000000000000000000000000000000000000000000000000")
      ("OptimizeStreamGroup.streamGroupAggEnabled", K16bFn ("Blade.OptimizeStreamGroup", "streamGroupAggEnabled", [  ]), "BLADE_STREAM_GROUP_AGG", [  ],
       [ "false"; "true" ], "000101000100000000000000000000000000000000000000000000000000")
      ("CodeGenExprSupport.ownedMoveEnabled", K16bFn ("Blade.CodeGenExprSupport", "ownedMoveEnabled", [  ]), "BLADE_OWNED_MOVE", [  ],
       [ "true"; "false" ], "000010111010000000000000000000000000000000000000000000000000")
      ("CodeGenExprSupport.foldRowSlotsPolicy", K16bFn ("Blade.CodeGenExprSupport", "foldRowSlotsPolicy", [  ]), "BLADE_FOLD_ROW_SLOTS", [  ],
       [ "RowSlotsAdmit"; "RowSlotsOff"; "RowSlotsPrefer" ], "000010111010000000000000000000000000000000000200000000000000")
      ("CodeGenExprSupport.gemmTileEnabled", K16bFn ("Blade.CodeGenExprSupport", "gemmTileEnabled", [  ]), "BLADE_GEMM_TILE", [  ],
       [ "true"; "false" ], "000010111010000000000000000000000000000000000000000000000000")
      ("CodeGenExprSupport.syrkTileEnabled", K16bFn ("Blade.CodeGenExprSupport", "syrkTileEnabled", [  ]), "BLADE_SYRK_TILE", [  ],
       [ "true"; "false" ], "000010111010000000000000000000000000000000000000000000000000")
      ("CodeGenExprSupport.antisymTileSchedule", K16bFn ("Blade.CodeGenExprSupport", "antisymTileSchedule", [  ]), "BLADE_ANTISYM_TILE", [  ],
       [ "AntiSeq6x8"; "AntiOff"; "AntiPaired4x4" ], "000010111010110000000000022000000000000000000000000000000000")
      ("CodeGenExprSupport.simplexTileEnabled", K16bFn ("Blade.CodeGenExprSupport", "simplexTileEnabled", [  ]), "BLADE_SIMPLEX_TILE", [  ],
       [ "true"; "false" ], "000010111010000000000000000000000000000000000000000000000000")
      ("CodeGenExprSupport.foldLanesMode", K16bFn ("Blade.CodeGenExprSupport", "foldLanesMode", [  ]), "BLADE_FOLD_LANES", [  ],
       [ "FoldLanesAuto"; "FoldLanesOff"; "FoldLanesFixed(4)"; "FoldLanesFixed(8)" ], "000010111010110023000000000000000000000000000000000000000000")
      ("CodeGenState.fpReproReason", K16bFn ("Blade.CodeGenState", "fpReproReason", [  ]), "BLADE_FP_REPRO", [  ],
       [ "\"BLADE_FP_REASSOC=0 -- this build keeps the serial association of every fold (the reorder licence in source is unchanged)\""; "\"BLADE_FP_REPRO=1 -- this build keeps the serial association of every fold (the reorder licence in source is unchanged)\"" ], "000101000100000000000000000000000000000000000000000000000000")
      ("CodeGenState.domainDiagonalEnabled", K16bFn ("Blade.CodeGenState", "domainDiagonalEnabled", [  ]), "BLADE_DOMAIN_DIAGONAL", [  ],
       [ "true"; "false" ], "000010111010000000000000000000000000000000000000000000000000")
      ("CodeGenState.fpReassocExplicitOptIn", K16bFn ("Blade.CodeGenState", "fpReassocExplicitOptIn", [  ]), "BLADE_FP_REASSOC", [  ],
       [ "false"; "true" ], "000101000100000000000000000000000000000000000000000000000000")
      ("CodeGenState.ompThreadsSuppressedReason", K16bFn ("Blade.CodeGenState", "ompThreadsSuppressedReason", [  ]), "BLADE_OMP_THREADS", [  ],
       [ "\"BLADE_OMP_THREADS= -- this build emits no thread-level OpenMP (the omp licence in source is unchanged; omp simd is unaffected)\""; "\"BLADE_OMP_THREADS=  -- this build emits no thread-level OpenMP (the omp licence in source is unchanged; omp simd is unaffected)\""; "\"BLADE_OMP_THREADS=1 -- this build emits no thread-level OpenMP (the omp licence in source is unchanged; omp simd is unaffected)\""; "\"BLADE_OMP_THREADS=0 -- this build emits no thread-level OpenMP (the omp licence in source is unchanged; omp simd is unaffected)\""; "\"BLADE_OMP_THREADS=on -- this build emits no thread-level OpenMP (the omp licence in source is unchanged; omp simd is unaffected)\""; "\"BLADE_OMP_THREADS=OFF -- this build emits no thread-level OpenMP (the omp licence in source is unchanged; omp simd is unaffected)\""; "\"BLADE_OMP_THREADS=Off -- this build emits no thread-level OpenMP (the omp licence in source is unchanged; omp simd is unaffected)\""; "\"BLADE_OMP_THREADS= off  -- this build emits no thread-level OpenMP (the omp licence in source is unchanged; omp simd is unaffected)\""; "\"BLADE_OMP_THREADS= true  -- this build emits no thread-level OpenMP (the omp licence in source is unchanged; omp simd is unaffected)\""; "\"BLADE_OMP_THREADS=False -- this build emits no thread-level OpenMP (the omp licence in source is unchanged; omp simd is unaffected)\""; "\"BLADE_OMP_THREADS=yes -- this build emits no thread-level OpenMP (the omp licence in source is unchanged; omp simd is unaffected)\""; "\"BLADE_OMP_THREADS=no -- this build emits no thread-level OpenMP (the omp licence in source is unchanged; omp simd is unaffected)\""; "\"BLADE_OMP_THREADS= NO  -- this build emits no thread-level OpenMP (the omp licence in source is unchanged; omp simd is unaffected)\""; "\"BLADE_OMP_THREADS=2 -- this build emits no thread-level OpenMP (the omp licence in source is unchanged; omp simd is unaffected)\""; "\"BLADE_OMP_THREADS=3 -- this build emits no thread-level OpenMP (the omp licence in source is unchanged; omp simd is unaffected)\""; "\"BLADE_OMP_THREADS=4 -- this build emits no thread-level OpenMP (the omp licence in source is unchanged; omp simd is unaffected)\""; "\"BLADE_OMP_THREADS=8 -- this build emits no thread-level OpenMP (the omp licence in source is unchanged; omp simd is unaffected)\""; "\"BLADE_OMP_THREADS=16 -- this build emits no thread-level OpenMP (the omp licence in source is unchanged; omp simd is unaffected)\""; "\"BLADE_OMP_THREADS=64 -- this build emits no thread-level OpenMP (the omp licence in source is unchanged; omp simd is unaffected)\""; "\"BLADE_OMP_THREADS=65 -- this build emits no thread-level OpenMP (the omp licence in source is unchanged; omp simd is unaffected)\""; "\"BLADE_OMP_THREADS=-1 -- this build emits no thread-level OpenMP (the omp licence in source is unchanged; omp simd is unaffected)\""; "\"BLADE_OMP_THREADS= 5  -- this build emits no thread-level OpenMP (the omp licence in source is unchanged; omp simd is unaffected)\""; "\"BLADE_OMP_THREADS=garbage -- this build emits no thread-level OpenMP (the omp licence in source is unchanged; omp simd is unaffected)\""; "\"BLADE_OMP_THREADS=lanes -- this build emits no thread-level OpenMP (the omp licence in source is unchanged; omp simd is unaffected)\""; "\"BLADE_OMP_THREADS= 4x4  -- this build emits no thread-level OpenMP (the omp licence in source is unchanged; omp simd is unaffected)\""; "\"BLADE_OMP_THREADS=paired -- this build emits no thread-level OpenMP (the omp licence in source is unchanged; omp simd is unaffected)\""; "\"BLADE_OMP_THREADS=6x8 -- this build emits no thread-level OpenMP (the omp licence in source is unchanged; omp simd is unaffected)\""; "\"BLADE_OMP_THREADS=strict -- this build emits no thread-level OpenMP (the omp licence in source is unchanged; omp simd is unaffected)\""; "\"BLADE_OMP_THREADS= TOP  -- this build emits no thread-level OpenMP (the omp licence in source is unchanged; omp simd is unaffected)\""; "\"BLADE_OMP_THREADS=top -- this build emits no thread-level OpenMP (the omp licence in source is unchanged; omp simd is unaffected)\""; "\"BLADE_OMP_THREADS=nostream -- this build emits no thread-level OpenMP (the omp licence in source is unchanged; omp simd is unaffected)\""; "\"BLADE_OMP_THREADS=streamed -- this build emits no thread-level OpenMP (the omp licence in source is unchanged; omp simd is unaffected)\""; "\"BLADE_OMP_THREADS=chain -- this build emits no thread-level OpenMP (the omp licence in source is unchanged; omp simd is unaffected)\""; "\"BLADE_OMP_THREADS=literal -- this build emits no thread-level OpenMP (the omp licence in source is unchanged; omp simd is unaffected)\""; "\"BLADE_OMP_THREADS=stencil -- this build emits no thread-level OpenMP (the omp licence in source is unchanged; omp simd is unaffected)\""; "\"BLADE_OMP_THREADS=always -- this build emits no thread-level OpenMP (the omp licence in source is unchanged; omp simd is unaffected)\""; "\"BLADE_OMP_THREADS=b4 -- this build emits no thread-level OpenMP (the omp licence in source is unchanged; omp simd is unaffected)\""; "\"BLADE_OMP_THREADS=gather -- this build emits no thread-level OpenMP (the omp licence in source is unchanged; omp simd is unaffected)\""; "\"BLADE_OMP_THREADS=unshared -- this build emits no thread-level OpenMP (the omp licence in source is unchanged; omp simd is unaffected)\""; "\"BLADE_OMP_THREADS=licensed -- this build emits no thread-level OpenMP (the omp licence in source is unchanged; omp simd is unaffected)\""; "\"BLADE_OMP_THREADS=linear -- this build emits no thread-level OpenMP (the omp licence in source is unchanged; omp simd is unaffected)\""; "\"BLADE_OMP_THREADS=bitmap -- this build emits no thread-level OpenMP (the omp licence in source is unchanged; omp simd is unaffected)\""; "\"BLADE_OMP_THREADS=hash -- this build emits no thread-level OpenMP (the omp licence in source is unchanged; omp simd is unaffected)\""; "\"BLADE_OMP_THREADS=auto -- this build emits no thread-level OpenMP (the omp licence in source is unchanged; omp simd is unaffected)\""; "\"BLADE_OMP_THREADS=prefer -- this build emits no thread-level OpenMP (the omp licence in source is unchanged; omp simd is unaffected)\""; "\"BLADE_OMP_THREADS=fast -- this build emits no thread-level OpenMP (the omp licence in source is unchanged; omp simd is unaffected)\""; "\"BLADE_OMP_THREADS=FAST -- this build emits no thread-level OpenMP (the omp licence in source is unchanged; omp simd is unaffected)\""; "\"BLADE_OMP_THREADS=body -- this build emits no thread-level OpenMP (the omp licence in source is unchanged; omp simd is unaffected)\""; "\"BLADE_OMP_THREADS=none -- this build emits no thread-level OpenMP (the omp licence in source is unchanged; omp simd is unaffected)\""; "\"BLADE_OMP_THREADS=native -- this build emits no thread-level OpenMP (the omp licence in source is unchanged; omp simd is unaffected)\""; "\"BLADE_OMP_THREADS=library -- this build emits no thread-level OpenMP (the omp licence in source is unchanged; omp simd is unaffected)\""; "\"BLADE_OMP_THREADS=mkl -- this build emits no thread-level OpenMP (the omp licence in source is unchanged; omp simd is unaffected)\""; "\"BLADE_OMP_THREADS=C:\\\\abs -- this build emits no thread-level OpenMP (the omp licence in source is unchanged; omp simd is unaffected)\""; "\"BLADE_OMP_THREADS=rel\\\\dir -- this build emits no thread-level OpenMP (the omp licence in source is unchanged; omp simd is unaffected)\""; "\"BLADE_OMP_THREADS=/abs -- this build emits no thread-level OpenMP (the omp licence in source is unchanged; omp simd is unaffected)\""; "\"BLADE_OMP_THREADS=fmf:off -- this build emits no thread-level OpenMP (the omp licence in source is unchanged; omp simd is unaffected)\""; "\"BLADE_OMP_THREADS=-fmf -- this build emits no thread-level OpenMP (the omp licence in source is unchanged; omp simd is unaffected)\""; "\"BLADE_OMP_THREADS=a, b;c -- this build emits no thread-level OpenMP (the omp licence in source is unchanged; omp simd is unaffected)\""; "\"BLADE_OMP_THREADS=root=C:\\\\k16spool,mem=1M,disk=2M -- this build emits no thread-level OpenMP (the omp licence in source is unchanged; omp simd is unaffected)\"" ], "00123456789abcdefghijklmnopqrstuvwxyzABCDEFGHIJKLMNOPQRSTUVW")
      ("CodeGenState.workspaceCensusEnabled", K16bFn ("Blade.CodeGenState", "workspaceCensusEnabled", [  ]), "BLADE_WORKSPACE_CENSUS", [  ],
       [ "false"; "true" ], "000101000100000000000000000000000000000000000000000000000000")
      ("CodeGenState.memcheckEnabled", K16bFn ("Blade.CodeGenState", "memcheckEnabled", [  ]), "BLADE_MEMCHECK", [  ],
       [ "false"; "true" ], "000101000100000000000000000000000000000000000000000000000000")
      ("CodeGenTiles.tileCacheEnabled", K16bFn ("Blade.CodeGenTiles", "tileCacheEnabled", [  ]), "BLADE_TILE_CACHE", [  ],
       [ "false"; "true" ], "000101000100000000000000000000000000000000000000000001010000")
      ("CodeGenTiles.verbose (inline)", K16bInline "tileCacheVerbose", "BLADE_TILE_CACHE_VERBOSE", [  ],
       [ "false"; "true" ], "000101000100000000000000000000000000000000000000000000000000")
      ("CodeGenPrivateSpool.knobPolicy", K16bFn ("Blade.CodeGenPrivateSpool", "knobPolicy", [  ]), "BLADE_PRIVATE_SPOOL", [  ],
       [ "Ok(None)"; "Error(\"`1` is not key=value\")"; "Error(\"`on` is not key=value\")"; "Error(\"`true` is not key=value\")"; "Error(\"`yes` is not key=value\")"; "Error(\"`no` is not key=value\")"; "Error(\"`NO` is not key=value\")"; "Error(\"`2` is not key=value\")"; "Error(\"`3` is not key=value\")"; "Error(\"`4` is not key=value\")"; "Error(\"`8` is not key=value\")"; "Error(\"`16` is not key=value\")"; "Error(\"`64` is not key=value\")"; "Error(\"`65` is not key=value\")"; "Error(\"`-1` is not key=value\")"; "Error(\"`5` is not key=value\")"; "Error(\"`garbage` is not key=value\")"; "Error(\"`lanes` is not key=value\")"; "Error(\"`4x4` is not key=value\")"; "Error(\"`paired` is not key=value\")"; "Error(\"`6x8` is not key=value\")"; "Error(\"`strict` is not key=value\")"; "Error(\"`TOP` is not key=value\")"; "Error(\"`top` is not key=value\")"; "Error(\"`nostream` is not key=value\")"; "Error(\"`streamed` is not key=value\")"; "Error(\"`chain` is not key=value\")"; "Error(\"`literal` is not key=value\")"; "Error(\"`stencil` is not key=value\")"; "Error(\"`always` is not key=value\")"; "Error(\"`b4` is not key=value\")"; "Error(\"`gather` is not key=value\")"; "Error(\"`unshared` is not key=value\")"; "Error(\"`licensed` is not key=value\")"; "Error(\"`linear` is not key=value\")"; "Error(\"`bitmap` is not key=value\")"; "Error(\"`hash` is not key=value\")"; "Error(\"`auto` is not key=value\")"; "Error(\"`prefer` is not key=value\")"; "Error(\"`fast` is not key=value\")"; "Error(\"`FAST` is not key=value\")"; "Error(\"`body` is not key=value\")"; "Error(\"`none` is not key=value\")"; "Error(\"`native` is not key=value\")"; "Error(\"`library` is not key=value\")"; "Error(\"`mkl` is not key=value\")"; "Error(\"`C:\\\\abs` is not key=value\")"; "Error(\"`rel\\\\dir` is not key=value\")"; "Error(\"`/abs` is not key=value\")"; "Error(\"`fmf:off` is not key=value\")"; "Error(\"`-fmf` is not key=value\")"; "Error(\"`a` is not key=value\")"; "Ok(Some({Root=\"C:\\\\k16spool\"; TrackedWorkspaceBytes=1048576; LogicalDiskBytes=2097152; BlockCells=0; ResidentBytes=1048576}))" ], "00010200030456789abcdefghijklmnopqrstuvwxyzABCDEFGHIJKLMNOPQ")
      ("CodeGenPrivateSpool.fpSupported", K16bFn ("Blade.CodeGenPrivateSpool", "fpSupported", [  ]), "BLADE_FP_CONTRACT", [ ("BLADE_FP_REPRO", Some "1") ],
       [ "false"; "true" ], "000000110000000000000000000000000000000000000000000000000000")
      ("EmitLlvm.factEnabled fmf", K16bFn ("Blade.EmitLlvm", "factEnabled", [ "fmf" ]), "BLADE_LLVM_FACTS", [  ],
       [ "true"; "false" ], "000010111000000000000000000000000000000000000000010000001100")
      ("EmitLlvm.factEnabled fold", K16bFn ("Blade.EmitLlvm", "factEnabled", [ "fold" ]), "BLADE_LLVM_FACTS", [  ],
       [ "true"; "false" ], "000010111000000000000000000000000000000000000000010000000000")
      ("EmitLlvm.contractLicensed", K16bFn ("Blade.EmitLlvm", "contractLicensed", [  ]), "BLADE_FP_CONTRACT", [  ],
       [ "true"; "false" ], "000010111111111111111111111111111111111111111100111111111111")
      ("EmitLlvm.brickKnob", K16bFn ("Blade.EmitLlvm", "brickKnob", [  ]), "BLADE_LLVM_BRICKS", [  ],
       [ "BrickAuto"; "BrickOff"; "BrickFixed(2)"; "BrickFixed(3)"; "BrickFixed(4)"; "BrickFixed(8)"; "BrickFixed(16)"; "BrickFixed(64)"; "BrickFixed(65)"; "BrickFixed(5)" ], "000010111000002345678090000000000000000000000000010000000000")
      ("EmitLlvm.dumpIr (inline)", K16bInline "llvmDumpIr", "BLADE_LLVM_DUMP_IR", [  ],
       [ "false"; "true" ], "000100000000000000000000000000000000000000000000000000000000")
      ("GradCommon.haloGatherEnabled", K16bFn ("Blade.GradCommon", "haloGatherEnabled", [  ]), "BLADE_AD_HALO_GATHER", [  ],
       [ "true"; "false" ], "000010111010110000000000000000000000000000000000000000000000")
      ("GradCommon.adFoldEnabled", K16bFn ("Blade.GradCommon", "adFoldEnabled", [  ]), "BLADE_AD_FOLD", [  ],
       [ "true"; "false" ], "000010111010000000000000000000000000000000000000000000000000")
      ("GradCommon.adGatherFuseEnabled", K16bFn ("Blade.GradCommon", "adGatherFuseEnabled", [  ]), "BLADE_AD_GATHER_FUSE", [  ],
       [ "true"; "false" ], "000010111010000000000000000000000000000000000000000000000000")
      ("GradCommon.adCheckpointMode", K16bFn ("Blade.GradCommon", "adCheckpointMode", [  ]), "BLADE_AD_CHECKPOINT", [  ],
       [ "AdCkUnset"; "AdCkAuto"; "AdCkOff"; "AdCkEvery(2)"; "AdCkEvery(3)"; "AdCkEvery(4)"; "AdCkEvery(8)"; "AdCkEvery(16)"; "AdCkEvery(64)"; "AdCkEvery(65)"; "AdCkEvery(5)" ], "0001212221222234567892a2222222222222222222221222222222222222")
      ("GradCommon.adReplayPruneMode", K16bFn ("Blade.GradCommon", "adReplayPruneMode", [  ]), "BLADE_AD_REPLAY_PRUNE", [  ],
       [ "ArpUnset"; "ArpOn"; "ArpOff" ], "000121222122222222222222222222222222222222222222222222222222")
      ("GradSweeps.contractFast (inline)", K16bInline "gradContractFast", "BLADE_FP_CONTRACT", [  ],
       [ "true"; "false" ], "000000110000000000000000000000000000000000000000000000000000")
      ("IRMono.fusionEnabled", K16bFn ("Blade.IRMono", "fusionEnabled", [  ]), "BLADE_FUSION", [  ],
       [ "true"; "false" ], "000010111010000000000000000000000000000000000000000000000000")
      ("IRMono.shapeSpecCap", K16bFn ("Blade.IRMono", "shapeSpecCap", [  ]), "BLADE_SHAPE_SPEC_CAP", [  ],
       [ "4"; "1"; "64"; "2"; "3"; "8"; "16"; "5" ], "000120000000003405622270000000000000000000000000000000000000")
      ("IRMono.shapeSpecDebug", K16bFn ("Blade.IRMono", "shapeSpecDebug", [  ]), "BLADE_DEBUG_SHAPE_SPEC", [  ],
       [ "false"; "true" ], "001101111111111111111111111111111111111111111111111111111111")
      ("Interp.CppFormat.printBitsRequested", K16bFn ("Blade.Interp.CppFormat", "printBitsRequested", [  ]), "BLADE_PRINT_BITS", [  ],
       [ "false"; "true" ], "001101011111111111111111111111111111111111111111111111111111")
      ("LinAlgPatterns.blasFlavor", K16bFn ("Blade.LinAlgPatterns", "blasFlavor", [  ]), "BLADE_BLAS_FLAVOR", [  ],
       [ "FlavorOpenBlas"; "FlavorGeneric"; "FlavorMkl" ], "001111111111111111111111111111111111111111111111111121111111")
      ("LinAlgPatterns.blasPreference", K16bFn ("Blade.LinAlgPatterns", "blasPreference", [  ]), "BLADE_BLAS_PREFER", [  ],
       [ "{Prefer=PreferNative; Setting=\"auto\"; Source=\"default\"; Detail=\"the library is not identified as MKL: native kernels preferred where eligible\"}"; "{Prefer=PreferNative; Setting=\"auto\"; Source=\"env BLADE_BLAS_PREFER\"; Detail=\"the library is not identified as MKL: native kernels preferred where eligible\"}"; "{Prefer=PreferNative; Setting=\"auto\"; Source=\"env BLADE_BLAS_PREFER\"; Detail=\"unrecognized value '1' read as auto; the library is not identified as MKL: native kernels preferred where eligible\"}"; "{Prefer=PreferNative; Setting=\"auto\"; Source=\"env BLADE_BLAS_PREFER\"; Detail=\"unrecognized value '0' read as auto; the library is not identified as MKL: native kernels preferred where eligible\"}"; "{Prefer=PreferNative; Setting=\"auto\"; Source=\"env BLADE_BLAS_PREFER\"; Detail=\"unrecognized value 'on' read as auto; the library is not identified as MKL: native kernels preferred where eligible\"}"; "{Prefer=PreferNative; Setting=\"auto\"; Source=\"env BLADE_BLAS_PREFER\"; Detail=\"unrecognized value 'off' read as auto; the library is not identified as MKL: native kernels preferred where eligible\"}"; "{Prefer=PreferNative; Setting=\"auto\"; Source=\"env BLADE_BLAS_PREFER\"; Detail=\"unrecognized value 'true' read as auto; the library is not identified as MKL: native kernels preferred where eligible\"}"; "{Prefer=PreferNative; Setting=\"auto\"; Source=\"env BLADE_BLAS_PREFER\"; Detail=\"unrecognized value 'false' read as auto; the library is not identified as MKL: native kernels preferred where eligible\"}"; "{Prefer=PreferNative; Setting=\"auto\"; Source=\"env BLADE_BLAS_PREFER\"; Detail=\"unrecognized value 'yes' read as auto; the library is not identified as MKL: native kernels preferred where eligible\"}"; "{Prefer=PreferNative; Setting=\"auto\"; Source=\"env BLADE_BLAS_PREFER\"; Detail=\"unrecognized value 'no' read as auto; the library is not identified as MKL: native kernels preferred where eligible\"}"; "{Prefer=PreferNative; Setting=\"auto\"; Source=\"env BLADE_BLAS_PREFER\"; Detail=\"unrecognized value '2' read as auto; the library is not identified as MKL: native kernels preferred where eligible\"}"; "{Prefer=PreferNative; Setting=\"auto\"; Source=\"env BLADE_BLAS_PREFER\"; Detail=\"unrecognized value '3' read as auto; the library is not identified as MKL: native kernels preferred where eligible\"}"; "{Prefer=PreferNative; Setting=\"auto\"; Source=\"env BLADE_BLAS_PREFER\"; Detail=\"unrecognized value '4' read as auto; the library is not identified as MKL: native kernels preferred where eligible\"}"; "{Prefer=PreferNative; Setting=\"auto\"; Source=\"env BLADE_BLAS_PREFER\"; Detail=\"unrecognized value '8' read as auto; the library is not identified as MKL: native kernels preferred where eligible\"}"; "{Prefer=PreferNative; Setting=\"auto\"; Source=\"env BLADE_BLAS_PREFER\"; Detail=\"unrecognized value '16' read as auto; the library is not identified as MKL: native kernels preferred where eligible\"}"; "{Prefer=PreferNative; Setting=\"auto\"; Source=\"env BLADE_BLAS_PREFER\"; Detail=\"unrecognized value '64' read as auto; the library is not identified as MKL: native kernels preferred where eligible\"}"; "{Prefer=PreferNative; Setting=\"auto\"; Source=\"env BLADE_BLAS_PREFER\"; Detail=\"unrecognized value '65' read as auto; the library is not identified as MKL: native kernels preferred where eligible\"}"; "{Prefer=PreferNative; Setting=\"auto\"; Source=\"env BLADE_BLAS_PREFER\"; Detail=\"unrecognized value '-1' read as auto; the library is not identified as MKL: native kernels preferred where eligible\"}"; "{Prefer=PreferNative; Setting=\"auto\"; Source=\"env BLADE_BLAS_PREFER\"; Detail=\"unrecognized value '5' read as auto; the library is not identified as MKL: native kernels preferred where eligible\"}"; "{Prefer=PreferNative; Setting=\"auto\"; Source=\"env BLADE_BLAS_PREFER\"; Detail=\"unrecognized value 'garbage' read as auto; the library is not identified as MKL: native kernels preferred where eligible\"}"; "{Prefer=PreferNative; Setting=\"auto\"; Source=\"env BLADE_BLAS_PREFER\"; Detail=\"unrecognized value 'lanes' read as auto; the library is not identified as MKL: native kernels preferred where eligible\"}"; "{Prefer=PreferNative; Setting=\"auto\"; Source=\"env BLADE_BLAS_PREFER\"; Detail=\"unrecognized value '4x4' read as auto; the library is not identified as MKL: native kernels preferred where eligible\"}"; "{Prefer=PreferNative; Setting=\"auto\"; Source=\"env BLADE_BLAS_PREFER\"; Detail=\"unrecognized value 'paired' read as auto; the library is not identified as MKL: native kernels preferred where eligible\"}"; "{Prefer=PreferNative; Setting=\"auto\"; Source=\"env BLADE_BLAS_PREFER\"; Detail=\"unrecognized value '6x8' read as auto; the library is not identified as MKL: native kernels preferred where eligible\"}"; "{Prefer=PreferNative; Setting=\"auto\"; Source=\"env BLADE_BLAS_PREFER\"; Detail=\"unrecognized value 'strict' read as auto; the library is not identified as MKL: native kernels preferred where eligible\"}"; "{Prefer=PreferNative; Setting=\"auto\"; Source=\"env BLADE_BLAS_PREFER\"; Detail=\"unrecognized value 'top' read as auto; the library is not identified as MKL: native kernels preferred where eligible\"}"; "{Prefer=PreferNative; Setting=\"auto\"; Source=\"env BLADE_BLAS_PREFER\"; Detail=\"unrecognized value 'nostream' read as auto; the library is not identified as MKL: native kernels preferred where eligible\"}"; "{Prefer=PreferNative; Setting=\"auto\"; Source=\"env BLADE_BLAS_PREFER\"; Detail=\"unrecognized value 'streamed' read as auto; the library is not identified as MKL: native kernels preferred where eligible\"}"; "{Prefer=PreferNative; Setting=\"auto\"; Source=\"env BLADE_BLAS_PREFER\"; Detail=\"unrecognized value 'chain' read as auto; the library is not identified as MKL: native kernels preferred where eligible\"}"; "{Prefer=PreferNative; Setting=\"auto\"; Source=\"env BLADE_BLAS_PREFER\"; Detail=\"unrecognized value 'literal' read as auto; the library is not identified as MKL: native kernels preferred where eligible\"}"; "{Prefer=PreferNative; Setting=\"auto\"; Source=\"env BLADE_BLAS_PREFER\"; Detail=\"unrecognized value 'stencil' read as auto; the library is not identified as MKL: native kernels preferred where eligible\"}"; "{Prefer=PreferNative; Setting=\"auto\"; Source=\"env BLADE_BLAS_PREFER\"; Detail=\"unrecognized value 'always' read as auto; the library is not identified as MKL: native kernels preferred where eligible\"}"; "{Prefer=PreferNative; Setting=\"auto\"; Source=\"env BLADE_BLAS_PREFER\"; Detail=\"unrecognized value 'b4' read as auto; the library is not identified as MKL: native kernels preferred where eligible\"}"; "{Prefer=PreferNative; Setting=\"auto\"; Source=\"env BLADE_BLAS_PREFER\"; Detail=\"unrecognized value 'gather' read as auto; the library is not identified as MKL: native kernels preferred where eligible\"}"; "{Prefer=PreferNative; Setting=\"auto\"; Source=\"env BLADE_BLAS_PREFER\"; Detail=\"unrecognized value 'unshared' read as auto; the library is not identified as MKL: native kernels preferred where eligible\"}"; "{Prefer=PreferNative; Setting=\"auto\"; Source=\"env BLADE_BLAS_PREFER\"; Detail=\"unrecognized value 'licensed' read as auto; the library is not identified as MKL: native kernels preferred where eligible\"}"; "{Prefer=PreferNative; Setting=\"auto\"; Source=\"env BLADE_BLAS_PREFER\"; Detail=\"unrecognized value 'linear' read as auto; the library is not identified as MKL: native kernels preferred where eligible\"}"; "{Prefer=PreferNative; Setting=\"auto\"; Source=\"env BLADE_BLAS_PREFER\"; Detail=\"unrecognized value 'bitmap' read as auto; the library is not identified as MKL: native kernels preferred where eligible\"}"; "{Prefer=PreferNative; Setting=\"auto\"; Source=\"env BLADE_BLAS_PREFER\"; Detail=\"unrecognized value 'hash' read as auto; the library is not identified as MKL: native kernels preferred where eligible\"}"; "{Prefer=PreferNative; Setting=\"auto\"; Source=\"env BLADE_BLAS_PREFER\"; Detail=\"unrecognized value 'prefer' read as auto; the library is not identified as MKL: native kernels preferred where eligible\"}"; "{Prefer=PreferNative; Setting=\"auto\"; Source=\"env BLADE_BLAS_PREFER\"; Detail=\"unrecognized value 'fast' read as auto; the library is not identified as MKL: native kernels preferred where eligible\"}"; "{Prefer=PreferNative; Setting=\"auto\"; Source=\"env BLADE_BLAS_PREFER\"; Detail=\"unrecognized value 'body' read as auto; the library is not identified as MKL: native kernels preferred where eligible\"}"; "{Prefer=PreferNative; Setting=\"auto\"; Source=\"env BLADE_BLAS_PREFER\"; Detail=\"unrecognized value 'none' read as auto; the library is not identified as MKL: native kernels preferred where eligible\"}"; "{Prefer=PreferNative; Setting=\"native\"; Source=\"env BLADE_BLAS_PREFER\"; Detail=\"\"}"; "{Prefer=PreferLibrary; Setting=\"library\"; Source=\"env BLADE_BLAS_PREFER\"; Detail=\"\"}"; "{Prefer=PreferNative; Setting=\"auto\"; Source=\"env BLADE_BLAS_PREFER\"; Detail=\"unrecognized value 'mkl' read as auto; the library is not identified as MKL: native kernels preferred where eligible\"}"; "{Prefer=PreferNative; Setting=\"auto\"; Source=\"env BLADE_BLAS_PREFER\"; Detail=\"unrecognized value 'c:\\\\abs' read as auto; the library is not identified as MKL: native kernels preferred where eligible\"}"; "{Prefer=PreferNative; Setting=\"auto\"; Source=\"env BLADE_BLAS_PREFER\"; Detail=\"unrecognized value 'rel\\\\dir' read as auto; the library is not identified as MKL: native kernels preferred where eligible\"}"; "{Prefer=PreferNative; Setting=\"auto\"; Source=\"env BLADE_BLAS_PREFER\"; Detail=\"unrecognized value '/abs' read as auto; the library is not identified as MKL: native kernels preferred where eligible\"}"; "{Prefer=PreferNative; Setting=\"auto\"; Source=\"env BLADE_BLAS_PREFER\"; Detail=\"unrecognized value 'fmf:off' read as auto; the library is not identified as MKL: native kernels preferred where eligible\"}"; "{Prefer=PreferNative; Setting=\"auto\"; Source=\"env BLADE_BLAS_PREFER\"; Detail=\"unrecognized value '-fmf' read as auto; the library is not identified as MKL: native kernels preferred where eligible\"}"; "{Prefer=PreferNative; Setting=\"auto\"; Source=\"env BLADE_BLAS_PREFER\"; Detail=\"unrecognized value 'a, b;c' read as auto; the library is not identified as MKL: native kernels preferred where eligible\"}"; "{Prefer=PreferNative; Setting=\"auto\"; Source=\"env BLADE_BLAS_PREFER\"; Detail=\"unrecognized value 'root=c:\\\\k16spool,mem=1m,disk=2m' read as auto; the library is not identified as MKL: native kernels preferred where eligible\"}" ], "00123455567899abcdefghijklmnoppqrstuvwxyzABC1DEEFGHIJKLMNOPQ")
      ("LinAlgPatterns.resolveBlasTier", K16bFn ("Blade.LinAlgPatterns", "resolveBlasTier", [  ]), "BLADE_BLAS", [  ],
       [ "TierOff"; "TierSystem" ], "000101000100000000000000000000000000000000000000000000000000")
      ("LinAlgPatterns.resolveBlasTier link", K16bFn ("Blade.LinAlgPatterns", "resolveBlasTier", [  ]), "BLADE_BLAS_LINK", [  ],
       [ "TierOff"; "TierExplicit" ], "001111111111111111111111111111111111111111111111111111111111")
      ("LinAlgPatterns.resolveBlasTier openblas", K16bFn ("Blade.LinAlgPatterns", "resolveBlasTier", [  ]), "OPENBLAS_DIR", [  ],
       [ "TierOff"; "TierOpenBlasDir" ], "001111111111111111111111111111111111111111111111111111111111")
      ("LinAlgPatterns.lapackAvailable", K16bFn ("Blade.LinAlgPatterns", "lapackAvailable", [  ]), "BLADE_LAPACK_LINK", [ ("BLADE_BLAS_LINK", Some "-lx") ],
       [ "false"; "true" ], "001111111111111111111111111111111111111111111111111111111111")
      ("LinAlgPatterns.cublasAvailable", K16bFn ("Blade.LinAlgPatterns", "cublasAvailable", [  ]), "BLADE_CUBLAS", [  ],
       [ "false"; "true" ], "000101000100000000000000000000000000000000000000000000000000")
      ("LinAlgPatterns.blasCompileLink", K16bInline "blasCompileLink", "BLADE_BLAS_INCLUDE", [ ("BLADE_BLAS_LINK", Some " -lx ") ],
       [ "( -DBLADE_HAS_BLAS |  -lx)"; "( -DBLADE_HAS_BLAS -I\"1\" |  -lx)"; "( -DBLADE_HAS_BLAS -I\"0\" |  -lx)"; "( -DBLADE_HAS_BLAS -I\"on\" |  -lx)"; "( -DBLADE_HAS_BLAS -I\"OFF\" |  -lx)"; "( -DBLADE_HAS_BLAS -I\"Off\" |  -lx)"; "( -DBLADE_HAS_BLAS -I\"off\" |  -lx)"; "( -DBLADE_HAS_BLAS -I\"true\" |  -lx)"; "( -DBLADE_HAS_BLAS -I\"False\" |  -lx)"; "( -DBLADE_HAS_BLAS -I\"yes\" |  -lx)"; "( -DBLADE_HAS_BLAS -I\"no\" |  -lx)"; "( -DBLADE_HAS_BLAS -I\"NO\" |  -lx)"; "( -DBLADE_HAS_BLAS -I\"2\" |  -lx)"; "( -DBLADE_HAS_BLAS -I\"3\" |  -lx)"; "( -DBLADE_HAS_BLAS -I\"4\" |  -lx)"; "( -DBLADE_HAS_BLAS -I\"8\" |  -lx)"; "( -DBLADE_HAS_BLAS -I\"16\" |  -lx)"; "( -DBLADE_HAS_BLAS -I\"64\" |  -lx)"; "( -DBLADE_HAS_BLAS -I\"65\" |  -lx)"; "( -DBLADE_HAS_BLAS -I\"-1\" |  -lx)"; "( -DBLADE_HAS_BLAS -I\"5\" |  -lx)"; "( -DBLADE_HAS_BLAS -I\"garbage\" |  -lx)"; "( -DBLADE_HAS_BLAS -I\"lanes\" |  -lx)"; "( -DBLADE_HAS_BLAS -I\"4x4\" |  -lx)"; "( -DBLADE_HAS_BLAS -I\"paired\" |  -lx)"; "( -DBLADE_HAS_BLAS -I\"6x8\" |  -lx)"; "( -DBLADE_HAS_BLAS -I\"strict\" |  -lx)"; "( -DBLADE_HAS_BLAS -I\"TOP\" |  -lx)"; "( -DBLADE_HAS_BLAS -I\"top\" |  -lx)"; "( -DBLADE_HAS_BLAS -I\"nostream\" |  -lx)"; "( -DBLADE_HAS_BLAS -I\"streamed\" |  -lx)"; "( -DBLADE_HAS_BLAS -I\"chain\" |  -lx)"; "( -DBLADE_HAS_BLAS -I\"literal\" |  -lx)"; "( -DBLADE_HAS_BLAS -I\"stencil\" |  -lx)"; "( -DBLADE_HAS_BLAS -I\"always\" |  -lx)"; "( -DBLADE_HAS_BLAS -I\"b4\" |  -lx)"; "( -DBLADE_HAS_BLAS -I\"gather\" |  -lx)"; "( -DBLADE_HAS_BLAS -I\"unshared\" |  -lx)"; "( -DBLADE_HAS_BLAS -I\"licensed\" |  -lx)"; "( -DBLADE_HAS_BLAS -I\"linear\" |  -lx)"; "( -DBLADE_HAS_BLAS -I\"bitmap\" |  -lx)"; "( -DBLADE_HAS_BLAS -I\"hash\" |  -lx)"; "( -DBLADE_HAS_BLAS -I\"auto\" |  -lx)"; "( -DBLADE_HAS_BLAS -I\"prefer\" |  -lx)"; "( -DBLADE_HAS_BLAS -I\"fast\" |  -lx)"; "( -DBLADE_HAS_BLAS -I\"FAST\" |  -lx)"; "( -DBLADE_HAS_BLAS -I\"body\" |  -lx)"; "( -DBLADE_HAS_BLAS -I\"none\" |  -lx)"; "( -DBLADE_HAS_BLAS -I\"native\" |  -lx)"; "( -DBLADE_HAS_BLAS -I\"library\" |  -lx)"; "( -DBLADE_HAS_BLAS -I\"mkl\" |  -lx)"; "( -DBLADE_HAS_BLAS -I\"C:\\abs\" |  -lx)"; "( -DBLADE_HAS_BLAS -I\"rel\\dir\" |  -lx)"; "( -DBLADE_HAS_BLAS -I\"/abs\" |  -lx)"; "( -DBLADE_HAS_BLAS -I\"fmf:off\" |  -lx)"; "( -DBLADE_HAS_BLAS -I\"-fmf\" |  -lx)"; "( -DBLADE_HAS_BLAS -I\"a, b\" -I\"c\" |  -lx)"; "( -DBLADE_HAS_BLAS -I\"root=C:\\k16spool,mem=1M,disk=2M\" |  -lx)" ], "000123456789abcdefghijklmnopqrstuvwxyzABCDEFGHIJKLMNOPQRSTUV")
      ("LinAlgPatterns.lapackCompileLink", K16bInline "lapackCompileLink", "BLADE_LAPACK_INCLUDE", [ ("BLADE_BLAS_LINK", Some "-lx"); ("BLADE_LAPACK_LINK", Some " -ly ") ],
       [ "( -DBLADE_HAS_BLAS -DBLADE_HAS_LAPACK |  -lx -ly)"; "( -DBLADE_HAS_BLAS -DBLADE_HAS_LAPACK -I\"1\" |  -lx -ly)"; "( -DBLADE_HAS_BLAS -DBLADE_HAS_LAPACK -I\"0\" |  -lx -ly)"; "( -DBLADE_HAS_BLAS -DBLADE_HAS_LAPACK -I\"on\" |  -lx -ly)"; "( -DBLADE_HAS_BLAS -DBLADE_HAS_LAPACK -I\"OFF\" |  -lx -ly)"; "( -DBLADE_HAS_BLAS -DBLADE_HAS_LAPACK -I\"Off\" |  -lx -ly)"; "( -DBLADE_HAS_BLAS -DBLADE_HAS_LAPACK -I\"off\" |  -lx -ly)"; "( -DBLADE_HAS_BLAS -DBLADE_HAS_LAPACK -I\"true\" |  -lx -ly)"; "( -DBLADE_HAS_BLAS -DBLADE_HAS_LAPACK -I\"False\" |  -lx -ly)"; "( -DBLADE_HAS_BLAS -DBLADE_HAS_LAPACK -I\"yes\" |  -lx -ly)"; "( -DBLADE_HAS_BLAS -DBLADE_HAS_LAPACK -I\"no\" |  -lx -ly)"; "( -DBLADE_HAS_BLAS -DBLADE_HAS_LAPACK -I\"NO\" |  -lx -ly)"; "( -DBLADE_HAS_BLAS -DBLADE_HAS_LAPACK -I\"2\" |  -lx -ly)"; "( -DBLADE_HAS_BLAS -DBLADE_HAS_LAPACK -I\"3\" |  -lx -ly)"; "( -DBLADE_HAS_BLAS -DBLADE_HAS_LAPACK -I\"4\" |  -lx -ly)"; "( -DBLADE_HAS_BLAS -DBLADE_HAS_LAPACK -I\"8\" |  -lx -ly)"; "( -DBLADE_HAS_BLAS -DBLADE_HAS_LAPACK -I\"16\" |  -lx -ly)"; "( -DBLADE_HAS_BLAS -DBLADE_HAS_LAPACK -I\"64\" |  -lx -ly)"; "( -DBLADE_HAS_BLAS -DBLADE_HAS_LAPACK -I\"65\" |  -lx -ly)"; "( -DBLADE_HAS_BLAS -DBLADE_HAS_LAPACK -I\"-1\" |  -lx -ly)"; "( -DBLADE_HAS_BLAS -DBLADE_HAS_LAPACK -I\"5\" |  -lx -ly)"; "( -DBLADE_HAS_BLAS -DBLADE_HAS_LAPACK -I\"garbage\" |  -lx -ly)"; "( -DBLADE_HAS_BLAS -DBLADE_HAS_LAPACK -I\"lanes\" |  -lx -ly)"; "( -DBLADE_HAS_BLAS -DBLADE_HAS_LAPACK -I\"4x4\" |  -lx -ly)"; "( -DBLADE_HAS_BLAS -DBLADE_HAS_LAPACK -I\"paired\" |  -lx -ly)"; "( -DBLADE_HAS_BLAS -DBLADE_HAS_LAPACK -I\"6x8\" |  -lx -ly)"; "( -DBLADE_HAS_BLAS -DBLADE_HAS_LAPACK -I\"strict\" |  -lx -ly)"; "( -DBLADE_HAS_BLAS -DBLADE_HAS_LAPACK -I\"TOP\" |  -lx -ly)"; "( -DBLADE_HAS_BLAS -DBLADE_HAS_LAPACK -I\"top\" |  -lx -ly)"; "( -DBLADE_HAS_BLAS -DBLADE_HAS_LAPACK -I\"nostream\" |  -lx -ly)"; "( -DBLADE_HAS_BLAS -DBLADE_HAS_LAPACK -I\"streamed\" |  -lx -ly)"; "( -DBLADE_HAS_BLAS -DBLADE_HAS_LAPACK -I\"chain\" |  -lx -ly)"; "( -DBLADE_HAS_BLAS -DBLADE_HAS_LAPACK -I\"literal\" |  -lx -ly)"; "( -DBLADE_HAS_BLAS -DBLADE_HAS_LAPACK -I\"stencil\" |  -lx -ly)"; "( -DBLADE_HAS_BLAS -DBLADE_HAS_LAPACK -I\"always\" |  -lx -ly)"; "( -DBLADE_HAS_BLAS -DBLADE_HAS_LAPACK -I\"b4\" |  -lx -ly)"; "( -DBLADE_HAS_BLAS -DBLADE_HAS_LAPACK -I\"gather\" |  -lx -ly)"; "( -DBLADE_HAS_BLAS -DBLADE_HAS_LAPACK -I\"unshared\" |  -lx -ly)"; "( -DBLADE_HAS_BLAS -DBLADE_HAS_LAPACK -I\"licensed\" |  -lx -ly)"; "( -DBLADE_HAS_BLAS -DBLADE_HAS_LAPACK -I\"linear\" |  -lx -ly)"; "( -DBLADE_HAS_BLAS -DBLADE_HAS_LAPACK -I\"bitmap\" |  -lx -ly)"; "( -DBLADE_HAS_BLAS -DBLADE_HAS_LAPACK -I\"hash\" |  -lx -ly)"; "( -DBLADE_HAS_BLAS -DBLADE_HAS_LAPACK -I\"auto\" |  -lx -ly)"; "( -DBLADE_HAS_BLAS -DBLADE_HAS_LAPACK -I\"prefer\" |  -lx -ly)"; "( -DBLADE_HAS_BLAS -DBLADE_HAS_LAPACK -I\"fast\" |  -lx -ly)"; "( -DBLADE_HAS_BLAS -DBLADE_HAS_LAPACK -I\"FAST\" |  -lx -ly)"; "( -DBLADE_HAS_BLAS -DBLADE_HAS_LAPACK -I\"body\" |  -lx -ly)"; "( -DBLADE_HAS_BLAS -DBLADE_HAS_LAPACK -I\"none\" |  -lx -ly)"; "( -DBLADE_HAS_BLAS -DBLADE_HAS_LAPACK -I\"native\" |  -lx -ly)"; "( -DBLADE_HAS_BLAS -DBLADE_HAS_LAPACK -I\"library\" |  -lx -ly)"; "( -DBLADE_HAS_BLAS -DBLADE_HAS_LAPACK -I\"mkl\" |  -lx -ly)"; "( -DBLADE_HAS_BLAS -DBLADE_HAS_LAPACK -I\"C:\\abs\" |  -lx -ly)"; "( -DBLADE_HAS_BLAS -DBLADE_HAS_LAPACK -I\"rel\\dir\" |  -lx -ly)"; "( -DBLADE_HAS_BLAS -DBLADE_HAS_LAPACK -I\"/abs\" |  -lx -ly)"; "( -DBLADE_HAS_BLAS -DBLADE_HAS_LAPACK -I\"fmf:off\" |  -lx -ly)"; "( -DBLADE_HAS_BLAS -DBLADE_HAS_LAPACK -I\"-fmf\" |  -lx -ly)"; "( -DBLADE_HAS_BLAS -DBLADE_HAS_LAPACK -I\"a, b\" -I\"c\" |  -lx -ly)"; "( -DBLADE_HAS_BLAS -DBLADE_HAS_LAPACK -I\"root=C:\\k16spool,mem=1M,disk=2M\" |  -lx -ly)" ], "000123456789abcdefghijklmnopqrstuvwxyzABCDEFGHIJKLMNOPQRSTUV")
      ("Lowering.phaseTimingEnabled", K16bFn ("Blade.Lowering", "phaseTimingEnabled", [  ]), "BLADE_PHASE_TIMING", [  ],
       [ "false"; "true" ], "000101000100000000000000000000000000000000000000000000000000")
      ("OrbitFold.orbitFoldEnabled", K16bFn ("Blade.OrbitFold", "orbitFoldEnabled", [  ]), "BLADE_ORBIT_FOLD", [  ],
       [ "true"; "false" ], "000010111010000000000000000000000000000000000000000000000000")
      ("OrbitFold.orbitScatterEnabled", K16bFn ("Blade.OrbitFold", "orbitScatterEnabled", [  ]), "BLADE_ORBIT_SCATTER", [  ],
       [ "true"; "false" ], "000010111010000000000000000000000000000000000000000000000000")
      ("OrbitFold.orbitPullEnabled", K16bFn ("Blade.OrbitFold", "orbitPullEnabled", [  ]), "BLADE_ORBIT_PULL", [  ],
       [ "true"; "false" ], "000010111010000000000000000000000000000000000000000000000000")
      ("OrbitFold.orbitActionsMode", K16bFn ("Blade.OrbitFold", "orbitActionsMode", [  ]), "BLADE_ORBIT_ACTIONS", [  ],
       [ "ActionsOn"; "ActionsOff"; "ActionsStrict" ], "000010111010000000000000000020000000000000000000000000000000")
      ("PerfCounters.refresh", K16bInline "perfCounters", "BLADE_PERF_COUNTERS", [  ],
       [ "false"; "true" ], "000101000100000000000000000000000000000000000000000000000000")
      ("PrintSelection.names", K16bFn ("Blade.PrintSelection", "names", [  ]), "BLADE_PRINT", [  ],
       [ "None"; "Some(set[\"1\"])"; "Some(set[\"0\"])"; "Some(set[\"on\"])"; "Some(set[\"OFF\"])"; "Some(set[\"Off\"])"; "Some(set[\"off\"])"; "Some(set[\"true\"])"; "Some(set[\"False\"])"; "Some(set[\"yes\"])"; "Some(set[\"no\"])"; "Some(set[\"NO\"])"; "Some(set[\"2\"])"; "Some(set[\"3\"])"; "Some(set[\"4\"])"; "Some(set[\"8\"])"; "Some(set[\"16\"])"; "Some(set[\"64\"])"; "Some(set[\"65\"])"; "Some(set[\"-1\"])"; "Some(set[\"5\"])"; "Some(set[\"garbage\"])"; "Some(set[\"lanes\"])"; "Some(set[\"4x4\"])"; "Some(set[\"paired\"])"; "Some(set[\"6x8\"])"; "Some(set[\"strict\"])"; "Some(set[\"TOP\"])"; "Some(set[\"top\"])"; "Some(set[\"nostream\"])"; "Some(set[\"streamed\"])"; "Some(set[\"chain\"])"; "Some(set[\"literal\"])"; "Some(set[\"stencil\"])"; "Some(set[\"always\"])"; "Some(set[\"b4\"])"; "Some(set[\"gather\"])"; "Some(set[\"unshared\"])"; "Some(set[\"licensed\"])"; "Some(set[\"linear\"])"; "Some(set[\"bitmap\"])"; "Some(set[\"hash\"])"; "Some(set[\"auto\"])"; "Some(set[\"prefer\"])"; "Some(set[\"fast\"])"; "Some(set[\"FAST\"])"; "Some(set[\"body\"])"; "Some(set[\"none\"])"; "Some(set[\"native\"])"; "Some(set[\"library\"])"; "Some(set[\"mkl\"])"; "Some(set[\"C:\\\\abs\"])"; "Some(set[\"rel\\\\dir\"])"; "Some(set[\"/abs\"])"; "Some(set[\"fmf:off\"])"; "Some(set[\"-fmf\"])"; "Some(set[\"a\"; \"b\"; \"c\"])"; "Some(set[\"disk=2M\"; \"mem=1M\"; \"root=C:\\\\k16spool\"])" ], "000123456789abcdefghijklmnopqrstuvwxyzABCDEFGHIJKLMNOPQRSTUV")
      ("Display.GrRender.resolveGrEnv", K16bFn ("Blade.Display.GrRender", "resolveGrEnv", [  ]), "GRDIR", [  ],
       [ "Error(\"GR unavailable: GRDIR not set\")"; "Error(\"GR unavailable: GRDIR bin missing (1\\\\bin does not exist)\")"; "Error(\"GR unavailable: GRDIR bin missing (0\\\\bin does not exist)\")"; "Error(\"GR unavailable: GRDIR bin missing (on\\\\bin does not exist)\")"; "Error(\"GR unavailable: GRDIR bin missing (OFF\\\\bin does not exist)\")"; "Error(\"GR unavailable: GRDIR bin missing (Off\\\\bin does not exist)\")"; "Error(\"GR unavailable: GRDIR bin missing (off\\\\bin does not exist)\")"; "Error(\"GR unavailable: GRDIR bin missing (true\\\\bin does not exist)\")"; "Error(\"GR unavailable: GRDIR bin missing (False\\\\bin does not exist)\")"; "Error(\"GR unavailable: GRDIR bin missing (yes\\\\bin does not exist)\")"; "Error(\"GR unavailable: GRDIR bin missing (no\\\\bin does not exist)\")"; "Error(\"GR unavailable: GRDIR bin missing (NO\\\\bin does not exist)\")"; "Error(\"GR unavailable: GRDIR bin missing (2\\\\bin does not exist)\")"; "Error(\"GR unavailable: GRDIR bin missing (3\\\\bin does not exist)\")"; "Error(\"GR unavailable: GRDIR bin missing (4\\\\bin does not exist)\")"; "Error(\"GR unavailable: GRDIR bin missing (8\\\\bin does not exist)\")"; "Error(\"GR unavailable: GRDIR bin missing (16\\\\bin does not exist)\")"; "Error(\"GR unavailable: GRDIR bin missing (64\\\\bin does not exist)\")"; "Error(\"GR unavailable: GRDIR bin missing (65\\\\bin does not exist)\")"; "Error(\"GR unavailable: GRDIR bin missing (-1\\\\bin does not exist)\")"; "Error(\"GR unavailable: GRDIR bin missing (5\\\\bin does not exist)\")"; "Error(\"GR unavailable: GRDIR bin missing (garbage\\\\bin does not exist)\")"; "Error(\"GR unavailable: GRDIR bin missing (lanes\\\\bin does not exist)\")"; "Error(\"GR unavailable: GRDIR bin missing (4x4\\\\bin does not exist)\")"; "Error(\"GR unavailable: GRDIR bin missing (paired\\\\bin does not exist)\")"; "Error(\"GR unavailable: GRDIR bin missing (6x8\\\\bin does not exist)\")"; "Error(\"GR unavailable: GRDIR bin missing (strict\\\\bin does not exist)\")"; "Error(\"GR unavailable: GRDIR bin missing (TOP\\\\bin does not exist)\")"; "Error(\"GR unavailable: GRDIR bin missing (top\\\\bin does not exist)\")"; "Error(\"GR unavailable: GRDIR bin missing (nostream\\\\bin does not exist)\")"; "Error(\"GR unavailable: GRDIR bin missing (streamed\\\\bin does not exist)\")"; "Error(\"GR unavailable: GRDIR bin missing (chain\\\\bin does not exist)\")"; "Error(\"GR unavailable: GRDIR bin missing (literal\\\\bin does not exist)\")"; "Error(\"GR unavailable: GRDIR bin missing (stencil\\\\bin does not exist)\")"; "Error(\"GR unavailable: GRDIR bin missing (always\\\\bin does not exist)\")"; "Error(\"GR unavailable: GRDIR bin missing (b4\\\\bin does not exist)\")"; "Error(\"GR unavailable: GRDIR bin missing (gather\\\\bin does not exist)\")"; "Error(\"GR unavailable: GRDIR bin missing (unshared\\\\bin does not exist)\")"; "Error(\"GR unavailable: GRDIR bin missing (licensed\\\\bin does not exist)\")"; "Error(\"GR unavailable: GRDIR bin missing (linear\\\\bin does not exist)\")"; "Error(\"GR unavailable: GRDIR bin missing (bitmap\\\\bin does not exist)\")"; "Error(\"GR unavailable: GRDIR bin missing (hash\\\\bin does not exist)\")"; "Error(\"GR unavailable: GRDIR bin missing (auto\\\\bin does not exist)\")"; "Error(\"GR unavailable: GRDIR bin missing (prefer\\\\bin does not exist)\")"; "Error(\"GR unavailable: GRDIR bin missing (fast\\\\bin does not exist)\")"; "Error(\"GR unavailable: GRDIR bin missing (FAST\\\\bin does not exist)\")"; "Error(\"GR unavailable: GRDIR bin missing (body\\\\bin does not exist)\")"; "Error(\"GR unavailable: GRDIR bin missing (none\\\\bin does not exist)\")"; "Error(\"GR unavailable: GRDIR bin missing (native\\\\bin does not exist)\")"; "Error(\"GR unavailable: GRDIR bin missing (library\\\\bin does not exist)\")"; "Error(\"GR unavailable: GRDIR bin missing (mkl\\\\bin does not exist)\")"; "Error(\"GR unavailable: GRDIR bin missing (C:\\\\abs\\\\bin does not exist)\")"; "Error(\"GR unavailable: GRDIR bin missing (rel\\\\dir\\\\bin does not exist)\")"; "Error(\"GR unavailable: GRDIR bin missing (/abs\\\\bin does not exist)\")"; "Error(\"GR unavailable: GRDIR bin missing (fmf:off\\\\bin does not exist)\")"; "Error(\"GR unavailable: GRDIR bin missing (-fmf\\\\bin does not exist)\")"; "Error(\"GR unavailable: GRDIR bin missing (a, b;c\\\\bin does not exist)\")"; "Error(\"GR unavailable: GRDIR bin missing (root=C:\\\\k16spool,mem=1M,disk=2M\\\\bin does not exist)\")" ], "000123456789abcdefghijklmnopqrstuvwxyzABCDEFGHIJKLMNOPQRSTUV")
      ("ModuleResolve.envVal (inline)", K16bInline "stdlibEnv", "BLADE_STDLIB", [  ],
       [ ""; " "; "1"; "0"; "on"; "OFF"; "Off"; " off "; " true "; "False"; "yes"; "no"; " NO "; "2"; "3"; "4"; "8"; "16"; "64"; "65"; "-1"; " 5 "; "garbage"; "lanes"; " 4x4 "; "paired"; "6x8"; "strict"; " TOP "; "top"; "nostream"; "streamed"; "chain"; "literal"; "stencil"; "always"; "b4"; "gather"; "unshared"; "licensed"; "linear"; "bitmap"; "hash"; "auto"; "prefer"; "fast"; "FAST"; "body"; "none"; "native"; "library"; "mkl"; "C:\\abs"; "rel\\dir"; "/abs"; "fmf:off"; "-fmf"; "a, b;c"; "root=C:\\k16spool,mem=1M,disk=2M" ], "00123456789abcdefghijklmnopqrstuvwxyzABCDEFGHIJKLMNOPQRSTUVW")
      ("OptimizeSiblingFolds.lanesOff (inline)", K16bInline "siblingFoldsLanesOff", "BLADE_FOLD_LANES", [  ],
       [ "false"; "true" ], "000010111010110000000000000000000000000000000000000000000000")
      ("OptimizeSiblingFolds.cellEpilogueOn (inline)", K16bInline "siblingFoldsCellEpilogueOn", "BLADE_CELL_EPILOGUE", [  ],
       [ "true"; "false" ], "000010111010110000000000000000000000000000000000000000000000")
      ("OptimizeSiblingMaps.tileCache (inline)", K16bInline "siblingMapsTileCache", "BLADE_TILE_CACHE", [  ],
       [ "false"; "true" ], "001101111111111111111111111111111111111111111111111111111111")
      ("OptimizeAssemblyDest.tileCacheOn (inline)", K16bInline "envSwitchTileCacheOn", "BLADE_TILE_CACHE", [  ],
       [ "false"; "true" ], "000101000101111111111111111111111111111111111111111111111111")
      ("OptimizeStreaming.tileCacheOn (inline)", K16bInline "envSwitchTileCacheOn", "BLADE_TILE_CACHE", [  ],
       [ "false"; "true" ], "000101000101111111111111111111111111111111111111111111111111")
      ("OptimizeJoinAgg.contractOff (inline)", K16bInline "contractOffExact", "BLADE_FP_CONTRACT", [  ],
       [ "false"; "true" ], "000000110000000000000000000000000000000000000000000000000000")
      ("OptimizeSort.contractOff (inline)", K16bInline "contractOffExact", "BLADE_FP_CONTRACT", [  ],
       [ "false"; "true" ], "000000110000000000000000000000000000000000000000000000000000")
      ("OptimizePoolReuse.runtimeOn (inline)", K16bInline "poolReuseRuntimeOn", "BLADE_POOL_REUSE", [  ],
       [ "true"; "false" ], "000000000000000000000000000000000010000000000000000000000000")
      ("Build.optFlags", K16bFn ("Blade.Build", "optFlags", [  ]), "BLADE_FP_CONTRACT", [ ("BLADE_MARCH", Some "off") ],
       [ "\"-O3 -ffp-contract=fast -fno-math-errno -fno-trapping-math -fwrapv\""; "\"-O3 -ffp-contract= -fno-math-errno -fno-trapping-math -fwrapv\""; "\"-O3 -ffp-contract=1 -fno-math-errno -fno-trapping-math -fwrapv\""; "\"-O3 -ffp-contract=0 -fno-math-errno -fno-trapping-math -fwrapv\""; "\"-O3 -ffp-contract=on -fno-math-errno -fno-trapping-math -fwrapv\""; "\"-O3 -ffp-contract=OFF -fno-math-errno -fno-trapping-math -fwrapv\""; "\"-O3 -ffp-contract=Off -fno-math-errno -fno-trapping-math -fwrapv\""; "\"-O3 -ffp-contract=off -fno-math-errno -fno-trapping-math -fwrapv\""; "\"-O3 -ffp-contract=true -fno-math-errno -fno-trapping-math -fwrapv\""; "\"-O3 -ffp-contract=False -fno-math-errno -fno-trapping-math -fwrapv\""; "\"-O3 -ffp-contract=yes -fno-math-errno -fno-trapping-math -fwrapv\""; "\"-O3 -ffp-contract=no -fno-math-errno -fno-trapping-math -fwrapv\""; "\"-O3 -ffp-contract=NO -fno-math-errno -fno-trapping-math -fwrapv\""; "\"-O3 -ffp-contract=2 -fno-math-errno -fno-trapping-math -fwrapv\""; "\"-O3 -ffp-contract=3 -fno-math-errno -fno-trapping-math -fwrapv\""; "\"-O3 -ffp-contract=4 -fno-math-errno -fno-trapping-math -fwrapv\""; "\"-O3 -ffp-contract=8 -fno-math-errno -fno-trapping-math -fwrapv\""; "\"-O3 -ffp-contract=16 -fno-math-errno -fno-trapping-math -fwrapv\""; "\"-O3 -ffp-contract=64 -fno-math-errno -fno-trapping-math -fwrapv\""; "\"-O3 -ffp-contract=65 -fno-math-errno -fno-trapping-math -fwrapv\""; "\"-O3 -ffp-contract=-1 -fno-math-errno -fno-trapping-math -fwrapv\""; "\"-O3 -ffp-contract=5 -fno-math-errno -fno-trapping-math -fwrapv\""; "\"-O3 -ffp-contract=garbage -fno-math-errno -fno-trapping-math -fwrapv\""; "\"-O3 -ffp-contract=lanes -fno-math-errno -fno-trapping-math -fwrapv\""; "\"-O3 -ffp-contract=4x4 -fno-math-errno -fno-trapping-math -fwrapv\""; "\"-O3 -ffp-contract=paired -fno-math-errno -fno-trapping-math -fwrapv\""; "\"-O3 -ffp-contract=6x8 -fno-math-errno -fno-trapping-math -fwrapv\""; "\"-O3 -ffp-contract=strict -fno-math-errno -fno-trapping-math -fwrapv\""; "\"-O3 -ffp-contract=TOP -fno-math-errno -fno-trapping-math -fwrapv\""; "\"-O3 -ffp-contract=top -fno-math-errno -fno-trapping-math -fwrapv\""; "\"-O3 -ffp-contract=nostream -fno-math-errno -fno-trapping-math -fwrapv\""; "\"-O3 -ffp-contract=streamed -fno-math-errno -fno-trapping-math -fwrapv\""; "\"-O3 -ffp-contract=chain -fno-math-errno -fno-trapping-math -fwrapv\""; "\"-O3 -ffp-contract=literal -fno-math-errno -fno-trapping-math -fwrapv\""; "\"-O3 -ffp-contract=stencil -fno-math-errno -fno-trapping-math -fwrapv\""; "\"-O3 -ffp-contract=always -fno-math-errno -fno-trapping-math -fwrapv\""; "\"-O3 -ffp-contract=b4 -fno-math-errno -fno-trapping-math -fwrapv\""; "\"-O3 -ffp-contract=gather -fno-math-errno -fno-trapping-math -fwrapv\""; "\"-O3 -ffp-contract=unshared -fno-math-errno -fno-trapping-math -fwrapv\""; "\"-O3 -ffp-contract=licensed -fno-math-errno -fno-trapping-math -fwrapv\""; "\"-O3 -ffp-contract=linear -fno-math-errno -fno-trapping-math -fwrapv\""; "\"-O3 -ffp-contract=bitmap -fno-math-errno -fno-trapping-math -fwrapv\""; "\"-O3 -ffp-contract=hash -fno-math-errno -fno-trapping-math -fwrapv\""; "\"-O3 -ffp-contract=auto -fno-math-errno -fno-trapping-math -fwrapv\""; "\"-O3 -ffp-contract=prefer -fno-math-errno -fno-trapping-math -fwrapv\""; "\"-O3 -ffp-contract=FAST -fno-math-errno -fno-trapping-math -fwrapv\""; "\"-O3 -ffp-contract=body -fno-math-errno -fno-trapping-math -fwrapv\""; "\"-O3 -ffp-contract=none -fno-math-errno -fno-trapping-math -fwrapv\""; "\"-O3 -ffp-contract=native -fno-math-errno -fno-trapping-math -fwrapv\""; "\"-O3 -ffp-contract=library -fno-math-errno -fno-trapping-math -fwrapv\""; "\"-O3 -ffp-contract=mkl -fno-math-errno -fno-trapping-math -fwrapv\""; "\"-O3 -ffp-contract=C:\\\\abs -fno-math-errno -fno-trapping-math -fwrapv\""; "\"-O3 -ffp-contract=rel\\\\dir -fno-math-errno -fno-trapping-math -fwrapv\""; "\"-O3 -ffp-contract=/abs -fno-math-errno -fno-trapping-math -fwrapv\""; "\"-O3 -ffp-contract=fmf:off -fno-math-errno -fno-trapping-math -fwrapv\""; "\"-O3 -ffp-contract=-fmf -fno-math-errno -fno-trapping-math -fwrapv\""; "\"-O3 -ffp-contract=a, b;c -fno-math-errno -fno-trapping-math -fwrapv\""; "\"-O3 -ffp-contract=root=C:\\\\k16spool,mem=1M,disk=2M -fno-math-errno -fno-trapping-math -fwrapv\"" ], "00123456789abcdefghijklmnopqrstuvwxyzABCDEFGHI0JKLMNOPQRSTUV")
    ]

/// The INTENDED changes (review row T12: one parser per knob, the registry's,
/// trimmed and case-insensitive, and every site agreeing with what the build
/// does): reader, spelling, the NEW result. Every other cell of `k16bTables`
/// equals the old reader's, and each entry here differs from it.
///   * BLADE_FP_CONTRACT (`Knobs.fpContractMode`): g++ gets the mode trimmed and
///     lower-cased, blanks are `fast`; the plans call contraction off exactly
///     when the build does not contract (any mode but fast / on / 1, the LLVM
///     lane's rule, which is unchanged), where they tested for an untrimmed `off`.
///   * BLADE_TILE_CACHE (`Knobs.tileCacheOn`): the optimizer sites plan revision
///     reuse exactly when the build names a store (on, or a rooted path); they
///     read a relative path or an unknown word as on, and OptimizeSiblingMaps any
///     spelling but `0` / `off` (case-sensitive, untrimmed).
///   * `no` is not an off word (the one switch grammar): BLADE_FOLD_LANES,
///     BLADE_CELL_EPILOGUE, BLADE_ANTISYM_TILE, BLADE_AD_HALO_GATHER.
let private k16bT12Groups : (string * string * string option list) list =
    [
      ("OptimizeGates.cellEpilogueMode", "CellEpilogueOn",
       [ Some "no"; Some " NO " ])
      ("OptimizeGates.cellEpilogueEnabled", "true",
       [ Some "no"; Some " NO " ])
      ("OptimizeGates.foldLanesSwitchedOff", "false",
       [ Some "no"; Some " NO " ])
      ("CodeGenExprSupport.antisymTileSchedule", "AntiSeq6x8",
       [ Some "no"; Some " NO " ])
      ("CodeGenExprSupport.foldLanesMode", "FoldLanesAuto",
       [ Some "no"; Some " NO " ])
      ("CodeGenPrivateSpool.fpSupported", "true",
       [ Some "0"; Some " off "; Some " true "; Some "False"; Some "yes"; Some "no"; Some " NO "; Some "2"; Some "3"; Some "4"; Some "8"; Some "16"; Some "64"; Some "65"; Some "-1"; Some " 5 "; Some "garbage"; Some "lanes"; Some " 4x4 "; Some "paired"; Some "6x8"; Some "strict"; Some " TOP "; Some "top"; Some "nostream"; Some "streamed"; Some "chain"; Some "literal"; Some "stencil"; Some "always"; Some "b4"; Some "gather"; Some "unshared"; Some "licensed"; Some "linear"; Some "bitmap"; Some "hash"; Some "auto"; Some "prefer"; Some "body"; Some "none"; Some "native"; Some "library"; Some "mkl"; Some "C:\\abs"; Some "rel\\dir"; Some "/abs"; Some "fmf:off"; Some "-fmf"; Some "a, b;c"; Some "root=C:\\k16spool,mem=1M,disk=2M" ])
      ("GradCommon.haloGatherEnabled", "true",
       [ Some "no"; Some " NO " ])
      ("GradSweeps.contractFast (inline)", "false",
       [ Some "0"; Some " off "; Some " true "; Some "False"; Some "yes"; Some "no"; Some " NO "; Some "2"; Some "3"; Some "4"; Some "8"; Some "16"; Some "64"; Some "65"; Some "-1"; Some " 5 "; Some "garbage"; Some "lanes"; Some " 4x4 "; Some "paired"; Some "6x8"; Some "strict"; Some " TOP "; Some "top"; Some "nostream"; Some "streamed"; Some "chain"; Some "literal"; Some "stencil"; Some "always"; Some "b4"; Some "gather"; Some "unshared"; Some "licensed"; Some "linear"; Some "bitmap"; Some "hash"; Some "auto"; Some "prefer"; Some "body"; Some "none"; Some "native"; Some "library"; Some "mkl"; Some "C:\\abs"; Some "rel\\dir"; Some "/abs"; Some "fmf:off"; Some "-fmf"; Some "a, b;c"; Some "root=C:\\k16spool,mem=1M,disk=2M" ])
      ("OptimizeSiblingFolds.lanesOff (inline)", "false",
       [ Some "no"; Some " NO " ])
      ("OptimizeSiblingFolds.cellEpilogueOn (inline)", "true",
       [ Some "no"; Some " NO " ])
      ("OptimizeSiblingMaps.tileCache (inline)", "false",
       [ Some " "; Some "OFF"; Some "Off"; Some " off "; Some "False"; Some "yes"; Some "no"; Some " NO "; Some "2"; Some "3"; Some "4"; Some "8"; Some "16"; Some "64"; Some "65"; Some "-1"; Some " 5 "; Some "garbage"; Some "lanes"; Some " 4x4 "; Some "paired"; Some "6x8"; Some "strict"; Some " TOP "; Some "top"; Some "nostream"; Some "streamed"; Some "chain"; Some "literal"; Some "stencil"; Some "always"; Some "b4"; Some "gather"; Some "unshared"; Some "licensed"; Some "linear"; Some "bitmap"; Some "hash"; Some "auto"; Some "prefer"; Some "fast"; Some "FAST"; Some "body"; Some "none"; Some "native"; Some "library"; Some "mkl"; Some "rel\\dir"; Some "fmf:off"; Some "-fmf"; Some "a, b;c"; Some "root=C:\\k16spool,mem=1M,disk=2M" ])
      ("OptimizeAssemblyDest.tileCacheOn (inline)", "false",
       [ Some "yes"; Some "no"; Some " NO "; Some "2"; Some "3"; Some "4"; Some "8"; Some "16"; Some "64"; Some "65"; Some "-1"; Some " 5 "; Some "garbage"; Some "lanes"; Some " 4x4 "; Some "paired"; Some "6x8"; Some "strict"; Some " TOP "; Some "top"; Some "nostream"; Some "streamed"; Some "chain"; Some "literal"; Some "stencil"; Some "always"; Some "b4"; Some "gather"; Some "unshared"; Some "licensed"; Some "linear"; Some "bitmap"; Some "hash"; Some "auto"; Some "prefer"; Some "fast"; Some "FAST"; Some "body"; Some "none"; Some "native"; Some "library"; Some "mkl"; Some "rel\\dir"; Some "fmf:off"; Some "-fmf"; Some "a, b;c"; Some "root=C:\\k16spool,mem=1M,disk=2M" ])
      ("OptimizeStreaming.tileCacheOn (inline)", "false",
       [ Some "yes"; Some "no"; Some " NO "; Some "2"; Some "3"; Some "4"; Some "8"; Some "16"; Some "64"; Some "65"; Some "-1"; Some " 5 "; Some "garbage"; Some "lanes"; Some " 4x4 "; Some "paired"; Some "6x8"; Some "strict"; Some " TOP "; Some "top"; Some "nostream"; Some "streamed"; Some "chain"; Some "literal"; Some "stencil"; Some "always"; Some "b4"; Some "gather"; Some "unshared"; Some "licensed"; Some "linear"; Some "bitmap"; Some "hash"; Some "auto"; Some "prefer"; Some "fast"; Some "FAST"; Some "body"; Some "none"; Some "native"; Some "library"; Some "mkl"; Some "rel\\dir"; Some "fmf:off"; Some "-fmf"; Some "a, b;c"; Some "root=C:\\k16spool,mem=1M,disk=2M" ])
      ("OptimizeJoinAgg.contractOff (inline)", "true",
       [ Some "0"; Some " off "; Some " true "; Some "False"; Some "yes"; Some "no"; Some " NO "; Some "2"; Some "3"; Some "4"; Some "8"; Some "16"; Some "64"; Some "65"; Some "-1"; Some " 5 "; Some "garbage"; Some "lanes"; Some " 4x4 "; Some "paired"; Some "6x8"; Some "strict"; Some " TOP "; Some "top"; Some "nostream"; Some "streamed"; Some "chain"; Some "literal"; Some "stencil"; Some "always"; Some "b4"; Some "gather"; Some "unshared"; Some "licensed"; Some "linear"; Some "bitmap"; Some "hash"; Some "auto"; Some "prefer"; Some "body"; Some "none"; Some "native"; Some "library"; Some "mkl"; Some "C:\\abs"; Some "rel\\dir"; Some "/abs"; Some "fmf:off"; Some "-fmf"; Some "a, b;c"; Some "root=C:\\k16spool,mem=1M,disk=2M" ])
      ("OptimizeSort.contractOff (inline)", "true",
       [ Some "0"; Some " off "; Some " true "; Some "False"; Some "yes"; Some "no"; Some " NO "; Some "2"; Some "3"; Some "4"; Some "8"; Some "16"; Some "64"; Some "65"; Some "-1"; Some " 5 "; Some "garbage"; Some "lanes"; Some " 4x4 "; Some "paired"; Some "6x8"; Some "strict"; Some " TOP "; Some "top"; Some "nostream"; Some "streamed"; Some "chain"; Some "literal"; Some "stencil"; Some "always"; Some "b4"; Some "gather"; Some "unshared"; Some "licensed"; Some "linear"; Some "bitmap"; Some "hash"; Some "auto"; Some "prefer"; Some "body"; Some "none"; Some "native"; Some "library"; Some "mkl"; Some "C:\\abs"; Some "rel\\dir"; Some "/abs"; Some "fmf:off"; Some "-fmf"; Some "a, b;c"; Some "root=C:\\k16spool,mem=1M,disk=2M" ])
      ("Build.optFlags", "\"-O3 -ffp-contract=fast -fno-math-errno -fno-trapping-math -fwrapv\"",
       [ Some " "; Some "FAST" ])
      ("Build.optFlags", "\"-O3 -ffp-contract=off -fno-math-errno -fno-trapping-math -fwrapv\"",
       [ Some "OFF"; Some "Off" ])
      ("Build.optFlags", "\"-O3 -ffp-contract=false -fno-math-errno -fno-trapping-math -fwrapv\"",
       [ Some "False" ])
      ("Build.optFlags", "\"-O3 -ffp-contract=no -fno-math-errno -fno-trapping-math -fwrapv\"",
       [ Some " NO " ])
      ("Build.optFlags", "\"-O3 -ffp-contract=top -fno-math-errno -fno-trapping-math -fwrapv\"",
       [ Some " TOP " ])
      ("Build.optFlags", "\"-O3 -ffp-contract=c:\\\\abs -fno-math-errno -fno-trapping-math -fwrapv\"",
       [ Some "C:\\abs" ])
      ("Build.optFlags", "\"-O3 -ffp-contract=root=c:\\\\k16spool,mem=1m,disk=2m -fno-math-errno -fno-trapping-math -fwrapv\"",
       [ Some "root=C:\\k16spool,mem=1M,disk=2M" ])
    ]

let private k16bT12 : (string * string option * string) list =
    [ for (id, n, ss) in k16bT12Groups do for s in ss -> (id, s, n) ]

let private k16bDigits = "0123456789abcdefghijklmnopqrstuvwxyzABCDEFGHIJKLMNOPQRSTUVWXYZ"
let private k16bFlags = BindingFlags.Public ||| BindingFlags.NonPublic ||| BindingFlags.Static

/// A result as record.fsx prints it: F# unions, records, tuples, options, sets
/// and lists by their structure, strings quoted.
let rec private k16bShow (ty: Type) (o: objnull) : string =
    if ty = typeof<unit> then "()"
    elif ty = typeof<string> then fmtStr (unbox<string | null> o)
    elif ty = typeof<bool> then fmtBool (o :?> bool)
    elif ty.IsPrimitive then string o
    elif ty.IsGenericType && ty.GetGenericTypeDefinition() = typedefof<Set<int>> then
        let ety = ty.GetGenericArguments()[0]
        "set[" + (unbox<Collections.IEnumerable> o |> Seq.cast<objnull> |> Seq.map (k16bShow ety) |> String.concat "; ") + "]"
    elif ty.IsGenericType && ty.GetGenericTypeDefinition() = typedefof<int list> then
        let ety = ty.GetGenericArguments()[0]
        "[" + (unbox<Collections.IEnumerable> o |> Seq.cast<objnull> |> Seq.map (k16bShow ety) |> String.concat "; ") + "]"
    elif FSharpType.IsTuple ty then
        match o with null -> "null" | o -> "(" + (Array.map2 k16bShow (FSharpType.GetTupleElements ty) (FSharpValue.GetTupleFields o) |> String.concat ", ") + ")"
    elif FSharpType.IsUnion(ty, true) then
        let case, fields = FSharpValue.GetUnionFields(o, ty, true)
        if fields.Length = 0 then case.Name
        else case.Name + "(" + (Array.map2 k16bShow (case.GetFields() |> Array.map _.PropertyType) fields |> String.concat ", ") + ")"
    elif FSharpType.IsRecord(ty, true) then
        "{" + (FSharpType.GetRecordFields(ty, true) |> Array.map (fun p -> p.Name + "=" + k16bShow p.PropertyType (p.GetValue o)) |> String.concat "; ") + "}"
    else string o

/// The NEW spelling of each inline read `K16bInline` names, as the converted
/// site now reads it (record.fsx holds the old one).
let private k16bInlineNew (name: string) : string =
    match name with
    | "tileCacheVerbose" -> fmtBool (Toolchain.envFlag Knobs.tileCacheVerbose false)          // CodeGenTiles
    | "llvmDumpIr" -> fmtBool (Knobs.raw Knobs.llvmDumpIr = "1")                              // EmitLlvm
    | "gradContractFast" -> fmtBool (Knobs.fpContracting ())                                  // GradSweeps
    | "blasCompileLink" | "lapackCompileLink" ->
        let (c, l) = LinAlgPatterns.blasBuildFlags true (name = "lapackCompileLink")
        "(" + c + " | " + l + ")"
    | "perfCounters" ->
        PerfCounters.refresh ()
        fmtBool PerfCounters.enabled
    | "stdlibEnv" -> (match Knobs.raw Knobs.stdlib with null -> "" | v -> v)                 // ModuleResolve
    | "siblingFoldsLanesOff" -> fmtBool (Knobs.switch Knobs.foldLanes = Knobs.Parse.Off)      // OptimizeSiblingFolds
    | "siblingFoldsCellEpilogueOn" -> fmtBool (Knobs.switch Knobs.cellEpilogue <> Knobs.Parse.Off)
    | "siblingMapsTileCache" | "envSwitchTileCacheOn" -> fmtBool (Knobs.tileCacheOn ())      // OptimizeSiblingMaps / AssemblyDest / Streaming
    | "contractOffExact" -> fmtBool (Knobs.fpContractOff ())                                  // OptimizeJoinAgg / OptimizeSort
    | "poolReuseRuntimeOn" -> fmtBool (Knobs.word Knobs.poolReuse <> Some "literal")          // OptimizePoolReuse
    | _ -> "NO INLINE READER " + name

let private k16bRun (r: K16bReader) : string =
    try
        match r with
        | K16bFn (t, m, args) ->
            match typeof<Knobs.Knob>.Assembly.GetType(t, true) with
            | null -> $"NO METHOD {t}.{m}"
            | ty ->
            match ty.GetMethod(m, k16bFlags) with
            | null -> $"NO METHOD {t}.{m}"
            | mi ->
                let shown = k16bShow mi.ReturnType (mi.Invoke((null: objnull), args |> List.map box |> Array.ofList))
                if (t, m) = ("Blade.Build", "optFlags") then withoutPermutationGuard shown else shown
        | K16bInline n -> k16bInlineNew n
    with
    | :? TargetInvocationException as e -> "THROWS " + (match e.InnerException with null -> e.GetType().Name | i -> i.GetType().Name)
    | e -> "THROWS " + e.GetType().Name

/// Run the K16b tables: every registered knob cleared and no toolchain file for
/// the duration, each reader's fixed knobs set, its knob at each spelling.
let private runK16bTables (check: string -> bool -> string -> unit) =
    let names = Knobs.all |> List.map _.Name
    let saved = names |> List.map (fun k -> k, Environment.GetEnvironmentVariable k)
    let tc = Path.Combine(Path.GetTempPath(), $"blade_knobs_k16b_{System.Diagnostics.Process.GetCurrentProcess().Id}.json")
    let t12Used = Collections.Generic.HashSet<string * string option>()
    try
        for n in names do Environment.SetEnvironmentVariable(n, null)
        (try File.Delete tc with _ -> ())
        Environment.SetEnvironmentVariable(Knobs.toolchainFile.Name, tc)
        Toolchain.refresh ()
        check "K16b tables: one spelling per pattern character"
            (k16bTables |> List.forall (fun (_, _, _, _, values, pattern) ->
                pattern.Length = k16bSpellings.Length
                && pattern |> Seq.forall (fun c -> let i = k16bDigits.IndexOf c in i >= 0 && i < values.Length)))
            $"{k16bTables.Length} readers x {k16bSpellings.Length} spellings"
        for (id, r, knob, fixedEnv, values, pattern) in k16bTables do
            for (k, v) in fixedEnv do Environment.SetEnvironmentVariable(k, Option.toObj v)
            let mutable changed = 0
            let bad =
                [ for (i, s) in List.indexed k16bSpellings do
                    let hostText = hostTextOf id
                    // `/abs` has no drive, so Windows does not read it as `C:\abs`;
                    // elsewhere the two are one path.
                    let i =
                        if s = Some "/abs" && hostText "C:\\abs" = "/abs"
                        then List.findIndex ((=) (Some "C:\\abs")) k16bSpellings else i
                    Environment.SetEnvironmentVariable(knob, Option.toObj (Option.map hostText s))
                    let got = k16bRun r
                    Environment.SetEnvironmentVariable(knob, null)
                    let old = if i < pattern.Length then (let j = k16bDigits.IndexOf pattern[i] in if j >= 0 && j < values.Length then values[j] else "?") else "?"
                    let expected =
                        match k16bT12 |> List.tryFind (fun (rid, sp, _) -> rid = id && sp = s) with
                        | Some (_, _, n) ->
                            t12Used.Add((id, s)) |> ignore
                            changed <- changed + 1
                            if n = old then "T12 ROW EQUALS THE OLD RESULT " + old else n
                        | None -> old
                    let expected = hostText expected
                    if got <> expected then yield $"{knob}={fmtOpt s}: expected {expected} (old {old}), new {got}" ]
            for (k, _) in fixedEnv do Environment.SetEnvironmentVariable(k, null)
            check $"table {id}" bad.IsEmpty
                (if bad.IsEmpty then
                    $"{k16bSpellings.Length} spellings equal the old reader's" + (if changed > 0 then $" but {changed} intended T12 changes" else "")
                 else "a knob reader parses differently from the recorded old one: " + String.concat "; " (List.truncate 4 bad))
        let strayT12 = k16bT12 |> List.filter (fun (id, s, _) -> not (t12Used.Contains((id, s)))) |> List.map (fun (id, s, _) -> $"{id} at {fmtOpt s}")
        check "K16b T12 rows each name a reader and a spelling" strayT12.IsEmpty
            (if strayT12.IsEmpty then $"{k16bT12.Length} intended changes" else String.concat ", " strayT12)
    finally
        for (k, v) in saved do Environment.SetEnvironmentVariable(k, v)
        (try File.Delete tc with _ -> ())
        Toolchain.refresh ()
        PerfCounters.refresh ()

// ---------------------------------------------------------------------------
// docs/reference/knobs.md
// ---------------------------------------------------------------------------

let private kindTitle (k: Knobs.Kind) =
    match k with
    | Knobs.OptimizerGate -> "Optimizer gates"
    | Knobs.AbArm -> "Emission A/B arms"
    | Knobs.Policy -> "Policies"
    | Knobs.EmissionForm -> "Print selection and form"
    | Knobs.Instrumentation -> "Instrumentation"
    | Knobs.Infrastructure -> "Infrastructure"
    | Knobs.TestHarness -> "Test harness"

let private kindName (k: Knobs.Kind) =
    match k with
    | Knobs.OptimizerGate -> "optimizer gate"
    | Knobs.AbArm -> "A/B arm"
    | Knobs.Policy -> "policy"
    | Knobs.EmissionForm -> "emission form"
    | Knobs.Instrumentation -> "instrumentation"
    | Knobs.Infrastructure -> "infrastructure"
    | Knobs.TestHarness -> "test harness"

let private kindOrder =
    [ Knobs.Policy; Knobs.EmissionForm; Knobs.OptimizerGate; Knobs.AbArm; Knobs.Instrumentation
      Knobs.Infrastructure; Knobs.TestHarness ]

let private cell (s: string) = s.Replace("|", "\\|")

let private spell (s: string) =
    s.Split([| " / " |], StringSplitOptions.None) |> Array.map (fun p -> "`" + p + "`") |> String.concat " / "

/// The reference page, LF line endings.
let renderReference () : string =
    let sb = System.Text.StringBuilder()
    let line (s: string) = sb.Append(s).Append('\n') |> ignore
    line "# Environment knobs"
    line ""
    line "GENERATED from the registry in `src/Knobs.fs` by `blade test knobs --write`; do not edit by hand."
    line "`blade test knobs` fails when this page and the registry disagree."
    line ""
    line ("Every environment variable the compiler, the programs it compiles and the test harness read, "
          + $"{Knobs.all.Length} in all, grouped by kind. `blade test` is what the suite does with the knob for its run "
          + "(cleared, pinned to a value, or left alone); `toolchain` says whether `blade.toolchain.json` is read when the "
          + "variable is unset (`file`) and whether bare `blade setup` persists it (`persisted`). A knob marked "
          + "*no notes* has no row in the hand-written notes, `docs/reference/knob-notes.md`.")
    for kind in kindOrder do
        let ks = Knobs.all |> List.filter (fun k -> k.Kind = kind)
        if not ks.IsEmpty then
            line ""
            line ("## " + kindTitle kind)
            line ""
            line "| Knob | Kind | Default | Values | Read by | `blade test` | toolchain | What it does |"
            line "|---|---|---|---|---|---|---|---|"
            for k in ks do
                let values =
                    k.Values
                    |> List.map (fun v -> spell v.Spell + " " + v.Means + (if v.Mirror then " (opt-diff mirror arm)" else ""))
                    |> String.concat "; "
                let readers =
                    k.Readers
                    |> List.map (function Knobs.Compiler -> "compiler" | Knobs.CompiledProgram -> "compiled program" | Knobs.Harness -> "harness")
                    |> String.concat ", "
                let suite =
                    match k.Suite with
                    | Knobs.Untouched -> "left alone"
                    | Knobs.Cleared -> "cleared"
                    | Knobs.Pinned p -> $"pinned `{p}`"
                    | Knobs.ClearedAndPinned p -> $"cleared, pinned `{p}`"
                let tc =
                    match k.Toolchain with
                    | Knobs.EnvOnly -> "env only"
                    | Knobs.FileFallback -> "file"
                    | Knobs.Persisted -> "file, persisted"
                let text = if k.Documented then k.Text else k.Text + " *No notes.*"
                line ("| `" + k.Name + "` | " + kindName k.Kind + " | " + cell k.Default + " | " + cell values + " | "
                      + readers + " | " + suite + " | " + tc + " | " + cell text + " |")
    sb.ToString()

// ---------------------------------------------------------------------------
// The block.
// ---------------------------------------------------------------------------

/// The files of src/ allowed a raw environment read: the registry itself, and
/// the CLI self-tests, which save and restore the variables their blocks set.
let private rawReadExempt = set [ "src/Knobs.fs"; "src/CliSelfTests.fs" ]

/// A raw read of anything but PATH and INCLUDE (the operating system's and the
/// MSVC environment's search variables, which are not Blade knobs).
let private rawEnvRead = Regex("GetEnvironmentVariable(?!\\s*\\(?\\s*\"(PATH|INCLUDE)\")")

/// A knob name spelled as a literal to a name-keyed helper.
let private literalKnobName = Regex("\\b(envFlag|envSwitch|gateOn|Toolchain\\.get|getWithOrigin)\\s+\\(?\\s*\"")

/// The BLADE_* names in the first column of the notes table (docs/reference/knob-notes.md, its
/// "Notes by knob" section), plus its non-BLADE rows.
let private notesTableNames (notes: string) : string list =
    let lines = notes.Replace("\r\n", "\n").Split('\n')
    let start = lines |> Array.tryFindIndex (fun l -> l.StartsWith "## Notes by knob")
    match start with
    | None -> []
    | Some s ->
        lines
        |> Array.skip (s + 1)
        |> Array.takeWhile (fun l -> not (l.StartsWith "## "))
        |> Array.filter (fun l -> l.StartsWith "| `")
        |> Array.collect (fun l ->
            let first = l.Split([| " | " |], StringSplitOptions.None)[0]
            [| for m in Regex.Matches(first, "`([A-Z][A-Z0-9_]+)`") -> m.Groups[1].Value |])
        |> Array.distinct
        |> Array.toList

/// The tables whose readers touch PrintForm's process state (`describe` reads
/// the CLI resolution's recorded source; `applyCliDefault` records it): run by
/// the standalone `blade test knobs` only, after everything else, because an
/// earlier in-process `blade run` in the full suite may have set that source.
let private statefulReaders =
    set [ "PrintForm.describe"; "PrintForm.applyCliDefault.flag"; "PrintForm.applyCliDefault.env" ]

/// The checks. `stateful` adds the PrintForm-state tables (standalone only).
let private runChecks (blockName: string) (stateful: bool) (suiteCleared: string list)
                      (suitePinned: (string * string) list) (args: string list) : BlockResult =
    printHeader (blockName + ": the environment-knob registry (src/Knobs.fs)")
    let mutable passed = 0
    let mutable failed = 0
    let mutable failedNames = []
    let check name cond detail =
        if cond then
            passed <- passed + 1
            resultLine Pass name detail
        else
            failed <- failed + 1
            failedNames <- failedNames @ [ name ]
            resultLine Fail name detail
    let regen = "then run `blade test knobs --write` and commit docs/reference/knobs.md"
    // A registry set against a hand-kept list, each side's extra names with the fix.
    let setDiff (label: string) (listName: string) (registry: string list) (witness: string list) =
        let r = Set.ofList registry
        let w = Set.ofList witness
        let extra = Set.difference r w |> Set.toList
        let missing = Set.difference w r |> Set.toList
        let parts =
            [ if not missing.IsEmpty then
                  yield $"""in {listName} but not so in src/Knobs.fs: {String.concat ", " missing} -- add or correct the entry in src/Knobs.fs, {regen}"""
              if not extra.IsEmpty then
                  yield $"""so in src/Knobs.fs but not in {listName}: {String.concat ", " extra} -- correct the entry in src/Knobs.fs (or the list), {regen}""" ]
        check label parts.IsEmpty (if parts.IsEmpty then $"{r.Count} names" else String.concat "; " parts)

    let root = DocTests.tryDocRoot ()

    // ---- --write (standalone only): regenerate the page first ----
    match root with
    | Some r when List.contains "--write" args ->
        let path = Path.Combine(r, "docs", "reference", "knobs.md")
        Blade.Nullness.directoryOf path |> Option.iter (Directory.CreateDirectory >> ignore)
        File.WriteAllText(path, renderReference (), System.Text.UTF8Encoding(false))
        printfn "  wrote %s" path
    | _ -> ()

    // ---- 1. the old-versus-new tables ----
    let runTables (pick: string -> bool) =
        let byReader = tables |> List.filter (fun (r, _, _, _) -> pick r) |> List.groupBy (fun (r, _, _, _) -> r)
        for (readerName, rows) in byReader do
            match readers |> List.tryFind (fun (n, _) -> n = readerName) with
            | None -> check $"table {readerName}" false "no new reader of that name in tests/KnobsTests.fs `readers`"
            | Some (_, f) ->
                let bad =
                    rows
                    |> List.choose (fun (_, env, file, expected) ->
                        let hostPaths = hostTextOf readerName
                        let hostEnv = env |> List.map (fun (k, v) -> (k, Option.map hostPaths v))
                        let got = withRow hostEnv file (f hostEnv)
                        let expected =
                            match tablesT12 |> List.tryFind (fun (r, e, _) -> r = readerName && e = env && file.IsNone) with
                            | Some (_, _, changed) -> hostPaths changed
                            | None -> hostPaths expected
                        if got = expected then None
                        else
                            let envText = env |> List.map (fun (k, v) -> $"{k}={fmtOpt v}") |> String.concat " "
                            Some $"{envText}: old {expected}, new {got}")
                check $"table {readerName}" bad.IsEmpty
                    (if bad.IsEmpty then $"{rows.Length} rows equal the old reader's"
                     else "a knob reader parses differently from the recorded old one: " + String.concat "; " (List.truncate 4 bad))
    runTables (fun r -> not (statefulReaders.Contains r))
    check "every new reader has a table"
        (readers |> List.forall (fun (n, _) -> tables |> List.exists (fun (r, _, _, _) -> r = n)))
        $"{readers.Length} readers, {tables.Length} rows"
    check "first tables: each T12 row names a recorded row whose old result differs"
        (tablesT12 |> List.forall (fun (r, e, n) -> tables |> List.exists (fun (r2, e2, f2, old) -> r = r2 && e = e2 && f2.IsNone && old <> n)))
        $"{tablesT12.Length} intended changes"
    runK16bTables check

    // ---- 2. the registry ----
    let names = Knobs.all |> List.map _.Name
    let dups = names |> List.countBy id |> List.filter (fun (_, c) -> c > 1) |> List.map fst
    check "registry: names unique" dups.IsEmpty
        (if dups.IsEmpty then $"{names.Length} knobs" else $"""duplicated in src/Knobs.fs `all`: {String.concat ", " dups}""")
    let longText = Knobs.all |> List.filter (fun k -> k.Text.Length = 0 || k.Text.Length >= 160) |> List.map _.Name
    check "registry: one line under 160 characters each" longText.IsEmpty
        (if longText.IsEmpty then "" else $"""shorten the Text of {String.concat ", " longText} in src/Knobs.fs, {regen}""")
    let noValues = Knobs.all |> List.filter (fun k -> k.Values.IsEmpty || k.Default = "") |> List.map _.Name
    check "registry: a default and at least one value each" noValues.IsEmpty
        (if noValues.IsEmpty then "" else $"""give {String.concat ", " noValues} a Default and Values in src/Knobs.fs, {regen}""")
    let strayMirror =
        Knobs.all |> List.filter (fun k -> k.Kind <> Knobs.OptimizerGate && k.Values |> List.exists _.Mirror)
        |> List.map _.Name
    check "registry: mirror arms only on optimizer gates" strayMirror.IsEmpty
        (if strayMirror.IsEmpty then "" else $"""{String.concat ", " strayMirror}: a mirror value on a knob whose Kind is not OptimizerGate""")
    check "registry: Knobs.tryFind finds every entry"
        (Knobs.all |> List.forall (fun k -> Knobs.tryFind k.Name = Some k)) ""
    setDiff "registry optimizer gates = Optimize.optimizerGates" "Optimize.optimizerGates (Kind = OptimizerGate)"
        (Knobs.all |> List.filter (fun k -> k.Kind = Knobs.OptimizerGate) |> List.map _.Name)
        Optimize.optimizerGates
    check "Optimize.optimizerGates has no duplicate"
        (List.length (List.distinct Optimize.optimizerGates) = Optimize.optimizerGates.Length) ""
    setDiff "registry mirror arms = Optimize.optimizerGateMirrors" "Optimize.optimizerGateMirrors (a `mirror` value)"
        (Knobs.all |> List.collect (fun k -> k.Values |> List.filter _.Mirror |> List.map (fun v -> k.Name + "=" + v.Spell)))
        (Optimize.optimizerGateMirrors |> List.map (fun (k, v) -> k + "=" + v))
    setDiff "registry cleared knobs = suiteClearedKnobs" "CliSelfTests.suiteClearedKnobs (Suite = Cleared / ClearedAndPinned)"
        (Knobs.all
         |> List.filter (fun k -> match k.Suite with Knobs.Cleared | Knobs.ClearedAndPinned _ -> true | _ -> false)
         |> List.map _.Name)
        suiteCleared
    setDiff "registry pinned knobs = suitePinnedKnobs" "CliSelfTests.suitePinnedKnobs (Suite = Pinned / ClearedAndPinned)"
        (Knobs.all
         |> List.choose (fun k -> match k.Suite with Knobs.Pinned p | Knobs.ClearedAndPinned p -> Some (k.Name + "=" + p) | _ -> None))
        (suitePinned |> List.map (fun (k, v) -> k + "=" + v))
    setDiff "registry persisted keys = Setup.persistedToolchainKeys" "Setup.persistedToolchainKeys (Toolchain = Persisted)"
        (Knobs.all |> List.filter (fun k -> k.Toolchain = Knobs.Persisted) |> List.map _.Name)
        Setup.persistedToolchainKeys

    match root with
    | None ->
        resultLine Skip "registry vs docs/reference/knob-notes.md, raw reads, docs/reference/knobs.md" "no repository root (docs/formalism.md + CLAUDE.md) above the working directory or the binary"
    | Some r ->
        let notes = File.ReadAllText(Path.Combine(r, "docs", "reference", "knob-notes.md"))
        let inNotes (name: string) = Regex.IsMatch(notes, "(?<![A-Z0-9_])" + Regex.Escape name + "(?![A-Z0-9_])")
        let wrongDoc =
            Knobs.all |> List.filter (fun k -> inNotes k.Name <> k.Documented)
            |> List.map (fun k ->
                if k.Documented then $"{k.Name} is marked Documented in src/Knobs.fs but docs/reference/knob-notes.md does not name it (set Documented = false)"
                else $"{k.Name} is named in docs/reference/knob-notes.md but marked Documented = false in src/Knobs.fs (set it true)")
        check "registry: Documented = named in docs/reference/knob-notes.md" wrongDoc.IsEmpty
            (if wrongDoc.IsEmpty then "" else String.concat "; " wrongDoc + "; " + regen)
        let tableNames = notesTableNames notes
        let notInRegistry = tableNames |> List.filter (fun n -> (Knobs.tryFind n).IsNone)
        check "knob-notes.md table: every row's knob is in the registry"
            (not tableNames.IsEmpty && notInRegistry.IsEmpty)
            (if tableNames.IsEmpty then "no knob table found under the `## Notes by knob` heading of docs/reference/knob-notes.md"
             elif notInRegistry.IsEmpty then $"{tableNames.Length} names"
             else $"""in the knob-notes.md table but not in src/Knobs.fs: {String.concat ", " notInRegistry} -- add an entry to src/Knobs.fs (and to `all`), {regen}""")

        // ---- 3. no raw read and no literal knob name in src/ ----
        let srcRoot = Path.Combine(r, "src")
        let sources =
            Directory.GetFiles(srcRoot, "*.fs", SearchOption.AllDirectories)
            |> Array.map (fun p -> "src/" + Path.GetRelativePath(srcRoot, p).Replace('\\', '/'))
            |> Array.filter (fun rel -> not (rawReadExempt.Contains rel))
            |> Array.sort
        let offending (rx: Regex) =
            sources
            |> Array.toList
            |> List.collect (fun rel ->
                File.ReadAllLines(Path.Combine(r, rel))
                |> Array.mapi (fun i l -> (i + 1, l))
                |> Array.filter (fun (_, l) -> not (l.TrimStart().StartsWith "//") && rx.IsMatch l)
                |> Array.map (fun (i, _) -> $"{rel}:{i}")
                |> Array.toList)
        let rawOffenders = offending rawEnvRead
        check "src/ reads the environment only through the registry" rawOffenders.IsEmpty
            (if rawOffenders.IsEmpty then $"{sources.Length} files; PATH and INCLUDE are not knobs; src/CliSelfTests.fs restores what it sets"
             else String.concat ", " rawOffenders + " -- read it through the registry (Knobs.raw / Knobs.flag / Knobs.switch / Knobs.word with the entry; a new variable gets an entry in src/Knobs.fs)")
        let literalOffenders = offending literalKnobName
        check "src/ passes registry entries, not knob names, to the name-keyed helpers" literalOffenders.IsEmpty
            (if literalOffenders.IsEmpty then ""
             else String.concat ", " literalOffenders + " -- pass the entry (Blade.Knobs.x, or Knobs.x.Name to Toolchain.get / getWithOrigin)")

        // ---- 4. the generated page is in sync ----
        let page = Path.Combine(r, "docs", "reference", "knobs.md")
        let onDisk = if File.Exists page then File.ReadAllText(page).Replace("\r\n", "\n") else ""
        check "docs/reference/knobs.md is the registry's rendering"
            (onDisk = renderReference ())
            (if onDisk = renderReference () then ""
             elif File.Exists page then "the page is stale: run `blade test knobs --write` and commit docs/reference/knobs.md"
             else "the page is missing: run `blade test knobs --write` and commit docs/reference/knobs.md")

    // ---- last, standalone only: the tables that touch PrintForm's process state ----
    if stateful then runTables statefulReaders.Contains

    printFooter blockName [ $"{passed} passed"; $"{failed} failed" ]
    { Block = blockName; Passed = passed; Failed = failed; Skipped = 0; FailedNames = failedNames }

/// The default suite's block: every check that holds no process state -- the
/// registry against the hand-written notes and the hand-kept lists, the literal-read check,
/// the generated page, and the old-versus-new tables except PrintForm's.
let runKnobsSyncTests (suiteCleared: string list) (suitePinned: (string * string) list) : BlockResult =
    runChecks "Knobs Sync" false suiteCleared suitePinned []

/// `blade test knobs [--write]`: the sync checks plus the PrintForm-state tables.
let runKnobsTests (suiteCleared: string list) (suitePinned: (string * string) list) (args: string list) : BlockResult =
    runChecks "Knobs" true suiteCleared suitePinned args

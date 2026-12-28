// blade.toolchain.json -- the durable, OS-neutral record of where this
// machine keeps Blade's native toolchain (docs/plans/plan-toolchain-packaging.md).
// Written by `blade setup` (future phase), read here by the configuration
// gates that historically read only process environment variables
// (BLAS/LAPACK tiers, NETCDF_DIR, MSMPI_BIN).
//
// Precedence per key: process env var > toolchain file > absent. The env
// half is LIVE -- re-read on every call, because the test harnesses pin
// BLADE_* variables mid-process and expect the next consultation to honor
// them (the same rule that keeps `blasAvailable` and `Build.optFlags`
// functions rather than module-level values). The file half is cached per
// path: `blade setup` writes the file and exits, so a running process never
// needs to observe a mid-run edit, and gates are consulted from codegen's
// routing decisions where per-call file IO would be waste.
//
// File location: $BLADE_TOOLCHAIN_FILE if set (tests point this at temp
// files; the per-path cache is what makes that work in-process), else
// blade.toolchain.json beside the executable (AppContext.BaseDirectory --
// the same anchor the C++ runtime headers deploy from).
//
// Shape: one flat JSON object with string values, keys spelled EXACTLY like
// the env vars they mirror ({"OPENBLAS_DIR": "...", "BLADE_BLAS": "1"}).
// One vocabulary, two sources -- documentation for either is documentation
// for both, and `blade doctor` can report a value's origin by comparing.
module Blade.Toolchain

open System
open System.IO
open System.Text.Json

/// A missing file is the normal unconfigured state. A malformed one must
/// never be used as an empty base for a setup merge.
let internal readFile (path: string) : Map<string, string> =
    try
        use doc = JsonDocument.Parse(File.ReadAllText path)
        if doc.RootElement.ValueKind <> JsonValueKind.Object then
            raise (InvalidDataException "expected a JSON object")
        let mutable settings = Map.empty
        for p in doc.RootElement.EnumerateObject() do
            if p.Value.ValueKind <> JsonValueKind.String || settings.ContainsKey p.Name then
                raise (InvalidDataException $"expected a unique string setting for {p.Name}")
            match p.Value.GetString() with
            | null -> raise (InvalidDataException $"expected a string for {p.Name}")
            | value -> settings <- settings.Add(p.Name, value)
        settings
    with
    | :? FileNotFoundException | :? DirectoryNotFoundException -> Map.empty

let private parseFile (path: string) =
    try
        let settings = readFile path
        for knob in Knobs.all do
            if knob.Toolchain = Knobs.EnvOnly && settings.ContainsKey knob.Name then
                eprintfn "Warning: %s: %s is environment-only and ignored here" path knob.Name
        settings
    with
    | :? JsonException | :? InvalidDataException | :? IOException | :? UnauthorizedAccessException as ex ->
        eprintfn "Warning: ignoring toolchain file %s: %s" path ex.Message
        Map.empty

let private fileCache =
    System.Collections.Concurrent.ConcurrentDictionary<string, Map<string, string>>()

/// The file consulted for THIS process: $BLADE_TOOLCHAIN_FILE if set, else
/// beside the executable. Public so `blade setup` writes exactly where the
/// reader reads, and doctor can name the file it consulted.
let activePath () : string =
    match Knobs.raw Knobs.toolchainFile with
    | null | "" -> Path.Combine(AppContext.BaseDirectory, "blade.toolchain.json")
    | p -> p

/// Drop the per-path parse cache. `blade setup` calls this after writing the
/// file (the cache exists because setup normally writes and EXITS; setup
/// itself is the one process that edits mid-run), as do tests.
let refresh () : unit =
    fileCache.Clear()

let private fileValues () : Map<string, string> =
    fileCache.GetOrAdd(activePath (), parseFile)

/// Which source supplied a configuration value -- `blade doctor` reports
/// this so a stale toolchain.json shadowed by an env var (or vice versa) is
/// visible instead of mysterious.
type Origin =
    | FromEnv
    | FromFile

/// Env-first lookup with provenance. Empty strings count as unset on BOTH
/// sides, matching the `null | ""` convention every existing env gate
/// already used.
let getWithOrigin (key: string) : (string * Origin) option =
    match Knobs.rawNamed key with
    | null | "" ->
        fileValues ()
        |> Map.tryFind key
        |> Option.filter (fun v -> v <> "")
        |> Option.map (fun v -> (v, FromFile))
    | v -> Some (v, FromEnv)

/// Env-first lookup (the common form; provenance dropped).
let get (key: string) : string option =
    getWithOrigin key |> Option.map fst

/// The reading of an on/off switch. ONE grammar for every BLADE_* boolean
/// knob, trimmed and case-insensitive: `1` / `on` / `true` is on, `0` / `off`
/// / `false` is off, unset or empty (or all blanks) is unset, and anything
/// else is `SwitchOther` with the trimmed text, for the knobs that also take
/// a value (a cache directory). The knobs used to parse independently --
/// three accepted only an exact `1` or `on`, the cache knobs trimmed and
/// accepted `true`, and BLADE_MEMCHECK read anything but `0` as ON, so
/// `BLADE_MEMCHECK=off` turned memcheck on.
type Switch =
    | SwitchOn
    | SwitchOff
    | SwitchUnset
    | SwitchOther of string

/// `Knobs.Parse.Reading` under this type's case names (the grammar lives in
/// Knobs.Parse; this type predates it and its cases are matched across the
/// compiler).
let private ofReading (r: Knobs.Parse.Reading) : Switch =
    match r with
    | Knobs.Parse.On -> SwitchOn
    | Knobs.Parse.Off -> SwitchOff
    | Knobs.Parse.Unset -> SwitchUnset
    | Knobs.Parse.Other t -> SwitchOther t

/// Parse one switch value (`None` = unset).
let parseSwitch (value: string option) : Switch =
    ofReading (Knobs.Parse.switchOf value)

/// The switch knob `k` (a registry entry), read from the process environment
/// PER CALL (never cached: harnesses pin these mid-process).
let envSwitch (k: Knobs.Knob) : Switch =
    ofReading (Knobs.switch k)

/// A boolean knob: on or off as spelled, else `defaultOn` -- an unset knob
/// AND an unrecognized value both read as the default, so a typo never
/// flips a default-off knob on (or a default-on pass off).
let envFlag (k: Knobs.Knob) (defaultOn: bool) : bool =
    Knobs.flag k defaultOn

/// Does THIS BUILD keep the serial association of every fold
/// (`BLADE_FP_REPRO=1|on`, or the compatibility spelling `BLADE_FP_REASSOC=0|off`)?
/// The canonical predicate; `Blade.CodeGenState.fpReproEnabled` re-exports it
/// (its doc comment states the policy). It lives here so the optimizer
/// (which compiles before the emitters) reads the SAME predicate. Per call,
/// never cached.
let fpReproEnabled () : bool =
    Knobs.flag Knobs.fpRepro false
    || Knobs.switch Knobs.fpReassoc = Knobs.Parse.Off

/// Does this build take the PLATFORM LIBM's exp & co. everywhere (BLADE_MATH=libm, or a repro build) instead of Blade's
/// own (docs/formalism.md section 2.4)? Read once, by the lowering, which writes the answer into each call's name
/// (`IR.libmMark`). Per call, never cached.
let platformMath () : bool =
    fpReproEnabled ()
    || (match Knobs.raw Knobs.math with
        | null -> false
        | s -> s.Trim().Equals("libm", System.StringComparison.OrdinalIgnoreCase))

/// One key of BLADE_TILE_TUNE, the SPEED-ONLY parameter list (`key=value`
/// pairs separated by commas, spaces or semicolons; unknown keys ignored, a
/// malformed value = `dflt`). The one parser: the emitters' keys
/// (`CodeGenExprSupport.tileTune`, which documents them) and the optimizer's
/// (`sel_cap`, Optimize.compactionSelCapBytes) both read it here. Per call,
/// never cached.
let tileTune (key: string) (dflt: int64) : int64 =
    Knobs.Parse.tileTune key dflt (Knobs.raw Knobs.tileTune)

/// The threaded reduction join (bench gap G7, `CodeGenFusion.joinedFoldThreadPlan`):
/// `BLADE_JOIN_THREADS` unset / `1` / `on` = an explicitly requested, fully
/// licensed `<&!>` join opens one Path B team over its shared traversal;
/// `0` / `off` = today's serial (vectorized) join, for A/B. Emission-only.
/// Lives here so the sibling-fold pass (which compiles before the emitters)
/// reads the SAME predicate. Per call, never cached.
let joinThreadsEnabled () : bool =
    Knobs.flag Knobs.joinThreads true

/// Does this build emit thread-level OpenMP constructs? `BLADE_OMP_THREADS`
/// is a THREAD COUNT with off-words: `1` (one thread) suppresses exactly as
/// `0` / `off` / `false` do, while `on` / `true` are no count at all and
/// leave emission on; unset = on. The canonical predicate;
/// `Blade.CodeGenState.ompThreadEmissionEnabled` re-exports it (its doc
/// comment states the policy). Per call, never cached.
let ompThreadEmissionEnabled () : bool =
    // ONE read: the switch and the count test see the same value (a second read could find it unset).
    let raw = Knobs.raw Knobs.ompThreads
    match Knobs.Parse.switch raw with
    | Knobs.Parse.Off -> false
    | Knobs.Parse.On ->
        // `1` reads as On in the shared grammar; here it is the count 1. (On means set: never null here.)
        (match raw with null -> true | v -> v.Trim() <> "1")
    | _ -> true

/// BLADE_POOL_RETAIN -- the RUNTIME allocator's retention policy (round-3 A4,
/// bench gap G52), an OPT-IN arm beside the default, never the default (the
/// user's decision, 2026-10-21). Both lane runtimes keep a cache of freed
/// pools committed for the next request of the same size: the C++ lane's
/// `blade_pool` (nested_array_utilities.hpp, per THREAD, thread_local) and
/// the LLVM lane's shim allocator (blade_llvm_shim.c, plain globals: that lane
/// has no threads, so its one cache is the process's). The policy is two
/// numbers -- the largest block retained and the retained-bytes budget:
///
///   unset / `default`     -> the default, 32 MB blocks / 64 MB budget since
///                            round 4 wave 6 (G185 (a), the user's decision of
///                            2026-11-08, measured: pm08_churn's 24 MB per-call
///                            temporary 0.199 -> 0.10 s in both lanes, stencil
///                            mt8 peak WS 51.4 -> 51.6 MiB); no define, the
///                            runtimes' own constants;
///   `0` / `off`           -> the PRE-WAVE-6 limits, 4 MB / 8 MB, restated as
///                            the define pair (a non-default arm, `off`);
///   `1` / `on`            -> the measured probe's retention: 64 MB / 96 MB;
///   `<maxMB>:<budgetMB>`  -> an explicit pair for A/B sweeps, whole MB with
///                            0 < max <= budget <= 1048576;
///   `small`               -> the default limits AND the small-block cache (gap
///                            G677): freed blocks of at most 512 B are kept too,
///                            eight a size; `<any of the above>+small` adds it
///                            to that policy. One more define, BLADE_POOL_SMALL;
///   anything else         -> the DEFAULT, with a warning line on stderr and
///                            the plan line naming the malformed value.
///
/// A non-default policy reaches the C++ lane as `#define BLADE_POOL_MAX_BLOCK`
/// / `BLADE_POOL_BUDGET` lines at the top of the generated .cpp (so the exe
/// cache keys on it through the emitted text), and the LLVM lane as the same
/// two `-D` defines on the shim's compile, which enter the shim object's
/// identity hash and through it `llvmExeCacheKey`. Env first, then the
/// toolchain-file key of the same name (`blade setup` persists an env value).
///
/// HONESTY (what the arm is and is not): retention RELOCATES the release of a
/// large pool out of the timed region (to its reuse, an eviction, or the
/// thread's exit -- the main thread's at process exit); it is not less total
/// work. The budget is PER THREAD in the C++ lane, so T threads may retain
/// T x budget. And the process's peak working set can RISE under the arm
/// without any page reuse (a retained A stays resident while an unrelated B
/// allocates) -- or stay where it was. Per call, never cached.
type PoolRetention =
    { /// "default" (unset, `default`, or malformed) | "off" (`0`/`off`, the pre-wave-6 limits) | "retain" (`1`/`on`) | "pair"
      /// | "small" (the default limits with the small-block cache)
      Arm: string
      /// As the plan and the emitted comment spell it: "default" | "0" | "1" | "<max>:<budget>", with "+small"; "small"
      Setting: string
      MaxBlockMB: int64
      BudgetMB: int64
      /// The small-block cache is on (`small`, `<policy>+small`).
      Small: bool
      /// "env BLADE_POOL_RETAIN" | "blade.toolchain.json" | "default"
      Source: string
      /// The unrecognized value that was read as the default, if any.
      Malformed: string option }
    member p.IsDefault = p.Arm = "default"
    member p.MaxBlockBytes = p.MaxBlockMB <<< 20
    member p.BudgetBytes = p.BudgetMB <<< 20

/// The default policy (MB) -- the runtime headers' own constants, restated
/// (round 4 wave 6, G185 (a)).
let poolRetainDefaultMB = (32L, 64L)
/// `BLADE_POOL_RETAIN=0` / `off`: the pre-wave-6 default, as a define pair.
let poolRetainOffMB = (4L, 8L)
/// `BLADE_POOL_RETAIN=1`: the probe arm measured in wave 3 (G52).
let poolRetainArmMB = (64L, 96L)
/// The largest budget a pair may name (1 TiB): keeps every shift in range.
let poolRetainLimitMB = 1048576L
/// The largest block the small-block cache keeps (bytes): the runtimes' own
/// constant (blade_pool::kSmallBytes, BLADE_SMALL_MAX), restated.
let poolSmallBlockBytes = 512

/// Parse one BLADE_POOL_RETAIN value (None = unset). Pure; `source` is
/// carried into the record.
let rec parsePoolRetention (value: string option) (source: string) : PoolRetention =
    let (dMax, dBud) = poolRetainDefaultMB
    let mk arm setting mx bud malformed =
        { Arm = arm; Setting = setting; MaxBlockMB = mx; BudgetMB = bud; Small = false; Source = source; Malformed = malformed }
    let dflt setting malformed = mk "default" setting dMax dBud malformed
    match value |> Option.map (_.Trim()) with
    | None | Some "" -> dflt "default" None
    | Some v ->
        match v.ToLowerInvariant() with
        | "default" -> dflt "default" None
        | "small" -> { mk "small" "small" dMax dBud None with Small = true }
        | low when low.EndsWith("+small", StringComparison.Ordinal) ->
            // the policy in front, which must be a limit setting of its own
            let p = parsePoolRetention (Some (v.Substring(0, v.Length - "+small".Length))) source
            if p.Malformed.IsSome || p.Small || v.StartsWith("+", StringComparison.Ordinal) then dflt "default" (Some v)
            elif p.IsDefault then { p with Arm = "small"; Setting = "small"; Small = true }
            else { p with Setting = p.Setting + "+small"; Small = true }
        | "0" | "off" | "false" -> (let (m, b) = poolRetainOffMB in mk "off" "0" m b None)
        | "1" | "on" | "true" -> (let (m, b) = poolRetainArmMB in mk "retain" "1" m b None)
        | _ ->
            match v.Split(':') with
            | [| a; b |] ->
                match Int64.TryParse(a.Trim()), Int64.TryParse(b.Trim()) with
                | (true, mx), (true, bud) when mx > 0L && mx <= bud && bud <= poolRetainLimitMB ->
                    mk "pair" $"{mx}:{bud}" mx bud None
                | _ -> dflt "default" (Some v)
            | _ -> dflt "default" (Some v)

/// The policy in force for this compile: env BLADE_POOL_RETAIN, else the
/// toolchain-file key, else the default. Per call, never cached.
let poolRetention () : PoolRetention =
    match getWithOrigin Knobs.poolRetain.Name with
    | Some (v, FromEnv) -> parsePoolRetention (Some v) "env BLADE_POOL_RETAIN"
    | Some (v, FromFile) -> parsePoolRetention (Some v) "blade.toolchain.json"
    | None -> parsePoolRetention None "default"

/// The preprocessor defines a NON-default policy compiles both runtimes with
/// (name, bytes); empty for the default, so the default build is untouched.
let poolRetentionDefines (p: PoolRetention) : (string * int64) list =
    (if p.IsDefault || p.Arm = "small" then []
     else [ "BLADE_POOL_MAX_BLOCK", p.MaxBlockBytes; "BLADE_POOL_BUDGET", p.BudgetBytes ])
    @ (if p.Small then [ ("BLADE_POOL_SMALL", 1L) ] else [])

/// WHERE A FRESH BLOCK LIES (gap G1311): the smallest block both runtimes ask huge pages
/// for (BLADE_POOL_HUGE, bytes here), and the smallest the C++ lane lays on a 64-byte
/// boundary (BLADE_POOL_ALIGN); 0 = off. And the pool's middle band (BLADE_POOL_MID, gap
/// G1316): the smallest freed block kept below the 16 KB of the retention policy, 0 = off.
/// The defaults are the runtimes' own constants (nested_array_utilities.hpp,
/// blade_llvm_shim.c), restated. Per call, never cached.
type PoolPlacement = { HugeMin: int64; AlignMin: int64; MidMin: int64 }
let poolPlacementDefault = { HugeMin = 4L <<< 20; AlignMin = 1024L; MidMin = 1024L }
/// The alignment's default without the middle band (a block used once must earn the call).
let poolAlignWithoutMid = 4096L
let poolPlacement () : PoolPlacement =
    let read (knob: Knobs.Knob) (lo: int64) (hi: int64) (scale: int64) (dflt: int64) =
        match Knobs.raw knob with
        | null | "" -> dflt
        | v ->
            match v.Trim().ToLowerInvariant() with
            | "0" | "off" | "false" -> 0L
            | t ->
                match Int64.TryParse t with
                | true, n when n >= lo && n <= hi -> n * scale
                | _ -> dflt
    let mid = if Knobs.flag Knobs.poolMid true then poolPlacementDefault.MidMin else 0L
    { HugeMin = read Knobs.poolHuge 1L 1048576L (1L <<< 20) poolPlacementDefault.HugeMin
      AlignMin = read Knobs.poolAlign 64L (1L <<< 30) 1L (if mid = 0L then poolAlignWithoutMid else poolPlacementDefault.AlignMin)
      MidMin = mid }

/// The defines of a placement that is not the default; none for the default.
let poolPlacementDefines (p: PoolPlacement) : (string * int64) list =
    [ if p.HugeMin <> poolPlacementDefault.HugeMin then "BLADE_POOL_HUGE_MIN", p.HugeMin
      if p.MidMin <> poolPlacementDefault.MidMin then "BLADE_POOL_MID_MIN", p.MidMin
      if p.AlignMin <> poolPlacementDefault.AlignMin then "BLADE_POOL_ALIGN_MIN", p.AlignMin
      // (a test instrument: storage filled with NaN bytes before the program gets it)
      if Knobs.flag Knobs.poolPoison false then "BLADE_POOL_POISON", 1L ]

/// `blade plan`'s build line for it. Off Linux the runtimes leave the first two to the heap.
let describePoolPlacement (llvmLane: bool) (p: PoolPlacement) : string =
    let align =
        if llvmLane then "every block on a 64-byte boundary"
        elif p.AlignMin = 0L then "no alignment beyond new[]'s"
        else $"blocks of {p.AlignMin} B and more on a 64-byte boundary"
    let huge = if p.HugeMin = 0L then "huge pages not asked for" else $"huge pages asked for from {p.HugeMin >>> 20} MB"
    let mid =
        if p.MidMin = 0L then "freed blocks below 16 KB not kept"
        else (let scope = (if llvmLane then "the process" else "a thread") in $"freed blocks of {p.MidMin} B to 16 KB kept, 16 at most, {scope}")
    $"pool placement: {align}, {huge} (on Linux); {mid}"

/// `blade plan`'s build line for the policy.
/// Which runtime holds the retained pools -- the lane that BUILDS the program
/// (`blade plan` passes the lane its own verdict selected; an LLVM refusal or
/// fallback is the C++ lane). It decides the budget's SCOPE: the C++ lane's
/// `blade_pool` is thread_local (one budget per thread), the LLVM shim's cache
/// is plain globals (one budget for the process; that lane has no threads).
type PoolLane =
    | PoolLaneCpp
    | PoolLaneLlvm

/// The budget scope as the plan JSON and the C++ run record spell it.
let poolBudgetScope (lane: PoolLane) : string =
    match lane with
    | PoolLaneCpp -> "per-thread"
    | PoolLaneLlvm -> "process"

/// `blade plan`'s build line for the policy in the lane that builds the
/// program. A VALID default (unset or `0`/`off`) prints no provenance; a
/// non-default policy names its setting and source; a malformed value keeps
/// its diagnostic.
let describePoolRetention (lane: PoolLane) (p: PoolRetention) : string =
    let small =
        if not p.Small then ""
        else
            match lane with
            | PoolLaneCpp ->
                $"; small-block cache on (opt-in): freed pools and row tables of 2 to 64 elements, at most {poolSmallBlockBytes} B, are kept for the next request of the same type and length, 8 a length, per thread"
            | PoolLaneLlvm ->
                $"; small-block cache on (opt-in): freed pools of at most {poolSmallBlockBytes} B are kept for the next request of the same rounded size, 8 a size, for the process"
    let scope = match lane with PoolLaneCpp -> "per thread" | PoolLaneLlvm -> "per process"
    if p.IsDefault then
        let (m, b) = poolRetainDefaultMB
        let laneNote = match lane with PoolLaneCpp -> "" | PoolLaneLlvm -> ", the LLVM lane's shim allocator"
        let why =
            match p.Malformed with
            | Some v -> $" -- BLADE_POOL_RETAIN='{v}' ({p.Source}) is not default, 1/on, 0/off, small or <maxMB>:<budgetMB> with 0 < max <= budget (each with or without +small), read as the default"
            | None -> ""
        $"pool retention: default ({m} MB / {b} MB {scope}{laneNote}){why}"
    else
        let head = $"pool retention: BLADE_POOL_RETAIN={p.Setting} ({p.Source}) -> {p.MaxBlockMB} MB / {p.BudgetMB} MB {scope} "
        (match lane with
         | _ when p.Arm = "small" -> head + "(the default limits)"
         | PoolLaneCpp when p.Arm = "off" ->
            head
            + "(the pre-wave-6 limits, C++ lane blade_pool, restated as defines; the default since round 4 wave 6 is "
            + $"{fst poolRetainDefaultMB} MB / {snd poolRetainDefaultMB} MB per thread; the run record's policy.pool says which arm ran)"
         | PoolLaneLlvm when p.Arm = "off" ->
            head
            + "(the pre-wave-6 limits, LLVM lane shim allocator, ONE budget for the process, restated as defines; "
            + "this lane writes NO run record)"
         | PoolLaneCpp ->
            head
            + $"(opt-in arm, C++ lane blade_pool; a released pool of 16 KB .. {p.MaxBlockMB} MB stays committed until reuse, eviction, flush or thread exit, "
            + $"so T threads may retain T x {p.BudgetMB} MB and the peak working set can rise without any reuse; it moves the release out of the timed region, "
            + "it is not less work; the run record's policy.pool says which arm ran)"
         | PoolLaneLlvm ->
            head
            + $"(opt-in arm, LLVM lane shim allocator: ONE {p.BudgetMB} MB budget for the process, no threads; a released pool of 16 KB .. {p.MaxBlockMB} MB stays committed until reuse, eviction or the atexit flush, "
            + "so the peak working set can rise without any reuse; it moves the release out of the timed region, it is not less work; "
            + "this lane writes NO run record: this line and the shim object's identity, captured beside a measurement, are build evidence, not an observed runtime record)")
        + small

/// Coverage mode is shared by admission and rendering. A retained inline
/// must not be admitted when the instrumentation renderer owns its nest.
let private ompCoverageMode = System.Threading.AsyncLocal<bool ref | null>()
let ompCoverageModeCell () =
    match ompCoverageMode.Value with
    | null ->
        let fresh = ref false
        ompCoverageMode.Value <- fresh
        fresh
    | v -> v
let setOmpCoverageMode on = ompCoverageMode.Value <- ref on

let private poolRetentionWarned = System.Collections.Concurrent.ConcurrentDictionary<string, bool>()

/// The warning line for a malformed value, once per value per process.
let warnPoolRetention (p: PoolRetention) : unit =
    match p.Malformed with
    | Some v when poolRetentionWarned.TryAdd(v, true) ->
        let (m, b) = poolRetainDefaultMB
        eprintfn "warning: BLADE_POOL_RETAIN='%s' (%s) is not default, 1/on, 0/off, small or <maxMB>:<budgetMB> with 0 < max <= budget <= %d (each with or without +small); the default pool retention (%d MB / %d MB per thread) is used" v p.Source poolRetainLimitMB m b
    | _ -> ()

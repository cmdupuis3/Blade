// Interpreter driver (Milestone M0).
//
// Wraps the tree-walking evaluator (Blade.Interp.Core) and value printer
// (Blade.Interp.Print) into a single process-like entry point, runProgram,
// whose (ExitCode, Stdout, Stderr) result the differential gate
// (tests/InterpDiff.fs) diffs against the compiled C++ binary produced by
// CodeGen. The driver owns only sequencing, output assembly, and the mapping
// of every failure mode to the gate's exit-code protocol; it evaluates and
// prints nothing itself.
//
// Compiled inside Blade.fsproj after Interp/{Value,CppFormat,Numerics,
// RandMirror}.fs and after Core/Print, so it references the concrete IR and
// the sibling interpreter modules directly.
module Blade.Interp.Run

open System
open System.Text
open Blade.Types
open Blade.IR
open Blade.IRLoopStructure
open Blade.IRStorage
open Blade.IRLift
open Blade.IRMono
open Blade.IRPrint
open Blade.IRValidate
open Blade.Interp.Value

/// The process-like result of one interpreter run -- the triple the
/// differential gate compares, mirroring an OS process's exit code + streams.
type InterpResult =
    { ExitCode: int
      Stdout: string
      Stderr: string
      /// A private-memo plan table the run IGNORED because it is not this
      /// program's (lead ruling L27; Core.InterpState.IgnoredPlan): the first
      /// plan's map that does not belong. None: the plans that reached the run
      /// were the program's own, or there were none. Test harnesses assert None.
      IgnoredPlanTable: string option
      /// The run stopped because it used up `InterpLimits.MaxSteps`, and for no
      /// other reason. Its exit code and stderr are the BL8005 panic's, as they
      /// always were; this says the PROGRAM has no fault, only more work than
      /// the budget allows, which is what lets a session compile it instead.
      StepBudgetExceeded: bool }

/// What a completed run leaves behind for the NEXT run of a session that
/// EXTENDS it (`ReplSession`, notebook/REPL lanes).
///
/// The REPL re-lowers and re-runs the whole accumulated session on every
/// submission, because SSA IRIds are minted fresh by each lowering pass, so a
/// root Env keyed by IRId cannot survive into the next pass (Interp/Repl.fs).
/// That argument is about the Env, not about the VALUES: a top-level binding
/// whose defining source and preceding session are unchanged computes the same
/// value whatever ids it drew this time. Keying on the binding NAME -- the one
/// handle that IS stable across passes -- lets the next run adopt those values
/// and skip their initializers, which is what turns a session's cost from
/// quadratic in cell count into linear.
///
/// NOT EVERY VALUE CAN BE CARRIED (`memoizableValue`), and a binding that is
/// not carried runs again, on top of the END state of the prefix. That is only
/// the same as its first run when it writes nothing and reads nothing that was
/// written after it. `planRestore` decides it before anything runs, and offers
/// the memo as a whole or not at all: a session whose prefix cannot be restored
/// runs from the start, which is always right.
///
/// CORRECTNESS ALSO RESTS ON THE CALLER'S PREFIX RULE: a memo may only be offered to
/// a run whose session snippets START WITH exactly the snippets that produced
/// it (ReplSession.EvalCandidate). Then these values are the true end state of
/// running that prefix -- including any mutation a later prefix binding
/// performed on an earlier one, since the memo was taken after the prefix had
/// wholly run -- and the names it carries are exactly the prefix's, because
/// top-level names are unique within a session and a redefinition splices in
/// place (so it changes the snippet list and misses the prefix test).
type SessionMemo =
    { /// name -> (the IR type the binding had when cached, its value).
      Values: Map<string, IRType * Value>
      /// Every top-level name that ran, carried or not: what tells a binding
      /// that would run a SECOND time from one that is new.
      Ran: Set<string>
      /// The names whose evaluation may write storage bound outside them
      /// (`writingBindings`), filled in by the caller. It licenses reusing a
      /// PROPER prefix of the cached snippets: a cached snippet that the new
      /// candidate drops may have written into a binding being kept, and then
      /// the kept values do not describe the prefix alone.
      Writers: Set<string>
      /// Names whose evaluation is what produces this session's display frames
      /// (see the `emitted` bracketing in execProgram). Recorded so the fact
      /// survives into later runs: such a binding may only be adopted when
      /// `Frames` also carries what it emitted, since a binding that does not
      /// re-run cannot re-emit, and a plot that stopped re-emitting would
      /// vanish from the editor's panel.
      FrameEmitters: Set<string>
      /// For each frame emitter, the frames it emitted, ready to REPLAY.
      /// Cached beside the value and sound for the same reason: under the
      /// prefix rule a binding eligible for adoption had the same inputs, so
      /// the frames it would emit now are the frames it emitted then.
      /// Replaying them is what lets an unchanged plot cost nothing on the
      /// next cell's evaluation instead of recomputing its whole field --
      /// which, for a notebook whose cells render, is the difference between
      /// a fixed per-evaluation tax the size of every plot in the session and
      /// no tax at all.
      Frames: Map<string, (string * bool * bool) list> }

let emptyMemo : SessionMemo =
    { Values = Map.empty; Ran = Set.empty; Writers = Set.empty; FrameEmitters = Set.empty; Frames = Map.empty }

/// INSTRUMENT (session-memo tests only; the compiler never reads them). How
/// many top-level bindings the most recent `runProgramMemo` ADOPTED from its
/// incoming memo -- initializer skipped -- and how many it had to evaluate.
/// "The cache survived" has no other observable: a memo hit and a recompute
/// print the same value, and wall clock is not a pin. Overwritten per run;
/// single-threaded by construction, since the REPL/notebook lanes evaluate one
/// candidate at a time in one process.
let mutable lastMemoAdopted = 0
let mutable lastMemoEvaluated = 0

/// Does a cached type still describe the same value SHAPE as the binding's
/// freshly lowered type? Deliberately NOT structural equality, and that is the
/// whole point of this function existing.
///
/// An `IRIndexTypeG.Id` is an SSA ordinal minted by the lowering pass that
/// produced it (`IRBuilder.FreshId`, counting up from 0 in declaration order).
/// Two passes over the SAME session therefore hand one array type DIFFERENT
/// ids as soon as anything ahead of it consumes a different number of ids --
/// and a later cell that triggers fresh domain elaboration does exactly that,
/// because `Blade.ML.Elaborate.expand` splices its generated functions at the
/// FRONT of the module (so every user declaration shifts). `Blade.Grad.expand`
/// splices each synthesized derivative BESIDE ITS ROOT declaration instead,
/// which is why `ad.grad` in a later cell never showed this and `ml.*` always
/// did. Comparing ids rejected every array binding in the session over a
/// difference the memo's own doc calls unpreservable -- it is precisely why
/// the cache is keyed on NAMES and not on ids.
///
/// What the guard is actually FOR is the inference hazard: Blade infers across
/// the whole session, so a later cell can pin an earlier binding's element
/// type or its rank, and a value cached under the old type would be the wrong
/// shape. `canonTypeKey` (IRMono, written for HM specialization dedup) is
/// already the occurrence-id-INDEPENDENT structural key -- same element type,
/// rank, extent and symmetry => same key -- so it decides exactly that
/// question and nothing else. Its opaque catch-all ("T", for the type forms it
/// does not describe) is excluded: such a type can still be adopted, but only
/// on exact equality, never on a key match.
let private memoTypeAgrees (cachedTy: IRType) (nowTy: IRType) : bool =
    cachedTy = nowTy
    || (let k = canonTypeKey cachedTy
        k <> "T" && k = canonTypeKey nowTy)

/// Is this value safe to carry across a lowering boundary?
///
/// Only self-contained MATERIALIZED data is. `VDeferred` and `VLoopObj` close
/// over an `Env` and `VClosure` over capture cells keyed by IRId; adopting one
/// into a freshly lowered program would resurrect ids from a dead pass. They
/// are also precisely the CHEAP values -- a deferred binding has not computed
/// anything yet -- so refusing them costs nothing. The expense this memo exists
/// to remove sits in `|> compute`-materialized arrays, which carry no env.
///
/// Compound and sparse arrays, sum values and group keys are such data too: a
/// buffer beside a table of integers, with no environment in either. A write
/// to one goes into that buffer, so leaving them out lost the write (G850).
let rec private memoizableValue (v: Value) : bool =
    match v with
    | VInt _ | VInt32 _ | VNat32 _ | VNat64 _ | VFloat _ | VFloat32 _ | VComplex _ | VComplex64 _
    | VBool _ | VString _ | VChar _ | VUnit -> true
    | VArray _ | VCompound _ | VSparse _ | VGroupKeys _ -> true
    | VTuple vs -> Array.forall memoizableValue vs
    | VStruct (_, fields) -> fields |> Array.forall (snd >> memoizableValue)
    | VVariant (_, _, payload) -> payload |> Option.forall memoizableValue
    | VClosure _ | VLoopObj _ | VDeferred _ -> false

/// Assemble the printable module for a (possibly multi-module) program. M0
/// corpus programs are single-module; for a merged multi-module program the
/// printer runs over one synthetic module carrying every binding in module
/// order, exactly as CodeGen.genSelfContainedProgramFromIR merges modules
/// (functions first, bindings concatenated in module order).
let private printableModule (program: IRProgram) : IRModule =
    match program.Modules with
    | [ single ] -> single
    | many ->
        // Every per-module table merges, as codegen's merge does -- TYPES
        // included: taking the head module's alone left the printer unable to
        // see a struct any later module (main, typically) declared, while the
        // compiled lane's merged module could.
        let mergeMaps (pick: IRModule -> Map<'k, 'v>) =
            many |> List.fold (fun acc m -> Map.fold (fun a k v -> Map.add k v a) acc (pick m)) Map.empty
        { many.Head with
            Types = many |> List.collect _.Types
            Functions = many |> List.collect _.Functions
            Bindings = many |> List.collect _.Bindings
            ProviderReads = mergeMaps _.ProviderReads
            ProviderWrites = mergeMaps _.ProviderWrites
            RandomInits = mergeMaps _.RandomInits
            CompoundInits = mergeMaps _.CompoundInits
            SparseInits = mergeMaps _.SparseInits
            MutableArrayLets = many |> List.fold (fun acc m -> Set.union acc m.MutableArrayLets) Set.empty
            LetMutBinders = many |> List.fold (fun acc m -> Set.union acc m.LetMutBinders) Set.empty
            DerivedFuncOrigins = mergeMaps _.DerivedFuncOrigins
            FunctionAliasNames = many |> List.fold (fun acc m -> Set.union acc m.FunctionAliasNames) Set.empty
            StaticTables = many |> List.map _.StaticTables |> Set.unionMany }

/// Bound without being evaluated: a loop object, an uncomputed map, another
/// name for one. It reads its operands where it is used.
let private bindsOnly (deferred: Set<IRId>) (b: IRBinding) : bool =
    match b.Value with
    | IRMethodFor _ | IRObjectFor _ | IRVar _ -> true
    | _ -> deferred.Contains b.Id

/// Which top-level bindings may write, when they are evaluated, storage bound
/// outside them: an assignment, a call of a function that writes a variable of
/// the session or a `mut` parameter, a block with either in it. A binding that
/// only fills storage of its own does not count.
let private writingBindingsOf (merged: IRModule) : IRBinding -> bool =
    let hasAssign (e: IRExpr) =
        e :: Blade.OptimizeAnalysis.embeddedExtentExprs e |> List.exists (existsIRExpr (function IRAssign _ -> true | _ -> false))
    let payload (b: IRBinding) = Blade.Optimize.bindingPayloadExpr merged b
    let deferred = Blade.CodeGen.computeDeferredIds merged.Bindings
    // what runs where it is named
    let code =
        dict [ for f in merged.Functions do yield (f.Id, f.Body)
               for b in merged.Bindings do if bindsOnly deferred b then yield (b.Id, payload b) ]
    // No assignment in reach is proof enough; the write analysis also answers
    // "may write" for a function value it cannot follow.
    let reachesAssign (root: IRExpr) =
        let seen = System.Collections.Generic.HashSet<IRId>()
        let work = System.Collections.Generic.Stack<IRExpr>([ root ])
        let mutable found = false
        while not found && work.Count > 0 do
            let e = work.Pop()
            if hasAssign e then found <- true
            else
                for r in e :: Blade.OptimizeAnalysis.embeddedExtentExprs e do
                    iterIRExpr (function
                        | IRVar (id, _) when code.ContainsKey id && seen.Add id -> work.Push code[id]
                        | _ -> ()) r
        found
    let mayWrite = lazy (Blade.Optimize.scheduleMayWriteWithCallbacksIn [] merged)
    if not (code.Values |> Seq.exists hasAssign || merged.Bindings |> List.exists (payload >> hasAssign)) then fun _ -> false
    else fun b -> (let e = payload b in reachesAssign e && mayWrite.Force () e)

/// The names of `writingBindingsOf` over a whole program. What a hidden binding
/// writes is said of the one it was split off from.
let writingBindings (program: IRProgram) : Set<string> =
    let merged = printableModule program
    let writes = writingBindingsOf merged
    let names = merged.Bindings |> List.map (fun b -> (b.Id, b.Name)) |> Map.ofList
    merged.Bindings
    |> List.filter writes
    |> List.map (fun b ->
        Map.tryFind b.Id merged.DerivedFuncOrigins
        |> Option.bind (fun origin -> Map.tryFind origin names)
        |> Option.defaultValue b.Name)
    |> Set.ofList

/// The part of a memo a run may use, decided over the whole program before
/// anything runs.
type private Restore =
    { /// The memo itself, or `emptyMemo` when the prefix cannot be restored.
      Memo: SessionMemo
      /// Bindings that are not evaluated at all: a hidden one a pass split off
      /// (`__shared_r`, the call behind `let r = snap(a)`) whose only readers
      /// are adopted. Running it again ran the user's call twice (G870).
      Skip: Set<IRId> }

/// May the bindings of `merged` that the memo does not carry run (again) on the
/// state the memo describes? `adopts` says which ones it does carry.
let private planRestore (merged: IRModule) (memo: SessionMemo) (adopts: IRBinding -> bool) : Restore =
    let bindings = merged.Bindings |> List.filter (fun b -> not (isRecReplayBinding b)) |> Array.ofList
    let adopted = bindings |> Array.map adopts
    if memo.Ran.IsEmpty then { Memo = emptyMemo; Skip = Set.empty }
    elif Array.forall id adopted then { Memo = memo; Skip = Set.empty }
    else
    let synthesized (b: IRBinding) = Map.containsKey b.Id merged.DerivedFuncOrigins
    let payloads = lazy (bindings |> Array.map (Blade.Optimize.bindingPayloadExpr merged))
    let names (id: IRId) (e: IRExpr) =
        e :: Blade.OptimizeAnalysis.embeddedExtentExprs e |> List.exists (existsIRExpr (function IRVar (v, _) -> v = id | _ -> false))
    let skip =
        bindings
        |> Array.filter (fun b ->
            synthesized b
            && not (merged.Functions |> List.exists (fun f -> names b.Id f.Body))
            && (let readers = [ for i in 0 .. bindings.Length - 1 do if names b.Id (payloads.Force()[i]) then i ]
                not readers.IsEmpty && readers |> List.forall (fun i -> adopted[i])))
        |> Array.map _.Id
        |> Set.ofArray
    // The prefix: everything up to the last binding that is known to have run.
    // A name the memo does not know in there (one a pass spelled differently
    // this time) is judged like the others.
    let last = bindings |> Array.tryFindIndexBack (fun b -> memo.Ran.Contains b.Name) |> Option.defaultValue -1
    let writes = lazy (writingBindingsOf merged)
    let writesAt = Array.init bindings.Length (fun i -> lazy (writes.Force () bindings[i]))
    let deferred = lazy (Blade.CodeGen.computeDeferredIds merged.Bindings)
    let harmless (i: int) =
        not (writesAt[i].Force ())
        && (bindsOnly (deferred.Force ()) bindings[i]
            || seq { i + 1 .. last } |> Seq.forall (fun j -> skip.Contains bindings[j].Id || not (writesAt[j].Force ())))
    let rerunsHarmless =
        seq { 0 .. last }
        |> Seq.forall (fun i -> adopted[i] || skip.Contains bindings[i].Id || harmless i)
    if rerunsHarmless then { Memo = memo; Skip = skip } else { Memo = emptyMemo; Skip = Set.empty }

// Exit-code protocol (mirrors the C++ runtime plus a private interpreter lane):
//   0   - normal completion.
//   1   - InterpPanic: a Blade runtime guard fired. Matches blade_rt::panic,
//         which prints the diagnostic and std::exit(1) (cpp/blade_runtime.hpp).
//   125 - a feature the interpreter/printer does not implement yet
//         (Core.InterpUnsupported / Print.PrintUnsupported). A distinct code so
//         the gate classifies SKIP-UNSUPPORTED apart from a real divergence.
//   70  - any other .NET exception escaping the run: an interpreter bug, not a
//         program fault (70 == BSD EX_SOFTWARE, "internal software error").

[<Literal>]
let ExitOk = 0

[<Literal>]
let ExitPanic = 1

[<Literal>]
let ExitUnsupported = 125

[<Literal>]
let ExitInterpBug = 70

/// Format an InterpPanic byte-for-byte like cpp/blade_runtime.hpp:29-41's
/// blade_rt::panic: an `error[CODE]: msg\n` line, then a `  --> file:line\n`
/// location line when a span is carried (file present and line > 0), then the
/// Blade shadow-stack frames innermost-first (`frames` is already in that
/// order -- Core.capturedFrames walks `depth-1 .. 0`). Each frame carries
/// file=nullptr and line=0 (`BLADE_FRAME(name, nullptr, 0)`), so panic's
/// `if (stack[i].file && stack[i].line > 0)` guard is always false: a frame
/// line is exactly `  at <name>\n`, no ` (file:line)` suffix.
let private formatPanic (code: string) (msg: string) (file: string option) (line: int) (frames: string list) : string =
    let sb = StringBuilder()
    sb.Append("error[").Append(code).Append("]: ").Append(msg).Append('\n') |> ignore
    match file with
    | Some f when line > 0 ->
        sb.Append("  --> ").Append(f).Append(':').Append(line).Append('\n') |> ignore
    | _ -> ()
    for fn in frames do
        sb.Append("  at ").Append(fn).Append('\n') |> ignore
    sb.ToString()

// Random-fill bindings (rand.<fam>, RandomInits/RandGen).
//
// Lowering records a `let A = rand.<kind>(key, params.., shape)` binding with a
// unit placeholder Value and its RandGen(kind, keyIR, parIRs) in
// IRModule.RandomInits. CodeGen materializes it at the binding's position via
// genRandGenBinding: allocate the dense pool, then ONE
// `blade_rand::<kind>(pool_base(A.data), card, (int64_t)(key)[, (double)(p)..])`
// call (card = product of extents, row-major flat pool, one draw per slot). The
// interpreter mirrors this so output prints byte-for-byte like the compiled
// binary; RandMirror.draws reproduces the mt19937_64 stream bit-exactly.

/// Truncate a key value toward zero to int64, exactly as codegen's cast
/// `(int64_t)(key)` (mirrors Core.toI64, which is private to Core).
let private keyToInt64 (v: Value) : int64 =
    match v with
    | VInt n -> n
    | VInt32 n -> int64 n
    | VNat32 n -> int64 n
    | VNat64 n -> int64 n
    | VFloat f -> int64 f
    | VFloat32 f -> int64 (float f)
    | VBool b -> if b then 1L else 0L
    | VChar c -> int64 (int c)
    | _ -> 0L

/// Widen a distribution-parameter value to float, exactly as codegen's
/// `(double)(p)` cast (the checker already types these against Float64, so the
/// integer arms only cover a literal that promoted).
let private parToFloat (v: Value) : float =
    match v with
    | VFloat f -> f
    | VFloat32 f -> float f
    | VInt n -> float n
    | VInt32 n -> float n
    | VNat32 n -> float n
    | VNat64 n -> float n
    | VBool b -> if b then 1.0 else 0.0
    | VChar c -> float (int c)
    | _ -> 0.0

/// Unwrap the categorical weights argument to the flat `double*` pool codegen
/// hands the runtime. The checker guarantees a dense rank-1 Float64 array, so
/// its store is a plain SFloat; anything else means the guarantee was lost
/// upstream and is raised rather than coerced. `k` is the checker-pinned extent
/// codegen passes as the length -- a disagreement with the actual pool would
/// desynchronize interpreter and binary, so it is caught here instead.
let private weightsPool (v: Value) (k: int) : float[] =
    match v with
    | VArray ba ->
        match ba.Data with
        | SFloat data when data.Length = k -> data
        | SFloat data ->
            raise (Core.InterpUnsupported
                     $"rand.categorical weights pool has {data.Length} elements but the pinned extent is {k}")
        | _ -> raise (Core.InterpUnsupported "rand.categorical weights are not a dense Float64 pool")
    | _ -> raise (Core.InterpUnsupported "rand.categorical weights did not evaluate to an array")

/// Materialize a `rand.<fam>` binding as CodeGen.genRandGenBinding emits it.
/// Component extents come from the binding's ArrayElem type (one entry per rank
/// component, all static IRLitInt -- codegen `#error`s otherwise). card
/// = product of extents; the key, the family's runtime Float64 parameters and
/// (for categorical) the weights array are evaluated in the ROOT env (they may
/// reference earlier bindings) and cast as codegen casts them; RandMirror draws
/// `card` values keyed by it. The flat pool is reshaped via
/// ArrayOps.mkDenseArray, exactly as every other dense interpreter array is.
///
/// STORE TYPE follows the binding's element type, which is the same fork the
/// C++ pool type takes: categorical fills an SInt store from `int64[]` draws,
/// every other family an SFloat store from `float[]` draws. Routing categorical
/// through the float path would print its indices as `0` vs `0.0`-formatted
/// doubles and break byte-parity with the binary.
let private materializeRandGen (state: Core.InterpState) (root: Env) (binding: IRBinding) (kind: string) (keyExpr: IRExpr) (parExprs: IRExpr list) (weightsExpr: (IRExpr * int) option) (addressExpr: (IRExpr * IRExpr) option) : Value =
    match binding.Type with
    | ArrayElem arrTy ->
        let extents =
            arrTy.IndexTypes
            |> List.collect (fun idx ->
                List.replicate idx.Rank
                    (match idx.Extent with
                     | IRLit (IRLitInt n) -> n
                     | _ -> raise (Core.InterpUnsupported "rand binding with a non-literal extent")))
        let card = int64 (ArrayOps.denseLength (Array.ofList extents))
        let key = keyToInt64 (Core.evalExpr state root keyExpr)
        // Params are evaluated ONCE, before the fill, left-to-right -- matching
        // the single C++ call whose arguments are evaluated before the loop.
        let pars = parExprs |> List.map (fun p -> parToFloat (Core.evalExpr state root p))
        // .NET arrays are int-indexed, so the draw count is int-bounded exactly
        // as the pool it fills; card stays int64 to match codegen's `1L` fold.
        // The `_at` address channel: stream key and sample offset, cast as
        // codegen casts them (`(int64_t)`), evaluated once like the key.
        let address =
            addressExpr |> Option.map (fun (sExpr, oExpr) ->
                (keyToInt64 (Core.evalExpr state root sExpr), keyToInt64 (Core.evalExpr state root oExpr)))
        let store =
            match weightsExpr, address with
            | Some (wExpr, k), None ->
                let w = weightsPool (Core.evalExpr state root wExpr) k
                SInt (RandMirror.drawsCategorical kind key w (int card))
            | Some (wExpr, k), Some (s, o) ->
                let w = weightsPool (Core.evalExpr state root wExpr) k
                SInt (RandMirror.drawsCategoricalAt kind key s o w (int card))
            | None, _ ->
                // A Float32 fill (the _f32 kind): the Float64 draws of the same addresses, converted (RandMirror.f32Of).
                let (baseKind, is32) = Blade.Rand.Elaborate.splitWidth kind
                let ds =
                    match address with
                    | Some (s, o) -> RandMirror.drawsAt baseKind key s o pars (int card)
                    | None -> RandMirror.draws baseKind key pars (int card)
                if is32 then SFloat32 (ds |> Array.map (RandMirror.f32Of baseKind)) else SFloat ds
        state.Cells <- state.Cells + card
        VArray (ArrayOps.mkDenseArray arrTy.ElemType arrTy.IndexTypes (Array.ofList extents) store)
    | _ -> raise (Core.InterpUnsupported "rand binding is not an array type")

// Provider reads (`let A = view |> alias.read` over a netcdf/zarr var).
//
// Lowering records a deferred provider read in IRModule.ProviderReads (keyed by
// the receiving binding's IRId; IR.fs ProviderReadSpec) and CodeGen materializes
// it at the binding's position via genProviderReadBinding (CodeGen.fs ~L8296):
// dispatched on the registered ProviderSpec (Blade.ProviderRegistry), it emits
// the provider's runtime C++ reader (nc_get_var_* / zarr fstream chunk reads).
//
// The interpreter mirrors that in-process: at the binding's position (exactly
// like RandomInits), it invokes the registered F# provider's compile-time
// whole-payload reader -- ProviderSpec.ReadVarData, the same entry point the
// static fold (ProviderStatics.readAndFold) uses -- and shapes the result into
// a dense BladeArray of the variable's declared type.
//
// CWD ASYMMETRY (load-bearing gotcha). spec.FilePath is the store path baked
// as given in the source. The compiled binary resolves it against its own cwd
// (the exe's directory at runtime); the interpreter resolves it against the
// compiler process cwd. A relative path reads identical bytes on both sides
// only when the fixture is staged at both locations (the two-copy scheme
// NetcdfTests/ZarrTests use). An absolute path is cwd-independent and always
// agrees. ReadVarData is called with the path verbatim (no rewriting).
//
// SCOPE: dense whole-variable reads, packed (SymIdx/AntisymIdx) reads and
// their windows, OrbIdx pools and compound (load_compound) reads are mirrored.
//
// STREAMS AND WRITES are interpreted only for a caller that asks for them
// (`runProgramWithStores`, the provider tests' second lane). A `.stream` holds
// the same cells as a `.read`, which that caller reads whole; a session keeps
// the compiled lane, which holds one block at a time. A write is a side
// effect: this lane never touches a file, it hands the cells it would write
// back to the caller.

/// The cells an `alias.write` hands its provider, in the order the store holds
/// them: row-major for a dense array, the canonical pool for a packed one.
type StoreWrite =
    { Spec: ProviderWriteSpec
      Cells: Blade.ProviderRegistry.ProviderPayload }

/// A numeric payload as a store of `elemTy`'s cells: the cell the compiled
/// lane's pool holds (one rounding for a Float32, a wrap for an Int32).
let private payloadStore (what: string) (elemTy: IRType) (payload: Blade.ProviderRegistry.ProviderPayload) : Store =
    match ArrayOps.elemThrough elemTy, payload with
    | Some ETFloat64, Blade.ProviderRegistry.PFloats xs -> SFloat xs
    | Some ETFloat64, Blade.ProviderRegistry.PInts xs -> SFloat (xs |> Array.map float)
    | Some ETInt64, Blade.ProviderRegistry.PInts xs -> SInt xs
    // an integer variable's cells are integers: only a file that changed after the program was lowered answers floats
    | Some (ETInt64 | ETInt32), Blade.ProviderRegistry.PFloats _ ->
        raise (InterpPanic ("BL2011", $"{what}: a cell is not an integer in the Int64 range -- file changed since compilation?", None, 0))
    | Some ETFloat32, Blade.ProviderRegistry.PFloats xs -> SFloat32 (xs |> Array.map float32)
    | Some ETFloat32, Blade.ProviderRegistry.PInts xs -> SFloat32 (xs |> Array.map float32)
    | Some ETInt32, Blade.ProviderRegistry.PInts xs -> SInt32 (xs |> Array.map int32)
    | Some ETNat32, Blade.ProviderRegistry.PNats (xs, _) -> SNat32 (xs |> Array.map uint32)
    | Some ETNat64, Blade.ProviderRegistry.PNats (xs, _) -> SNat64 xs
    | _ -> raise (Core.InterpUnsupported $"{what} into a non-numeric element type")

/// The packed (SymIdx/AntisymIdx) read: the canonical pool, or of a window
/// [lo, hi) the cells whose packed coordinates all lie in it, moved down by lo.
let private materializePackedRead (state: Core.InterpState) (spec: ProviderReadSpec) : Value =
    let what = $"provider read of '{spec.VarName}'"
    match Blade.ProviderRegistry.tryFind spec.Provider |> Option.bind (fun p -> p.ReadPackedPool |> Option.map (fun read -> (p, read))) with
    | None -> raise (Core.InterpUnsupported $"{what}: provider '{spec.Provider}' has no packed pool reader")
    | Some (pspec, readPool) ->
    match readPool spec.FilePath spec.VarName with
    | Error e -> raise (Core.InterpUnsupported $"{what} from '{spec.FilePath}': {e}")
    | Ok data ->
        let idxTys = spec.VarType.IndexTypes
        let extents =
            idxTys |> List.collect (fun ix ->
                match ix.Extent with
                | IRLit (IRLitInt n) -> List.replicate (max 1 ix.Rank) n
                | _ -> raise (Core.InterpUnsupported $"{what}: a packed read of a length known only at run time"))
            |> Array.ofList
        let isPacked = idxTys |> List.collect (fun ix -> List.replicate (max 1 ix.Rank) (ix.Symmetry <> SymNone && ix.Rank >= 2)) |> Array.ofList
        let (lo, stored) =
            match spec.Window with
            | None -> (0L, extents)
            | Some (lo, hi) ->
                // the store's own packed length: its pool walks every tuple of it
                let rank = isPacked |> Array.filter id |> Array.length
                let strict = idxTys |> List.exists (fun ix -> ix.Symmetry = SymAntisymmetric)
                let card = int64 (List.head data.DimLengths)
                let cells n = if strict then Blade.OrbRank.binomOrZero n rank else Blade.OrbRank.binomOrZero (n + int64 rank - 1L) rank
                let rec lengthOf n = if cells n >= card then n else lengthOf (n + 1L)
                let n = lengthOf hi
                (lo, Array.map2 (fun packed e -> if packed then n else e) isPacked extents)
        let picked = ResizeArray<int64 list * int>()
        let mutable k = 0
        ArrayOps.forEachStorageCell idxTys stored (fun _ logical ->
            let moved = logical |> List.mapi (fun d c -> if isPacked[d] then c - lo else c)
            if List.forall2 (fun c e -> c >= 0L && c < e) moved (List.ofArray extents) then picked.Add (moved, k)
            k <- k + 1)
        if k <> (data.DimLengths |> List.fold (*) 1) then
            Blade.Failure.environment (Blade.Diagnostics.ResourceStore (spec.Provider, spec.FilePath)) $"{what}: the store's pool holds {data.DimLengths |> List.fold (*) 1} cells but its declared type has {k}"
        let payload =
            match data.Payload with
            | Blade.ProviderRegistry.PFloats xs -> Blade.ProviderRegistry.PFloats (picked |> Seq.map (fun (_, i) -> xs[i]) |> Array.ofSeq)
            | Blade.ProviderRegistry.PInts xs -> Blade.ProviderRegistry.PInts (picked |> Seq.map (fun (_, i) -> xs[i]) |> Array.ofSeq)
            | Blade.ProviderRegistry.PNats (xs, elem) -> Blade.ProviderRegistry.PNats (picked |> Seq.map (fun (_, i) -> xs[i]) |> Array.ofSeq, elem)
        // the boundary rule over the cells this read hands on (BL8015)
        (match Blade.ProviderRegistry.checkPayload (pspec.MissingRuleOf spec.FilePath spec.VarName) spec.VarName spec.FilePath [ picked.Count ] payload with
         | Some refusal -> raise (InterpPanic ("BL8015", refusal, None, 0))
         | None -> ())
        let flat = payloadStore what spec.VarType.ElemType payload
        let (osym, ostrict) = buildSymmVecWithStrict (mkArrayLike spec.VarType)
        let arr = ArrayOps.allocCompact spec.VarType.ElemType idxTys extents (Array.ofList osym) (Array.ofList ostrict)
        let cells = ArrayOps.mkDenseArray spec.VarType.ElemType [] [| int64 picked.Count |] flat
        picked |> Seq.iteri (fun i (coords, _) -> ArrayOps.writeCompact arr coords (ArrayOps.readCell cells [ int64 i ]))
        state.Cells <- state.Cells + int64 picked.Count
        VArray arr

/// The cells an `alias.write` binding hands its provider. A waiting map is
/// forced under its own name first, as every use by name does (gap G104).
let private capturedWrite (state: Core.InterpState) (root: Env) (spec: ProviderWriteSpec) : StoreWrite =
    let what = $"provider write of '{spec.VarName}'"
    let source =
        match envTryFind root spec.SourceId with
        | Some cell -> Loops.force state root cell.V
        | None -> Blade.Failure.internalError "Interp.Run.capturedWrite" $"{what}: its source has no value"
    let arr =
        match source with
        | VArray arr -> arr
        | _ -> raise (Core.InterpUnsupported $"{what}: a source that is not a dense or packed array")
    let cells = ResizeArray<Value>()
    if ArrayOps.hasWreath arr.IndexTypes then
        for i in 0 .. ArrayOps.wreathCellCount arr - 1 do cells.Add (ArrayOps.readCell arr [ int64 i ])
    else
        ArrayOps.forEachStorageCell arr.IndexTypes arr.Extents (fun storage _ -> cells.Add (ArrayOps.readCell arr storage))
    let payload =
        match ArrayOps.elemThrough spec.SourceType.ElemType with
        | Some (ETFloat64 | ETFloat32) -> Blade.ProviderRegistry.PFloats (cells |> Seq.map ArrayOps.toF64v |> Array.ofSeq)
        | Some (ETInt64 | ETInt32) -> Blade.ProviderRegistry.PInts (cells |> Seq.map ArrayOps.toI64v |> Array.ofSeq)
        | Some (ETNat32 | ETNat64 as elem) -> Blade.ProviderRegistry.PNats (cells |> Seq.map (ArrayOps.toI64v >> uint64) |> Array.ofSeq, elem)
        | _ -> raise (Core.InterpUnsupported $"{what}: a non-numeric element type")
    // blade_rt::refuse_nonfinite_write, before any file effect
    (match payload with
     | Blade.ProviderRegistry.PFloats xs ->
         (match xs |> Array.filter (Double.IsFinite >> not) |> Array.length with
          | 0 -> ()
          | n ->
              let first = xs |> Array.findIndex (Double.IsFinite >> not)
              raise (InterpPanic ("BL8015",
                                  $"{what} to '{spec.FilePath}': {n} cell(s) are NaN or infinite (first at flat cell {first}) -- a read of the store would refuse them; mask or replace them before writing",
                                  None, 0)))
     | Blade.ProviderRegistry.PInts _ | Blade.ProviderRegistry.PNats _ -> ())
    { Spec = spec; Cells = payload }

/// BL8012, the twin of CppNetcdf.ncShapeGuard: a variable's rank and dimension
/// lengths at run time are the ones the program was compiled against (literal
/// extents only -- a non-literal extent has nothing to compare, and the
/// compiled side emits no check for it either).
let private requireBakedShape (spec: ProviderReadSpec) (varName: string) (idxTys: IRIndexType list) (observed: int64 list) : unit =
    let refuse (why: string) =
        raise (InterpPanic ("BL8012", $"NetCDF variable '{varName}' in '{spec.FilePath}' has {why}", None, 0))
    if idxTys.Length <> observed.Length then
        refuse $"rank {observed.Length} at run time; the program was compiled against rank {idxTys.Length}"
    List.zip idxTys observed
    |> List.iteri (fun d (ix, o) ->
        match ix.Extent with
        | IRLit (IRLitInt n) when n <> o -> refuse $"dimension {d} of length {o} at run time; the program was compiled against {n}"
        | _ -> ())

/// A `load_compound(var, mask)` read, as CppNetcdf.genReadCompoundVar does it:
/// both variables whole, each against its baked shape (BL8012), the mask under
/// its own missing rule and the variable's under its own over the PRESENT cells
/// only (BL8015), then the kept cells in a compact store. A provider whose
/// compiled reader has no compound form has none here either. `spec.VarType` is
/// the variable as the file holds it; the compound type is the binding's.
let private materializeCompoundRead (state: Core.InterpState) (binding: IRBinding) (spec: ProviderReadSpec) (maskName: string) (maskType: IRArrayType) : Value =
    let what (v: string) = $"provider read of '{v}'"
    match Blade.ProviderRegistry.tryFind spec.Provider with
    | Some pspec when pspec.GenReadCompoundVar.IsSome ->
        let read (varName: string) =
            match pspec.ReadVarData spec.FilePath varName with
            | Ok data -> data
            | Error e -> raise (Core.InterpUnsupported $"{what varName} from '{spec.FilePath}': {e}")
        let checkRule (varName: string) (data: Blade.ProviderRegistry.ProviderVarData) (inScope: int -> bool) =
            match Blade.ProviderRegistry.checkCells (pspec.MissingRuleOf spec.FilePath varName) varName spec.FilePath data.DimLengths inScope data.Payload with
            | Some refusal -> raise (InterpPanic ("BL8015", refusal, None, 0))
            | None -> ()
        let dense, mask = read spec.VarName, read maskName
        let extentsOf (data: Blade.ProviderRegistry.ProviderVarData) = data.DimLengths |> List.map int64
        requireBakedShape spec spec.VarName spec.VarType.IndexTypes (extentsOf dense)
        requireBakedShape spec maskName maskType.IndexTypes (extentsOf mask)
        checkRule maskName mask (fun _ -> true)
        let present =
            match mask.Payload with
            | Blade.ProviderRegistry.PInts xs -> xs |> Array.map (fun n -> n <> 0L)
            | Blade.ProviderRegistry.PNats (xs, _) -> xs |> Array.map (fun n -> n <> 0UL)
            | Blade.ProviderRegistry.PFloats _ -> raise (Core.InterpUnsupported $"{what maskName}: a floating mask")
        let trail = dense.DimLengths |> List.skip mask.DimLengths.Length |> List.fold (*) 1
        checkRule spec.VarName dense (fun i -> present[i / trail])
        let arrayOf (elemTy: IRType) (data: Blade.ProviderRegistry.ProviderVarData) (store: Store) =
            ArrayOps.mkDenseArray elemTy [] (extentsOf data |> Array.ofList) store
        let compoundType =
            match binding.Type with
            | ArrayElem at -> at
            | _ -> Blade.Failure.internalError "Interp.Run.materializeCompoundRead" $"{what spec.VarName}: the binding is not an array"
        let cv =
            ArrayOps.buildCompound compoundType
                (arrayOf spec.VarType.ElemType dense (payloadStore (what spec.VarName) spec.VarType.ElemType dense.Payload))
                (arrayOf (IRTScalar ETBool) mask (SBool present))
        state.Cells <- state.Cells + cv.Cardinality * cv.TrailingStride
        VCompound cv
    | _ -> raise (Core.InterpUnsupported $"provider '{spec.Provider}' does not support load_compound (variable '{spec.VarName}')")

/// Materialize a deferred provider read as CodeGen.genProviderReadBinding's DENSE
/// arm does, but in-process (see the section header for the cwd asymmetry and
/// gated non-dense arms). Extents come from the payload's own DimLengths; the
/// element/index types come from the spec's VarType. Narrow element types
/// widen into the wide store (Float32 -> SFloat, Int32 -> SInt); Print
/// narrows back at format time, matching `cout << (float)` / `(int32_t)`.
let private materializeProviderRead (streams: bool) (state: Core.InterpState) (binding: IRBinding) (spec: ProviderReadSpec) : Value =
    if spec.Streamed && not streams then
        raise (Core.InterpUnsupported "streamed provider read (.stream -- per-fiber reads not interpreted)")
    elif spec.MaskName.IsSome && spec.MaskType.IsSome then
        materializeCompoundRead state binding spec spec.MaskName.Value spec.MaskType.Value
    // Ahead of the packed gate (which a wreath group also trips) so the wreath
    // arm owns it: a wreath array is a flat pool, not an Array-with-a-skeleton,
    // and `mkDenseArray` below would shape it as a dense prod(ri)-axis tensor.
    // Materialized here from the provider's canonical-pool reader, cell for
    // cell. A provider with no wreath pools (ReadWreathPool = None) still
    // refuses, and it FAILS rather than SKIPs: InterpUnsupported would
    // classify as SKIP-UNSUPPORTED and let a divergence hide behind it.
    elif spec.VarType.IndexTypes |> List.exists (fun ix -> ix.Symmetry = SymWreath) then
        let ix = spec.VarType.IndexTypes |> List.find (fun ix -> ix.Symmetry = SymWreath)
        let levels = Blade.IR.orbitLevelsOf ix
        let refuse (why: string) =
            Blade.Failure.unsupported (Blade.IR.orbitStorageUnsupported
                                     $"provider read of '{spec.VarName}' ({why})" levels)
        match Blade.ProviderRegistry.tryFind spec.Provider with
        | None -> refuse $"provider '{spec.Provider}' is not registered"
        | Some pspec ->
        match pspec.ReadWreathPool with
        | None -> refuse $"provider '{spec.Provider}' stores no OrbIdx pools"
        | Some readPool ->
            if spec.VarType.IndexTypes.Length <> 1 then
                refuse "a wreath group combined with other index groups has no pool layout"
            let n =
                match Blade.IR.orbitBaseExtent ix with
                | IRLit (IRLitInt v) -> v
                | _ -> refuse "a wreath class needs a compile-time extent"
            match readPool spec.FilePath spec.VarName with
            | Error e ->
                // Unlike the dense arm below, this is NOT a SKIP: the compiled
                // side reads the same store from the same path, so a failure
                // here is a real disagreement, not an un-interpreted feature.
                Blade.Failure.environment (Blade.Diagnostics.ResourceStore (spec.Provider, spec.FilePath)) $"provider read of '{spec.VarName}' from '{spec.FilePath}': {e}"
            | Ok data ->
                // The pool arrives as ONE axis of `cardinality` cells; allocWreath
                // sizes the store from cellCountChecked (the same fold that
                // validated shape[0] at metadata parse), so a length disagreement
                // here is the store lying about its own class.
                // The boundary rule over the pool (BL8015), as the compiled
                // reader's assembly tallies it.
                (match Blade.ProviderRegistry.checkPayload (pspec.MissingRuleOf spec.FilePath spec.VarName)
                                                          spec.VarName spec.FilePath data.DimLengths data.Payload with
                 | Some refusal -> raise (InterpPanic ("BL8015", refusal, None, 0))
                 | None -> ())
                let arr = ArrayOps.allocWreath spec.VarType.ElemType spec.VarType.IndexTypes levels n
                let cells = ArrayOps.wreathCellCount arr
                let got = data.DimLengths |> List.fold (*) 1
                if got <> cells then
                    Blade.Failure.environment (Blade.Diagnostics.ResourceStore (spec.Provider, spec.FilePath)) $"provider read of '{spec.VarName}': the store's pool holds {got} cells but OrbIdx{(Blade.IR.ppOrbitLevels levels)} at extent {n} has {cells}"
                let put (i: int) (v: Value) = ArrayOps.wreathWriteAt arr (int64 i) v
                (match ArrayOps.elemThrough spec.VarType.ElemType, data.Payload with
                 | Some (ETFloat64 | ETFloat32), Blade.ProviderRegistry.PFloats xs -> xs |> Array.iteri (fun i x -> put i (VFloat x))
                 | Some (ETFloat64 | ETFloat32), Blade.ProviderRegistry.PInts xs -> xs |> Array.iteri (fun i x -> put i (VFloat (float x)))
                 | Some (ETInt64 | ETInt32), Blade.ProviderRegistry.PInts xs -> xs |> Array.iteri (fun i x -> put i (VInt x))
                 | Some (ETInt64 | ETInt32), Blade.ProviderRegistry.PFloats xs -> xs |> Array.iteri (fun i x -> put i (VInt (int64 x)))
                 | Some ETNat32, Blade.ProviderRegistry.PNats (xs, _) -> xs |> Array.iteri (fun i x -> put i (VNat32 (uint32 x)))
                 | Some ETNat64, Blade.ProviderRegistry.PNats (xs, _) -> xs |> Array.iteri (fun i x -> put i (VNat64 x))
                 | _ ->
                     raise (Core.InterpUnsupported
                             $"provider read of '{spec.VarName}' into a non-numeric element type"))
                state.Cells <- state.Cells + int64 cells
                VArray arr
    elif spec.VarType.IndexTypes |> List.exists (fun ix -> ix.Symmetry <> SymNone && ix.Rank >= 2) then
        materializePackedRead state spec
    else
        match Blade.ProviderRegistry.tryFind spec.Provider with
        | None ->
            raise (Core.InterpUnsupported $"provider '{spec.Provider}' is not registered (ProviderStatics.install)")
        | Some pspec ->
            match pspec.ReadVarData spec.FilePath spec.VarName with
            | Error e ->
                // The provider could not read this variable in-process (missing
                // store relative to the compiler cwd, a packed var ReadVarData
                // refuses, a corrupt chunk, ...). No faithful image -> SKIP rather
                // than diverge; the caller classifies SKIP-UNSUPPORTED.
                raise (Core.InterpUnsupported $"provider read of '{spec.VarName}' from '{spec.FilePath}': {e}")
            | Ok data ->
                let arrTy = spec.VarType
                // Before this guard the array below took its extents from the
                // file while its TYPE kept the baked ones, so a changed file
                // read silently.
                let observed = data.DimLengths |> List.map int64
                requireBakedShape spec spec.VarName arrTy.IndexTypes observed
                // The provider boundary rule (BL8015), the compiled readers'
                // twin: the same rule record, the same sentence. The masked
                // read's raw half (AllowMissing) is exempt -- its mask is
                // derived from these cells in-language.
                if not spec.AllowMissing then
                    match Blade.ProviderRegistry.checkPayload (pspec.MissingRuleOf spec.FilePath spec.VarName)
                                                             spec.VarName spec.FilePath data.DimLengths data.Payload with
                    | Some refusal -> raise (InterpPanic ("BL8015", refusal, None, 0))
                    | None -> ()
                let extents = observed |> Array.ofList
                let store = payloadStore $"provider read of '{spec.VarName}'" arrTy.ElemType data.Payload
                let card = extents |> Array.fold (fun acc e -> acc * e) 1L
                state.Cells <- state.Cells + card
                VArray (ArrayOps.mkDenseArray arrTy.ElemType arrTy.IndexTypes extents store)

/// Execute a program: build state, evaluate every top-level binding in module
/// order into the root env (keyed by the binding's globally-unique IRId -- the
/// SSA scoping discipline in Interp/Value.fs), then print. Raising evaluators
/// propagate out to runProgram's handler.
///
/// `printDeferred` (the borrow oracle, under an evaluation reading): the
/// names of the top-level uncomputed bindings that print -- the set the
/// interpreter's own schedule prints, so a binding prints under a reading
/// exactly when it prints today (COMMON R5 as rewritten: printing is a use).
/// Under reading A the binding prints the cells evaluated at its binding;
/// under reading B it is evaluated at the END of the program, from the inputs
/// as they are then (the print is its last use). None under a reading: no
/// uncomputed binding prints. The third result is the names of the
/// uncomputed bindings this run printed.
let private execProgram (state: Core.InterpState) (merged: IRModule) (program: IRProgram)
                        (testName: string) (memoIn: SessionMemo)
                        (printOnly: Set<string> option) (printDeferred: Set<string> option)
                        (stores: ResizeArray<StoreWrite> option)
                        : InterpResult * SessionMemo * Set<string> =
    // Display frames are per-RUN state (their `meta.id` ordinals restart), so
    // a re-run of the same session produces the same ids and the editor's plot
    // panel updates its entries in place instead of appending duplicates.
    // Frames are NEVER replayed from a memo: the bindings that emit them are
    // excluded from it below, so they re-run and re-emit every pass, and the
    // ids stay the dense 0..n-1 sequence the editor expects.
    Blade.Display.Frame.resetRun ()
    let root = envNew ()
    // A binding an optimizer pass SYNTHESIZED (filed in DerivedFuncOrigins: the
    // top-level sibling-fold carriers `__sfj<id>`) is never adopted from the
    // memo: its name derives from an IR id, so after a later cell shifts the
    // ids the same name may hold another computation (round 4 wave 9, lane A,
    // A4, Codex 0d750baf member 1: `c = 6.0` for 14.0).
    let adoptable (memo: SessionMemo) (synthesized: bool) (b: IRBinding) : Value option =
        if synthesized then None
        else
            match Map.tryFind b.Name memo.Values with
            | Some (cachedTy, cachedV) when memoTypeAgrees cachedTy b.Type
                                            && (not (Set.contains b.Name memo.FrameEmitters)
                                                || Map.containsKey b.Name memo.Frames) -> Some cachedV
            | _ -> None
    let restore =
        planRestore merged memoIn (fun b -> (adoptable memoIn (Map.containsKey b.Id merged.DerivedFuncOrigins) b).IsSome)
    let memoIn = restore.Memo
    // Bindings whose evaluation emitted a display frame this run. They are
    // barred from the outgoing memo so that they re-run next time; a restored
    // binding produces no frame, and a plot that stopped re-emitting would
    // vanish from the panel.
    let frameEmitters = System.Collections.Generic.HashSet<string>(memoIn.FrameEmitters)
    // What each emitter emitted THIS run -- whether it recomputed them or
    // replayed them from the incoming memo. Published so the next run can
    // replay in turn, which is what keeps a warm session warm.
    let outFrames = System.Collections.Generic.Dictionary<string, (string * bool * bool) list>()
    // The run's own memo tally. Zeroed HERE rather than published at the end,
    // so a run that raises partway leaves a truthful partial count instead of
    // the previous run's total.
    lastMemoAdopted <- 0
    lastMemoEvaluated <- 0
    // Function bodies may reference module-level bindings (emitted as
    // main-local capturing lambdas in C++) -- expose the root scope to call
    // frames before any binding evaluates.
    state.Global <- Some root
    for m in program.Modules do
        // A print-replay binding (rec-print-replay v1) is the C++ lane's
        // schedule for x's print; the interpreter keeps x's full buffer.
        for b in m.Bindings |> List.filter (fun b -> not (Blade.IR.isRecReplayBinding b)) do
          // A memo hit adopts the cached value and SKIPS the initializer --
          // the whole point of the cache. The type guard is load-bearing:
          // Blade infers across the whole session, so a later cell can pin an
          // earlier binding's element type (or its rank), and a value cached
          // under the old type would then be the wrong shape. Shapes differ ->
          // fall through and recompute (`memoTypeAgrees` says what "differ"
          // means, and why it is not `=`).
          // Named BEFORE the binding runs or is adopted: the frames it emits
          // or replays are filed under it, and a run that stops inside it
          // leaves the name behind for the session to read.
          Blade.Display.Frame.setOwner b.Name
          let framesBefore = Blade.Display.Frame.emitted ()
          let producedBefore = Blade.Display.Frame.producedCount ()
          if restore.Skip.Contains b.Id then ()
          else
          match adoptable memoIn (Map.containsKey b.Id m.DerivedFuncOrigins) b with
          | Some cachedV ->
              // An emitter is adopted only WITH its frames, which are replayed
              // here, in the binding's own position -- so the run's frame
              // sequence, ids included, is the one it would have computed.
              match Map.tryFind b.Name memoIn.Frames with
              | Some fs when not (List.isEmpty fs) ->
                  Blade.Display.Frame.replay fs
                  frameEmitters.Add b.Name |> ignore
                  outFrames[b.Name] <- fs
              | _ -> ()
              lastMemoAdopted <- lastMemoAdopted + 1
              envBind root b.Id cachedV |> ignore
          | None ->
            lastMemoEvaluated <- lastMemoEvaluated + 1
            // Defer-aware: a deferred combinator binding stores VDeferred (no
            // eager force); a method_for/object_for binding stores VLoopObj;
            // everything else evaluates eagerly, mirroring CodeGen.genBinding.
            // RandomInits / ProviderReads / ProviderWrites bindings are
            // placeholders intercepted here at their position in the binding
            // sequence (so a key expr referencing an earlier binding resolves
            // against the root env, as the C++ counterpart reads earlier
            // main()-locals); the intercept order mirrors CodeGen.genBinding's
            // dispatch (ProviderReads, ProviderWrites, RandomInits, CompoundInits).
            let v =
              try
                match Map.tryFind b.Id m.ProviderReads with
                | Some spec ->
                    materializeProviderRead stores.IsSome state b spec
                | None ->
                match Map.tryFind b.Id m.ProviderWrites with
                | Some spec ->
                    match stores with
                    | Some sink -> sink.Add (capturedWrite state root spec); VUnit
                    // a filesystem side effect: the whole program SKIP-classifies
                    | None -> raise (Core.InterpUnsupported "provider write (alias.write -- a side effect, left to the compiled program)")
                | None ->
                match Map.tryFind b.Id m.RandomInits with
                | Some (RandGen (kind, keyExpr, parExprs, weightsExpr, addressExpr)) ->
                    materializeRandGen state root b kind keyExpr parExprs weightsExpr addressExpr
                | Some (FillModulus _) ->
                    // fill_random(mod) fills with C `rand() % mod`: nondeterministic
                    // and NOT mirrored by RandMirror (only the deterministic
                    // mt19937_64 uniform/normal streams are), so no byte-parity is
                    // possible -- classify SKIP-UNSUPPORTED.
                    raise (Core.InterpUnsupported "fill_random(mod) (C rand()%mod is nondeterministic)")
                | None ->
                    // A CompoundInits binding (compound(A, m) / load_compound)
                    // materializes its compact buffer + rank-to-tuple table here, at
                    // its position in sequence, exactly as genCompoundInitBinding
                    // scatters present cells at the binding's site in main().
                    match Map.tryFind b.Id m.CompoundInits with
                    | Some (denseExpr, maskExpr) ->
                        Loops.materializeCompoundBinding state root b denseExpr maskExpr
                    | None ->
                        // A SparseInits binding (sparse(values, keys)) bundles
                        // the rank-1 values buffer with the key table here, at
                        // its position, mirroring genSparseInitBinding.
                        match Map.tryFind b.Id m.SparseInits with
                        | Some valuesExpr ->
                            Loops.materializeSparseBinding state root b valuesExpr
                        | None ->
                            Core.evalBinding state root b
              with
              // A runtime GUARD (shape / extent / key / empty reduce) carries no
              // expression span; the compiled lane locates it at the declaration
              // being emitted (CodeGenState.declPanicArgs), so this lane names
              // the top-level binding being evaluated -- when lowering recorded
              // its span in this flow. Otherwise it stays unlocated, as before.
              | InterpPanic (code, msg, None, 0)
                    when (let s = Blade.IR.declSpanOf b.Name in s.StartLine > 0 && s.File.IsSome) ->
                  let s = Blade.IR.declSpanOf b.Name
                  raise (InterpPanic (code, msg, s.File, s.StartLine))
            envBind root b.Id v |> ignore
            if Blade.Display.Frame.emitted () > framesBefore then
                frameEmitters.Add b.Name |> ignore
                outFrames[b.Name] <- Blade.Display.Frame.producedSince producedBefore

    // Resolve a binding id to its computed value for the printer. Print decides
    // which bindings render and in what order/format (iostream parity), and
    // emits the leading "<name> completed in 0s" timing line (the gate strips
    // timing lines on both sides).
    // ALIAS CLASSES (gap G60, formalism 10.2; IRLift.deferredAliasClasses, the
    // classification the compiled lanes' print passes share): a deferred map
    // and its top-level aliases are ONE value, so once any member was forced
    // at module level every member prints, with that member's cells (a write
    // through any member is refused at lowering, so they are the same cells).
    let aliasClasses =
        Blade.IRLift.deferredAliasClasses merged.Bindings (Blade.CodeGen.computeDeferredIds merged.Bindings)
    let forcedOwn = System.Collections.Generic.HashSet<IRId>(state.ForcedDeferred)
    aliasClasses |> Map.iter (fun m cls ->
        if cls |> List.exists forcedOwn.Contains then state.ForcedDeferred.Add m |> ignore)
    // Under an evaluation reading an uncomputed binding prints exactly when
    // it prints today (`printDeferred`, the oracle passes today's set); with
    // no set given (the knob alone), none prints.
    let printForced =
        if state.Reading = ReadingToday then state.ForcedDeferred
        else
            match printDeferred with
            | None -> System.Collections.Generic.HashSet<IRId>()
            | Some names ->
                let ids = System.Collections.Generic.HashSet<IRId>()
                for b in merged.Bindings do
                    if names.Contains b.Name then
                        ids.Add b.Id |> ignore
                        // reading B: the print is the last use -- evaluated
                        // now, from the inputs as they are at the end
                        if state.Reading = ReadingAtUse then
                            match envTryFind root b.Id with
                            | Some cell when cell.V.IsVDeferred -> cell.V <- Loops.force state root cell.V
                            | _ -> ()
                ids
    let lookup (id: IRId) : Value option =
        let own = match envTryFind root id with Some cell -> Some cell.V | None -> None
        match own, Map.tryFind id aliasClasses with
        | Some (VDeferred _), Some cls when state.ForcedDeferred.Contains id ->
            cls |> List.tryPick (fun m ->
                if forcedOwn.Contains m then
                    match envTryFind root m with
                    | Some cell when not cell.V.IsVDeferred -> Some cell.V
                    | _ -> None
                else None)
            |> Option.orElse own
        | _ -> own
    let sb = StringBuilder()
    // Frames first, one whole line each at column 0 -- the position the
    // compiled binary puts them in (main()'s body precedes the timing line and
    // the print block), which is what keeps the two lanes byte-identical.
    for frame in Blade.Display.Frame.drain () do
        sb.Append(frame).Append('\n') |> ignore
    // `--print` (BLADE_PRINT) selects the same bindings in BOTH lanes, so a
    // differential run compares like with like. An explicit argument -- the
    // REPL's snippet echo, which shows one binding and hides the session --
    // is a per-call decision and wins over the ambient pin.
    let printOnly =
        match printOnly with
        | Some _ -> printOnly
        | None ->
            let ambient = Blade.CodeGenState.printSelection ()
            // The ambient pin is the user's `--print`: a name that would
            // print nothing is refused, as codegen refuses it (BL7004).
            ambient |> Option.iter (Print.checkAmbientSelection printForced merged)
            ambient
    Print.printBindingsOnly testName lookup printForced merged printOnly sb
    let printedDeferred =
        let deferredIds = Blade.CodeGen.computeDeferredIds merged.Bindings
        merged.Bindings
        |> List.filter (fun b -> deferredIds.Contains b.Id && printForced.Contains b.Id
                                 && (match printOnly with Some only -> only.Contains b.Name | None -> true))
        |> List.map (_.Name)
        |> Set.ofList

    // The memo this run hands to its successor: every top-level binding that
    // holds carryable data, under the type it holds it at. Bindings that were
    // themselves restored are re-published unchanged -- a session that keeps
    // extending keeps its whole prefix warm.
    let outValues =
        program.Modules
        |> List.collect (fun m -> m.Bindings |> List.filter (fun b -> not (Map.containsKey b.Id m.DerivedFuncOrigins)))
        |> List.fold (fun acc b ->
            match envTryFind root b.Id with
            | Some cell when memoizableValue cell.V
                             && (not (frameEmitters.Contains b.Name)
                                 || outFrames.ContainsKey b.Name) ->
                Map.add b.Name (b.Type, cell.V) acc
            | _ -> acc) Map.empty

    // state.Err collects any non-fatal interpreter diagnostics -> stderr.
    // BLADE_NAN_POISON=trace: a run that ends has thrown its NaNs away (blade_rt::nan_farewell)
    if state.NansMade > 0L then state.Err.Append($"nan-poison: {state.NansMade} NaNs were made and thrown away\n") |> ignore
    ({ ExitCode = ExitOk; Stdout = sb.ToString(); Stderr = state.Err.ToString(); IgnoredPlanTable = state.IgnoredPlan; StepBudgetExceeded = false },
     { Values = outValues
       Ran = program.Modules |> List.collect _.Bindings |> List.map _.Name |> Set.ofList
       // Filled in by the caller, which asks before it knows which lane runs.
       Writers = Set.empty
       FrameEmitters = Set.ofSeq frameEmitters
       Frames = outFrames |> Seq.map (fun kv -> kv.Key, kv.Value) |> Map.ofSeq },
     printedDeferred)

/// Run a lowered program under the tree-walking interpreter, mapping each
/// outcome onto the exit-code protocol above. The whole run executes on the
/// large stack (Runtime.fs) -- the same worker the compile pipeline uses --
/// because deep recursion arrives in later milestones; catching on that worker
/// thread means no exception ever crosses back to the caller.
///
/// `memoIn` carries values from a run of a session this one EXTENDS (see
/// SessionMemo for the prefix rule the caller must honour); pass `emptyMemo`
/// for a one-shot run. The returned memo is meaningful only on ExitOk -- any
/// other outcome hands back `emptyMemo`, so a failed or partially-executed run
/// can never seed the next one.
///
/// This form takes the evaluation reading of uncomputed array bindings
/// explicitly (the borrow oracle compares two readings in one process);
/// `runProgramMemo` below reads it from BLADE_INTERP_READING.
let rec runProgramMemoReading (reading: DeferReading) (program: IRProgram) (testName: string) (limits: InterpLimits)
                              (memoIn: SessionMemo) (printOnly: Set<string> option) : InterpResult * SessionMemo =
    let (r, memo, _) = runProgramCore reading None program testName limits memoIn printOnly None
    (r, memo)

/// The run itself: `runProgramMemoReading` plus the oracle's print set in and
/// the printed uncomputed binding names out (execProgram's `printDeferred`).
and runProgramCore (reading: DeferReading) (printDeferred: Set<string> option) (program: IRProgram) (testName: string)
                   (limits: InterpLimits) (memoIn: SessionMemo) (printOnly: Set<string> option)
                   (stores: ResizeArray<StoreWrite> option)
                   : InterpResult * SessionMemo * Set<string> =
    Blade.Runtime.runOnLargeStack (fun () ->
        // The private mirror is a compiled-lane form (rule `private-mirror
        // v1`): this lane evaluates every pair of a certified pair space, as
        // the declared dense layout elaborates it.
        let program = Blade.OptimizePrivateMirror.denseForInterpreter program
        // The program's declaration spans (lowering attached them, gap G76):
        // this flow may not be the one that lowered (the interpreter
        // differential runs it in a Task), and the guard locator reads them.
        Blade.IR.installDeclSpansOf program
        // Build the interpreter state OUTSIDE execProgram but capture it in a ref
        // the panic handler can read: on an escaping InterpPanic we render the
        // shadow-stack frames still live in the state (evalCall never pops on
        // the exception path). (`ref None` guards makeState itself throwing.)
        let stateRef : Core.InterpState option ref = ref None
        try
            // One merged module drives the callables table AND printing, exactly
            // as CodeGen.genSelfContainedProgramFromIR merges modules for main().
            let merged = printableModule program
            // Install the module's callables into the AsyncLocal AnalysisContext
            // on THIS worker thread so buildLoopNestCodeGen can resolve kernels
            // (via resolveKernel/resolveCallable in Interp/Loops.fs). AsyncLocal
            // does not flow from makeState's private table, so it must be set
            // here and restored on exit. Harmless for a pure-scalar run.
            let savedCtx = Blade.IR.setCallablesContext (Blade.IRPrint.buildCallablesTableForModule merged)
            try
                let state = Core.makeStateWith reading merged limits
                // Wire the M2 loop/array backend (Interp/Loops.fs).
                let hooks : Core.InterpHooks =
                    { EvalArrayNode = Loops.evalArrayNode
                      Force = Loops.force
                      ForceCell = Loops.forceCell }
                state.Hooks <- Some hooks
                stateRef.Value <- Some state
                execProgram state merged program testName memoIn printOnly printDeferred stores
            finally
                Blade.IR.restoreAnalysisContext savedCtx
        with
        | InterpPanic (code, msg, file, line) ->
            let frames = match stateRef.Value with Some st -> Core.capturedFrames st | None -> []
            ({ ExitCode = ExitPanic; Stdout = ""; Stderr = formatPanic code msg file line frames; IgnoredPlanTable = (match stateRef.Value with Some st -> st.IgnoredPlan | None -> None); StepBudgetExceeded = (code = "BL8005" && msg = StepBudgetMessage) }, emptyMemo, Set.empty)
        | Core.InterpUnsupported feature ->
            ({ ExitCode = ExitUnsupported; Stdout = ""; Stderr = $"interp-unsupported: {feature}"; IgnoredPlanTable = (match stateRef.Value with Some st -> st.IgnoredPlan | None -> None); StepBudgetExceeded = false }, emptyMemo, Set.empty)
        // Array layer's own "not yet interpreted" signal: ArrayOps compiles
        // before Core, so it raises its own ArrayOpUnsupported instead, which
        // must SKIP-classify identically (Interp/ArrayOps.fs CONTRACT NOTE (2)).
        | ArrayOps.ArrayOpUnsupported feature ->
            ({ ExitCode = ExitUnsupported; Stdout = ""; Stderr = $"interp-unsupported: {feature}"; IgnoredPlanTable = (match stateRef.Value with Some st -> st.IgnoredPlan | None -> None); StepBudgetExceeded = false }, emptyMemo, Set.empty)
        | Print.PrintUnsupported feature ->
            ({ ExitCode = ExitUnsupported; Stdout = ""; Stderr = $"interp-unsupported: {feature}"; IgnoredPlanTable = (match stateRef.Value with Some st -> st.IgnoredPlan | None -> None); StepBudgetExceeded = false }, emptyMemo, Set.empty)
        // Scalar-numerics layer's own signal, on the same footing and for the
        // same reason (Numerics.fs compiles before Core, so it cannot raise
        // InterpUnsupported): a complex intrinsic this build cannot reproduce
        // bit-exactly is a gap in the INTERPRETER, not a fault in the program.
        | Numerics.NumericsUnsupported feature ->
            ({ ExitCode = ExitUnsupported; Stdout = ""; Stderr = $"interp-unsupported: {feature}"; IgnoredPlanTable = (match stateRef.Value with Some st -> st.IgnoredPlan | None -> None); StepBudgetExceeded = false }, emptyMemo, Set.empty)
        | ex ->
            ({ ExitCode = ExitInterpBug; Stdout = ""; Stderr = $"interp-error: {ex.Message}"; IgnoredPlanTable = (match stateRef.Value with Some st -> st.IgnoredPlan | None -> None); StepBudgetExceeded = false }, emptyMemo, Set.empty))

/// `runProgramMemoReading` under the reading BLADE_INTERP_READING selects now.
let runProgramMemo (program: IRProgram) (testName: string) (limits: InterpLimits)
                   (memoIn: SessionMemo) (printOnly: Set<string> option) : InterpResult * SessionMemo =
    runProgramMemoReading (deferReadingFromKnob ()) program testName limits memoIn printOnly

/// The one-shot form: no memo in, memo discarded. Every caller outside the
/// REPL/notebook session lanes (tests, the differential gate, `blade test
/// interp`) runs a whole program exactly once and wants this.
let runProgram (program: IRProgram) (testName: string) (limits: InterpLimits) : InterpResult =
    fst (runProgramMemo program testName limits emptyMemo None)

/// The one-shot form that also reads streams (whole) and interprets provider
/// writes, by returning what each would write; no file is touched. The writes
/// of a run that stopped are the ones it reached. The provider tests compare
/// them with the stores the compiled program wrote.
let runProgramWithStores (program: IRProgram) (testName: string) (limits: InterpLimits) : InterpResult * StoreWrite list =
    let stores = ResizeArray<StoreWrite>()
    let (r, _, _) = runProgramCore (deferReadingFromKnob ()) None program testName limits emptyMemo None (Some stores)
    (r, List.ofSeq stores)

/// The one-shot form under an explicit evaluation reading (the borrow oracle).
let runProgramReading (reading: DeferReading) (program: IRProgram) (testName: string) (limits: InterpLimits) : InterpResult =
    fst (runProgramMemoReading reading program testName limits emptyMemo None)

/// The borrow oracle's one-shot form: an evaluation reading, the set of
/// uncomputed bindings that print (today's: see execProgram), and the names of
/// the uncomputed bindings the run printed.
let runProgramPrinting (reading: DeferReading) (printDeferred: Set<string> option) (program: IRProgram)
                       (testName: string) (limits: InterpLimits) : InterpResult * Set<string> =
    let (r, _, printed) = runProgramCore reading printDeferred program testName limits emptyMemo None None
    (r, printed)

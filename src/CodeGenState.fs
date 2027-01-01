// Code-generation state and vocabulary: the per-compilation emission state
// (CppEmission) and the emission settings (EmitModes),
// env-var gates (BLADE_FP_REASSOC / BLADE_OMP_THREADS / BLADE_MEMCHECK --
// deliberately FUNCTIONS, re-read per call so tests can pin them),
// diagnostics collectors, CodeGenContext helpers, the array-shape
// predicates the interpreter shares, and the type-rendering rec-chain.
module Blade.CodeGenState

open Blade.IR
open Blade.IRLoopStructure
open Blade.IRStorage
open Blade.IRLift
open Blade.IRMono
open Blade.IRPrint
open Blade.IRValidate
open Blade.Types
open Blade.EmitCpp
open Blade.ReynoldsCore

// Runtime diagnostics emission helpers

/// Escape a string for embedding inside a C++ double-quoted string literal
/// (backslashes and double quotes only -- control chars are not expected in
/// Blade identifiers or spans).
let internal cppStrEscape (s: string) : string =
    s.Replace("\\", "\\\\").Replace("\"", "\\\"")

/// Render a Blade source span as the trailing `(file, line)` argument pair for
/// a `blade_rt::panic(...)` call. Absent/empty file -> `nullptr`; a
/// zero/negative start line -> `0`. panic degrades gracefully on either.
let internal panicSpanArgs (span: Blade.Ast.Span) : string =
    let fileArg =
        match span.File with
        | Some f when f <> "" -> $"\"{(cppStrEscape f)}\""
        | _ -> "nullptr"
    let lineArg = if span.StartLine > 0 then string span.StartLine else "0"
    $"{fileArg}, {lineArg}"

// Code Generation Context

/// Tracks information needed during code generation
/// Revision reuse (docs/plans/structural/04, v1): one tiled binding's plan,
/// built by CodeGenTiles.planTiles and consumed at three seams -- the
/// need-masked provider read (CodeGenBinding), the tile run loop around the
/// nest (CodeGenCuda.genApplyCombinator), and the remainder read after it.
type TileInputPlan = {
    /// The provider-read binding this input is.
    ReadId: IRId
    CppName: string
    Spec: ProviderReadSpec
    /// Chunks in the variable's grid (row-major flat), and the product of
    /// the trailing grid dims -- tile t's chunks are [t*G, (t+1)*G).
    ChunkCount: int
    TrailingGrid: int64
    /// Whether anything OTHER than the tiled binding observes this input: a
    /// later consumer, a function body, or the print pass (which prints every
    /// top-level binding unless `--print` selects; docs/plans/structural/04,
    /// 3.5). False means the remainder read has no reader, so the chunks the
    /// compute phase did not need are never fetched at all -- the total-bytes
    /// saving the plan says appears exactly when the input is not printed.
    Observed: bool
    /// The need-masked read emitted at the binding, the remainder read (every
    /// chunk the compute phase did not need) emitted after the tiled binding,
    /// and the buffer release alone -- what an UNOBSERVED input emits in
    /// place of the remainder, so nothing leaks. All unindented.
    Phase1: string list
    Phase2: string list
    Release: string list
}
and TilePlan = {
    /// The tiled binding's C++ name (genApplyCombinator's `name`).
    Output: string
    BindingId: IRId
    Inputs: TileInputPlan list
    /// Tiles = leading-axis chunks; LeadBounds has Tiles + 1 entries.
    Tiles: int
    LeadBounds: int64 list
    /// Cells per leading-axis row (the product of the trailing extents).
    Trailing: int64
    ElemCpp: string
    /// One SHA-256 hex key per tile.
    Keys: string list
    /// The probe runs at the inputs' reads (read avoidance) when nothing
    /// between the read and the tiled binding observes the input; otherwise
    /// the tile loop probes by loading (recompute avoidance only).
    Hoisted: bool
}

/// A program emitted as a shared library (`blade build-lib`, CodeGenLibrary.fs): the functions to export, or None
/// for every one that can be. `AllowNone`: a file with nothing to export is an answer, not a refusal (the manifest
/// alone was asked for).
type LibraryRequest = { Exports: string list option; AllowNone: bool }

type ProgramEmissionOptions =
    { PrivateSpool: PrivateSpoolPolicy option
      /// Some: entry points instead of `main`. None (every other verb): the program, its text unchanged.
      Library: LibraryRequest option }
let defaultProgramEmissionOptions : ProgramEmissionOptions = { PrivateSpool = None; Library = None }

type PrivateSpoolEmission = { Plan: Blade.OptimizePrivateSpool.Plan; Committed: bool }

type CodeGenContext = {
    /// Map from IR variable IDs to C++ variable names
    VarNames: Map<IRId, string>
    /// The VarIds of the PARAMETERS of the function body being emitted
    /// (empty at module level). A parameter's array type may carry a LITERAL
    /// extent that is not a statement about the runtime array: shape
    /// monomorphization pins a `T^k` parameter from one argument, and a
    /// co-iterating body unifies the parameters' records, so a curried or
    /// let-bound partial application leaves a second parameter typed at the
    /// first one's extent. The co-iteration extent guard (BL8011) therefore
    /// compares runtime extents whenever a parameter is involved, and trusts
    /// equal literals only between non-parameter (allocated) arrays.
    ParamIds: Set<IRId>
    /// Current indentation level
    Indent: int
    /// Generated static declarations (symmetry vectors, extents)
    StaticDecls: string list
    /// C++ var name -> tuple children names (extents provenance), e.g. "_0" -> ["_0_0", "_0_1"].
    TupleChildren: Map<string, string list>
    /// Deferred computation exprs (L <@> f), materialized only when |> compute forces them;
    /// <&!> looks through variables to find the original ApplyInfo for fusion.
    DeferredComputations: Map<IRId, IRExpr>
    /// A deferred ARRAY alias (`let g2 = g`, g a deferred map) -> the deferred
    /// binding it names (gap G60, formalism 10.2 "Aliases and printing of
    /// deferred maps"). The alias is the SAME deferred value: it evaluates
    /// nothing at its `let`, and the first forcing use through it forces the
    /// SOURCE under its own name first (forceDeferredArrayInput), then binds
    /// the alias as an assignable copy of the stored cells.
    DeferredAliasOf: Map<IRId, IRId>
    /// Let-bound loop-object provenances (`let o = object_for(f)`); kept SEPARATE from
    /// DeferredComputations so array-position consumers never see a bare loop object --
    /// only genComposeApply reads this, to chase a composed leaf back to its IRObjectFor
    /// (the fix for `(o1 >>@ o2) <@> A` over let-bound objects).
    ObjectLoopBindings: Map<IRId, IRExpr>
    /// Let-bound compositions (`let nd = neg >> dbl`, lane x3): a `<$>` stage that
    /// names one is applied as its two stages in order (expandStage), since
    /// a kernel slot takes a callable, which a composition value is not.
    StageCompositions: Map<IRId, IRExpr>
    /// Deferred provider reads keyed by binding id (from IRModule.ProviderReads);
    /// genBinding emits the registry-dispatched reader (genReadVar / genReadCompoundVar).
    ProviderReads: Map<IRId, ProviderReadSpec>
    /// Deferred provider writes keyed by binding id; genBinding emits a flatten
    /// prologue + the registry-dispatched writer (genWriteVar).
    ProviderWrites: Map<IRId, ProviderWriteSpec>
    /// Streamed provider reads whose prologue is already emitted, keyed by cpp name:
    /// a hit means inline a fiber read at the S/T boundary instead of peeling.
    StreamedArrays: Map<string, ProviderReadSpec>
    /// Whole-PROGRAM demand census for certified terminals (the rank-1 streamed
    /// reduction join and the stored sparse wildcard scalar fold):
    /// the sole assembler has merged every module. Low-level genModule callers
    /// have None. Context-owned; no ambient flag or omitted resident allocation.
    StreamTerminalModule: IRModule option
    /// Explicit whole-program policy/certificate only. Never inherited by
    /// generic module APIs; commit is immutable context state at the producer.
    PrivateSpoolRegion: PrivateSpoolEmission option
    /// An explicit capability for the CURRENT ordinary module-level provider
    /// binding only. genModuleBinding grants/restores it; nested bindings and
    /// generic provider API calls have no scope/cleanup proof for PM43.
    TopLevelProviderRead: IRId option
    /// Groupings emitted by genSegmentsBinding (structural: static offsets,
    /// identity accessor), by cpp name. A group_by over a STREAMED rank-1
    /// variable and one of these reads per run (docs/plans/structural/07 §3.4).
    StructuralGroupings: Set<string>
    /// Grid (tile) groupings emitted by genSegmentsGridBinding, by cpp name:
    /// the per-slot run boundaries. group_by gathers tiles from a rank-2
    /// value through these; `__at` is not used for them.
    GridGroupings: Map<string, int64 list list>
    /// Deferred random-fill constructors keyed by binding id (from IRModule.RandomInits);
    /// genBinding emits allocate<> + a pool fill from the RandomFillSpec.
    RandomInits: Map<IRId, RandomFillSpec>
    /// Deferred compound(dense, mask) constructors keyed by binding id (from
    /// IRModule.CompoundInits); genBinding emits P0 index materialization + a
    /// dense->compact scatter from (loweredDense, loweredMask).
    CompoundInits: Map<IRId, IRExpr * IRExpr>
    /// Deferred sparse(values, keys) constructors keyed by binding id (from IRModule.SparseInits).
    SparseInits: Map<IRId, IRExpr>
    /// Grouped-array cpp name -> source GroupKeys cpp name; populated by genBinding for
    /// IRGroupBy, consulted by method_for when peeling a ragged outer dim (Tag = "__group_outer").
    GroupedArrays: Map<string, string>
    /// Block-level `let mut` array bindings (from IRModule.MutableArrayLets): genVarAliasBinding
    /// deep-copies storage (fresh alloc + pool copy) instead of aliasing the Array wrapper by
    /// value, so mutation can't corrupt the source array.
    MutableArrayLets: Set<IRId>
    /// Revision reuse (docs/plans/structural/04): tile plans by the tiled
    /// binding's C++ name, and the hoisted probes by the provider-read
    /// binding they attach to. Empty unless BLADE_TILE_CACHE is set.
    TilePlans: Map<string, TilePlan>
    TileReads: Map<IRId, TilePlan>
    /// The callable whose BODY is being emitted (None: main's top level). Set by
    /// CodeGen.genFuncDef / genFuncDefAsLambda for their body; read by the private
    /// memo's emission (decision 6, private-memo v1): a force inside a callable body
    /// is a private use the plan may serve from its slot.
    MemoCallable: IRId option
    /// Accumulated code generation warnings (unsupported IR nodes, fallbacks, etc.)
    Warnings: string list ref
}

// ---- THE EMISSION STATE: the types its fields hold -------------------------
// (moved here from the files that use them, so ONE record can name them all;
// see CppEmission below)

/// Append-only, insertion-ordered line collector for the emission-side cells
/// below. Replaces the `string list ref` they used to be: every contribution
/// was `cell.Value <- cell.Value @ lines` (an O(n) list copy per append) and the
/// de-duplicating ones added an O(n) `List.contains` scan on top, so collecting
/// n declarations cost O(n^2). Here appends are amortized O(1) and membership is
/// a hash lookup, while `Value` still reads the lines back as a list in exactly
/// the insertion order the emitted C++ depends on.
///
/// `Value` is settable so the existing per-program reset sites (`.Value <- []`)
/// keep working unchanged; assignment replaces the contents wholesale.
type DeclCollector() =
    let items = System.Collections.Generic.List<string>()
    let seen = System.Collections.Generic.HashSet<string>()
    /// Append lines unconditionally, in order.
    member _.Append (lines: string list) = items.AddRange lines
    /// Append `line` only if an identical line was never appended (by any
    /// route) -- the idempotent-declaration case. Insertion order is kept.
    member _.AppendDistinct (line: string) = if seen.Add line then items.Add line
    /// Does any collected line satisfy `p`? Non-allocating.
    member _.Exists (p: string -> bool) = Seq.exists p items
    member _.Value
        with get () : string list = List.ofSeq items
        and set (v: string list) =
            items.Clear()
            seen.Clear()
            items.AddRange v
            for l in v do seen.Add l |> ignore

/// PRINT REPLAY (rec-print-replay v1, round 4 wave 4 B1). An ADMITTED plan
/// (CodeGenBinding.planRecPrintReplays): x is never stored; its ring sweep
/// (the `__replay_<x>` binding) is one C++ lambda `Sweep` run through
/// `blade_rt::replay_sweep` -- once at the replay binding's slot (filling the
/// snapshots), once at x's print slot (printing each row).
type RecReplayPlan =
    { TargetId: int
      TargetName: string
      ReplayId: int
      Sweep: string
      /// The trajectory's rank (rows have rank - 1), element C++ type and
      /// static extents (leading = the recursion axis).
      Rank: int
      ElemCpp: string
      Extents: int64 list
      /// (row p, snapshot binding id, its C++ name) -- `__snap_<p>_<x> = x(p)`.
      Snapshots: (int64 * int * string) list }

/// A closure bound to a local under a DECLARED type, `std::function<R(P...)>`
/// (a main-local function, CodeGen.genFuncDefAsLambda; a `let` of a lifted
/// lambda, CodeGenBinding.genVarAliasBindingCore). The assembler
/// (CodeGen.settleCallables) re-declares it `auto` when the finished unit only
/// ever CALLS the name, so the call inlines.
type BoundClosure =
    { /// The local's C++ name.
      Name: string
      /// The declared type, exactly as the definition spells it.
      Erased: string
      /// It keeps the declared type however it is used: its own body names it
      /// (an `auto` name cannot be read inside its initializer), or the
      /// function is `where repro` (the indirect call keeps the body out of a
      /// caller whose contraction licence would re-fuse it).
      KeepErased: bool }

/// The closure a lifted lambda with captures is rendered as where it stands for a
/// value (CodeGenExpr.renderVarExpr). A block's `let f = lambda(..) -> ..` is
/// `auto f = <Text>;`, which CodeGen.settleCallables reads back.
type ClosureLiteral =
    { /// The lifted function it calls.
      Callee: string
      Text: string
      /// The `std::function` type it converts to where it is a value.
      Erased: string }

/// One step into a returned tuple or struct.
type FreshReturnStep =
    | TupleReturnMember of int
    | StructReturnMember of string

/// A member of a returned tuple or struct literal: the steps to it from outside, one
/// for a direct member, more for a tuple inside a tuple (gap G715).
type FreshReturnMember = FreshReturnStep list

/// Whether a callee's return value is a pool the CALLER owns. `FreshPool` means
/// every return hands back storage this call allocated; `NotFresh` means it may
/// alias a parameter, a capture, or a view, so freeing it at the call site would
/// free storage the callee's caller still uses. Absent from the facts map reads
/// as `NotFresh` -- unproven means leaked, never freed.
///
/// Declared HERE, ahead of the loop emitters, rather than beside its classifier
/// (`computeFreshReturnFacts`, further down): stage S3's array-valued kernel
/// return frees the row the callee handed back, once per outer cell, and that
/// free is only sound for a `FreshPool` callee. The classifier still lives with
/// the rest of the deterministic-deallocation block; only the fact TYPE, its
/// cell and the lookup moved up.
type FreshReturn =
    | NotFresh
    | FreshPool
    // EVERY array member of a returned tuple or struct literal, each a pool of
    // its own that no other member names (gap G640). This is deliberately not
    // FreshPool: neither the carrier nor an arbitrary projection owns a pool.
    // Caller admission must prove the carrier and its borrowed reads die here.
    | FreshMembers of (FreshReturnMember * IRType) list
    /// The array handed in at one of these argument positions (a `mut` parameter,
    /// which a function hands back as itself, formalism 2.7), or a row of it; or,
    /// when `mayBeNew`, an array this call made that nobody else names. Not
    /// FreshPool: only the caller can tell which came back, by comparing it with
    /// what it handed in (gap G964, `mayBeNewCall`).
    | LentOrNew of positions: int list * mayBeNew: bool
    /// EVERY array member of a returned tuple or struct, where one may be an array handed
    /// in (or a row of it), or where two may be one array: `((if k > 0 then x else [7.0]),
    /// 1.0)`, `(pick(k, x), pick(k + 1, x))`. The caller frees each distinct one that it
    /// did not hand in (gap G964, `mayBeNewMembers`).
    | LentMembers of LentMember list

/// A member of LentMembers: the arguments it may stand in, and whether it may be an array
/// the call made.
and LentMember = { Path: FreshReturnMember; Type: IRType; Positions: int list; MayBeNew: bool }

/// One tracked allocation, with everything needed to free it recorded at
/// REGISTRATION time. TemplateArgs in particular is stored verbatim rather than
/// recomputed at scope exit, so a later hoist cannot make the free's template
/// arguments drift from the allocation's.
type TrackedAlloc =
    /// allocate<> / allocate_strict<> pool + pointer skeleton, freed by the
    /// mirrored runtime routine. OwnedExtentsName is Some only where this site
    /// itself did `new size_t[R]` (genApplyCombinator and the fused leaves);
    /// static-constexpr and borrowed-alias extents are None.
    | PoolAlloc of
        ArrayName: string *
        Routine: string *
        TemplateArgs: string *
        OwnedExtentsName: string option *
        OwnerBindingId: IRId option
    /// Streamed `_fb_p` fiber buffers: plain `delete[] <name>;`.
    /// Registered by the streamedNestSetup call sites when a frame is live.
    | RawAlloc of Name: string * OwnerBindingId: IRId option
    /// An `Array<T,1> N = { new T[n], ext }` whose backing is a raw `new[]`
    /// rather than an allocate<> pool (the mask / sort / unique / union /
    /// intersect family): `delete[] N.data;`. The tracked NAME is the wrapper
    /// `N`, not `N.data`, so the return-suppression token test in genFuncBody
    /// still recognises `return N;`. OwnedExtentsName mirrors PoolAlloc's --
    /// Some where the site did its own `new size_t[R]` -- and is deleted under
    /// the SAME spare/free decision as the backing, which is the whole reason
    /// it is a field here instead of a separate RawAlloc registration.
    | RawArrayData of Name: string * OwnedExtentsName: string option * OwnerBindingId: IRId option
    /// Ragged / compound teardown. Unlike PoolAlloc there is no template-argument
    /// mirror to preserve: the ragged and compound layouts have no per-level span
    /// formula, so the free is a fixed runtime call whose arguments are all NAMES
    /// chosen at the emission site. Storing the fully rendered argument list
    /// (rather than a wrapper name plus a convention) is what keeps a site that
    /// shares its input's tables from being freed as though it owned them.
    /// Name is the wrapper (for suppression/token tests); Routine is the
    /// unqualified nested_array_utilities function; Args the complete call text.
    | ShapedAlloc of
        Name: string *
        Routine: string *
        Args: string *
        OwnerBindingId: IRId option

type AllocScopeKind = SFunc | SLoop

/// A PLAIN FREE SAYS SO. An emitter that frees an array where the array's own block ends, whatever ran before,
/// marks the free with the array's name. The marks are read once, when the module's text is assembled: an array the
/// IR lets live in the frame (Blade.OptimizeSmallStorage) goes there only if every declaration of it has its plain
/// free (CodeGenSmallStorage), and no mark is left in the text either way. A free that is anything else (under a
/// test, part of a move, of an array handed on) carries no mark, and its array stays on the heap.
let plainFreeMark (name: string) : string = $"/*@free {name}*/"
/// ... a free ahead of a `break`, beside the plain one at the block's end.
let earlyFreeMark (name: string) : string = $"/*@early {name}*/"
/// ... an array of a function's own body handed to its `frame_pools`, which free it when the call ends.
let heldFreeMark (name: string) : string = $"/*@held {name}*/"
/// ... and one any other holder keeps (FrameHolder): never in the frame, and the plan says why.
let keptFreeMark (name: string) : string = $"/*@kept {name}*/"
let private freeMarkRe = System.Text.RegularExpressions.Regex(@"/\*@(?:free|early|held|kept) [^*]*\*/", System.Text.RegularExpressions.RegexOptions.Compiled)
let withoutFreeMarks (text: string) : string =
    if text.Contains "/*@" then freeMarkRe.Replace (text, "") else text

/// How an array handed over to the end of its function (CodeGenExpr.holdToEnd) is told
/// from what the function returns.
type HeldKey =
    /// A dense or packed pool; the text that counts its cells, "0" for a packed one.
    | HeldPool of cells: string
    /// A heap table, or another bare block.
    | HeldTable
    /// A keyed, ragged or compound array: only beside a value that holds no array.
    | HeldShape

/// THE RULE FOR HELD ARRAYS IN THE FRAME: an array that a holder keeps may live in the frame of its call only when the
/// holder is `__fr_held`, the `frame_pools` object that CodeGen.withFramePools declares on the stack of that same call
/// and that hands nothing up; every other holder, now or later, refuses it. So StackHolder is written once, beside
/// that declaration, and the storage pass asks for it by name (CodeGenLoopNest.holdSince marks no other).
type FrameHolder =
    | StackHolder
    /// Any other: shared by closures, handing arrays to the caller, lent by a maker or a loop.
    | OtherHolder

/// The `frame_pools` of the function body being rendered (Scope.FramePools).
type FramePools = {
    /// Its value holds no dense or packed array, so storage of any shape may be held: a
    /// keyed array is returned whole or not at all. Otherwise only a pool the return can
    /// be compared with, a row of it too: `leave` spares the one it names.
    AnyShape: bool
    /// The body is that of a function of Facts.HandsUp: what it returns is held too, so
    /// that the return can hand it to the caller's holder.
    HandsUp: bool
    /// The body is that of a function of Facts.ClosureFrames: the holder is counted
    /// (`__fr_own`), and its closures share it.
    Shared: bool
    /// The lets of the block these belong to (CodeGenExpr.renderLetExpr), which open none
    /// of their own.
    Chain: Set<IRId>
    /// The function's own body frame is open (or was): every later one is a part of it,
    /// an arm or a block, which hands its array to the statement around it.
    mutable BodyOpen: bool
    /// Which holder it is, for the storage of small arrays (heldFreeMark).
    Holder: FrameHolder
    /// The C++ names of the arrays handed over so far, for what the plan says of them.
    mutable Held: Set<string>
    /// What the plan is told once the body is written (settleFramePools): a block hands an
    /// array over behind the statements that name it.
    mutable Reports: (Set<string> -> unit) list }

/// The body these belong to is written: tell the plan what became of its arrays.
let settleFramePools (pools: FramePools option) : unit =
    match pools with
    | Some p ->
        let reports = List.rev p.Reports
        p.Reports <- []
        for report in reports do report p.Held
    | None -> ()

/// One live scope's bookkeeping. Mutable because registration happens deep inside
/// string-building code that cannot thread a return value back out; the frame is
/// reached through the emission state's stack instead.
type AllocScope = {
    Kind: AllocScopeKind
    /// Newest FIRST (prepend). Plain iteration at pop time is therefore
    /// registration-REVERSE order, which is what guarantees a result that borrows
    /// an operand's `.extents` is freed before that operand.
    mutable Allocs: TrackedAlloc list
    mutable Escapes: Set<IRId>
    mutable SuppressNames: Set<string>
    /// The heap tables of lengths emitted while this frame was innermost, by their
    /// C++ names (emitExtentsTable). A return may hand one on with its array.
    mutable HeapTables: Set<string>
    /// The condition a free waits for, by the tracked name: storage the frame owns
    /// on some runs only (an array a call may have made or handed back, gap G964).
    mutable Guards: Map<string, string>
    mutable CurrentOwner: IRId option
    /// The owners asTemporaries stamped: storage a statement makes to build its
    /// value from, which the value does not refer to. It is freed here even where
    /// the value leaves.
    mutable Temporaries: Set<IRId>
    /// The targets of whole-array assignments whose previous arrays this frame may keep
    /// and free at its end: nothing of them outlives it (genFuncBody, gap G964).
    mutable Keeps: Set<IRId>
    /// The C++ names of the `GivenUp` stores the frame's assignments use, one a target;
    /// the body declares them at its top (CodeGenLoopNest.givenUpStores).
    mutable GivenUp: Set<string>
    /// The C++ name of the array the body returns, when it may be one of the arrays kept.
    mutable Returned: string option
    /// Does this frame's renderer declare them?
    mutable DeclaresGivenUp: bool
    /// Streamed fiber buffers (`_fb_p*`) DECLARED while this frame was live.
    /// Their C++ names die with the frame's closing brace, so the pop (and the
    /// exception-path truncate) retires them from streamBufDeclsCell -- a later
    /// nest in a different scope must re-declare, not reference a dead name.
    mutable StreamBufNames: Set<string>
    /// The lets whose value outlives this frame (gap G595,
    /// CodeGenLoopNest.literalsLeavingScope). Read for a ragged literal only,
    /// whose cells are automatic arrays unless it is named here. Not `Escapes`:
    /// that set also pins what a kernel of the frame merely reads.
    mutable Leaves: Set<IRId>
    /// Where the frame's statements may hand a pinned array to the end of the function
    /// (CodeGenLoopNest.holdPinned): the lets that leave with its value under their own
    /// names, which need no such care. None: an arm or a block whose own value is an array
    /// may hand it to the statement around it, so nothing of it is held.
    mutable Holds: Set<IRId> option
    /// The frame is the body of a function that hands up what it returns (Facts.HandsUp), or
    /// returns closures over what it holds (Facts.ClosureFrames).
    mutable HandsUp: bool
    /// What was spared of this frame when the rendering of its return began: a name spared
    /// later leaves with the value (CodeGenLoopNest.returnBegins).
    mutable SparedAhead: Set<string> option
}

type internal SibStash =
    { SName: string; SCodeGen: LoopNestCodeGen; SNames: Map<int, string>
      SOperandTypes: IRArrayType list; SIndent: int }

/// A STREAMED halo member's run loop (E1 / G106, kind SibHaloStream): its
/// geometry key, its per-run body (slab bounds + kernel loop, scoped), its
/// window name, and its ordinary render (the fallback flush).
type internal SegStash =
    { GName: string; GKey: string; GBody: string list; GWin: string; GNormal: unit -> string list }

/// A blocked sweep being emitted (OptimizeBlockedSweep): the maps' nest records,
/// stashed at their own statements, until the join's loop takes them.
type internal BlockedEmission =
    { Plan: Blade.OptimizePlans.BlockedSweepPlan
      mutable Maps: SibStash list
      /// By map: the lanes of its loop's 512-bit form, asked once for all arms.
      Wide: System.Collections.Generic.Dictionary<string, int option>
      /// The join's emission is running.
      mutable Active: bool
      /// Decided at the join's nest, once for all its arms: Ok (the form the join's
      /// own loop keeps inside the blocks) = the maps ride it; Error = why not.
      mutable Rides: Result<string, string> option
      /// The maps' cells are written (in the join's loop, or by their own loops).
      mutable Done: bool }

type internal SibEmission =
    { Group: Blade.Optimize.SiblingMapGroup
      mutable Committed: bool
      mutable Stash: SibStash list
      mutable SegStash: SegStash list
      mutable Completed: bool }

// ---- THE EMISSION STATE ----------------------------------------------------
//
// ONE OBJECT PER COMPILATION. Every per-compilation cell of the C++ generator is
// a field of `CppEmission` below, grouped by purpose, and `newCppEmission` is its
// only constructor: what one program can inherit from the last one compiled in
// the same flow is answered by reading that one function. CodeGen's
// `beginProgramAssembly` installs a fresh object for every assembly, and the LLVM
// lane's entry for every program it emits (it reads the facts group and calls
// this lane's helpers). The object stays readable after the assembly -- the
// driver drains the channels, getCudaFileContent reads the .cu collector -- until
// the next assembly in the flow replaces it.
//
// Reached ambiently, through ONE AsyncLocal (`emission ()`), so that each flow --
// one test task, one CLI compile -- has its own. An ExecutionContext copy
// (Task.Run, Array.Parallel, a new Thread in Runtime.runOnLargeStack) hands a
// child flow the very object its parent installed, so an assembly INSTALLS a new
// object and never clears the one it finds (a reset that mutated a shared cell
// once cleared a flag a sibling pipeline had just set: a program lost its
// `#include "blade_packed_gemm.hpp"`). A flow that never began an assembly (a
// renderer a test calls directly) gets a fresh object on first use, from the
// same constructor.
//
// Not here, and why: the SETTINGS the harness and the CLI set before an assembly
// and keep across programs (split timing, CUDA / MPI emission); the
// process-wide CONTENT caches `hoistDeclRegexCache` and
// CodeGenLoopNest.cppRuntimeHeaderCache; constant tables (the reserved C++
// names, CodeGenEmitterNames); and cells other phases own (IR's callables
// context, struct-fields cache and declaration spans, Diagnostics.EmitterWarnings,
// LinAlgPatterns' repro scope, the Optimize plan tables).

/// The program's C++ name table (installCppNameTable fills it).
type internal EmissionNames =
    { /// Per-program table of user binding names emitted under a different C++
      /// spelling (RAW IR spelling -> emitted form); see `installCppNameTable`.
      UserNameRenames: Map<string, string> ref
      /// Per-program census of the C++ spellings the PROGRAM's own names take
      /// (bindings, callables, parameters, captures), against which a name the
      /// emitter mints for a body local (`localVarName`) or a renamed parameter is
      /// lengthened (gap G252); see `installCppNameTable`.
      UserSpellingCensus: Set<string> ref
      /// The types that name TEXT, by `TypeOrigins.cppName` spelling: the string EnumIdx types of the program
      /// (`installTextIndexAliases`). A value that holds such a type's ORDINAL
      /// carries the same tag over an Int64, and must not be declared under the
      /// alias (`irTypeToCpp`).
      TextIndexAliases: Set<string> ref
      /// Per-program tables of the types and of the sum-type constructors emitted
      /// under another spelling (`TypeOrigins.cppName` form -> emitted form); see
      /// `typeCppName`, `ctorCppName`.
      TypeRenames: Map<string, string> ref
      CtorRenames: Map<string, string> ref }

/// Which declaration is being emitted: diagnostics and `blade plan` attribution.
type internal EmissionDecl =
    { /// The declaration currently being emitted, for attributing an unhandled node
      /// to a source position. `genModule`/`genModuleSplit` set it around each item.
      CurrentDecl: string ref
      /// The IRId of the declaration being emitted (a top-level binding or a
      /// function), beside its name: membership hoisting's probes (the IRContains
      /// arm) read the hoisted structure only while their host binding or one of
      /// its probing kernels is the declaration being emitted. -1 outside
      /// genModule / genModuleSplit's item loop.
      CurrentDeclId: IRId ref
      /// Emitted declaration name -> the name the PROGRAM wrote, for the emitted
      /// functions whose two differ (IRCallable.SourceName: a specialization clone,
      /// an arrow parameter's array instance `walk__arrow1`). Per program.
      DeclShownNames: Map<string, string> ref
      /// G55 (the plan subject of a FUNCTION-BODY fold let): while CodeGen's
      /// genFuncBody emits a scalar fold let through the statement path, `Some
      /// (emitted C++ name, enclosing declaration, source subject)` -- the subject
      /// being `<function>.<let name>` (`fsum.s`). A decision recorded about that
      /// binding -- by its emitted name (`__v<id>`, the applied `[omp]` record), by
      /// the enclosing declaration's name, or with no subject (`""`, a decline) --
      /// is attributed to the source subject, so the fold is ONE `blade plan`
      /// subject whatever the outcome. None outside that window.
      LocalDecisionSubject: (string * string * string) option ref }

/// Whole-module facts, computed from the module before any body is emitted
/// (CodeGen.installModuleFacts; the LLVM lane installs the write facts and the
/// split set it shares with this lane).
type internal EmissionFacts =
    { /// Per-module fresh-return facts, installed by genModule / genModuleSplit after
      /// the callables table (freshReturnOf resolves through it).
      FreshReturnFacts: Map<IRId, FreshReturn> ref
      /// Module-level mut array bindings whose whole-array reassignments compile to a
      /// copy-into-place, mapped to the STATIC element count of the shared pool.
      /// Filled by `computeCopyInPlaceMuts` (below, where the freshness helpers live);
      /// read here so `exprToCppCore`'s IRAssign arm can consult it.
      CopyInPlaceMuts: Map<IRId, int> ref
      /// The waiting maps of the module that a function computes for what it returns
      /// (CodeGenLoopNest.placeReturnedCarriers): `let c = g |> compute` in a body is
      /// then an array of the body's own, whichever way it is made (CodeGen's arm).
      ComputedModuleMaps: Set<IRId> ref
      /// Every let-bound value of the module being emitted (module bindings and the
      /// lets inside every function body; ids are unique per program), installed by
      /// each emitter's program entry (CodeGen.genModule*, EmitLlvm) so the write
      /// analysis can follow a NAMED deferred computation that a kernel or a fold
      /// operand reads to the kernels that run when it is read (gaps G41 / G43).
      /// Stored values (`|> compute`, calls) are never followed: only deferred forms.
      ProgramLetValues: Map<IRId, IRExpr> ref
      /// Every argument a call site of the module passes for a FUNCTION-VALUED
      /// parameter, keyed by that parameter's id (gap G41, Codex finding 20): a
      /// kernel that calls a callback is judged through what the callback can be.
      /// Installed beside programLetValuesCell (after the callables table).
      ProgramCallbackArgs: Map<IRId, IRExpr list> ref
      /// The module's ASSIGNABLE array lets (IRModule.MutableArrayLets: every block
      /// array `let`, since a plain block let is assignable in its scope, and every
      /// `let mut`), installed beside programLetValuesCell by each emitter's program
      /// entry. A dense one initialized from an existing array DEEP-COPIES it in
      /// every lane (gap G46): genVarAliasBinding for a binding-level let, the
      /// expression emitter's kernel-body copy (CodeGenExpr.kernelLetCopy) for a let
      /// inside an IIFE kernel body -- the interpreter's IRLet arm copies both.
      ProgramMutableArrayLets: Set<IRId> ref
      /// See the note at `groupedCaptureFactsCell` in CodeGenExprSupport.fs.
      GroupedCaptureFacts: Map<IRId, IRId> ref
      /// See the note at `reboundVarIdsCell` in CodeGenExprSupport.fs.
      ReboundVarIds: Set<IRId> ref
      /// The rebound bindings that are LOCAL (a let inside a function body or inside
      /// a module binding's value): see closureValueCaptureOf in CodeGenExprSupport.fs.
      ReboundLocalIds: Set<IRId> ref
      /// The PARAMETER ids of the program's source functions (lifted kernel lambdas
      /// excluded: their parameters are cells of the operands they peel). Shape
      /// monomorphization copies one argument's literal extent onto another
      /// parameter, so a parameter's literal extent is not a statement about the
      /// runtime array (the co-iteration guards compare such operands at run time;
      /// prodsum's guard reads this set -- the wave-end review of G249). Installed
      /// by CodeGen's program entries beside reboundVarIds.
      FunctionParamIds: Set<IRId> ref
      /// The `mut` parameters (Lowering.lentParamIds): what a returned `if` may name
      /// and hand back as itself, never as a copy (copiedChoice). Installed before
      /// FreshReturnFacts, by both compiled lanes.
      LentParamIds: Set<IRId> ref
      /// Which small arrays may live in the frame, as the IR has it (OptimizeSmallStorage).
      /// Installed by both compiled lanes, for the module as that lane writes it.
      SmallArrays: Blade.OptimizeSmallStorage.SmallStorage option ref
      /// The functions (and members of what they return) whose array comes with a
      /// table of lengths fixed at compile time, though the declared type leaves one
      /// open (CodeGenExprSupport.computeFixedTableReturns): nobody frees it.
      FixedTableReturns: Set<IRId * FreshReturnMember option> ref
      /// The functions no array of which outlives a call but in what it returns
      /// (CodeGenLoopNest.computeClosedFrames): each may free, when it ends, an array
      /// whose last name it cannot place.
      ClosedFrames: Set<IRId> ref
      /// ... and those of which the same holds and whose body binds no let, so that they
      /// have nothing to free (`function f(k, x: mut A) = (pick(k, x), 1.0)`).
      ClosedWithoutLets: Set<IRId> ref
      /// The lets of those functions that a closure of theirs assigns: the closure hands
      /// what it assigns to its maker's `frame_pools` (framePoolsParam).
      FrameTargets: Map<IRId, bool> ref
      /// The functions that hand what they return up to their caller's `frame_pools`
      /// (CodeGenLoopNest.computeHandsUp): no fact says whose the array is, so the call
      /// that made it tells its caller (handUpParams).
      HandsUp: Set<IRId> ref
      /// The functions whose arrays a closure they return may read after the call
      /// (CodeGenLoopNest.computeClosureFrames, gap G641): their `frame_pools` is counted,
      /// and every closure made in them over an array is one of its owners.
      ClosureFrames: Set<IRId> ref
      /// See the note at `extentsOnlyGroupBysCell` in CodeGenExprSupport.fs.
      ExtentsOnlyGroupBys: Set<IRId> ref
      /// The admitted owned moves, `R -> T`: the assignment `T = R` (R a single-use
      /// fresh pool, T an owned dense pool no other name can hold) frees T's
      /// previous pool and hands T R's. Filled by `computeOwnedMoveAssigns`; read
      /// by computeScopeEscapes (R is spared from its scope's frees, T is not
      /// pinned) and by the two statement-position IRAssign emitters.
      OwnedMoveAssigns: Map<IRId, IRId> ref
      /// The values among them that may be the target's own array handed back (`x =
      /// pick(k, x)`, LentOrNew, gap G964): the move compares the two first.
      OwnedMoveLent: Set<IRId> ref
      /// The targets of admitted moves whose previous array another name of the body
      /// may stand for: the C++ lane keeps it until the body ends (gap G964).
      OwnedMoveHeld: Set<IRId> ref
      /// The statement text of an admitted owned move, `T = R` -> `deallocate(T);
      /// T = R` (no trailing `;`), given (T, R) and their emitted names. Installed per
      /// program by CodeGen (it reads the allocation frames, which live in
      /// CodeGenLoopNest, compiled after this file): `CodeGenLoopNest.renderOwnedMove`.
      mutable OwnedMoveRenderer: IRId * IRId -> string -> string -> bool -> string
      /// The bodies that take the Int64 -> Float64 split (CodeGenExprSupport,
      /// i64SplitReachOf), installed once per module before any body is rendered.
      mutable I64SplitReach: Set<IRId>
      /// The ADMITTED print-replay plans of this program (RecReplayPlan, above;
      /// CodeGenBinding.planRecPrintReplays installs them per module).
      RecReplayPlans: RecReplayPlan list ref }

/// The translation unit's collected parts: the namespace-scope collectors and the
/// include flags the assembler reads after body generation.
type internal EmissionUnit =
    { /// Collector for CUDA kernel definitions destined for the .cu file. genCudaKernel
      /// appends each __global__ kernel + extern "C" wrapper here; the assembler reads
      /// it to produce the .cu (only when non-empty). Ambient, like exprWarningsCell, so a
      /// deep emission site can contribute without a threaded return.
      CudaKernelDefs: DeclCollector
      /// Collector for symmetry-vector array declarations, which must live at NAMESPACE
      /// scope: MSVC (C2131) refuses to treat the ADDRESS of a function-local `static
      /// constexpr` array as a constant expression, but allocate<>'s SYMM template
      /// argument for a symmetric output needs one (rectangular outputs dodge this by
      /// passing nullptr). Mirrors cudaKernelDefsCell; reset at program assembly.
      SymmDecls: DeclCollector
      /// Collector for module-level bindings PROMOTED to namespace scope (S0 of the
      /// kernel-body-materialization plan, docs/plan-kernel-body-materialization.md
      /// section 6). A module-level `let` is normally a `main()` local, while lifted
      /// kernels and user functions are namespace-scope -- so a namespace-scope
      /// function that must NAME a module-level binding (to forward it as a capture
      /// argument, or because the kernel body was inlined into its loop) emits an
      /// undeclared identifier. Promotion moves only the DECLARATION out to namespace
      /// scope; the initialization stays at its original point inside `main()` as a
      /// plain assignment, so evaluation order, timing phases and allocation scopes
      /// are untouched. Mirrors symmDeclsCell; reset at program assembly.
      ModuleGlobalDecls: DeclCollector
      /// Collector: did THIS program assembly emit a `blade_linalg::` dispatch call?
      /// Set by the gram / matmul emitters during genModule; the program assemblers
      /// append the `#include "blade_linalg.hpp"` line after body generation (the
      /// cudaKernelDefsCell collect-then-assemble pattern).
      ///
      /// Codegen does not decide BLAS-vs-native: a recognised route always emits the
      /// same `blade_linalg::` call text, and the shim header's `#ifdef
      /// BLADE_HAS_BLAS` -- driven by Build.fs's OPENBLAS_DIR/BLADE_BLAS resolution --
      /// picks cblas or the native fallback at C++ compile time. The include line
      /// below is what keeps codegen and build in lockstep; Build.fs keys its
      /// -D/-I/link flags off it.
      LinalgUsed: bool ref
      /// Collector: did THIS program assembly emit a `blade_cuda_*` (cuBLAS) dispatch
      /// call? Set when `LinAlgPatterns.resolveNodeRoute` picks `CudaBlas`; assemblers
      /// append `#include "blade_linalg_cuda.hpp"`, which Build.fs sniffs to build the
      /// companion `.cu` with nvcc and link it in.
      ///
      /// A THIRD SEPARATE CELL because the three headers carry independent build
      /// consequences (`-DBLADE_HAS_BLAS`+`-lopenblas`, `-DBLADE_HAS_LAPACK`, nvcc+
      /// `-lcublas`): a host-BLAS program must not advertise CUDA, a device program
      /// must not advertise OpenBLAS, yet one program can legitimately need BOTH (a
      /// device `matmul` beside a host `dot`).
      CudaLinalgUsed: bool ref
      /// Collector: did THIS program assembly emit a `blade_lapack::` dispatch call?
      /// Set by the eigh emitter; assemblers append `#include "blade_lapack.hpp"`,
      /// which Build.fs sniffs to add `-DBLADE_HAS_LAPACK`. Separate from
      /// `linalgUsedCell` (independent headers/defines) so a gram/matmul program
      /// never advertises a LAPACK dependency it doesn't have, or vice versa.
      LapackUsed: bool ref
      /// Revision reuse: set when a tiled binding or a hoisted probe was emitted
      /// this assembly, so the assemblers include `blade_tilecache.hpp` (and
      /// Build.fs keys `-DBLADE_TOOLCHAIN_ID` off the include line). Same shape
      /// as linalgUsedCell.
      TilesUsed: bool ref
      /// Set when a fold emitted a `blade_fold::` call (the explicit K-lane vector
      /// forms and the Path B chunk partition in blade_fold_lanes.hpp); the assembly
      /// appends that include only then. Same collect-then-append shape as
      /// tilesUsedCell.
      FoldLanesUsed: bool ref
      /// How many `where repro` functions whose C++ definition carries
      /// BLADE_REPRO_FN (contraction off) enclose the text being rendered: 1 inside
      /// one, 0 elsewhere, and 0 in a main-local lambda, which cannot carry it.
      ReproAttrDepth: int ref
      /// Set when a solver was emitted as a `blade_dense::` call (nativeBodiesEnabled);
      /// the assembly appends blade_dense.hpp only then.
      DenseUsed: bool ref
      /// The same for the transforms of `blade_fft::`.
      FftUsed: bool ref
      /// Set when the native matmul arm emitted a `blade_pgemm::` call (the packed
      /// kernel in blade_packed_gemm.hpp); the assembly appends that include only
      /// then. Same collect-then-append shape as tilesUsedCell.
      PackedGemmUsed: bool ref
      /// Set when a fold took the ordered orbit scatter (a `blade_scatter::` call,
      /// blade_orbit_scatter.hpp); the assembly appends that include only then.
      OrbitScatterUsed: bool ref
      /// Collector: did THIS program assembly emit code calling the OpenMP RUNTIME
      /// API (`omp_get_max_threads`/`omp_get_thread_num`), vs only `#pragma omp`
      /// (which needs no header)? Set by the comm-licensed parallel-fold's manual
      /// chunked path (which computes its own team size); assemblers append
      /// `#include <omp.h>`. Same shape as linalgUsedCell.
      OmpApiUsed: bool ref
      /// Collector: does THIS program assembly carry a membership-hoist plan
      /// (Optimize.MemberHoistTable)? The assembler then appends
      /// `#include "blade_member.h"` and the plans' file-scope structures.
      MemberUsed: bool ref
      /// The external stable sort (round 4 wave 4 D1, ST14, rule `external-sort
      /// v1`): the private-spool GRANT this assembly may use for a sort site (the
      /// CLI's BLADE_PRIVATE_SPOOL, threaded as ProgramEmissionOptions; None = no
      /// grant, every sort resident), and whether a site emitted the external form
      /// (the include of blade_external_sort.hpp is appended after generation).
      ExternalSortGrant: PrivateSpoolPolicy option ref
      /// Whether a sort site emitted the external form (see ExternalSortGrant).
      ExternalSortUsed: bool ref
      /// A library build's manifest (CodeGenLibrary.manifest), "" for a program; the CLI reads it after the assembly.
      LibraryManifest: string ref
      /// Is this assembly a library's (`ProgramEmissionOptions.Library`)? Read where the text of one emitted form
      /// must differ (memoGuarded).
      LibraryBuild: bool ref
      /// Whether the program CURRENTLY being assembled has MPI scaffolding (emit gate
      /// on AND module uses mpi) -- MPI_Init has run and __blade_mpi_rank/size exist.
      /// Set alongside the generators' mpiOn computation; consumed by provider-I/O
      /// intercepts (distributed packed reads, rank-0 write guards).
      MpiProgramOn: bool ref
      /// Why this program keeps the row tables of its dense arrays under BLADE_FLAT_ROWS=1
      /// (flatRows); None: it has none.
      FlatRowsDeclined: string option ref }

/// The diagnostic channels the driver (or the harness) drains after an assembly.
type internal EmissionChannels =
    { /// Module-level expression warnings collector: exprToCpp is pure (returns a
      /// string) so it can't use CodeGenContext directly; warnings sync back into
      /// CodeGenContext after.
      ExprWarnings: string list ref
      /// Expression-position codegen refusals, verbatim, for the `#error` directives
      /// the assembler appends to the generated translation unit. Separate from
      /// `exprWarningsCell` because that cell also carries `codegenError`'s messages
      /// (which already emit their own `#error` at the refusal site) and the
      /// unresolved-type notes, none of which should be re-emitted.
      ///
      /// WHY this exists. `exprError` alone emits a bare `BLADE_CODEGEN_ERROR_...`
      /// identifier. That does fail the C++ compile -- but as an
      /// "identifier not declared" from g++, not as a Blade refusal. The corpus
      /// runner's `// REJECT-AT: codegen` verdict is decided by
      /// `cppCode.Contains "#error"` (tests/Runner.fs), so without this the entire
      /// expression-position sentinel class could never form a PASSING reject probe.
      ExprSentinels: string list ref
      /// See the note at `unhandledNodesCell` in CodeGenState.fs.
      UnhandledNodes: (string * string) list ref
      /// See the note at `codegenRefusalsCell` in CodeGenState.fs.
      CodegenRefusals: (string * string) list ref
      /// See the note at `streamedLeaksCell` in CodeGenState.fs.
      StreamedLeaks: (string * string * string) list ref }

/// ONE SLOT OF THE PRIVATE MEMO the C++ lane builds (decision 6, private-memo v1;
/// m_scratch EMISSION.md section 3). File-scope static storage: a dense pool
/// wrapper, its own extents table and a filled flag, declared ahead of every
/// function (CodeGen.memoSlotDecls) so a file-scope function, a main-local lambda
/// and a lifted kernel all reach the same slot; filled at the first executed
/// private use (CodeGenBinding.memoServedForce) and freed at main's exit
/// (CodeGen.memoSlotFrees). `Locked`: the flag is a `std::atomic<bool>` and every
/// use fills double-checked under `#pragma omp critical(blade_memo_<id>)` (fill
/// mode locked). `Served`: the callables whose private forces the slot
/// serves -- the plan's listed uses and what IRMono derived from them (a lane may
/// serve fewer uses than the plan lists, never more).
type MemoSlot =
    { Plan: Blade.OptimizePlans.PrivateMemoPlan
      /// The map's array type (the alias class root's).
      Type: IRType
      Slot: string
      Flag: string
      Ext: string
      Elem: string
      /// The pool's skeleton rank (one level per flat subscript).
      Rank: int
      /// The slot's C++ wrapper type (`cppArrayTypeStr` of the map's type).
      CppType: string
      /// A COMPACT pool (SymIdx / AntisymIdx / HermitianIdx groups, lead ruling L25):
      /// filled through the stored-copy form of its storage kind, freed by the
      /// routine that storage kind's allocate pairs with (`Free`).
      Compact: bool
      /// A compact slot's free at main's exit (`routine<args>`), set by the first
      /// fill emitted; a dense slot's is the dense `deallocate`.
      Free: string ref
      Locked: bool
      /// EAGER (lead ruling L30, fill mode eager: the whole fill is proved total):
      /// filled once at the map's binding in its module's top-level code
      /// (CodeGen.genModuleBinding), unguarded; no flag is declared and every use
      /// reads the slot with no test, as a stored array.
      Eager: bool
      Served: Set<IRId>
      /// The served callables whose holder is a deep COPY of the slot (the plan's
      /// `mustCopyIn` of the listed callable, or of the listed origin a derived
      /// callable comes from): a use there escapes or may write the value.
      CopyIn: Set<IRId> }

/// Tables one binding's emission leaves for a later binding, the print pass or a scope exit.
type internal EmissionTables =
    { /// Ids of module-level DEFERRED bindings codegen actually FORCED (materialized
      /// under their own name at main's top level) by forceDeferredArrayInput's
      /// IRVar arm. genPrintStatements consults this: a forced binding auto-prints
      /// like any eager one; a still-deferred binding prints nothing. Nested-scope
      /// forcing (Indent > 0) is NOT recorded -- that C++ variable is block-scoped
      /// and a main-end print would not compile. Reset per program assembly.
      ForcedDeferredIds: Set<int> ref
      /// The holder names a FUNCTION BODY's private forces of module deferred maps
      /// (gap G75) have declared so far, innermost body on top (G190 (b)). A body
      /// forces such a map once per reading STATEMENT (the statement pre-pass of
      /// genFuncBodyScoped and genForRangeBinding), each force at the body's own
      /// scope, so a second force of the same map -- an ad.grad derivative's forward
      /// and reverse sweep, two scalar lets -- used to redeclare `forcing` /
      /// `forcing_extents` in one C++ scope. forceDeferredArrayInput consults the
      /// top set: a name already declared there takes a fresh `__bfh<id>_<name>`
      /// holder. Empty stack = main's top level (forces there are memoized and
      /// never repeat). Reset per program assembly.
      BodyForceNames: System.Collections.Generic.HashSet<string> list ref
      /// main()'s FLAT tuples: the module-level ctx.TupleChildren genModule /
      /// genModuleSplit end with (C++ name -> the flat leaf names). Every fusion /
      /// join emitter builds ONE flat `std::make_tuple(t_0, t_1, t_2)` while the
      /// binding's IR type is the left-nested pair tree, so the print pass must
      /// index such a tuple by FLAT leaf (`std::get<k>(t)`) and take only the
      /// parentheses from the type. Reset per program assembly.
      ModuleTupleChildren: Map<string, string list> ref
      /// The bindings (by IRId, unique per program) whose C++ value is a FLAT tuple
      /// -- a fusion / join emitter's `std::make_tuple(t_0, t_1, t_2)`, an alias or
      /// a sub-tuple projection of one -- while their IR type is the left-nested
      /// pair tree. Read by the INLINE tuple-projection render (exprToCpp's
      /// IRTupleProj arm), which has no ctx.TupleChildren: a projection chain rooted
      /// at one of these ids is translated to flat leaf positions (`t[1]` of
      /// ((a, b), c) is `std::get<2>(t)`) instead of walking the nested type against
      /// a flat value (gap G42). Registered by genBinding wherever the binding's own
      /// C++ name gained TupleChildren. Reset per program assembly.
      FlatTupleIds: Set<IRId> ref
      /// GROUPED BINDINGS: binding id -> (emitted C++ name, grouping stem) for every
      /// binding whose value is a group_by result -- the group_by itself, and an
      /// alias of one (genVarAliasBinding). A grouped array's row LENGTHS live in
      /// the grouping (`<gk>__offsets`), not in the value (whose inner extent is the
      /// ragged placeholder 0), so the printer needs the grouping to print the rows;
      /// it reads this map because genPrintStatements runs after body generation
      /// and has no codegen context. Reset per assembly, like forcedDeferredIdsCell.
      GroupedBindings: Map<IRId, string * string> ref
      /// G90 (group-rowmap v1): the per-group ROW MAPS the ragged peel emitted as a
      /// grouped value (C++ name -> the grouping's C++ name). tryRaggedPeel returns
      /// code only, so the binding sites that own the codegen context read this to
      /// register the result in ctx.GroupedArrays (and noteGroupedBinding) exactly as
      /// a group_by binding registers itself: a peel, a print, an ungroup of the map
      /// then resolve its row lengths through the SAME grouping. Reset per assembly.
      GroupRowMaps: Map<string, string> ref
      /// G283: a grouping's SOURCE ROW COUNT when it is a literal the emitter can
      /// trust (group_keys over a non-parameter array of literal extent, a
      /// structural `segments` / `files` grouping), by the grouping binding's id.
      /// group_by compares its values' extent with the grouping's `__nsrc` before
      /// the gather (BL8011); two equal literals fold that comparison away. Reset
      /// per assembly.
      GroupingStaticRows: Map<IRId, int64> ref
      /// See the note at `streamedBindingsCell` in CodeGenState.fs.
      StreamedBindings: Map<IRId, string> ref
      /// DEFERRED VALUES NEVER REACH C++ EITHER (floor round F9, gap G279): a `let`
      /// of a map with no `|> compute` emits only a comment, so nothing named after
      /// it exists until a consumer forces it under its own name
      /// (CodeGenBinding.forceDeferredArrayInput). id -> emitted name of every such
      /// binding not yet forced anywhere in the program; the forwarded-capture
      /// renderer (CodeGenExprSupport.captureForwardArgs) answers a capture of one
      /// with a refusal sentinel settled exactly like a streamed leak. Removal on ANY
      /// force keeps the check conservative (no refusal of a name some scope stores).
      DeferredUnstored: Map<IRId, string> ref
      /// THE READ HELPERS of this program (decision 6, Lowering's `__bfr` shape: no
      /// captures, one subscript of a deferred module binder by exactly its own
      /// parameters) -> the binder they read, as `IRVar (d, its type)`, whether or
      /// not CodeGen.rewriteOneCellReads rewrote the body. A recogniser that reads a
      /// kernel's cell reads asks it back (CodeGenBinding.tryGenOrbitActionCpp).
      ReadHelperMaps: Map<IRId, IRExpr> ref
      /// Every closure bound under a `std::function` type so far
      /// (BoundClosure, above; CodeGen.settleCallables).
      BoundClosures: System.Collections.Generic.List<BoundClosure>
      /// Every closure literal rendered so far (ClosureLiteral, above).
      ClosureLiterals: System.Collections.Generic.HashSet<ClosureLiteral>
      /// THE SLOT READERS (the private memo's run-time loop versioning): per read
      /// helper served by a built slot, (the helper's C++ name, its reader's -- a
      /// file-scope function that reads the cell from the slot with no flag test --
      /// and the C++ test that the slot is filled). CodeGen.installMemoSlotReaders.
      MemoSlotReaders: (string * string * string) list ref
      /// The maps whose EAGER fill is being emitted (CodeGenBinding.memoFillLines):
      /// a force of one of them inside its own fill evaluates it, never its slot.
      MemoFilling: Set<IRId> ref
      /// THE PROGRAM'S TOP-LEVEL BINDINGS for the totality reading
      /// (CodeGenBinding.deferredBinderIsTotal, routed change 2 of lane m): id ->
      /// (proved stored by OptimizeStorage.storedArrayProof in its own module, its
      /// value). A streamed provider read is never proved stored: its store is read
      /// while a map over it is traversed. None for an id no module binds (a local
      /// of a function body). Installed per program assembly (CodeGen).
      TopLevelStored: (IRId -> (bool * IRExpr) option) ref
      /// ARE THE ARRAYS A MAP WALKS TOGETHER PROVED EQUAL IN LENGTH?
      /// (OptimizeStorage.coIterationAgrees over every module: is an id a parameter ->
      /// the application.) Installed with TopLevelStored, for the same reading.
      CoIterationAgrees: ((IRId -> bool) -> ApplyInfo -> bool) ref
      /// THE DEFERRED MODULE VALUES A CALLABLE MAY NAME (decision 6, L18 / L22): module
      /// binding id -> its deferred value, for every module let of a map (or another
      /// deferred form) with no `|> compute`. A callable's capture of one is a MARKER
      /// ("this body names deferred module map d"), never a parameter: the body evaluates d
      /// privately where its executing statement uses it, as a named function's body does
      /// (CodeGen.genFuncDef, captureParamDecls, CodeGenExprSupport.captureForwardArgs).
      /// Installed once per program by CodeGen.installDeferredCaptureValues.
      DeferredCaptureValues: Map<IRId, IRExpr> ref
      /// THE PRIVATE MEMO'S SLOTS THIS PROGRAM BUILDS (decision 6, private-memo v1,
      /// m_scratch EMISSION.md): every member of an admitted alias class -> its slot,
      /// for the plans the C++ lane builds (a declined plan has no entry: its uses
      /// evaluate privately, as with the gate off). Installed once per program by
      /// CodeGen.installPrivateMemoSlots.
      MemoSlots: Map<IRId, MemoSlot> ref
      /// The LU column-major companions THIS program emitted (gap G109, round 4
      /// wave 4 lane K; Blade.Optimize.LuCompanionTable admits, the C++ emitter
      /// builds): factor binding id -> the C++ name of the `blade_lu_cm` object
      /// kept beside (LU, piv). Set only when the factor's ROUTED arm emitted it,
      /// so a solve reads a companion that exists.
      LuCompanion: Map<IRId, string> ref
      /// The plan whose sweep body is being emitted (the IRReplayRow arm reads it).
      RecReplayActive: (RecReplayPlan * Map<int64, string>) option ref
      /// Fiber destination buffers already declared in the CURRENT program --
      /// a program with several nests over one streamed source must declare
      /// each `<v>_fb_p<pos>` buffer once and reuse it (sequential nests; same
      /// source => same length and element type).
      StreamBufDecls: Set<string> ref
      /// The live allocation scopes, innermost first (AllocScope, above).
      AllocScopeStack: AllocScope list ref
      /// MAIN'S LEDGER (gap G92): main's top level registers nothing for freeing
      /// (module bindings live for the whole program), but an owned move at main must
      /// still know how its target's pool was allocated before freeing it. Every
      /// registration made with NO live frame is recorded here by name; it frees
      /// nothing and is read only by `renderOwnedMove`.
      MainAllocLedger: Map<string, TrackedAlloc> ref
      /// The packed (symmetric, antisymmetric) pools registered so far, by C++ name:
      /// the free that mirrors each one's allocation, and whether its extents table is
      /// known to be static. Written by `CodeGenLoopNest.registerAlloc`; read by the
      /// two owners such a pool passes to, a caller and an owned move (gap G981).
      PackedPools: System.Collections.Generic.Dictionary<string, string * string * bool>
      /// The free of the packed pool each emitted function returns, whole (None) or as
      /// a member of a tuple or a struct (gap G980), taken from the allocation itself:
      /// a caller cannot derive it from its own type (gap G981).
      ReturnedPacked: System.Collections.Generic.Dictionary<struct (IRId * FreshReturnMember option), string * string>
      /// The emitted functions whose returned array brings a HEAP extents table, made
      /// for that array alone: whoever frees the pool deletes the table (gap G1050).
      ReturnedTables: System.Collections.Generic.HashSet<IRId>
      /// The let each registered pool was made for, by the pool's C++ name (None: the
      /// value a body ends in).
      PoolOwners: System.Collections.Generic.Dictionary<string, IRId option>
      /// The names an expression gives an array for one use: its value holds no storage
      /// and the use keeps no reference (IR types and the retention analysis). By C++ name, for the
      /// whole module: a name in it answers for every array of that name (`__rowv`). So it admits
      /// nothing by itself. Each declaration must have its own mark (`plainFreeMark`), and only a free
      /// that is plain may be marked, whatever this set says.
      ScratchArrays: System.Collections.Generic.HashSet<string> }

/// Hand-overs set around one emitter call and consumed inside it (keyed by C++
/// output name, group id, operand node or binding id).
type internal EmissionHandoffs =
    { /// Hot-row fold scheduling handoff (Blade.Optimize.planHotRowFolds): the
      /// plan the compute binding being emitted carries, keyed by its C++ output
      /// name. Set by the two statement-form producer sites (CodeGen's
      /// function-body arm, genComputeBinding's top-level arm) around their
      /// `genApplyCombinator` call, because the apply emitter knows the output's
      /// NAME and not its let id; cleared right after.
      HotRowPending: System.Collections.Generic.Dictionary<string, Blade.Optimize.HotRowPlan>
      /// Compact row-class scheduling's twin of `hotRowPendingCell`: the
      /// Blade.Optimize.CompactRowPlan of the compact producer being emitted, keyed
      /// by its C++ output name, set around the statement-form `genApplyCombinator`
      /// call and cleared right after.
      CompactRowPending: System.Collections.Generic.Dictionary<string, Blade.Optimize.CompactRowPlan>
      /// How many loop nests have declared scalar pre-reads (G429): the number is
      /// part of the local's name, so two nests of one scope never declare the
      /// same name and the nest needs no brace of its own (what it declares for
      /// later statements, a hot-row array, stays visible).
      PreReadNests: int ref
      /// Per sibling-map group id, this emission's state of the group (SibEmission,
      /// above; the sibling-maps section of CodeGenLoopNest.fs).
      SiblingEmission: System.Collections.Generic.Dictionary<int, SibEmission>
      /// The member being emitted, keyed by its C++ output name (the apply emitter
      /// knows the name, not the let id): (group id, member position).
      SiblingPending: System.Collections.Generic.Dictionary<string, int * int>
      /// Blocked sweeps: by the join's id; a map's C++ name to its join while its
      /// statement is emitted.
      Blocked: System.Collections.Generic.Dictionary<IRId, BlockedEmission>
      BlockedPending: System.Collections.Generic.Dictionary<string, IRId>
      /// The C++ holders a fold over a deferred computation declared for its
      /// RUNTIME-extent anonymous range operands (`reduce(method_for(0..n) <@> k,
      /// op)`, `0..{ let .. ; bump(s) }` -- gap G201), by operand node (reference
      /// identity): the fold's array-name maps read the holder instead of a bare
      /// `__range<i>` nothing declared. Set by CodeGenBinding.genReduceComputeBinding
      /// for the extent of its own emission.
      ReduceRangeHolders: System.Collections.Generic.Dictionary<IRExpr, string>
      /// G209: the holder DECLARATIONS a fold binding owes its operand stage (by the
      /// binding's id), each with its OPERAND POSITION and rendered in the context
      /// current at that position (an earlier operand forced privately is named by
      /// its temporary there -- Codex diff review): genReduceComputeBinding sets
      /// them, the unheld emitter places each before the forced operand of a higher
      /// position (the rest after the last, before the co-iteration guard and the
      /// seed: a range operand is an operand, the lead ruling of round 4 wave 10)
      /// and removes the entry when it has placed them.
      ReduceRangeHolderDecls: System.Collections.Generic.Dictionary<IRId, (int * IRExpr list * (CodeGenContext -> string list)) list> }

/// What the emitters know about the length of the binding they are writing
/// (ledger G430; `Blade.LoopLength`). `Deferred` names the map an uncomputed
/// name of its scope stands for.
type internal BindingLength =
    { Length: System.Lazy<Blade.LoopLength.Length>
      Deferred: IRId -> IRExpr option }

/// Dynamically scoped switches: set around a sub-emission and restored after it.
type internal EmissionScope =
    { /// The length of the binding being emitted, priced on first use (G430,
      /// `withLoopLength`); None outside a binding.
      mutable LoopLength: BindingLength option
      /// Why the code being rendered right now is the SERIAL ARM of a loop whose
      /// length only the run knows (`inSerialArm`).
      mutable SerialArm: string option
      /// The CUDA device dialect gate (CodeGenExprSupport.withCudaDeviceDialect).
      CudaDeviceDialect: bool ref
      /// Is the code being rendered right now in Int64 -> Float64 split scope?
      /// (CodeGenExprSupport.withI64SplitScope sets and restores it.)
      mutable I64SplitScope: bool
      /// GAP G245 (a): KERNEL-LOCAL ARRAY OWNERSHIP inside an expression block. A
      /// kernel block's materialized let (`let mut out = [0.0, 0.0, 0.0]` inside a
      /// lambda body, rendered as an IIFE by renderLetExpr) used to DROP its
      /// allocation descriptors -- the pool leaked once per evaluation -- and a
      /// REBINDING `out = [1.0, 2.0, 3.0]` (lifted to `let t = [..]; out = t`)
      /// repointed the wrapper, leaking the old pool too. When the let's every use
      /// is IN PLACE (a full element read or write, an extent, a fold / prodsum
      /// operand) or a whole-array assignment of an ADMITTED fresh literal (same
      /// shape, read once, by that assignment), and the block's value holds no
      /// storage, nothing can hold the pool after the block: the rebinding copies
      /// the literal's cells into the pool the let owns and frees the literal (no
      /// view or alias of the old storage exists to tell a copy from a rebinding,
      /// the G227 decision), and the block frees the pool at its end. Every other
      /// shape keeps the leak (gap G245's remainder). The map: an admitted literal
      /// R -> its target T and the cell count; the frees of R, recorded when R's own
      /// let materializes.
      mutable KernelMoves: Map<IRId, IRId * int64>
      /// The frees of each admitted rebinding literal R, recorded when R's own let
      /// materializes (see KernelMoves).
      mutable KernelMoveFrees: Map<IRId, string list>
      /// For a let on the chain of an expression block, the names whose own blocks end
      /// where its block ends (gap G710): in `{ let mut a = ..; let s = sort(xs, k);
      /// a = s; .. }` nothing reads `a` after the block of `s`, so `a = s` keeps `s` no
      /// longer than its own let does. Set by the renderers of `a`'s block.
      mutable BlockTails: Map<IRId, Set<IRId>>
      /// The dense pools the lets of an expression block own (gap G508), by emitted
      /// name: the template arguments of their `deallocate<>`. Such a pool has no
      /// allocation frame, so the owned move (`CodeGenLoopNest.renderOwnedMove`) reads
      /// its registration here. Set by renderLetExpr around the block it renders.
      mutable InlinePools: Map<string, string>
      /// The names in InlinePools whose table of lengths is on the heap and their own:
      /// what a call made at a run-time length (gap G1050).
      mutable InlineTables: Set<string>
      /// The lets of an expression block that take arrays of run-time length over (gap
      /// G1050), by emitted name: the block declares a `GivenUp` beside each, where the
      /// tables they give up wait until the block ends, and frees what they hold last.
      /// The value: is the table the name holds its own to free (a call's), or freed under
      /// the name its let gave it? Set around the block, read by renderOwnedMove.
      mutable InlineKeeps: Map<string, bool>
      /// Expression-local owning sparse wrappers, scoped like InlinePools.
      mutable InlineSparsePools: Set<string>
      /// The function body being rendered may hold an array to its end (Facts.ClosedFrames,
      /// CodeGenLoopNest.holdToEnd). None: main's top level, or a body that cannot.
      mutable FramePools: FramePools option
      /// See the note at `streamedMaskCell` in CodeGenState.fs.
      StreamedMask: Set<string> ref
      /// See the note at `deferredMaskCell` in CodeGenState.fs.
      DeferredMask: Set<string> ref }

/// The whole per-compilation state of the C++ generator, by purpose (above).
type internal CppEmission =
    { Names: EmissionNames
      Decl: EmissionDecl
      Facts: EmissionFacts
      Unit: EmissionUnit
      Channels: EmissionChannels
      Tables: EmissionTables
      Handoffs: EmissionHandoffs
      Scope: EmissionScope }

/// THE ONE CONSTRUCTOR: every per-compilation cell, empty.
let internal newCppEmission () : CppEmission =
    { Names =
          { UserNameRenames = ref Map.empty
            UserSpellingCensus = ref Set.empty
            TextIndexAliases = ref Set.empty
            TypeRenames = ref Map.empty
            CtorRenames = ref Map.empty }
      Decl =
          { CurrentDecl = ref ""
            CurrentDeclId = ref -1
            DeclShownNames = ref Map.empty
            LocalDecisionSubject = ref None }
      Facts =
          { FreshReturnFacts = ref Map.empty
            CopyInPlaceMuts = ref Map.empty
            ComputedModuleMaps = ref Set.empty
            ProgramLetValues = ref Map.empty
            ProgramCallbackArgs = ref Map.empty
            ProgramMutableArrayLets = ref Set.empty
            GroupedCaptureFacts = ref Map.empty
            ReboundVarIds = ref Set.empty
            ReboundLocalIds = ref Set.empty
            FunctionParamIds = ref Set.empty
            LentParamIds = ref Set.empty
            SmallArrays = ref None
            FixedTableReturns = ref Set.empty
            ClosedFrames = ref Set.empty
            ClosedWithoutLets = ref Set.empty
            FrameTargets = ref Map.empty
            HandsUp = ref Set.empty
            ClosureFrames = ref Set.empty
            ExtentsOnlyGroupBys = ref Set.empty
            OwnedMoveAssigns = ref Map.empty
            OwnedMoveLent = ref Set.empty
            OwnedMoveHeld = ref Set.empty
            OwnedMoveRenderer = (fun _ t r _ -> $"{t} = {r}")
            I64SplitReach = Set.empty
            RecReplayPlans = ref [] }
      Unit =
          { CudaKernelDefs = DeclCollector()
            SymmDecls = DeclCollector()
            ModuleGlobalDecls = DeclCollector()
            LinalgUsed = ref false
            CudaLinalgUsed = ref false
            LapackUsed = ref false
            TilesUsed = ref false
            FoldLanesUsed = ref false
            ReproAttrDepth = ref 0
            DenseUsed = ref false
            FftUsed = ref false
            PackedGemmUsed = ref false
            OrbitScatterUsed = ref false
            OmpApiUsed = ref false
            MemberUsed = ref false
            ExternalSortGrant = ref None
            ExternalSortUsed = ref false
            LibraryManifest = ref ""
            LibraryBuild = ref false
            MpiProgramOn = ref false
            FlatRowsDeclined = ref None }
      Channels =
          { ExprWarnings = ref []
            ExprSentinels = ref []
            UnhandledNodes = ref []
            CodegenRefusals = ref []
            StreamedLeaks = ref [] }
      Tables =
          { ForcedDeferredIds = ref Set.empty
            BodyForceNames = ref []
            ModuleTupleChildren = ref Map.empty
            FlatTupleIds = ref Set.empty
            GroupedBindings = ref Map.empty
            GroupRowMaps = ref Map.empty
            GroupingStaticRows = ref Map.empty
            StreamedBindings = ref Map.empty
            DeferredUnstored = ref Map.empty
            DeferredCaptureValues = ref Map.empty
            ReadHelperMaps = ref Map.empty
            BoundClosures = System.Collections.Generic.List<BoundClosure>()
            ClosureLiterals = System.Collections.Generic.HashSet<ClosureLiteral>()
            MemoSlotReaders = ref []
            MemoFilling = ref Set.empty
            TopLevelStored = ref (fun _ -> None)
            CoIterationAgrees = ref (fun _ info -> info.Arrays.Length < 2)
            MemoSlots = ref Map.empty
            LuCompanion = ref Map.empty
            RecReplayActive = ref None
            StreamBufDecls = ref Set.empty
            AllocScopeStack = ref []
            MainAllocLedger = ref Map.empty
            PackedPools = System.Collections.Generic.Dictionary<string, string * string * bool>()
            ReturnedPacked = System.Collections.Generic.Dictionary<struct (IRId * FreshReturnMember option), string * string>()
            ReturnedTables = System.Collections.Generic.HashSet<IRId>()
            PoolOwners = System.Collections.Generic.Dictionary<string, IRId option>()
            ScratchArrays = System.Collections.Generic.HashSet<string>() }
      Handoffs =
          { HotRowPending = System.Collections.Generic.Dictionary<string, Blade.Optimize.HotRowPlan>()
            CompactRowPending = System.Collections.Generic.Dictionary<string, Blade.Optimize.CompactRowPlan>()
            PreReadNests = ref 0
            SiblingEmission = System.Collections.Generic.Dictionary<int, SibEmission>()
            SiblingPending = System.Collections.Generic.Dictionary<string, int * int>()
            Blocked = System.Collections.Generic.Dictionary<IRId, BlockedEmission>()
            BlockedPending = System.Collections.Generic.Dictionary<string, IRId>()
            ReduceRangeHolders = System.Collections.Generic.Dictionary<IRExpr, string>(HashIdentity.Reference)
            ReduceRangeHolderDecls = System.Collections.Generic.Dictionary<IRId, (int * IRExpr list * (CodeGenContext -> string list)) list>() }
      Scope =
          { LoopLength = None
            SerialArm = None
            CudaDeviceDialect = ref false
            I64SplitScope = false
            KernelMoves = Map.empty
            InlinePools = Map.empty
            InlineTables = Set.empty
            InlineKeeps = Map.empty
            InlineSparsePools = Set.empty
            KernelMoveFrees = Map.empty
            BlockTails = Map.empty
            FramePools = None
            StreamedMask = ref Set.empty
            DeferredMask = ref Set.empty } }

let private emissionStorage = System.Threading.AsyncLocal<CppEmission | null>()

/// The current flow's emission state (a fresh one on first use in a flow that
/// never began an assembly).
let internal emission () : CppEmission =
    match emissionStorage.Value with
    | null ->
        let fresh = newCppEmission ()
        emissionStorage.Value <- fresh
        fresh
    | v -> v

/// Begin a compilation in this flow: install a FRESH emission state, never
/// clearing the one found (it may be a parent flow's, shared with every sibling).
let beginEmission () : unit = emissionStorage.Value <- newCppEmission ()

/// THE EMISSION SETTINGS: what the harness or the CLI asks of every program it
/// compiles from here on (split timing, CUDA / MPI emission), kept across
/// programs -- so not part of the per-compilation state above. One immutable
/// record in one AsyncLocal: a setter installs a NEW record in the current flow
/// and never mutates one a parent flow may share; a flow that set nothing reads
/// the defaults (everything off). The OpenMP test mode is the toolchain's
/// (Toolchain.ompCoverageModeCell), read by setOmpTestMode below.
type EmitModes =
    { /// main() emits two clock checkpoints (setup / compute): see setSplitTimingMode.
      SplitTiming: bool
      /// The binding that starts split timing's compute clock: see setSplitTimingOnlyBinding.
      SplitTimingOnlyBinding: string option
      /// `where cuda` kernels are emitted for the device: see setCudaEmitMode.
      CudaEmit: bool
      /// `where mpi` kernels decompose across ranks: see setMpiEmitMode.
      MpiEmit: bool
      /// Functions nothing in the program names are written too: see setKeepUncalled.
      KeepUncalled: bool }

let private defaultEmitModes : EmitModes =
    { SplitTiming = false; SplitTimingOnlyBinding = None; CudaEmit = false; MpiEmit = false; KeepUncalled = false }

let private emitModesStorage = System.Threading.AsyncLocal<EmitModes | null>()

/// The current flow's settings.
let emitModes () : EmitModes =
    match emitModesStorage.Value with
    | null -> defaultEmitModes
    | v -> v

/// DENSE ARRAYS WITHOUT A ROW TABLE (decision G1285, BLADE_FLAT_ROWS=1, off by
/// default): is every dense array of rank 2 and more of this program one block, its
/// rows computed from the lengths? One answer for the whole program, so a name's type
/// is the same wherever it is written: a program that needs the tables somewhere
/// (`FlatRowsDeclined`, set before the first line is emitted) has them everywhere.
let flatRows () : bool =
    Blade.OptimizeGates.flatRowsEnabled ()
    && (emission ()).Unit.FlatRowsDeclined.Value.IsNone

/// EmitCpp's spellings of a dense array, as this program stores one.
let denseType (elem: string) (rank: int) : string = denseTypeAs (flatRows ()) elem rank
let denseRowsType (elem: string) (rank: int) : string = denseRowsTypeAs (flatRows ()) elem rank
let denseAlloc (elem: string) (rank: int) (extents: string) : string = denseAllocAs (flatRows ()) elem rank extents
let denseFree (elem: string) (rank: int) (name: string) : string = denseFreeAs (flatRows ()) elem rank name
let denseDecl (ind: string) (elem: string) (rank: int) (name: string) (extents: string) : string = denseDeclAs (flatRows ()) ind elem rank name extents
/// ... in the short spelling that group arrays and fused maps have, which leaves out the
/// routine's default argument (tests pin it).
let denseDeclShort (ind: string) (elem: string) (rank: int) (name: string) (extents: string) : string =
    if flatRows () && rank >= 2 then denseDecl ind elem rank name extents
    else $"{ind}Array<{elem}, {rank}> {name} = {{ allocate<promote<{elem}, {rank}>::type>({extents}), {extents} }};"
let arrayAlloc (a: ArrayAlloc) : string = arrayAllocAs (flatRows ()) a
/// The free of `name`'s pool under the arguments it was registered with.
let poolFree (routine: string) (args: string) (name: string) : string = poolFreeAs (flatRows ()) routine args $"{name}.data" $"{name}.extents"
/// The type of an array emitAllocRhs allocates.
let allocatedType (spec: AllocSpec) (elem: string) (rank: int) (symmArg: string) : string =
    if spec = AllocDense && symmArg = "nullptr" then denseType elem rank else $"Array<{elem}, {rank}>"
/// `name`: the array that the leading index `index` of `source` leaves, as a declaration.
/// (`sub_view` gives it `source`'s own form: a packed array's rows have a table.)
let rowView (elem: string) (rank: int) (name: string) (source: string) (index: string) : string =
    if flatRows () && rank >= 2 then $"auto {name} = nested_array_utilities::sub_view({source}, {index});"
    else $"Array<{elem}, {rank}> {name} = {{ {source}.data[{index}], {source}.extents + 1 }};"
/// ... of a pool whose routine is `deallocate`.
let densePoolFree (args: string) (name: string) : string = poolFree "deallocate" args name
/// The rows of a dense array that has none yet.
let denseNoRows (rank: int) : string = if flatRows () && rank >= 2 then "{}" else "nullptr"
/// What a dense array's storage is known by, as a pointer (`GivenUp`, `frame_pools`).
let storageAddress (rows: string) : string = if flatRows () then $"nested_array_utilities::rows_address({rows})" else rows

/// The rows of the array `name` for a routine that takes a table of pointers (`T**`):
/// its own, or one made for the call.
let tableOf (name: string) : string =
    if flatRows () then $"nested_array_utilities::row_table({name}.data, {name}.extents)" else $"{name}.data"
let addressOf (name: string) : string = storageAddress $"{name}.data"

/// The arrays a provider's text declares, in this program's form: a provider writes
/// every dense array with its table, and knows nothing of the program.
let denseProviderText (lines: string list) : string list =
    if not (flatRows ()) then lines
    else
        let declared = System.Text.RegularExpressions.Regex(@"^(\s*)Array<(.+), (\d+)> (\w+) = \{ allocate<typename promote<.+>::type, nullptr>\((\w+)\), (\w+) \};")
        lines |> List.map (fun l ->
            let m = declared.Match l
            if m.Success && int m.Groups[3].Value >= 2 then
                denseDecl m.Groups[1].Value m.Groups[2].Value (int m.Groups[3].Value) m.Groups[4].Value m.Groups[5].Value + l.Substring m.Length
            else l)

/// Install new settings in the current flow.
let private setEmitModes (m: EmitModes) : unit = emitModesStorage.Value <- m

/// The emission state's `Decl.CurrentDecl` (CppEmission, CodeGenState.fs).
let currentDeclCell () : string ref = (emission ()).Decl.CurrentDecl

/// The emission state's `Decl.DeclShownNames` (CppEmission, CodeGenState.fs).
let private declShownNamesCell () : Map<string, string> ref = (emission ()).Decl.DeclShownNames

/// The emission state's `Decl.CurrentDeclId` (CppEmission, CodeGenState.fs).
let currentDeclIdCell () : IRId ref = (emission ()).Decl.CurrentDeclId

/// The emission state's `Unit.ExternalSortGrant` (CppEmission, CodeGenState.fs).
let externalSortGrantCell () : PrivateSpoolPolicy option ref = (emission ()).Unit.ExternalSortGrant
/// The emission state's `Unit.ExternalSortUsed` (CppEmission, CodeGenState.fs).
let externalSortUsedCell () : bool ref = (emission ()).Unit.ExternalSortUsed

/// The emission state's `Unit.MemberUsed` (CppEmission, CodeGenState.fs).
let memberUsedCell () : bool ref = (emission ()).Unit.MemberUsed

/// The file-scope structure of one membership-hoist plan: a zero-initialized
/// static (`BLADE_MEMBER_NONE`, "not built") that the host's build fills and
/// its free resets.
let memberHoistGlobalName (hostId: IRId) (setId: IRId) : string = $"__bl_member_{hostId}_{setId}"

/// Enter the emission of declaration `name` (its emitted name), which the
/// program wrote as `shown` -- a binding's name, or a function's SourceName.
let setCurrentCodegenDecl (name: string) (shown: string) : unit =
    (currentDeclCell ()).Value <- name
    if shown <> name then
        let c = declShownNamesCell ()
        c.Value <- Map.add name shown c.Value

/// What a diagnostic or a `blade plan` row says for the emitted declaration
/// `name`: the name the program wrote (setCurrentCodegenDecl's `shown`).
let shownDeclName (name: string) : string =
    match Map.tryFind name (declShownNamesCell ()).Value with
    | Some s -> s
    | None -> name

/// The source span of the emitted declaration `name`: its own recorded span
/// (IR.recordDeclSpan keys a module's functions by their emitted, prefixed
/// name), else its source declaration's -- an array instance or a
/// specialization clone is spanned at the declaration it was made from --
/// else, for a generated routine, the declaration it serves (IR.guardSpanOf).
let emittedDeclSpan (name: string) : Blade.Ast.Span = IR.guardSpanOf name (shownDeclName name)

/// `blade plan`'s CODEGEN half. The cost-only passes record during
/// lowering; the decisions only emission makes -- storage and iteration shape,
/// OpenMP placement and drops, BLAS/LAPACK routes, tile-cache admissions, the
/// jammed / packed microkernels -- record here, attributed to the declaration
/// being emitted. A no-op unless a collector is installed
/// (Blade.Effects.Decisions.start), so ordinary compiles pay one AsyncLocal read.
let decisionSpan () : Blade.Ast.Span = emittedDeclSpan (currentDeclCell ()).Value

/// The `file, line` arguments of a runtime GUARD panic (a shape / extent /
/// key / empty-reduce / solver check) that has no expression span of its
/// own: the declaration being emitted. Such guards used to pass `nullptr, 0`,
/// so a notebook showed their code at 1:1; the declaration's line is the
/// nearest position the source has. The arithmetic panics keep their
/// operator's own span (panicSpanArgs loc.Span).
let declPanicArgs () : string = panicSpanArgs (decisionSpan ())

/// The emission state's `Decl.LocalDecisionSubject` (CppEmission, CodeGenState.fs).
let localDecisionSubjectCell () : (string * string * string) option ref = (emission ()).Decl.LocalDecisionSubject

let recordCodegenDecision (rule: string) (subject: string) (outcome: Blade.Effects.DecisionOutcome) (evidence: string list) : unit =
    if Blade.Effects.Decisions.active () then
        let decl = (currentDeclCell ()).Value
        // The subject's own declaration when it has one (a top-level binding),
        // else the declaration being emitted (a function, a nested nest).
        let span =
            let s = IR.declSpanOf subject
            if s.StartLine > 0 then s else emittedDeclSpan decl
        let localSubject =
            match (localDecisionSubjectCell ()).Value with
            | Some (emitted, owner, shown) when subject = "" || subject = emitted || subject = owner -> Some shown
            | _ -> None
        Blade.Effects.Decisions.record
            { Rule = rule; Version = 1; Span = span
              Subject =
                  (match localSubject with
                   | Some s -> s
                   | None -> shownDeclName (if subject = "" then decl else subject))
              Outcome = outcome; Evidence = evidence }

/// Turn the applied record of `rule` on `subject` into a declined one: the emission did
/// not carry it out after all.
let withdrawCodegenDecision (rule: string) (subject: string) (why: string) (evidence: string list) : unit =
    Blade.Effects.Decisions.withdraw rule (shownDeclName subject) why evidence

/// The emission state's `Channels.ExprWarnings` (CppEmission, CodeGenState.fs).
let exprWarningsCell () : string list ref = (emission ()).Channels.ExprWarnings

/// The emission state's `Tables.ForcedDeferredIds` (CppEmission, CodeGenState.fs).
let forcedDeferredIdsCell () : Set<int> ref = (emission ()).Tables.ForcedDeferredIds

/// The emission state's `Tables.BodyForceNames` (CppEmission, CodeGenState.fs).
let bodyForceNamesCell () : System.Collections.Generic.HashSet<string> list ref = (emission ()).Tables.BodyForceNames

/// The emission state's `Tables.ModuleTupleChildren` (CppEmission, CodeGenState.fs).
let moduleTupleChildrenCell () : Map<string, string list> ref = (emission ()).Tables.ModuleTupleChildren

/// The emission state's `Tables.FlatTupleIds` (CppEmission, CodeGenState.fs).
let flatTupleIdsCell () : Set<IRId> ref = (emission ()).Tables.FlatTupleIds

/// The emission state's `Unit.CudaKernelDefs` (CppEmission, CodeGenState.fs).
let cudaKernelDefsCell () : DeclCollector = (emission ()).Unit.CudaKernelDefs

/// The emission state's `Unit.SymmDecls` (CppEmission, CodeGenState.fs).
let symmDeclsCell () : DeclCollector = (emission ()).Unit.SymmDecls

/// The emission state's `Unit.LibraryManifest` (CppEmission, CodeGenState.fs).
let libraryManifestCell () : string ref = (emission ()).Unit.LibraryManifest

/// The emission state's `Unit.LibraryBuild` (CppEmission, CodeGenState.fs).
let libraryBuildCell () : bool ref = (emission ()).Unit.LibraryBuild

/// The emission state's `Unit.ModuleGlobalDecls` (CppEmission, CodeGenState.fs).
let moduleGlobalDeclsCell () : DeclCollector = (emission ()).Unit.ModuleGlobalDecls

/// Per-binding-name cache for tryHoistModuleBindingDecl's pattern. The pattern
/// embeds the binding name, so it cannot be compiled once globally -- but it
/// CAN be compiled once per name instead of once per call, which is what this
/// gives. Concurrent-safe (the parallel test runner shares this process, and a
/// `Regex` is immutable and thread-safe for matching).
let internal hoistDeclRegexCache =
    System.Collections.Concurrent.ConcurrentDictionary<string, System.Text.RegularExpressions.Regex>()

/// Declaration keywords that disqualify a line from the split (hoisted out of
/// tryHoistModuleBindingDecl so the set is built once, not per call).
let internal hoistDeclReserved =
    set ["auto"; "const"; "constexpr"; "static"; "register"; "volatile"; "return"; "else"]

/// Split a module-level binding's emitted code into (namespace-scope
/// declaration, rewritten body) when its definition is a single ordinary
/// `TYPE NAME = RHS;` line -- the shape every scalar and every
/// `Array<T,N>`/`Ragged<T>` wrapper binding emits -- or `TYPE NAME { ... };`, the
/// shape of a `compound` or `sparse` one (gap G1344). Returns None (caller keeps
/// the status quo) for anything else: an `auto`/`const`/`constexpr`/reference
/// declaration, a binding with no definition line (deferred computations, unit
/// values) or more than one, since none of those can be split into a
/// default-construct-then-assign pair.
///
/// The declaration's TYPE is read back out of the emitted text rather than
/// recomputed, so this helper can never disagree with the emitter about it.
/// Namespace-scope objects are zero-initialized before `main` runs and the
/// assignment happens at exactly the original program point, so the promoted
/// binding holds the same value at every point the un-promoted one did.
let tryHoistModuleBindingDecl (name: string) (lines: string list) : (string * string list) option =
    let re =
        hoistDeclRegexCache.GetOrAdd(name, fun n ->
            let pattern =
                $"^(?<ind>\\s*)(?<ty>[A-Za-z_][A-Za-z0-9_:<>,\\* ]*?)\\s+{(System.Text.RegularExpressions.Regex.Escape n)}\\s*(=\\s*(?<rhs>.*;)|(?<rhs>\\{{.*\\}};))\\s*$"
            System.Text.RegularExpressions.Regex(pattern))
    let reserved = hoistDeclReserved
    let matches =
        lines
        |> List.mapi (fun i l -> (i, re.Match l))
        |> List.filter (fun (_, m) ->
            m.Success &&
            (let ty = m.Groups["ty"].Value.Trim()
             ty <> "" && not (ty.Contains "&") &&
             (ty.Split([|' '|], System.StringSplitOptions.RemoveEmptyEntries)
              |> Array.forall (fun w -> not (reserved.Contains w)))))
    match matches with
    | [ (idx, m) ] ->
        let ty = m.Groups["ty"].Value.Trim()
        let decl = $"{ty} {name};"
        let rewritten =
            lines |> List.mapi (fun i l ->
                if i = idx then $"""{(m.Groups["ind"].Value)}{name} = {(m.Groups["rhs"].Value)}"""
                else l)
        Some (decl, rewritten)
    | _ -> None

/// Append a namespace-scope symm-array decl to the hoist collector (idempotent
/// per distinct name). Returns the name for the allocate<> call site's template
/// argument, now a valid constant expression under MSVC since it's file-scope.
let hoistSymmDecl (name: string) (symmVec: int list) : string =
    let cell = symmDeclsCell ()
    let values = symmVec |> List.map string |> String.concat ", "
    let decl = $"static constexpr const size_t {name}[{symmVec.Length}] = {{{values}}};"
    cell.AppendDistinct decl
    name

/// Emit the right-hand side of an output array allocation from a backend-neutral
/// AllocSpec (allocRoutineFor / classifyOutputStorage), not the kernel's
/// Reynolds flag.
///   Ok rhs    -- the `{ allocate...(extents), extents }` brace-init expression
///               the Array<T,N> wrapper is initialized from, or
///   Error msg -- a diagnostic for a shape with no representable allocator; the
///               call site emits a `#error` line so the TU fails loudly.
///
///   AllocDense/AllocSymmetric -> allocate<promote<T,R>::type, SYMM>(extents)
///     (symmArg is "nullptr" for dense, a hoisted vec name for symmetric)
///   AllocAntisymmetric -> allocate<..., {1,..}, false>(extents) -- an all-grouped
///     mask + DIAGONALS=false (strict simplex), unified with the symmetric path:
///     antisym is a strict symmetric grouping. allocate_antisym in the runtime
///     header exists for C++-only testing.
///
/// AllocUnsupported has no representable allocator (allocate_antisym applies the
/// strict shrink at every depth, so it cannot express antisym-plus-free-dimension).
/// No current type annotation can trigger it (each yields one index group); the
/// Error path guards a future front-end change that might.
let internal emitAllocRhs
        (spec: AllocSpec)
        (elemType: string) (rank: int) (symmArg: string) (extentsName: string)
        : Result<string, string> =
    match spec with
    | AllocAntisymmetric ->
        // Matches allocate_antisym byte-for-byte (verified at ranks 2-4).
        let allOnes = List.replicate rank 1
        let maskName = hoistSymmDecl ($"{extentsName}_anti") allOnes
        Ok ($"{{ allocate<typename promote<{elemType}, {rank}>::type, {maskName}, false>({extentsName}), {extentsName} }}")
    | AllocDense when symmArg = "nullptr" -> Ok ($"{{ {denseAlloc elemType rank extentsName}, {extentsName} }}")
    | AllocDense | AllocSymmetric ->
        Ok ($"{{ allocate<typename promote<{elemType}, {rank}>::type, {symmArg}>({extentsName}), {extentsName} }}")
    | AllocPerGroupStrict strictVec ->
        // symmArg MUST be the compact-grouped SYMM mask (antisym grouped like
        // symmetric), built by the caller's buildSymmVecWithStrict so SYMM and
        // STRICT align position-for-position. Sign is lazy-on-read (canon_*),
        // never baked into storage.
        let strictName = hoistSymmDecl ($"{extentsName}_strict") strictVec
        Ok ($"{{ allocate_strict<typename promote<{elemType}, {rank}>::type, {symmArg}, {strictName}>({extentsName}), {extentsName} }}")
    | AllocWreath (levels, _, _) ->
        // Reaching here means some OTHER site (a copy, negate, materializer) tried
        // to put a wreath class into an Array wrapper; genWreathApply is the real
        // wreath emitter and never calls this function. Refuse loudly.
        Error (sprintf "Blade codegen: an OrbIdx%s (iterated-wreath) pool cannot be allocated as an \
Array<T,N>: allocate<> builds ONE shrinking simplex and a wreath's rows shrink per level. Only a \
deduced wreath OUTPUT of a comm-tied apply has an emitter (a flat orb_cell_count pool)."
                      (ppOrbitLevels levels))
    | AllocUnsupported reason ->
        Error ($"Blade codegen: unsupported antisymmetric output storage -- {reason}")

/// The free-side mirror of emitAllocRhs (above), case for case, reusing
/// hoistSymmDecl with the identical `%s_anti` / `%s_strict` names keyed off
/// extentsName (the hoist collector is idempotent per distinct decl, so
/// re-hoisting the same mask is safe). Returns (routine, templateArgs); an
/// AllocUnsupported spec returns Error and the caller skips registration
/// entirely -- that allocation site emitted a `#error`, so there is nothing valid
/// to free. (Lives here, beside its allocation twin, so the expression emitter
/// can free a kernel-body `let mut` copy at its IIFE's end -- gap G46.)
let deallocArgsFor
        (spec: AllocSpec)
        (elemType: string) (rank: int) (symmArg: string) (extentsName: string)
        : Result<string * string, string> =
    match spec with
    | AllocAntisymmetric ->
        let allOnes = List.replicate rank 1
        let maskName = hoistSymmDecl ($"{extentsName}_anti") allOnes
        Ok ("deallocate", $"typename promote<{elemType}, {rank}>::type, {maskName}, false")
    | AllocDense | AllocSymmetric ->
        Ok ("deallocate", $"typename promote<{elemType}, {rank}>::type, {symmArg}")
    | AllocPerGroupStrict strictVec ->
        let strictName = hoistSymmDecl ($"{extentsName}_strict") strictVec
        Ok ("deallocate_strict", $"typename promote<{elemType}, {rank}>::type, {symmArg}, {strictName}")
    | AllocWreath _ ->
        // The wreath pool is a plain `new T[cells]`, freed by its own
        // `delete[]` registration (registerRawArrayData at the emit site), not
        // by `deallocate`'s skeleton walk -- there is no skeleton to walk.
        Error "Blade codegen: an OrbIdx (iterated-wreath) pool is a flat new[] buffer; it is freed by \
delete[] at its emit site, not through the skeleton deallocator"
    | AllocUnsupported reason ->
        Error ($"Blade codegen: unsupported storage has no representable free -- {reason}")

/// The `orb_level<...>` template-argument list for an OrbIdx class, in the
/// header's public (doc) order: OUTERMOST LAST, exactly as `IROrbitClass`
/// carries it. ONE spelling, shared by every wreath emitter -- the traversal
/// nest, the canonical argument read, the arbitrary-tuple `orb_read`, the
/// decompaction nest and the printer. A level list rendered in the wrong order
/// is a DIFFERENT CLASS that still compiles, so this must not be re-spelled per
/// site. (Hoisted this far up the file only so `renderIndexExpr` can reach it;
/// it depends on nothing.)
let orbLevelArgs (levels: (int * bool) list) : string =
    levels
    |> List.map (fun (r, isPlus) ->
        $"""orbit_wreath_utilities::orb_level<{r},{(if isPlus then "true" else "false")}>""")
    |> String.concat ", "

// Materializer allocation descriptors (deterministic deallocation, site 7)
//
/// What a `materialize*Form` builder allocated, described BY the code that chose
/// the template arguments. The builders pick (spec, SYMM, STRICT) from
/// form-specific masks that their statement-level consumers never see;
/// re-deriving that triple at the consumer would risk `deallocate` walking a
/// different skeleton than `allocate` built -- silent heap corruption, not a
/// compile error. So each builder returns its own descriptors alongside the
/// emitted lines, and the consumer only decides WHETHER to register them:
/// statement-position consumers do (their scope's closing brace is a real exit
/// point), expression / IIFE consumers drop them (unchanged, still leaked).
///
/// Declared here, beside `emitAllocRhs` / `EmitCpp.arrayAlloc`, because the
/// builders live in the `exprToCppCore` rec group far above the allocation
/// registry; `registerMaterializedAllocs` (below the registry) converts these
/// into `TrackedAlloc`s.
/// EVERY array-shaped case carries `OwnedExtents`, the name of a heap extents
/// table this form allocated (`emitExtentsTable`'s second result), or `None`
/// for the static-constexpr table that owns nothing. It rides ON the array's
/// own descriptor rather than arriving as a separate raw-buffer entry because
/// the two must be spared TOGETHER: `genFuncBodyScoped`'s return suppression is
/// a whole-token match against the returned text, which sees `return g;` and
/// therefore `g` -- never `g_extents`. A separately tracked table would be
/// deleted out from under exactly the wrapper that just escaped, which is the
/// dangling-shape bug in a new spelling.
type MaterializedAlloc =
    /// `Array<Elem, Rank> Name = { allocate[_strict]<promote<Elem,Rank>::type,
    /// Symm[, Strict]>(ext), ext }` -- freed by the mirrored deallocate routine,
    /// then the owned extents table (in that order: the deallocate READS
    /// `Name.extents` to walk the skeleton).
    | MatPool of
        Name: string * Elem: string * Rank: int * Symm: string *
        Strict: string option * OwnedExtents: string option
    /// A form that built its allocation through `emitAllocRhs` from a data-dependent
    /// AllocSpec (negate / conjugate / array-copy: same storage class as the SOURCE).
    /// Freed via `deallocArgsFor` with the identical spec/elem/rank/SYMM/extents-name.
    | MatPoolSpec of
        Name: string * Spec: AllocSpec * Elem: string * Rank: int *
        Symm: string * ExtentsName: string * OwnedExtents: string option
    /// `Array<Elem, 1> Name = { new Elem[n], ext }` -- the mask / sort / unique /
    /// union / intersect family's raw backing. Freed with `delete[] Name.data`.
    | MatRawData of Name: string * OwnedExtents: string option
    /// A bare `T* Name = new T[n]` scratch buffer (sort's permutation table).
    /// Freed with `delete[] Name`.
    | MatRawBuf of Name: string
    | MatDomain of Name: string
    /// `Ragged<Elem> Name = { rows, ... }` whose row table and contiguous
    /// element pool `Pool` this form allocated, its extents / lens / offsets
    /// borrowed from the source (the second name of a ragged or
    /// dependent-index array, formalism 2.7). Freed with
    /// `deallocate_ragged_storage(Name.data, Pool)`.
    | MatRaggedPool of Name: string * Pool: string

/// Module-level OpenMP test-mode flag: when set, parallel loop nests emit
/// thread-coverage instrumentation (each region records which OpenMP threads
/// actually ran, printed after the loop) so the test harness can verify the
/// emitted pragmas produce GENUINE parallel regions, not just syntactic ones.
/// OFF by default (toggled on only by the harness, else it pollutes output).
/// AsyncLocal so parallel test tasks don't race on the flag.
let ompTestModeCell () : bool ref = Blade.Toolchain.ompCoverageModeCell ()

/// Admission and rendering read the same per-flow coverage capability.
let setOmpTestMode (on: bool) : unit = Blade.Toolchain.setOmpCoverageMode on

/// Split-timing mode: when on, main() emits TWO timing checkpoints -- input-data
/// setup and computation -- instead of one whole-body clock, so the differential
/// harness can report compute time excluding (sometimes large) input allocation.
/// Default OFF so every other test's single "completed in" line is unchanged.
/// A setting (EmitModes.SplitTiming).
let setSplitTimingMode (on: bool) : unit =
    setEmitModes { emitModes () with SplitTiming = on }

let splitTimingModeEnabled () : bool =
    (emitModes ()).SplitTiming

// ---- Floating-point fold association: fast by default, BLADE_FP_REPRO opts out --

/// Does THIS BUILD keep the serial association of every fold? The opt-in for
/// reproducibility (docs/plans/plan-fp-default-fastest.md):
///
///   BLADE_FP_REPRO=1|on      -> yes
///   BLADE_FP_REASSOC=0|off   -> yes (the compatibility spelling of the same thing)
///   unset (both)             -> NO -- the default emits every licensed fold in
///                               its fastest form (the owner's 2026-10-17 policy:
///                               "always fastest" by default, reproducibility
///                               opt-in)
///
/// BLADE_FP_REPRO=1 wins over BLADE_FP_REASSOC=1 when both are set: asking for
/// reproducibility is the stronger request. Under it, EVERY fold keeps the
/// ascending serial association the interpreter evaluates -- the K-lane and
/// `omp simd reduction` forms below, the LLVM lane's `reassoc nsz` flags, AND
/// the thread-level fold forms a `where omp` kernel would otherwise get (Path A
/// `parallel for simd reduction`, Path B's chunked partials), each of which
/// then prints the census marker naming this knob. Map loops are untouched
/// (their cells do not depend on an evaluation order) and so is contraction
/// (BLADE_FP_CONTRACT is its own knob; byte identity with the interpreter
/// needs BOTH `BLADE_FP_REPRO=1` and `BLADE_FP_CONTRACT=off`, which is exactly
/// what the differential harnesses pin).
///
/// A FUNCTION, per call, never cached -- see `fpReassocEnabled` below.
/// The predicate itself lives in Blade.Toolchain (so the optimizer reads the
/// same one); this is its re-export.
let fpReproEnabled () : bool = Blade.Toolchain.fpReproEnabled ()

/// Which spelling selected the repro build, for the census markers and the
/// `blade plan` fold-form lines (one phrase, so a grep finds every site).
let fpReproReason () : string =
    if Blade.Toolchain.envFlag Blade.Knobs.fpRepro false
    then "BLADE_FP_REPRO=1 -- this build keeps the serial association of every fold (the reorder licence in source is unchanged)"
    else "BLADE_FP_REASSOC=0 -- this build keeps the serial association of every fold (the reorder licence in source is unchanged)"

/// May the emitter spend a fold's reorder licence -- reassociate a SERIAL
/// floating-point accumulation chain into lanes / a vectorized reduction, or
/// (the thread-level fold paths) into per-thread partials?
///
///   unset                   -> YES (the default since 2026-10-17)
///   BLADE_FP_REASSOC=1|on   -> yes (still accepted; it is the default)
///   BLADE_FP_REASSOC=0|off  -> no  (= BLADE_FP_REPRO=1)
///   BLADE_FP_REPRO=1|on     -> no
///
/// CONTRACT, stated where the knob lives so it cannot be read without it:
///
///  * Reassociation CHANGES BITWISE RESULTS. `(a+b)+c` and `a+(b+c)` are
///    different doubles. The REPRO build therefore means NO REASSOCIATION
///    ANYWHERE: every site guarded by this predicate emits, character for
///    character, the serial chain it emitted before the knob existed. (The
///    separate `literalOrRuntimeExtent` rule below changes some of those
///    chains' loop BOUNDS from a runtime read to the literal the type already
///    carries. That is a textual change on both settings and a numerically
///    inert one -- same trip count, same summands, same order.)
///  * It reorders only what a SOURCE LICENCE covers: a recognised builtin fold
///    body or a declared `comm`, and never a `where repro` kernel
///    (`foldReorderLicensed`). An unlicensed user kernel is serial in every
///    build. What changed on 2026-10-17 is the polarity, not the licence.
///  * The INTERPRETER DIFFERENTIALS RUN THE REPRO BUILD. `src/Interp` is a
///    byte-identity twin of exactly these chains (`ArrayOps.prodSum` walks `t`
///    ascending through one accumulator, and so does the fold), so
///    `blade test interp ...`, `diff-oracle` and `opt-diff` compare two
///    evaluators that only agree while the emitter is not reassociating; they
///    pin `BLADE_FP_REPRO=1` for their own runs (beside the
///    `BLADE_FP_CONTRACT=off` pin they already carried), while the default
///    suite runs the fast default. A harness that compares bytes WITHOUT that
///    pin is asserting a false equality.
///  * DETERMINISM, and this is the part that CHANGED. What the knob buys is
///    instruction-level and SIMD parallelism, never threads -- no site guarded
///    by this predicate creates a team, so a surrounding parallel region and
///    OMP_NUM_THREADS remain irrelevant to the answer. What a knob-on result is
///    therefore guaranteed to be:
///
///        deterministic for a FIXED BINARY -- identical bytes across runs, and
///        across OMP_NUM_THREADS values
///
///    and what it is NOT guaranteed to be:
///
///        reproducible ACROSS compilers, compiler versions, or optimization
///        flags -- the same Blade program built twice differently may print
///        different low bits
///
///    on the sites that emit `omp simd reduction` (`fpReassocSimdStmts`), whose
///    summation order is the vectorizer's: its vector width, its unroll factor,
///    its choice to vectorize at all. That weakening is DELIBERATE, licensed by
///    the project policy that optimized (-O3) Release builds are not expected
///    to be bit-reproducible across builds, and it is what bought the measured
///    wins recorded at those sites (1.64x on the dot nest and 2.60x on the gemv
///    fiber, both of which the lane form left at PARITY with the serial chain;
///    3.36x on the 3-stream moment former against the lanes' 1.80x).
///
///    Which sites those are is a per-site MEASUREMENT, not a blanket switch,
///    and the split is real:
///
///        simd   IRProdSum's fiber IIFE; the reduce-over-computation nest
///        lanes  reduce over a MATERIALIZED array (both its statement and its
///               expression form) -- where the lanes measured 1.12x-1.90x
///               FASTER than simd, so nothing was traded away
///        lanes  any `comm`-declared kernel, at every site: its combine is a
///               call, which no reduction clause can name
///
///    So the older, stronger property -- a fixed function of the data and K
///    alone, reproducible across any toolchain -- is not gone; it still holds
///    wherever `fpReassocLaneStmts` is what got emitted. Off is, as always,
///    stronger than either: byte-identical to the serial chain everywhere.
///  * The knob licenses reassociation of arithmetic the COMPILER owns (a
///    recognised builtin fold body) or that the USER has declared reorderable
///    (`comm`) -- never an arbitrary user kernel. See `foldReorderLicensed`.
///    Which FORM that licence is spent in is a second, narrower question, and
///    `fpReassocSimdOp` answers it.
///
/// A FUNCTION, never a module-level `let`: a module-level binding freezes the
/// environment read at first touch, which would make a mid-process pin (a
/// test's scoped ON, a hand-run between two compiles in one process) silently
/// ineffective. Same reason `LinAlgPatterns.blasAvailable` and `Build.fs`'s
/// `fpContractFlag` are functions. Every consultation re-reads.
let fpReassocEnabled () : bool = not (fpReproEnabled ())

/// `BLADE_DOMAIN_DIAGONAL`: unset/`1`/`on` lets a LICENSED fold over a band
/// domain walk it by diagonal (`Types.domainDiagonal`; both lanes), `0`/`off`
/// keeps the row-major affine nest, for A/B. Inert under BLADE_FP_REPRO=1,
/// whose folds keep the lex order. Changes the emission, so the exe cache keys
/// on it for free. A function, re-read per call, like every knob here.
let domainDiagonalEnabled () : bool =
    Blade.Toolchain.envSwitch Blade.Knobs.domainDiagonal <> Blade.Toolchain.SwitchOff

/// BLADE_DOMAIN_DIAGONAL=single: one diagonal per inner run in the C++ lane, not groups of them.
let domainDiagonalGroups () : bool =
    match Blade.Toolchain.envSwitch Blade.Knobs.domainDiagonal with
    | Blade.Toolchain.SwitchOther w when w.ToLowerInvariant() = "single" -> false
    | _ -> true

/// `BLADE_WALKED_READS`: unset/`1`/`on` reads an array stored over the key set the
/// loop walks by position (`CodeGenLoopNest.walkedReads`); `0`/`off` looks each
/// key up, for A/B. A function, re-read per call, like every knob here.
let walkedReadsEnabled () : bool =
    Blade.Toolchain.envSwitch Blade.Knobs.walkedReads <> Blade.Toolchain.SwitchOff

/// May this build run a library kernel from its native body (`blade_dense.hpp`)
/// (or `blade_fft.hpp`) instead of the source that defines it? Only where the reorder licence holds:
/// the two agree to rounding, not to the bit. `BLADE_NATIVE_BODIES=0` compiles
/// the source, for A/B. A `where repro` body declines library routes, and an `lu`, `lu_solve` or
/// `solve` it performs is emitted inside it, so it keeps the source; a kernel it CALLS
/// (`inv`, `det`, ...) is a function of its own, and the demand is not transitive
/// (docs/formalism.md §2.4). A function, re-read per call, like every knob here.
let nativeBodiesEnabled () : bool =
    fpReassocEnabled () && not (Blade.LinAlgPatterns.reproScopeActive ())
    && Blade.Toolchain.envSwitch Blade.Knobs.nativeBodies <> Blade.Toolchain.SwitchOff

/// Explicit reassociation permits changes beyond a source fold licence.
/// The Reynolds merger may flatten a float chain (reynolds/026). An orbit
/// sum may also introduce a weight product if contraction is enabled.
/// An unset switch permits neither transformation.
let fpReassocExplicitOptIn () : bool =
    Blade.Toolchain.envSwitch Blade.Knobs.fpReassoc = Blade.Toolchain.SwitchOn
    && not (fpReproEnabled ())

/// Record, for `blade plan`, which FORM a fold was emitted in (rule
/// `fold-form`). `form` is one of the census spellings
///
///   simd-reduction | K-lanes(k) | threaded(...) | serial (repro) | serial (<why>)
///
/// and `where` names the emitter site. A fast form is `applied`; every serial
/// outcome is `declined` with its reason, so `blade plan` answers "what did
/// this fold become" for every fold the C++ lane emits.
let recordFoldForm (subject: string) (form: string) (where: string) : unit =
    let outcome =
        if form.StartsWith "serial" then Blade.Effects.Declined form
        else Blade.Effects.Applied
    recordCodegenDecision "fold-form" subject outcome [ $"fold form: {form}"; where ]

/// `blade plan`'s line for how a `range<R>` over a static-struct domain (or a
/// SparseIdx range in a fold) is ENUMERATED (docs/plans/structural/06): the
/// closed-form affine nest is `applied`; a table route is `declined` with why.
/// `domain` names the struct; `form` and `consumer` are the evidence.
let recordDomainEnum (subject: string) (domain: string) (closedForm: bool) (form: string) (consumer: string) : unit =
    let outcome = if closedForm then Blade.Effects.Applied else Blade.Effects.Declined form
    recordCodegenDecision "domain-enum" subject outcome [ $"enumeration of {domain}: {form}"; consumer ]

/// The serial-form label for a licensed fold this build did not reorder.
let serialFoldForm () : string =
    if fpReproEnabled () then "serial (repro)" else "serial (no reorder licence)"

/// How many independent LANE accumulators a reassociated accumulation chain
/// runs. A single accumulator makes the sweep a serial dependence chain through
/// the fold kernel; K lanes give the C++ compiler K independent chains over the
/// same contiguous range.
///
/// COMPILE-TIME CONSTANT on purpose: the lane count is part of the fold's
/// evaluation order, so a runtime knob would make the result depend on
/// something outside the program (OMP_NUM_THREADS); as a constant, the answer
/// is a fixed function of the data and K.
///
/// LICENCE: reordering elements within a chunk is the same reorder the fold's
/// comm/builtin-body gate already licensed. This constant is read only on
/// already-licensed arms -- Path B's chunked fold (which needs no knob), and
/// the `fpReassocEnabled ()` sites, which need one.
///
/// Why 8 (measured over 1e5/1e6/1e7 f64 at OMP_NUM_THREADS=1, K in
/// {1,4,8,16}): 8 is never worse than 4 and is 1.3-1.5x better while the data
/// is cache-resident; 16 REGRESSES (register pressure spills the lanes back to
/// the stack). At 1e7 the sweep is memory-bandwidth-bound and 4/8/16 converge.
///
/// DEFINED HERE, far above its first fold-path reader, because the `prodsum`
/// IIFE emitter in `exprToCppCore` needs it too and F# is order-dependent. One
/// definition is the point: two lane counts would be two evaluation orders.
let internal foldLaneCount = 8

/// The lane count for an accumulation whose every lane iteration keeps `s`
/// concurrent ARRAY OPERAND STREAMS live (prodsum's argument count; the number
/// of distinct array leaves a reduce-over-computation body reads; 1 for a plain
/// `reduce`/sumred sweep).
///
/// THE PRINCIPLE, not a tuning table: the lane count divides a FIXED
/// register/ILP budget among the concurrent value streams a lane iteration
/// keeps live. One lane of an s-stream body holds s loaded values plus its
/// accumulator, so K lanes hold roughly K*s live values; past the machine's
/// architectural register file the lanes spill to the stack and every update
/// becomes the load-modify-store the lanes existed to remove. The ANCHOR is the
/// repo's own measurement at one and two streams -- `foldLaneCount` = 8 (Round
/// C's K sweep over 1e5/1e6/1e7 f64, where 16 already regressed) and the
/// 2-operand prodsum's +15% at the same K -- and the 1/s scaling simply holds
/// the product K*s constant at that anchor:
///
///     K(1) = K(2) = 8   (the measured optimum; 1 and 2 streams share it)
///     K(s) = (2 * 8) / s  for s >= 3,  floored at 2 lanes
///
/// so K(3) = 5, K(4) = 4, K(8) = 2. Two lanes is the floor because one lane is
/// not a lane form at all -- it is the serial chain, which the callers' short
/// fallback already emits.
///
/// NOT machine-tuned per s: only the s <= 2 anchor is measured, and the rest is
/// the budget identity extrapolated from it. That is deliberate -- a per-s
/// table would be a fit to one microarchitecture, and the lane count is part of
/// the fold's EVALUATION ORDER, so it must be a stated rule the emitted answer
/// can be reproduced from, not a number someone searched for.
let internal laneCountForStreams (s: int) : int =
    if s <= 2 then foldLaneCount
    else max 2 ((2 * foldLaneCount) / s)

// ---- Thread-level OpenMP emission knob (BLADE_OMP_THREADS) ------------------

/// May this BUILD emit THREAD-level OpenMP constructs at all?
///
///   unset / "2" / "8" / anything unparseable -> YES (the default: status quo,
///                                              emit thread pragmas wherever
///                                              the source licensed them)
///   "1" / "0" / "off"                        -> NO  (serial emission)
///
/// THE DESIGN PRINCIPLE, stated here because this is the only place it is
/// enforced: the `omp` / `omp(a: n)` LICENCE IN SOURCE and this BUILD KNOB
/// answer two different questions and must not be conflated.
///
///   * The LICENCE is a statement about the KERNEL -- which dimensions are
///     safe to carry threads, which folds are safe to reassociate. It is a
///     property of the mathematics the program expresses, it is checked
///     (BL4016 refuses an unlicensed parallel fold), and it STAYS IN SOURCE
///     unchanged whatever this knob says.
///   * The KNOB decides whether a licensed parallelism is SPENT in this
///     particular build. That is a property of the machine the binary will run
///     on, not of the program. ONE SOURCE, PER-DEPLOYMENT BUILDS.
///
/// WHY THE KNOB EXISTS AT ALL, and why `OMP_NUM_THREADS=1` at RUNTIME is not
/// the same thing. GCC's `parallel for` outlines the loop body into a separate
/// function called through the OpenMP runtime; that outlining is a COMPILE-TIME
/// decision and its cost is paid even when the team turns out to have one
/// thread. Measured on the fiberdot row-map shape:
///
///     pragma emitted, OMP_NUM_THREADS=1   488 us
///     no pragma emitted (serial)          263 us   <- 1.86x FASTER
///     pragma emitted, multi-threaded      187 us   (parity with hand C++)
///
/// So on a single-core (or thread-pinned) deployment the licensed pragma is
/// pure loss and no runtime setting recovers it -- only not emitting it does.
///
/// `omp simd` IS NOT SUPPRESSED, in either mode, and that is the whole reason
/// this predicate is named "thread emission" rather than "omp emission". A
/// `simd` construct creates no team, calls no runtime, and is not outlined --
/// it is a vectorization hint the compiler consumes in place. It therefore
/// costs nothing at one thread and is kept unconditionally, which is why the
/// suppressed forms below are `omp simd` / `BLADE_OMP_SIMD_REDUCTION` rather
/// than "no pragma at all" wherever vectorization was already licensed.
///
/// A NUMERIC VALUE >= 2 DOES NOT BAKE `num_threads(n)`, deliberately, in v1.
/// Emission is unchanged from the default and the DEGREE of parallelism stays
/// the runtime's `OMP_NUM_THREADS`. The knob's v1 job is the binary
/// emit/don't-emit decision that runtime cannot make; baking a team size would
/// additionally freeze into the binary a number the deployment usually wants to
/// set per run, and would change Path B's chunk count -- which its determinism
/// contract is stated in terms of. `>= 2` is accepted (rather than rejected) so
/// a deployment can write the true thread count in one place and have both this
/// and `OMP_NUM_THREADS` read it.
///
/// `-fopenmp` STAYS IN THE BUILD FLAGS IN BOTH MODES (Build.compileCppWithExtra):
/// `omp simd` needs it, and it costs nothing in a program with no parallel
/// construct. A future refinement could pass `-fopenmp-simd` instead when this
/// returns false, which would additionally drop the libgomp link; that is a
/// Build.fs change and is not attempted here.
///
/// SET IT GLOBALLY. This is process-environment state, read per emission, so
/// `BLADE_OMP_THREADS=1` in the environment governs every compile that process
/// performs -- which is the intended usage (one setting per deployment box).
/// The omp test blocks pin it UNSET around their own scoped compiles so a
/// globally-serial box does not make them vacuous.
///
/// A FUNCTION, never a module-level `let`, for exactly the reason stated at
/// `fpReassocEnabled`: a module-level binding freezes the environment read at
/// first touch and would make a mid-process pin (a test's scoped guard)
/// silently ineffective. Every consultation re-reads.
///
/// Not a plain switch but a THREAD COUNT with off-words: `1` (one thread)
/// suppresses exactly as `0` / `off` / `false` do, while `on` / `true` are no
/// count at all and leave emission on. Trimmed and case-insensitive, like
/// Toolchain.parseSwitch. The predicate itself lives in Blade.Toolchain (so the
/// optimizer reads the same one); this is its re-export.
///
/// THE LENGTH CUTOFF (G430) answers here too: a binding whose loops are shorter
/// than `Knobs.ompMinLength` plain cells, and the serial arm of a loop whose
/// length is tested at run time, are emitted exactly as BLADE_OMP_THREADS=1
/// emits them -- one serial form, for every reason a team is not opened. A site
/// that asks about the BUILD (may any team run in this program?) reads
/// `Blade.Toolchain.ompThreadEmissionEnabled`.
let private ompShortReason () : string option =
    let scope = (emission ()).Scope
    match scope.SerialArm with
    | Some _ as why -> why
    | None ->
        let cutoff = Blade.Knobs.ompMinLengthValue ()
        if cutoff <= 0L then None
        else
        match scope.LoopLength with
        | None -> None
        | Some l ->
            match l.Length.Force() with
            | Blade.LoopLength.Cells cells when cells < float cutoff -> Some (Blade.LoopLength.shortReason cells cutoff)
            | _ -> None

let ompThreadEmissionEnabled () : bool =
    Blade.Toolchain.ompThreadEmissionEnabled () && (ompShortReason ()).IsNone

/// Run `f` as the emission of one binding whose value is `value`.
let internal withLoopLength (deferred: IRId -> IRExpr option) (value: IRExpr) (f: unit -> 'a) : 'a =
    let scope = (emission ()).Scope
    let saved = scope.LoopLength
    scope.LoopLength <-
        Some { Length = System.Lazy<Blade.LoopLength.Length>(fun () -> Blade.LoopLength.estimate resolveCallable deferred value)
               Deferred = deferred }
    try f () finally scope.LoopLength <- saved

/// Render `f` as the serial arm of a run-time length test.
let internal inSerialArm (f: unit -> 'a) : 'a =
    let scope = (emission ()).Scope
    let saved = scope.SerialArm
    scope.SerialArm <- Some "chosen at run time, when the loop is under the cutoff (BLADE_OMP_MIN_LENGTH / --omp-min-length)"
    try f () finally scope.SerialArm <- saved

/// Why one thread region of `trips` iterations of `bodies` is too short for a
/// team, for a region that is not its binding's whole work (a licence on an
/// inner level opens one per outer pass; a recursion's time loop opens one).
let internal regionShort (trips: float) (bodies: IRExpr list) : string option =
    let cutoff = Blade.Knobs.ompMinLengthValue ()
    match (emission ()).Scope.LoopLength with
    | Some l when cutoff > 0L ->
        (match Blade.LoopLength.perIteration Set.empty resolveCallable l.Deferred bodies with
         | Some (cells, _) when cells * trips < float cutoff -> Some (Blade.LoopLength.shortReason (cells * trips) cutoff)
         | _ -> None)
    | _ -> None

/// The trip count from which a loop whose length only the run knows is worth a
/// team: `bodies` is the work of one iteration (the kernel, then a fold's
/// combine). None when the test has no place: the cutoff is off, the loop is
/// already serial, its length is known here, or an iteration is not priced.
let internal runTimeCutoff (bodies: IRExpr list) : int64 option =
    let cutoff = Blade.Knobs.ompMinLengthValue ()
    match (emission ()).Scope.LoopLength with
    | Some l when cutoff > 0L && ompThreadEmissionEnabled () ->
        (match l.Length.Force() with
         | Blade.LoopLength.Cells _ -> None
         | _ ->
             Blade.LoopLength.perIteration Set.empty resolveCallable l.Deferred bodies
             |> Option.map (fun (cells, _) -> int64 (ceil (float cutoff / cells))))
    | _ -> None

/// The same question as a C++ test over the trip count `trips` (an expression),
/// for a kernel that may also work through the rows it receives: `rowCells`
/// gives each of those parameters its cell count. The license's region may be an
/// inner level, whose binding's length says nothing about one region, so a
/// length known here does not answer it when `wholeBinding` is false.
let internal runTimeLengthTest (wholeBinding: bool) (trips: string) (rowCells: Map<IRId, string>) (bodies: IRExpr list) : string option =
    let cutoff = Blade.Knobs.ompMinLengthValue ()
    match (emission ()).Scope.LoopLength with
    | Some l when cutoff > 0L && ompThreadEmissionEnabled () ->
        (match l.Length.Force() with
         | Blade.LoopLength.Cells _ when wholeBinding -> None
         | _ ->
             Blade.LoopLength.perIteration (rowCells |> Map.toSeq |> Seq.map fst |> Set.ofSeq) resolveCallable l.Deferred bodies
             |> Option.map (fun (cells, rows) ->
                 if rows.IsEmpty then $"{trips} >= {int64 (ceil (float cutoff / cells))}UL"
                 else
                     let number (x: float) = x.ToString("0.0###", System.Globalization.CultureInfo.InvariantCulture)
                     let perRow = rows |> Map.toList |> List.map (fun (p, c) -> $" + {number c} * (double)({rowCells[p]})") |> String.concat ""
                     $"(double)({trips}) * ({number cells}{perRow}) >= {cutoff}.0"))
    | _ -> None

/// Work of a non-rectangular traversal. `rowTotals` gives the SUM of each
/// parameter's row lengths, so empty and uneven rows need no average or division.
/// Metadata only: evaluating this expression must never evaluate a kernel.
let internal iterationWork (trips: string) (rowTotals: Map<IRId, string>) (bodies: IRExpr list) : string option =
    match (emission ()).Scope.LoopLength with
    | Some l ->
        Blade.LoopLength.perIteration (rowTotals |> Map.toSeq |> Seq.map fst |> Set.ofSeq) resolveCallable l.Deferred bodies
        |> Option.map (fun (cells, rows) ->
            let number (x: float) = x.ToString("0.0###", System.Globalization.CultureInfo.InvariantCulture)
            let terms = rows |> Map.toList |> List.map (fun (p, c) -> $"{number c} * (double)({rowTotals[p]})")
            $"{number cells} * (double)({trips})" :: terms |> String.concat " + ")
    | None -> None

let internal workLengthTest (work: string) : string option =
    let cutoff = Blade.Knobs.ompMinLengthValue ()
    if cutoff > 0L && ompThreadEmissionEnabled () then Some $"({work}) >= {cutoff}.0"
    else None

/// The reason string every site hands to the emitted-C++ marker when this knob
/// is what suppressed a thread construct. ONE spelling, so a census over
/// generated code (`grep "[omp]"`) finds every declined site with one pattern
/// and can tell a knob decline from a licence decline.
let ompThreadsSuppressedReason () : string =
    match (if Blade.Toolchain.ompThreadEmissionEnabled () then ompShortReason () else None) with
    | Some why -> why
    | None ->
    sprintf "BLADE_OMP_THREADS=%s -- this build emits no thread-level OpenMP (the omp licence in source is unchanged; omp simd is unaffected)"
        (Blade.Knobs.raw Blade.Knobs.ompThreads)

/// The same marker as a BLOCK comment, for the INTRINSIC emitters (gram /
/// matmul / the materialize*Form family), whose lines can be SPACE-JOINED into
/// a single-line IIFE at expression positions -- where a `//` comment would
/// swallow the rest of the statement. Same argument as the `dispatchMarkerTag`
/// block comments at those sites.
let ompThreadsSuppressedBlockMarker () : string =
    $"/* [omp] thread pragma suppressed: {(ompThreadsSuppressedReason ())} */"

/// The census phrase for "this kernel asked for `omp` and got serial code",
/// shared by BOTH comment forms so they cannot drift. `ompSuppressedMarker`
/// (the `//` line form, used by the loop-nest emitters) and
/// `ompSuppressedBlockMarker` (the `/* */` form below) are the only two
/// spellings, which is what lets one `grep "[omp] requested but emitted
/// serial"` enumerate every declined site.
///
/// Defined HERE, far above `ompSuppressedMarker`, only because F# is
/// order-dependent and the earliest consumer -- `renderReduceExpr`, an
/// expression-position emitter -- sits above that function.
let ompSuppressedPhrase (reason: string) : string =
    // The census phrase is also the decision record: every declined `omp`
    // passes through here exactly when its marker is emitted.
    recordCodegenDecision "omp" "" (Blade.Effects.Declined reason) [ "[omp] requested but emitted serial" ]
    $"[omp] requested but emitted serial: {reason}"

/// Record an emitted OpenMP construct for `blade plan` (rule `omp`, applied):
/// its spelling (the macro, first line) and where it sits.
let recordOmpConstruct (subject: string) (construct: string) (where: string) : unit =
    let c = (construct.Split('\n')[0]).Trim()
    if c <> "" then recordCodegenDecision "omp" subject Blade.Effects.Applied [ c; where ]

/// A native intrinsic's OUTPUT-ROW loop (gram / matmul / gram_apply without a BLAS
/// route) under its thread construct: BLADE_OMP_PARALLEL_FOR (`_DYNAMIC` for a
/// triangle, whose rows get shorter), or the block marker that says why there is
/// none -- recorded for `blade plan` either way. Rows are disjoint and every cell's
/// summation order is unchanged, so this needs no user licence.
///
/// It does need the length: a team opened for a 2 x 2 matrix costs far more than the
/// matrix. `trips` are the extents of the nest (rows, columns, the summed axis) as C++
/// expressions, half of the cells being visited for a triangle. The work is
/// `LoopLength.multiplyAddCells` plain cells for each multiply-add, and the cutoff is
/// every loop's (BLADE_OMP_MIN_LENGTH). Literal extents are decided here; others by a
/// test in the program, with the loop written twice, so the short arm calls nothing of
/// the thread library. Block comments only: the lines may be joined into one.
let intrinsicRowLoop (subject: string) (triangle: bool) (trips: string list) (loop: string list) : string list =
    let where = "output-row loop of the native intrinsic (disjoint rows, per-cell order unchanged)"
    let serial (why: string) =
        recordCodegenDecision "omp" subject (Blade.Effects.Declined why) [ where ]
        $"/* [omp] thread pragma suppressed: {why} */" :: loop
    if not (ompThreadEmissionEnabled ()) then serial (ompThreadsSuppressedReason ())
    else
    let macro = if triangle then "BLADE_OMP_PARALLEL_FOR_DYNAMIC" else "BLADE_OMP_PARALLEL_FOR"
    let cutoff = Blade.Knobs.ompMinLengthValue ()
    let perPass = Blade.LoopLength.multiplyAddCells * (if triangle then 0.5 else 1.0)
    let literal (t: string) =
        match System.Int64.TryParse(t, System.Globalization.NumberStyles.None, System.Globalization.CultureInfo.InvariantCulture) with
        | true, n -> Some (float n)
        | _ -> None
    let known = trips |> List.map literal
    if cutoff <= 0L then
        recordOmpConstruct subject macro where
        macro :: loop
    elif List.forall Option.isSome known then
        let cells = perPass * (known |> List.choose id |> List.fold (fun a n -> a * n) 1.0)
        if cells < float cutoff then serial (Blade.LoopLength.shortReason cells cutoff)
        else
            recordOmpConstruct subject macro where
            macro :: loop
    else
        let product = trips |> List.map (fun t -> $"(double)({t})") |> String.concat " * "
        let price = perPass.ToString("0.0###", System.Globalization.CultureInfo.InvariantCulture)
        let test = $"{price} * {product} >= {cutoff}.0"
        recordOmpConstruct subject macro $"{where}, where the run finds {Blade.LoopLength.spell (float cutoff)} plain cells or more (BLADE_OMP_MIN_LENGTH): {test}"
        [ $"if ({test}) {{ /* long enough for a thread team (BLADE_OMP_MIN_LENGTH) */" ]
        @ (macro :: loop |> List.map (fun l -> "    " + l))
        @ [ "} else {" ]
        @ (loop |> List.map (fun l -> "    " + l))
        @ [ "}" ]

/// The census marker as a BLOCK comment, for emitters whose output is a
/// SINGLE-LINE IIFE (`[&]() { ... }()`) at an expression position, where a `//`
/// comment would swallow the rest of the statement. Same argument as
/// `ompThreadsSuppressedBlockMarker` above; the trailing space is included so
/// callers can splice it directly after `[&]() { `.
///
/// Returns "" when the kernel never asked for `omp`, so a caller can prepend it
/// unconditionally.
let ompSuppressedBlockMarker (requested: bool) (reason: string) : string =
    if requested then $"/* {(ompSuppressedPhrase reason)} */ " else ""

/// `blade run --print <names>` / `BLADE_PRINT`: WHICH top-level bindings the
/// emitted program prints. `None` (unset, or empty) is the default and prints
/// every printable binding, which is what every corpus pin reads.
///
/// The CLI prints every top-level binding, so a program's own output can
/// dominate its cost -- a 4000 x 4000 map prints 231 MB before it does
/// anything else, which is why revision reuse's saved chunk reads were
/// invisible end to end (docs/plans/structural/04, 3.5 and the scale run).
/// Selecting the bindings is the honest fix: it changes WHAT THE PROGRAM
/// PRINTS, visibly and by request, rather than making printing lazy behind
/// the user's back.
///
/// Read per call like every other env gate (a harness pins it mid-process),
/// and read by BOTH lanes -- codegen's print pass and the interpreter's --
/// so a differential run compares like with like. Names are separated by
/// commas, spaces or semicolons. A name that is not a top-level binding at
/// all is a loud refusal (genPrintStatements); a name that IS one but never
/// prints (a deferred loop value, a streamed read) prints nothing, exactly
/// as it does without the flag.
let printSelection () : Set<string> option = Blade.PrintSelection.names ()

/// The emission state's `Unit.TilesUsed` (CppEmission, CodeGenState.fs).
let tilesUsedCell () : bool ref = (emission ()).Unit.TilesUsed

/// The emission state's `Unit.FoldLanesUsed` (CppEmission, CodeGenState.fs).
let foldLanesUsedCell () : bool ref = (emission ()).Unit.FoldLanesUsed
/// The emission state's `Unit.DenseUsed`.
let denseUsedCell () : bool ref = (emission ()).Unit.DenseUsed
/// The emission state's `Unit.FftUsed`.
let fftUsedCell () : bool ref = (emission ()).Unit.FftUsed

/// The emission state's `Unit.OrbitScatterUsed` (CppEmission, CodeGenState.fs).
let orbitScatterUsedCell () : bool ref = (emission ()).Unit.OrbitScatterUsed

/// The emission state's `Unit.PackedGemmUsed` (CppEmission, CodeGenState.fs).
let packedGemmUsedCell () : bool ref = (emission ()).Unit.PackedGemmUsed

/// The emission state's `Handoffs.HotRowPending` (CppEmission, CodeGenState.fs).
let hotRowPendingCell () : System.Collections.Generic.Dictionary<string, Blade.Optimize.HotRowPlan> = (emission ()).Handoffs.HotRowPending

/// The emission state's `Handoffs.CompactRowPending` (CppEmission, CodeGenState.fs).
let compactRowPendingCell () : System.Collections.Generic.Dictionary<string, Blade.Optimize.CompactRowPlan> = (emission ()).Handoffs.CompactRowPending

/// The probe emitted at the FIRST input read of a hoisted tile plan: every
/// input's need/done masks, the tile hit table, and the need of each unhit
/// tile's chunks. Emitted before the phase-1 read of that input (unindented).
let tileProbeLines (plan: TilePlan) : string list =
    let f = plan.Output
    let keys = plan.Keys |> List.map (fun k -> $"\"{k}\"") |> String.concat ", "
    let lo = plan.LeadBounds |> List.map (fun b -> $"{b}UL") |> String.concat ", "
    [ $"// revision reuse (docs/plans/structural/04): probe the tile store for {f} before its inputs are read,"
      $"// so a chunk only a stored tile depends on is not read for the compute phase"
      $"static const char* {f}__tkeys[{plan.Tiles}] = {{ {keys} }};"
      $"static const size_t {f}__tlo[{plan.Tiles + 1}] = {{ {lo} }};"
      $"bool {f}__hit[{plan.Tiles}];" ]
    @ (plan.Inputs |> List.collect (fun i ->
        [ $"bool {i.CppName}__need[{i.ChunkCount}]; bool {i.CppName}__done[{i.ChunkCount}];"
          $"for (size_t __c = 0; __c < {i.ChunkCount}UL; __c++) {{ {i.CppName}__need[__c] = false; {i.CppName}__done[__c] = false; }}" ]))
    @ [ $"for (size_t __tt = 0; __tt < {plan.Tiles}UL; __tt++) {{"
        $"    {f}__hit[__tt] = blade_tiles::probe({f}__tkeys[__tt], (std::uint64_t)({f}__tlo[__tt + 1] - {f}__tlo[__tt]) * {plan.Trailing}UL * sizeof({plan.ElemCpp}));" ]
    @ (plan.Inputs |> List.map (fun i ->
        $"    for (size_t __j = 0; __j < {i.TrailingGrid}UL; __j++) {i.CppName}__need[__tt * {i.TrailingGrid}UL + __j] = !{f}__hit[__tt];"))
    @ [ "}" ]

/// The tile run loop around the (outer-level-bounded) nest `loopCode`, then
/// the remainder reads and the verbose census. `ind` is the binding's indent.
let tileLoopLines (ind: string) (plan: TilePlan) (loopCode: string list) : string list =
    let f = plan.Output
    let keysDecl =
        if plan.Hoisted then []
        else
            let keys = plan.Keys |> List.map (fun k -> $"\"{k}\"") |> String.concat ", "
            let lo = plan.LeadBounds |> List.map (fun b -> $"{b}UL") |> String.concat ", "
            [ $"{ind}static const char* {f}__tkeys[{plan.Tiles}] = {{ {keys} }};"
              $"{ind}static const size_t {f}__tlo[{plan.Tiles + 1}] = {{ {lo} }};" ]
    // The hit branch. A load validates the whole entry (blade_tilecache.hpp:
    // header AND exact length) and a bad entry is a miss, so the
    // at-the-binding form simply computes the tile when its load fails. The
    // HOISTED form cannot: its probe decided which input chunks to read, and
    // a tile that passed the probe had its chunks skipped. Entries are only
    // ever published whole (private temp file + rename), so the one way here
    // is an entry REMOVED between the probe and the load (a concurrent
    // compile's eviction, a hand deletion) -- refused with that diagnosis.
    let hitHead, hitBody =
        if plan.Hoisted then
            $"{f}__hit[__tt]",
            [ $"{ind}        if (!blade_tiles::load({f}__tkeys[__tt], __tbase, __tbytes)) {{ blade_rt::panic(\"BL8005\", \"tile cache: a tile of '{f}' passed the probe but left the store before its load (a concurrent eviction?); its input chunks were never read, so this run cannot recompute it -- run again\", nullptr, 0); }}" ]
        else
            $"blade_tiles::load({f}__tkeys[__tt], __tbase, __tbytes)", []
    [ $"{ind}// revision reuse (docs/plans/structural/04): {f} is computed one leading-axis tile at a time;"
      $"{ind}// a tile whose key (task text + output geometry + the content identities of the chunks it reads)"
      $"{ind}// is in the tile store is loaded instead of recomputed. Values only: what prints is unchanged." ]
    @ keysDecl
    @ [ $"{ind}size_t {f}__computed = 0, {f}__loaded = 0;"
        $"{ind}for (size_t __tt = 0; __tt < {plan.Tiles}UL; __tt++) {{"
        $"{ind}    size_t __blade_mpi_lo_{f} = {f}__tlo[__tt];"
        $"{ind}    size_t __blade_mpi_hi_{f} = {f}__tlo[__tt + 1];"
        $"{ind}    {plan.ElemCpp}* __tbase = pool_base({f}.data) + __blade_mpi_lo_{f} * {plan.Trailing}UL;"
        $"{ind}    std::uint64_t __tbytes = (std::uint64_t)(__blade_mpi_hi_{f} - __blade_mpi_lo_{f}) * {plan.Trailing}UL * sizeof({plan.ElemCpp});"
        $"{ind}    if ({hitHead}) {{" ]
    @ hitBody
    @ [ $"{ind}        {f}__loaded++;"
        $"{ind}    }} else {{" ]
    @ (loopCode |> List.map (fun s -> "        " + s))
    @ [ $"{ind}        blade_tiles::store({f}__tkeys[__tt], __tbase, __tbytes);"
        $"{ind}        {f}__computed++;"
        $"{ind}    }}"
        $"{ind}}}" ]
    @ (if plan.Hoisted then
           plan.Inputs |> List.collect (fun i ->
               if i.Observed then
                   [ $"{ind}// the remainder of {i.CppName}: every chunk the compute phase did not need, for the consumers that read it whole (the print pass, a later binding)" ]
                   @ (i.Phase2 |> List.map (fun s -> ind + s))
               else
                   // Nothing reads this input but the tiled nest, so the
                   // chunks its hit tiles would have needed are never
                   // fetched: the buffers are released and the remainder
                   // read is not emitted at all.
                   [ $"{ind}// {i.CppName} has no reader but the tiled nest above, so its unneeded chunks are never read" ]
                   @ (i.Release |> List.map (fun s -> ind + s)))
       else [])
    @ [ $"{ind}if (blade_tiles::verbose()) {{"
        $"{ind}    std::fprintf(stderr, \"[tiles] {f}: computed %%zu/{plan.Tiles}, hit %%zu/{plan.Tiles}\\n\", {f}__computed, {f}__loaded);" ]
    @ (if plan.Hoisted then
           plan.Inputs |> List.map (fun i ->
               $"{ind}    std::fprintf(stderr, \"[chunks] {i.CppName}: read %%zu/{i.ChunkCount} (compute %%zu, remainder %%zu)\\n\", {i.CppName}__read1 + {i.CppName}__read2, {i.CppName}__read1, {i.CppName}__read2);")
       else [])
    @ [ $"{ind}}}" ]

/// The emission state's `Unit.LinalgUsed` (CppEmission, CodeGenState.fs).
let linalgUsedCell () : bool ref = (emission ()).Unit.LinalgUsed

/// The emission state's `Unit.CudaLinalgUsed` (CppEmission, CodeGenState.fs).
let cudaLinalgUsedCell () : bool ref = (emission ()).Unit.CudaLinalgUsed

/// The emission state's `Unit.LapackUsed` (CppEmission, CodeGenState.fs).
let lapackUsedCell () : bool ref = (emission ()).Unit.LapackUsed

/// The emission state's `Unit.OmpApiUsed` (CppEmission, CodeGenState.fs).
let ompApiUsedCell () : bool ref = (emission ()).Unit.OmpApiUsed

/// Optional refinement of split-timing: Some name starts the compute clock
/// immediately before that binding (everything earlier is "input allocation"),
/// isolating one final kernel's runtime from its input prep. None falls back to
/// "first compute binding starts the clock". Dependency-safe: bindings emit in
/// strict ID order, so everything the named binding reads is already emitted.
/// A setting (EmitModes.SplitTimingOnlyBinding).
let setSplitTimingOnlyBinding (name: string option) : unit =
    setEmitModes { emitModes () with SplitTimingOnlyBinding = name }

let splitTimingOnlyBinding () : string option =
    (emitModes ()).SplitTimingOnlyBinding


/// Query whether OpenMP test-mode instrumentation should be emitted.
let ompTestModeEnabled () : bool =
    (ompTestModeCell ()).Value

/// BLADE_WORKSPACE_CENSUS (round 4 wave 3 A4, PM06): COMPILE-TIME
/// instrumentation, read by the compiler only. `1`/`on` writes `#define
/// BLADE_WS_CENSUS 1` ahead of the includes (blade_pool then counts every pool
/// a thread allocates while a site is open) and brackets each threaded loop
/// nest's team with `blade_rr::ws_site_begin` / `ws_site_end`, so the C++ run
/// record (BLADE_RUN_RECORD) carries a `workspace` row per site. Unset/`0` =
/// no census code at all (the default emission). Read per call.
let workspaceCensusEnabled () : bool = Blade.Toolchain.envFlag Blade.Knobs.workspaceCensus false

/// Memcheck emission gate (BLADE_MEMCHECK=1): the generated program includes
/// blade_memcheck.hpp, whose static Report object brackets main() with
/// ASan-hook allocation accounting and prints one BLADE-MEMCHECK line on
/// stderr at exit; Build.fs switches to the Debug+ASan compile profile off
/// the same read. An environment read, not an AsyncLocal: the flag is a
/// per-process harness pin (like BLADE_MARCH/BLADE_FP_CONTRACT in Build.fs),
/// set by `blade run --memcheck` before codegen starts. Default
/// (unset/empty/"0") emits NOTHING -- default output stays byte-identical,
/// and the interpreter/REPL lanes never pay for it.
let memcheckEnabled () : bool = Blade.Toolchain.envFlag Blade.Knobs.memcheck false

/// CUDA emission gate. genCudaKernel[Simplicial] emits an `extern "C"` launch
/// call into the host .cpp plus a `__global__` kernel into a separate .cu, which
/// only links when the .cu is built alongside it -- true only in the dedicated
/// CUDA test phase. During ordinary (host-only) compilation the .cu is never
/// built, so a launch call would be an undefined-symbol link error; this flag
/// keeps the `cuda` clause inert (host fallback) outside that phase. Default OFF,
/// a setting (EmitModes.CudaEmit).
/// Enable/disable actual CUDA kernel emission (called by the CUDA test phase).
let setCudaEmitMode (on: bool) : unit =
    setEmitModes { emitModes () with CudaEmit = on }

/// Query whether CUDA kernels should actually be emitted (vs host fallback).
let cudaEmitModeEnabled () : bool =
    (emitModes ()).CudaEmit

/// MPI emission gate. When ON, `where mpi` kernels decompose across ranks (SPMD:
/// slab/flat-range local loop + MPI_Allgatherv), and the program gains
/// MPI_Init/Finalize + `#include <mpi.h>` (needs -lmsmpi, runs meaningfully only
/// under mpiexec). OFF during ordinary compilation, so the default suite never
/// needs an MPI toolchain. A setting (EmitModes.MpiEmit).
/// Enable/disable MPI decomposition emission (`blade run --mpi N`, MPI tests).
let setMpiEmitMode (on: bool) : unit =
    setEmitModes { emitModes () with MpiEmit = on }

/// Write every function of the program, the uncalled ones included. A test that
/// reads a function's TEXT asks for it: the assembler leaves out a definition
/// nothing in the unit names (CodeGen.settleCallables) -- the generic copy every
/// call left for its specialization, the lifted kernel every nest inlined.
/// Default OFF. A setting (EmitModes.KeepUncalled).
let setKeepUncalled (on: bool) : unit =
    setEmitModes { emitModes () with KeepUncalled = on }

let keepUncalledEnabled () : bool =
    (emitModes ()).KeepUncalled

/// Query whether MPI decomposition should actually be emitted (vs serial).
let mpiEmitModeEnabled () : bool =
    (emitModes ()).MpiEmit

/// The MPI datatype constant for an element type, or None when it has no direct
/// MPI datatype (bool, structs -- not MPI-eligible; Allgatherv needs a native
/// one). Complex uses the MPI-2.2 C complex datatypes: std::complex<T> is
/// layout-compatible with `T _Complex` (T[2]); verified byte-correct at -n
/// 1/2/4. No reduction-op support is assumed: every use site is pure data
/// movement (reductions are MPI-ineligible upfront).
let mpiDatatypeOf (et: ElemType) : string option =
    match et with
    | ETFloat64 -> Some "MPI_DOUBLE"
    | ETFloat32 -> Some "MPI_FLOAT"
    | ETInt64 -> Some "MPI_LONG_LONG"
    | ETInt32 -> Some "MPI_INT"
    | ETNat32 -> Some "MPI_UNSIGNED"
    | ETNat64 -> Some "MPI_UNSIGNED_LONG_LONG"
    | ETComplex128 -> Some "MPI_C_DOUBLE_COMPLEX"
    | ETComplex64 -> Some "MPI_C_FLOAT_COMPLEX"
    | _ -> None

/// Whether any callable in the module requested MPI decomposition. A PURE
/// module predicate (not an emission-time cell) because program assembly
/// computes includes and printCode BEFORE genModule runs. Lifted lambdas land
/// in module.Functions, so both kernel forms (lambda / top-level fn) are seen.
let moduleUsesMpi (modul: IRModule) : bool =
    modul.Functions |> List.exists (_.IsMpiParallel)

/// Whether any kernel is the MPI-outer/OpenMP-inner hybrid (`where mpi,
/// omp(...)`). Drives the thread-aware MPI init: hybrid ranks host an OMP
/// team, so main() must request MPI_THREAD_FUNNELED (only the main thread
/// makes MPI calls -- every Allgatherv is outside the omp region). Pure-mpi
/// modules keep plain MPI_Init byte-identically.
let moduleHybridMpiOmp (modul: IRModule) : bool =
    modul.Functions |> List.exists (fun f -> f.IsMpiParallel && f.IsOmpParallel)

/// The emission state's `Unit.MpiProgramOn` (CppEmission, CodeGenState.fs).
let internal mpiProgramOnCell () : bool ref = (emission ()).Unit.MpiProgramOn

let setMpiProgramOn (on: bool) : unit =
    (mpiProgramOnCell ()).Value <- on

let mpiProgramOn () : bool =
    (mpiProgramOnCell ()).Value


/// The emission state's `Channels.ExprSentinels` (CppEmission, CodeGenState.fs).
let exprSentinelsCell () : string list ref = (emission ()).Channels.ExprSentinels

// UNHANDLED IR NODES, as opposed to deliberate refusals.
//
// Every other message that reaches `exprError` / `codegenError` is a REFUSAL:
// codegen understood the construct and declined to render it, with a sentence
// saying what to write instead. Those are features, and their `#error`
// delivery is the contract `// REJECT-AT: codegen` probes are written against.
//
// A node arriving at a catch-all arm is a different animal: it means this
// position grew no arm for that shape, which is a hole in the back end, not a
// statement about the user's program. Delivering THAT as a C++ compile error
// naming `BLADE_CODEGEN_ERROR_UNSUPPORTED_IR_NODE_<X>` hands the user a g++
// diagnostic about an undeclared C++ identifier for a Blade-side gap -- no
// code, no file, no line, and nothing to search for.
//
// So the catch-alls ALSO record here, and the compile driver turns a non-empty
// channel into a coded, spanned Blade diagnostic (BL7001) and refuses BEFORE
// the C++ compiler is ever invoked. The `#error` half is kept as-is: the test
// harness drives codegen directly rather than through the driver, and the
// guard is what its codegen-stage verdict reads.
/// The emission state's `Channels.UnhandledNodes` (CppEmission, CodeGenState.fs).
let unhandledNodesCell () : (string * string) list ref = (emission ()).Channels.UnhandledNodes

/// Record that `nodeName` reached codegen with no arm in `position`, tagging it
/// with the declaration being emitted. Deduplicated: one loop nest can render
/// the same hole once per iteration of the emitter, and the user needs to be
/// told once.
let recordUnhandledIRNode (position: string) (nodeName: string) : unit =
    let cell = unhandledNodesCell ()
    let entry = ($"{nodeName} in {position}", (currentDeclCell ()).Value)
    if not (List.contains entry cell.Value) then
        cell.Value <- cell.Value @ [entry]

/// Drain the unhandled-node channel as ready-made diagnostics: BL7001
/// (backend limit), spanned at the enclosing declaration when Lowering
/// recorded one. Called by the compile driver after codegen.
let takeUnhandledIRNodeDiagnostics () : Blade.Diagnostics.Diagnostic list =
    let cell = unhandledNodesCell ()
    let entries = cell.Value
    cell.Value <- []
    entries |> List.map (fun (what, declName) ->
        let where = if declName = "" then "" else $" (while emitting '{shownDeclName declName}')"
        let way =
            // an array literal the lift could not give a statement of its own: a
            // name is always one (G631)
            if what.StartsWith("IRArrayLit ", System.StringComparison.Ordinal) then
                "an array literal needs a statement of its own here: bind it to a name \
                 first (`let a: <its type> = [...]`), and write the name where the \
                 literal stands -- in an `if` or `match` arm, bind each arm's literal \
                 before the branch."
            else
                "materializing the sub-expression with `|> compute` and binding it to \
                 a name often routes around the hole."
        Blade.Diagnostics.Codes.backendLimit (emittedDeclSpan declName)
            ($"code generation has no rule for {what}{where}")
        |> Blade.Diagnostics.withNote
            ("this is a gap in the C++ back end, not an error in your program -- \
              the construct typechecked and lowered. Please report it; meanwhile, " + way))

// DELIBERATE CODEGEN REFUSALS, surfaced as coded diagnostics.
//
// Every `#error` / `BLADE_CODEGEN_ERROR_` splice that reaches the generated
// C++ is a refusal codegen chose on purpose -- but delivering it THROUGH g++
// hands the user a preprocessor error (or an undeclared-identifier error)
// with no Blade file/line and no code to search for. So refusal sites ALSO
// record here, tagged with the declaration being emitted, and the compile
// driver turns a non-empty channel into BL7004 diagnostics and refuses
// before the C++ compiler runs -- the exact mechanism BL7001 uses for
// unhandled nodes, applied to the refusal class.
//
// The `#error` halves are kept as-is: the test harness drives codegen
// directly (never through the driver), and its `// REJECT-AT: codegen`
// verdict reads `cppCode.Contains "#error"`.
//
// GATING (see takeCodegenRefusalDiagnostics): a rendered-then-DISCARDED
// refusal line records here but never reaches the translation unit (the
// lazy-rendering trap documented at the row-write emitter). The driver
// therefore refuses only when the generated source actually carries a
// marker; otherwise the channel is drained and dropped, preserving the
// discarded-render behavior byte for byte.
/// The emission state's `Channels.CodegenRefusals` (CppEmission, CodeGenState.fs).
let codegenRefusalsCell () : (string * string) list ref = (emission ()).Channels.CodegenRefusals

let recordCodegenRefusal (msg: string) : unit =
    let cell = codegenRefusalsCell ()
    let entry = (msg, (currentDeclCell ()).Value)
    if not (List.contains entry cell.Value) then
        cell.Value <- cell.Value @ [entry]

/// Drain the refusal channel as BL7004 diagnostics, spanned at the enclosing
/// declaration. `cppCode` gates delivery: entries are returned only when the
/// generated source actually carries a refusal marker (a discarded render
/// records a message but splices nothing -- see the channel's note). The
/// channel is drained either way so state never leaks across compilations.
let takeCodegenRefusalDiagnostics (cppCode: string) : Blade.Diagnostics.Diagnostic list =
    let cell = codegenRefusalsCell ()
    let entries = cell.Value
    cell.Value <- []
    if entries.IsEmpty
       || not (cppCode.Contains "#error" || cppCode.Contains "BLADE_CODEGEN_ERROR_") then []
    else
        entries |> List.map (fun (msg, declName) ->
            let where = if declName = "" then "" else $" (while emitting '{shownDeclName declName}')"
            Blade.Diagnostics.Codes.backendRefusal (emittedDeclSpan declName)
                ($"{msg}{where}"))

// STREAMED VALUES NEVER REACH C++.
//
// A variable bound with `.stream` is never materialized: its binding emits a
// reader over the store (`A_zm`, `A_fillv`, ...) and NOTHING named `A`. The
// stream-eligible consumers -- the top-level fold (structural/07 D6), a
// group_by over a structural grouping, fiber-kernel method_for and the
// segment-run elementwise/stencil nests -- find it by name in
// ctx.StreamedArrays and read the store themselves. Every OTHER use needs the
// values as an array, and used to render the bare name, so g++ said "'A' was
// not declared in this scope" (a fold inside a kernel body inlined into
// main(), the same fold inside a named function's closure, a capture argument
// at a call site). ProviderReadSpec.Streamed has always promised a loud
// codegen error there instead; this is it.
//
// The renderers see only a name map, not the context. A lifted free function
// legitimately receives a capture parameter named `A`; that formal scope masks
// the binding's id/emitted name while rendering (`maskStreamedNames`, restored
// on Dispose -- bind it with `use`). Segment-window aliases are different:
// ordinary element peels use them directly, but arbitrary source-value access
// must retain this guard because a reused window is not the full source array.
//
// The refusal is DEFERRED: a render returns a sentinel identifier and queues
// the message, and `settleStreamedValueLeaks` turns it into a BL7004 refusal
// (plus the `#error` the corpus harness reads) only if that sentinel reached
// the translation unit. Renders that are made and then discarded -- a
// consumer that renders an operand before deciding it takes the streamed
// route -- therefore cost nothing, which is the lazy-rendering trap
// `exprError` cannot avoid.

/// The emission state's `Tables.StreamedBindings` (CppEmission, CodeGenState.fs).
let private streamedBindingsCell () = (emission ()).Tables.StreamedBindings
/// The emission state's `Scope.StreamedMask` (CppEmission, CodeGenState.fs).
let private streamedMaskCell () = (emission ()).Scope.StreamedMask
/// The emission state's `Channels.StreamedLeaks` (CppEmission, CodeGenState.fs).
let private streamedLeaksCell () = (emission ()).Channels.StreamedLeaks
/// The emission state's `Tables.DeferredUnstored` (CppEmission, CodeGenState.fs).
let private deferredUnstoredCell () = (emission ()).Tables.DeferredUnstored
/// The emission state's `Scope.DeferredMask` (CppEmission, CodeGenState.fs).
let private deferredMaskCell () = (emission ()).Scope.DeferredMask
/// The emission state's `Facts.RecReplayPlans` (CppEmission, CodeGenState.fs).
let recReplayPlansCell () = (emission ()).Facts.RecReplayPlans
/// The emission state's `Tables.RecReplayActive` (CppEmission, CodeGenState.fs).
let recReplayActiveCell () = (emission ()).Tables.RecReplayActive
/// The emission state's `Tables.LuCompanion` (CppEmission, CodeGenState.fs).
let private luCompanionCell () = (emission ()).Tables.LuCompanion
let noteLuCompanion (factorId: IRId) (cppName: string) : unit =
    let cell = luCompanionCell ()
    cell.Value <- Map.add factorId cppName cell.Value
let luCompanionOf (factorId: IRId) : string option =
    Map.tryFind factorId (luCompanionCell ()).Value

/// A `.stream` binding was emitted under C++ name `name`: from here on, a
/// render of that binding as a value is a leak unless a scope masks it.
let noteStreamedBinding (id: IRId) (name: string) : unit =
    let cell = streamedBindingsCell ()
    cell.Value <- Map.add id name cell.Value

/// The emitted name of a streamed binding, if `id` is one.
let streamedBindingName (id: IRId) : string option =
    Map.tryFind id (streamedBindingsCell ()).Value

/// Treat `names` as materialized until the returned handle is disposed: the
/// scope declares an array under that name (a lifted function's capture
/// parameter, a segment run's window alias).
let maskStreamedNames (names: string list) : System.IDisposable =
    let cell = streamedMaskCell ()
    let saved = cell.Value
    cell.Value <- Set.union saved (Set.ofList names)
    { new System.IDisposable with member _.Dispose () = cell.Value <- saved }

/// The sentinel to render instead of `resolved` when `id` is a streamed
/// binding that is not materialized in the current scope; None otherwise.
/// `resolved` must equal the binding's emitted name: a name map that sends
/// the id elsewhere (an alias) is already a materialized array.
let streamedValueSentinel (id: IRId) (resolved: string) : string option =
    match streamedBindingName id with
    | Some emitted when emitted = resolved && not (Set.contains emitted (streamedMaskCell ()).Value) ->
        let token =
            "BLADE_CODEGEN_ERROR_STREAMED_VALUE_"
            + System.String(emitted |> Seq.map (fun c -> if System.Char.IsLetterOrDigit c || c = '_' then c else '_') |> Array.ofSeq)
        let msg =
            $"'{emitted}' is bound with `.stream`, so it is never materialized -- no array named "
            + $"'{emitted}' exists, only a reader over its store -- and this use needs its values as an "
            + "array (a fold or read inside a kernel or function body, an index, an argument). A "
            + "streamed variable is read only by top-level consumers: fold it (`let t = reduce(x, (+))`), "
            + "group it by a structural grouping (`let g = group_by(x, segments(...))`), or map or "
            + "stencil it at top level, and use that result -- or bind it with `.read` to load it"
        let entry = (token, msg, (currentDeclCell ()).Value)
        let cell = streamedLeaksCell ()
        if not (List.contains entry cell.Value) then cell.Value <- cell.Value @ [entry]
        Some token
    | _ -> None

/// A binding was DEFERRED under C++ name `name` (only its comment is emitted).
let noteDeferredUnstored (id: IRId) (name: string) : unit =
    let cell = deferredUnstoredCell ()
    cell.Value <- Map.add id name cell.Value

/// A deferred binding was materialized (in any scope): it is no longer a leak.
let noteDeferredStored (id: IRId) : unit =
    let cell = deferredUnstoredCell ()
    if Map.containsKey id cell.Value then cell.Value <- Map.remove id cell.Value

/// Is this binding deferred and not materialized so far: a name with no array behind it?
let isDeferredUnstored (id: IRId) : bool = Map.containsKey id (deferredUnstoredCell ()).Value

/// The deferred value of a module binding a callable may capture (the marker table,
/// CppEmission.Tables.DeferredCaptureValues); None for anything else.
let deferredCaptureValue (id: IRId) : IRExpr option = Map.tryFind id (emission ()).Tables.DeferredCaptureValues.Value

/// Install the marker table of the program being emitted.
let setDeferredCaptureValues (m: Map<IRId, IRExpr>) : unit = (emission ()).Tables.DeferredCaptureValues.Value <- m

/// Is this capture a deferred-module-value MARKER (never a parameter)?
let isDeferredCaptureMarker (id: IRId) : bool = Map.containsKey id (emission ()).Tables.DeferredCaptureValues.Value

/// The read helpers of the program being emitted -> the binder each reads.
let readHelperMaps () : Map<IRId, IRExpr> = (emission ()).Tables.ReadHelperMaps.Value

/// Install the read-helper table (CodeGen.rewriteOneCellReads).
let setReadHelperMaps (m: Map<IRId, IRExpr>) : unit = (emission ()).Tables.ReadHelperMaps.Value <- m

/// The closures bound under a `std::function` type (BoundClosure).
let boundClosures () : BoundClosure list = (emission ()).Tables.BoundClosures |> List.ofSeq

/// Record one, where its definition is rendered.
let noteBoundClosure (c: BoundClosure) : unit = (emission ()).Tables.BoundClosures.Add c

/// The closure literals rendered so far (ClosureLiteral), and one more.
let closureLiterals () : ClosureLiteral list = (emission ()).Tables.ClosureLiterals |> List.ofSeq
let noteClosureLiteral (c: ClosureLiteral) : unit = (emission ()).Tables.ClosureLiterals.Add c |> ignore

/// Install the slot readers (CodeGen.installMemoSlotReaders).
let setMemoSlotReaders (rs: (string * string * string) list) : unit = (emission ()).Tables.MemoSlotReaders.Value <- rs

/// RUN-TIME LOOP VERSIONING ON THE SLOT FLAGS (the private memo, the review's
/// cost defect, item 3). A traversal cell's rendered body that calls read helpers
/// served by built slots has a HOT twin: the same text with each such call a call
/// of the helper's slot reader (no flag test, no fill). Returns (the C++ test that
/// every slot the body reads is filled, the hot body), or None when the body calls
/// no such helper. The twin is taken only where that test holds at run time, and
/// then each read is exactly what the helper would return: the slot holds the
/// map's cells (a filled slot is never refilled or written).
let memoHotBody (body: string) : (string * string) option =
    let hits =
        (emission ()).Tables.MemoSlotReaders.Value
        |> List.filter (fun (helper, _, _) ->
            System.Text.RegularExpressions.Regex.IsMatch(body, @"(?<![A-Za-z0-9_])" + System.Text.RegularExpressions.Regex.Escape helper + @"\("))
    if hits.IsEmpty then None
    else
        let hot =
            hits |> List.fold (fun (b: string) (helper, reader, _) ->
                System.Text.RegularExpressions.Regex.Replace(b, @"(?<![A-Za-z0-9_])" + System.Text.RegularExpressions.Regex.Escape helper + @"\(", reader + "(")) body
        let test = hits |> List.map (fun (_, _, t) -> t) |> List.distinct |> String.concat " && "
        Some (test, hot)

/// A traversal LOOP versioned on the slot flags: `emit lo hi body` writes the loop
/// over [lo, hi) with cell body `body`. When the body reads slot-served helpers
/// (memoHotBody): the first cell runs the body as written if a slot is not yet
/// filled (it fills the slots it reads, or fails exactly where the loop would);
/// then the remaining cells run the hot body if every slot is filled, else the
/// body as written. Only a run-time fact (the flags) selects the hot loop. The
/// cells run in the same order and each once; a licensed fold splits its first
/// cell off, an unlicensed one keeps its ascending chain. `hiName` is the loop's
/// upper bound, already declared; the lines declare `__rlo` in the caller's
/// block.
let memoVersionedLoop (ind: string) (hiName: string) (body: string) (emit: string -> string -> string -> string list) : string list option =
    match memoHotBody body with
    | None -> None
    | Some (test, hot) ->
        Some (
            [ $"{ind}size_t __rlo = 0;"
              $"{ind}if (BLADE_UNLIKELY(!({test})) && {hiName} > 0) {{" ]
            @ (emit "0" "1" body |> List.map (fun s -> ind + "    " + s))
            @ [ $"{ind}    __rlo = 1;"
                $"{ind}}}"
                $"{ind}if ({test}) {{" ]
            @ (emit "__rlo" hiName hot |> List.map (fun s -> ind + "    " + s))
            @ [ $"{ind}}} else {{" ]
            @ (emit "__rlo" hiName body |> List.map (fun s -> ind + "    " + s))
            @ [ $"{ind}}}" ])

/// Install the private memo's built slots of the program being emitted (by every
/// member of each alias class).
let setMemoSlots (m: Map<IRId, MemoSlot>) : unit = (emission ()).Tables.MemoSlots.Value <- m

/// Every built slot once (by its map), in map-id order.
let memoSlots () : MemoSlot list =
    (emission ()).Tables.MemoSlots.Value |> Map.toList |> List.map snd |> List.distinctBy _.Plan.MapId |> List.sortBy _.Plan.MapId

/// The slot that serves a private force of `id` inside the body of `callable`
/// (None at main's top level, for a callable the plan does not list, for a map
/// the lane does not build).
let memoSlotServing (id: IRId) (callable: IRId option) : MemoSlot option =
    match callable, Map.tryFind id (emission ()).Tables.MemoSlots.Value with
    | Some c, Some s when s.Served.Contains c -> Some s
    // an EAGER slot is filled at the map's binding, before anything after it in
    // program order can force the map: every force reads it (main's statements
    // and an unlisted callable through a copy, memoServedForce), except the
    // force inside its own fill
    | _, Some s when s.Eager && not ((emission ()).Tables.MemoFilling.Value.Contains s.Plan.MapId) -> Some s
    | _ -> None

/// Install the program's top-level storage facts from every module (the shared
/// proof, OptimizeStorage.storedArrayProof, in the module that binds each id).
let installTopLevelStored (modules: IRModule list) : unit =
    let owner = System.Collections.Generic.Dictionary<IRId, IRModule * IRBinding>()
    for m in modules do
        for b in m.Bindings do
            if not (owner.ContainsKey b.Id) then owner[b.Id] <- (m, b)
    let proofs = System.Collections.Generic.Dictionary<string, IRBinding -> Result<string * IRBinding list, string>>()
    let verdicts = System.Collections.Generic.Dictionary<IRId, bool>()
    (emission ()).Tables.CoIterationAgrees.Value <- Blade.OptimizeStorage.coIterationAgrees modules
    (emission ()).Tables.TopLevelStored.Value <-
        fun id ->
            match owner.TryGetValue id with
            | true, (m, b) ->
                let stored =
                    match verdicts.TryGetValue id with
                    | true, v -> v
                    | _ ->
                        let pf =
                            match proofs.TryGetValue m.Name with
                            | true, pf -> pf
                            | _ ->
                                let pf = Blade.OptimizeStorage.storedArrayProof m
                                proofs[m.Name] <- pf
                                pf
                        let v = Result.isOk (pf b)
                        verdicts[id] <- v
                        v
                Some (stored, b.Value)
            | _ -> None

/// The top-level storage fact of `id` (installTopLevelStored); None for a local.
let topLevelStored (id: IRId) : (bool * IRExpr) option = (emission ()).Tables.TopLevelStored.Value id

/// Are the arrays `info` walks together proved equal in length? (coIterationAgrees)
let coIterationAgrees (isParam: IRId -> bool) (info: ApplyInfo) : bool = (emission ()).Tables.CoIterationAgrees.Value isParam info

/// Is a slot's fill being emitted? (Its producer writes nothing and keeps
/// nothing: condition 4 of the plan, so a slot it reads is read in place.)
let memoFillActive () : bool = not (emission ()).Tables.MemoFilling.Value.IsEmpty

/// Run `f` while the eager fill of `slot` is being emitted.
let withMemoFilling (slot: MemoSlot) (f: unit -> 'T) : 'T =
    let cell = (emission ()).Tables.MemoFilling
    let saved = cell.Value
    cell.Value <- Set.add slot.Plan.MapId saved
    try f () finally cell.Value <- saved

/// The slot of `id`'s alias class, whoever forces it (the module-level force).
let memoSlotOf (id: IRId) : MemoSlot option = Map.tryFind id (emission ()).Tables.MemoSlots.Value

/// `body` (already indented for its depth: `ind` + 4 lazy, `ind` + 12 locked) run
/// once, the first time control reaches it: the slot's filled-flag guard. LAZY: a
/// plain flag test (every use is serial). LOCKED (fill mode locked): an acquire load, then the double-checked fill under
/// `#pragma omp critical(blade_memo_<id>)` and a release store -- a use inside
/// a team fills at most once, and a failing fill panics there (the runtime's
/// first-thread-wins panic). With thread emission off the critical section is
/// not written (no team can run).
///
/// In a LIBRARY the fill runs in whichever call reads the map first, so what it
/// allocates is taken off that call's account (blade_lib::Keep), and a locked
/// fill hands its failure over the end of the critical section, which no
/// exception may leave.
let memoGuarded (ind: string) (slot: MemoSlot) (body: string list) : string list =
    let f = slot.Flag
    let library = (libraryBuildCell ()).Value
    let keep = if library && not slot.Eager then [ $"{ind}    blade_lib::Keep __blade_keep;" ] else []
    let kept = if library && not slot.Eager then [ $"{ind}    __blade_keep.done();" ] else []
    let (guardOpen, guardClose, rethrow) =
        if library && slot.Locked then
            ([ $"{ind}            try {{" ], [ $"{ind}            }} catch (...) {{ __blade_fill.capture(); }}" ], [ $"{ind}    __blade_fill.rethrow();" ])
        else ([], [], [])
    // the slow path is an out-of-line lambda run once (BLADE_COLD_LAMBDA), so the
    // use is one flag test and one read and inlines into a traversal's cell
    if slot.Eager then
        // EAGER: run where it stands (the map's binding), once, unguarded
        [ $"{ind}{{" ] @ body @ [ $"{ind}}}" ]
    elif not slot.Locked then
        [ $"{ind}if (BLADE_UNLIKELY(!{f})) [&]() BLADE_COLD_LAMBDA {{" ] @ keep @ body @ kept @ [ $"{ind}    {f} = true;"; $"{ind}}}();" ]
    else
        [ $"{ind}if (BLADE_UNLIKELY(!{f}.load(std::memory_order_acquire))) [&]() BLADE_COLD_LAMBDA {{" ]
        @ (if rethrow.IsEmpty then [] else [ $"{ind}    blade_lib::TeamFailure __blade_fill;" ])
        // The BUILD's question, not this binding's (G430): a serial reader may run inside another binding's team.
        @ (if Blade.Toolchain.ompThreadEmissionEnabled () then [ $"{ind}    #pragma omp critical(blade_memo_{slot.Plan.MapId})" ] else [])
        @ [ $"{ind}    {{"
            $"{ind}        if (!{f}.load(std::memory_order_relaxed)) {{" ]
        @ guardOpen @ keep @ body @ kept
        @ [ $"{ind}            {f}.store(true, std::memory_order_release);" ]
        @ guardClose
        @ [ $"{ind}        }}"
            $"{ind}    }}" ]
        @ rethrow
        @ [ $"{ind}}}();" ]

/// Copy the stored dense array `src` (a C++ name) into the slot: the slot owns
/// its pool and its extents table, so nothing `src` shares (a borrowed extents
/// table, a scope's free, a later move) reaches it.
let memoStoreLines (ind: string) (slot: MemoSlot) (src: string) : string list =
    let t = $"typename promote<{slot.Elem}, {slot.Rank}>::type"
    let rows = denseAlloc slot.Elem slot.Rank slot.Ext
    [ $"{ind}for (size_t __blade_memo_r = 0; __blade_memo_r < {slot.Rank}; __blade_memo_r++) {slot.Ext}[__blade_memo_r] = {src}.extents[__blade_memo_r];"
      $"{ind}{slot.Slot} = {{ {rows}, {slot.Ext} }};"
      $"{ind}{{ const size_t __blade_memo_n = count_leaves<{t}, nullptr>({slot.Ext}); if (__blade_memo_n > 0) std::copy_n(pool_base({src}.data), __blade_memo_n, pool_base({slot.Slot}.data)); }}" ]

/// The file-scope declarations of a slot (ahead of every function).
let memoSlotDeclLines (slot: MemoSlot) : string list =
    let p = slot.Plan
    [ $"// private-memo v1 (decision 6): the slot of `{p.MapName}`, fill mode {Blade.OptimizePrivateMemo.fillModeName p.FillMode}, held to the end of main"
      (let rows = if slot.Compact then "nullptr" else denseNoRows slot.Rank in $"static {slot.CppType} {slot.Slot} = {{ {rows}, nullptr }};")
      $"static size_t {slot.Ext}[{slot.Rank}] = {{ 0 }};" ]
    @ (if slot.Eager then []
       elif slot.Locked then [ $"static std::atomic<bool> {slot.Flag}{{false}};" ]
       else [ $"static bool {slot.Flag} = false;" ])

/// The free of a filled slot at main's exit (L16: held to the end of main). An
/// eager slot has no flag: its pool is non-null once its binding ran.
let memoSlotFreeLines (ind: string) (slot: MemoSlot) : string list =
    let filled = if slot.Eager then $"{slot.Slot}.data != nullptr" elif slot.Locked then $"{slot.Flag}.load()" else slot.Flag
    if slot.Compact && slot.Free.Value = "" then []   // no fill was emitted: nothing to free
    else
    let free = if slot.Compact then $"{slot.Free.Value}({slot.Slot}.data, {slot.Slot}.extents)" else denseFree slot.Elem slot.Rank slot.Slot
    [ $"{ind}if ({filled}) {free};" ]

/// Treat `names` as declared until the handle is disposed: a lifted function
/// receives each capture as a parameter of that name.
let maskDeferredNames (names: string list) : System.IDisposable =
    let cell = deferredMaskCell ()
    let saved = cell.Value
    cell.Value <- Set.union saved (Set.ofList names)
    { new System.IDisposable with member _.Dispose () = cell.Value <- saved }

/// The sentinel to forward instead of `resolved` when capture `id` is a
/// deferred binding that nothing has stored and no scope declares; None
/// otherwise (gap G279: `function mk() = lambda(i: Int64) -> d(i)` over a
/// deferred module map `d` forwarded an undeclared `d`, a g++ rejection).
let deferredCaptureSentinel (id: IRId) (resolved: string) : string option =
    match Map.tryFind id (deferredUnstoredCell ()).Value with
    | Some emitted when emitted = resolved && not (Set.contains emitted (deferredMaskCell ()).Value) ->
        let token =
            "BLADE_CODEGEN_ERROR_DEFERRED_CAPTURE_"
            + System.String(emitted |> Seq.map (fun c -> if System.Char.IsLetterOrDigit c || c = '_' then c else '_') |> Array.ofSeq)
        let msg =
            $"'{emitted}' is a deferred map (a `let` of a map with no `|> compute`), so no array named '{emitted}' "
            + "is stored where this callable is formed, and the callable captures it: a closure value that "
            + "escapes, or is formed before anything forces the map, would have to evaluate it at each read "
            + $"inside the closure, which the C++ lane does not build (gap G279) -- bind `|> compute` first (`let {emitted} = ... |> compute`)"
        let entry = (token, msg, (currentDeclCell ()).Value)
        let cell = streamedLeaksCell ()
        if not (List.contains entry cell.Value) then cell.Value <- cell.Value @ [entry]
        Some token
    | _ -> None

/// A refusal that counts only if its sentinel reaches the translation unit: it
/// joins the queue settleStreamedValueLeaks settles, so a render that is made and
/// then discarded costs nothing (exprError refuses, and warns, at the render).
/// `token` is the identifier rendered in place, `BLADE_CODEGEN_ERROR_..`.
let deferredExprError (token: string) (msg: string) : string =
    let entry = (token, msg, (currentDeclCell ()).Value)
    let cell = streamedLeaksCell ()
    if not (List.contains entry cell.Value) then cell.Value <- cell.Value @ [entry]
    token

/// Settle the deferred leaks against the finished translation unit: each whose
/// sentinel actually appears becomes a BL7004 refusal (spanned at the
/// declaration that rendered it) and an `#error` appended to the unit.
/// Discarded renders are dropped. The queue is drained either way.
let settleStreamedValueLeaks (code: string) : string =
    let cell = streamedLeaksCell ()
    let pending = cell.Value
    cell.Value <- []
    let hits =
        pending |> List.filter (fun (token, _, _) ->
            System.Text.RegularExpressions.Regex.IsMatch(code, $@"\b{token}\b"))
    if hits.IsEmpty then code
    else
        let refusals = codegenRefusalsCell ()
        for (_, msg, decl) in hits do
            if not (List.contains (msg, decl) refusals.Value) then
                refusals.Value <- refusals.Value @ [(msg, decl)]
        let directives =
            hits
            |> List.map (fun (_, msg, _) -> "#error \"Blade codegen: " + msg.Replace("\"", "'") + "\"")
            |> List.distinct
        code + "\n" + (directives |> String.concat "\n") + "\n"

/// Record an expression-level warning and return a C++ expression that causes a compile error.
/// The identifier is the in-place marker; the companion `#error` directive is
/// appended to the translation unit by `genSelfContainedProgramFromIR` (an
/// expression position cannot host a preprocessor directive, which is why the
/// two halves are split).
let exprError (msg: string) : string =
    let cell = exprWarningsCell ()
    cell.Value <- cell.Value @ [msg]
    let sentinels = exprSentinelsCell ()
    if not (List.contains msg sentinels.Value) then
        sentinels.Value <- sentinels.Value @ [msg]
    // Refusal channel (BL7004): every sentinel becomes an `#error` in the
    // translation unit, so record it -- EXCEPT the unhandled-node catch-alls,
    // which have already recorded themselves on the BL7001 channel and would
    // otherwise be reported twice under two codes.
    if not (msg.StartsWith "unsupported IR node") then
        recordCodegenRefusal msg
    $"""BLADE_CODEGEN_ERROR_{(msg.Replace(" ", "_").Replace("'", "").Replace("(", "").Replace(")", "").Replace(",", "").Replace(":", "").Replace("\"", "").ToUpper())}"""

// Substitution map for contains-aware mask rendering.
//
// When a mask renderer hoists a contains-set build into its preamble, it
// registers each hoisted IRContains node here (keyed by object reference)
// alongside the C++ name of the precomputed set. As exprToCpp walks the
// predicate body to produce the C++ string for the count/fill loops'
// `if (...)` clauses, the IRContains arm consults this map first: a hit
// emits `<set>.count(<value>)`; a miss falls through to the original
// linear-scan IIFE.
//
// Reference equality (not structural) is essential: two structurally-equal
// IRContains nodes can appear at distinct positions (e.g. once where the
// build is hoistable, once where it isn't), and the map must distinguish
// them. Produced and consumed within a single rendering pass over the same
// IR tree, so references are stable. Linear search is fine: per-mask probe
// counts are small (typically 1-3).
type SubstMap = (IRExpr * string) list

let internal emptySubst : SubstMap = []

let internal trySubst (subst: SubstMap) (node: IRExpr) : string option =
    subst
    |> List.tryFind (fun (n, _) -> System.Object.ReferenceEquals(n, node))
    |> Option.map snd

/// Check if an expression is unit/void-typed (should not generate a value)
let isUnitExpr (expr: IRExpr) : bool =
    match expr with
    | IRLit IRLitUnit -> true
    | IRAssign _ -> true
    | IRForRange _ | IRBeginPoolScope _ | IRReleasePools _ -> true
    | _ -> false

/// A call of a function that returns nothing (`function wr(a: mut T^1, i) = {
/// a(i) = 1.0 }`): a statement, never a C++ value (`auto x = wr(a, i)` does not
/// compile).
let isUnitCall (expr: IRExpr) : bool =
    match expr with
    | IRApp (_, _, (IRTUnit | IRTScalar ETUnit)) -> true
    | _ -> false

/// isUnitExpr through a let CHAIN: `let t = [..]; out = t` is a statement
/// (gap G227: the lift pass binds an array literal assigned inside a kernel
/// block this way; rendered as a value it became `auto x = void`, BL9002).
// WALKER: spine -- follows a let chain to its tail; default isUnitExpr expr = the tail's own unit verdict, so no node is skipped
let rec isUnitValue (expr: IRExpr) : bool =
    // An `if` or `match` whose arms are all statements is a statement too:
    // rendered as a value, such an arm is a `void` operand.
    // WALKER: spine -- the arms of nested ifs and matches to their tails; default isUnitExpr / isUnitCall = the tail's own verdict
    let rec statementArm (e: IRExpr) =
        match e with
        | IRIf (_, a, b) -> statementArm a && statementArm b
        | IRLet (_, _, body) -> statementArm body
        | IRMatch (_, cases) -> not cases.IsEmpty && cases |> List.forall (fun c -> statementArm c.Body)
        | _ -> isUnitExpr e || isUnitCall e
    match expr with
    | IRLet (_, _, body) -> isUnitValue body
    | IRIf _ | IRMatch _ -> statementArm expr
    | _ -> isUnitExpr expr || isUnitCall expr

let emptyContext () = {
    VarNames = Map.empty
    ParamIds = Set.empty
    Indent = 0
    StaticDecls = []
    TupleChildren = Map.empty
    DeferredComputations = Map.empty
    DeferredAliasOf = Map.empty
    ObjectLoopBindings = Map.empty
    StageCompositions = Map.empty
    ProviderReads = Map.empty
    ProviderWrites = Map.empty
    StreamedArrays = Map.empty
    StreamTerminalModule = None
    PrivateSpoolRegion = None
    TopLevelProviderRead = None
    StructuralGroupings = Set.empty
    GridGroupings = Map.empty
    RandomInits = Map.empty
    CompoundInits = Map.empty
    SparseInits = Map.empty
    GroupedArrays = Map.empty
    MutableArrayLets = Set.empty
    TilePlans = Map.empty
    TileReads = Map.empty
    MemoCallable = None
    Warnings = ref []
}

let indent ctx = { ctx with Indent = ctx.Indent + 1 }
let indentStr ctx = String.replicate ctx.Indent "    "

/// Record a codegen warning and return a C++ #error directive.
/// This ensures the generated C++ will not compile silently. Also records on
/// the refusal channel so the compile driver reports it as BL7004 instead of
/// letting g++ deliver the raw `#error`.
let codegenError (ctx: CodeGenContext) (ind: string) (msg: string) : string list =
    ctx.Warnings.Value <- ctx.Warnings.Value @ [msg]
    recordCodegenRefusal msg
    [sprintf "%s#error \"Blade codegen: %s\"" ind (msg.Replace("\"", "'"))]

/// Direct-splice refusal for the sprintf-`#error` sites that have no ctx at
/// hand: record on the BL7004 channel and return the `#error` line, quoted
/// exactly as the site has always emitted it (msg goes inside the quotes
/// verbatim -- callers that historically carried a "Blade codegen: " prefix
/// pass it in msg).
let refusalErrorLine (ind: string) (msg: string) : string =
    recordCodegenRefusal msg
    sprintf "%s#error \"%s\"" ind (msg.Replace("\"", "'"))

/// C++ reserved words and built-in type names that cannot be used as identifiers
let cppReservedWords = Set.ofList [
    // Types that conflict with Blade names
    "double"; "float"; "int"; "long"; "short"; "char"; "bool"; "void"; "auto"
    "signed"; "unsigned"; "const"; "volatile"; "static"; "extern"; "register"
    // Keywords
    "class"; "struct"; "enum"; "union"; "namespace"; "template"; "typename"
    "virtual"; "override"; "final"; "public"; "private"; "protected"
    "new"; "delete"; "this"; "return"; "if"; "else"; "for"; "while"; "do"
    "switch"; "case"; "break"; "continue"; "goto"; "default"; "try"; "catch"; "throw"
    "sizeof"; "alignof"; "decltype"; "typedef"; "using"; "operator"
    "true"; "false"; "nullptr"; "inline"; "constexpr"; "mutable"
    // The rest of the C++17 keyword list and the alternative tokens (gap
    // G252: `let thread_local = 1.0` reached g++ verbatim), plus the C++20
    // keywords a newer -std would reserve.
    "alignas"; "asm"; "char16_t"; "char32_t"; "char8_t"; "const_cast"; "dynamic_cast"
    "explicit"; "export"; "friend"; "noexcept"; "reinterpret_cast"; "static_assert"
    "static_cast"; "thread_local"; "typeid"; "wchar_t"; "concept"; "requires"
    "consteval"; "constinit"; "co_await"; "co_return"; "co_yield"
    "and"; "and_eq"; "bitand"; "bitor"; "compl"; "not"; "not_eq"; "or"; "or_eq"; "xor"; "xor_eq"
]

/// The spelling rule alone: dots to `__`, reserved words `_`-suffixed.
let private baseCppName (name: string) : string =
    // A module member's IR name is qualified with dots (`units.SI.x`, see
    // Lowering.qualifyModuleNames). No Blade identifier contains a dot, but a
    // user name may SPELL `M__x` itself (gap G252) -- `installCppNameTable`
    // moves the dotted member then.
    if name.Contains '.' then name.Replace(".", "__")
    elif Set.contains name cppReservedWords then name + "_"
    else name

/// The C++ name of a binding: through the per-program rename table
/// (`installCppNameTable`) when its RAW IR spelling was moved there -- a
/// collision with another binding's spelling, a generated suffix, a reserved
/// spelling of the emitted translation unit -- else the spelling rule.
/// THE TABLE IS KEYED BY THE RAW SPELLING (gap G252): at module scope a raw
/// spelling is one binding (a dotted `Lib.a` is one module member; an
/// undotted name is one binding, BL2009; a reserved spelling moves every
/// binding of that spelling alike), while the MANGLED spelling is not
/// (`Lib.a` and a user `Lib__a` both mangle to `Lib__a`; keying by it moved
/// the importer's binding together with the import's reads, wave 9). The
/// binding that keeps its spelling is never a key and no emitted spelling is
/// one, so re-sanitizing an already emitted name is the identity.
let sanitizeCppName (name: string) : string =
    match Map.tryFind name (emission ()).Names.UserNameRenames.Value with Some t -> t | None -> baseCppName name

/// The suffixes the emitters append to a binding's C++ name (a census of the
/// `{name}_...` spellings in CodeGen*.fs and the provider emitters; a
/// digit run -- `{name}_{i}`, `{v}_extent_{k}`, `{v}_fb_p{pos}` -- is stripped
/// before the lookup). Every `__...` suffix is generated by convention.
let private generatedSuffixes =
    Set.ofList [
        "_"; "_F"; "_S"; "_T"; "_a"; "_anti"; "_b"; "_begin"; "_c"; "_cbuf"; "_cell"; "_cf"
        "_ch"; "_cidx"; "_cnt"; "_col"; "_cols"; "_comma"; "_compact"; "_count"; "_cs"
        "_cstrict"; "_d_"; "_d_out"; "_d_src"; "_dense"; "_densepool"; "_dev"; "_dhi"; "_dim"
        "_dimids"; "_dimlen_"; "_dlo"; "_dq"; "_dr"; "_dsp"; "_ec"; "_emptyb"; "_end"; "_ext"
        "_extent_"; "_extents"; "_fb_p"; "_fc"; "_fiber_ext"; "_fillv"; "_flat"; "_from"; "_fseg"
        "_g"; "_grid"; "_have"; "_hi"; "_i"; "_ib"; "_icb"; "_icfile"; "_icinl"; "_icoff"
        "_icpath"; "_idst"; "_idx"; "_in"; "_isrc"; "_j"; "_joff"; "_key"; "_keys"; "_l"; "_lc"
        "_len"; "_lens"; "_lim"; "_line"; "_lineno"; "_lo"; "_local"; "_log"; "_maskid"
        "_maskraw"; "_maskvec"; "_n"; "_ncid"; "_ncstat"; "_offsets"; "_os"; "_out"; "_p"
        "_pool"; "_pos"; "_q"; "_r"; "_row"; "_s"; "_sb"; "_sbc"; "_sbrow"; "_sbt"; "_start"
        "_strict"; "_symm"; "_t"; "_tc"; "_to"; "_total"; "_trail"; "_val"; "_valpool"; "_varid"
        "_vw"; "_w"; "_wbufv"; "_wc"; "_wdst"; "_whi"; "_wlo"; "_wr"; "_ws"; "_wsrc"; "_wst"
        "_wt"; "_x"; "_z"; "_za"; "_zg"; "_zm"; "_zt"
        // lane x3: two the census missed, both declared beside the user's bindings
        // (a join aggregate's `a_idx_extents`, a provider read's missing-value tally
        // `a_miss`); the loop-scoped provider locals (`_mq`, `_hs`, `_slo`, `_slen`)
        // and the replay sweep's `_v` shadow no binding their loops read
        "_idx_extents"; "_miss" ]

/// Could `suffix` (what follows a binding's name) be one codegen appends?
let private generatedNameSuffix (suffix: string) : bool =
    suffix.StartsWith "__"
    || generatedSuffixes.Contains (suffix.TrimEnd([| '0'; '1'; '2'; '3'; '4'; '5'; '6'; '7'; '8'; '9' |]))

/// GENERATED NAMES ARE THE BINDING'S NAME PLUS A SUFFIX: a top-level array
/// `a` brings `a_extents`, its print loop `a__first`, a compound `a_cidx`, a
/// provider read `a_flat` / `a_cbuf`, ... -- over a hundred such suffixes,
/// all in main's scope beside the user's own bindings. A user binding spelled
/// `a_extents` next to an array `a` therefore redeclared a generated name
/// (a g++ error at best). Rather than re-spell every generated name, the
/// USER name steps aside: a top-level binding spelled as another top-level
/// binding's name plus a GENERATED suffix (`generatedNameSuffix`) is emitted
/// with a trailing `_` (the reserved-word convention), lengthened until it
/// collides with nothing. `x` beside `x_mean` is not such a pair and emits
/// as before; programs without a pair emit byte for byte what they did.
/// The RAW spellings of the bindings at risk (`installCppNameTable` moves them).
let private generatedSuffixAtRisk (bindingNames: string list) : Set<string> =
    let names =
        bindingNames
        // `__` internals and `_(` tuple temps stay out; a SINGLE-underscore
        // user name (`_g`, `_a`) is an ordinary binding whose generated names
        // (`_g__win`, `_a_extents`) a user binding may spell too (round 4 wave
        // 9, lane A, A4, Codex 0219820a: `let _g__sga_n = 42` beside a grouping
        // `_g` redeclared the generated count)
        |> List.filter (fun n -> not (n.StartsWith "__") && not (n.StartsWith "_("))
        |> List.distinct
    let bases = names |> List.map baseCppName |> Set.ofList
    names |> List.filter (fun raw ->
        let n = baseCppName raw
        bases |> Set.exists (fun b -> b <> n && n.StartsWith (b + "_") && generatedNameSuffix (n.Substring b.Length)))
    |> Set.ofList

/// Identifiers the generated TU's own includes declare at GLOBAL scope. None
/// of them is a C++ keyword, so `cppReservedWords` does not catch them, but a
/// `using <name> = ...;` alias redeclares them just as fatally:
///
///     using time = int64_t;   // error: redeclared as different kind of entity
///
/// which is what a Zarr/NetCDF store with a dimension named `time` -- the
/// geoscience default -- used to emit. The list is the C standard library
/// (<cmath>/<cstdlib>/<cstdio>/<cstring>/<ctime>/<cctype>, all included or
/// pulled in transitively), the two `using std::` declarations the preamble
/// hoists into global scope, and the POSIX names MinGW and glibc leak from the
/// same headers. Blade's OWN runtime headers need no entries: everything they
/// declare lives in a namespace.
let cppLibraryGlobals = Set.ofList [
    // <cmath>, plus the non-standard Bessel/gamma names both MinGW and glibc declare
    "abs"; "acos"; "acosh"; "asin"; "asinh"; "atan"; "atan2"; "atanh"; "cbrt"
    "ceil"; "copysign"; "cos"; "cosh"; "drem"; "erf"; "erfc"; "exp"; "exp2"
    "expm1"; "fabs"; "fdim"; "floor"; "fma"; "fmax"; "fmin"; "fmod"; "frexp"
    "gamma"; "hypot"; "ilogb"; "j0"; "j1"; "jn"; "ldexp"; "lgamma"; "llrint"
    "llround"; "log"; "log10"; "log1p"; "log2"; "logb"; "lrint"; "lround"
    "modf"; "nan"; "nearbyint"; "nextafter"; "nexttoward"; "pow"; "remainder"
    "remquo"; "rint"; "round"; "scalbln"; "scalbn"; "significand"; "sin"
    "sinh"; "sqrt"; "tan"; "tanh"; "tgamma"; "trunc"; "y0"; "y1"; "yn"
    // <cstdlib>
    "abort"; "atexit"; "atof"; "atoi"; "atol"; "atoll"; "bsearch"; "calloc"
    "div"; "free"; "getenv"; "labs"; "ldiv"; "llabs"; "lldiv"; "malloc"
    "mblen"; "mbstowcs"; "mbtowc"; "qsort"; "rand"; "realloc"; "srand"
    "strtod"; "strtof"; "strtol"; "strtold"; "strtoll"; "strtoul"; "strtoull"
    "system"; "wcstombs"; "wctomb"
    // <cstdio>
    "clearerr"; "fclose"; "feof"; "ferror"; "fflush"; "fgetc"; "fgetpos"
    "fgets"; "fopen"; "fprintf"; "fputc"; "fputs"; "fread"; "freopen"
    "fscanf"; "fseek"; "fsetpos"; "ftell"; "fwrite"; "getc"; "getchar"
    "gets"; "perror"; "printf"; "putc"; "putchar"; "puts"; "remove"; "rename"
    "rewind"; "scanf"; "setbuf"; "setvbuf"; "snprintf"; "sprintf"; "sscanf"
    "tmpfile"; "tmpnam"; "ungetc"; "vfprintf"; "vprintf"; "vsprintf"
    // <cstring>
    "memchr"; "memcmp"; "memcpy"; "memmove"; "memset"; "strcat"; "strchr"
    "strcmp"; "strcoll"; "strcpy"; "strcspn"; "strerror"; "strlen"; "strncat"
    "strncmp"; "strncpy"; "strpbrk"; "strrchr"; "strspn"; "strstr"; "strtok"
    "strxfrm"
    // <ctime> -- reached transitively through <chrono> and pthread.h
    "asctime"; "clock"; "ctime"; "difftime"; "gmtime"; "localtime"; "mktime"
    "strftime"; "time"
    // <cctype>, <csignal>, <csetjmp>, <clocale>
    "isalnum"; "isalpha"; "isblank"; "iscntrl"; "isdigit"; "isgraph"
    "islower"; "isprint"; "ispunct"; "isspace"; "isupper"; "isxdigit"
    "tolower"; "toupper"; "longjmp"; "raise"; "setjmp"; "signal"
    "localeconv"; "setlocale"
    // Hoisted into global scope by the preamble's `using std::cout/endl;`
    "cout"; "endl"
    // POSIX names MinGW/glibc declare alongside the above
    "access"; "close"; "daylight"; "dup"; "environ"; "index"; "kill"; "link"
    "open"; "optarg"; "optind"; "pclose"; "pipe"; "popen"; "random"; "read"
    "recv"; "rindex"; "select"; "send"; "sleep"; "socket"; "srandom"; "stat"
    "timezone"; "times"; "tzname"; "unlink"; "wait"; "write"
]

/// The C++ name of a TYPE (a struct, a sum type, an alias, an index type's
/// `using`) by its identity. A type is declared at namespace scope, so its name
/// must miss the C++ keywords, the macros and everything the translation unit's
/// headers declare (`struct time`, `using time = int64_t;`):
/// `installCppNameTable` moves those and this reads its table. Every emission of
/// a type name, the definition and each reference, goes through here.
let typeCppName (identity: string) : string =
    let s = Blade.Types.TypeOrigins.cppName identity
    match Map.tryFind s (emission ()).Names.TypeRenames.Value with Some t -> t | None -> s

/// The C++ name of a sum type's CONSTRUCTOR: an enumerator, or a constructor
/// function / constant and its `<ctor>_T` payload struct, all at namespace scope.
/// An `IRParam` spelled like no constructor (an intrinsic, a name the emitter
/// minted) keeps its spelling.
let ctorCppName (identity: string) : string =
    let s = Blade.Types.TypeOrigins.cppName identity
    match Map.tryFind s (emission ()).Names.CtorRenames.Value with Some t -> t | None -> s

let addVarName id name ctx =
    { ctx with VarNames = Map.add id (sanitizeCppName name) ctx.VarNames }

/// THE RESERVED SPELLINGS OF THE EMITTED TRANSLATION UNIT (gap G252), generated
/// mechanically from the configured prelude by
/// tools/cpp-reserved-names/generate.sh into src/CppReservedNames.txt and
/// src/CppReservedNames.linux.txt (embedded resources, one per system; a name
/// either one reserves is reserved everywhere, so a program's C++ does not
/// depend on where it is emitted): the object-like and function-like macros (`g++ -dM -E`),
/// the functions of the global namespace and of every named namespace, the
/// global types / variables / templates, and nested_array_utilities, which the
/// runtime hoists with a using-directive (`g++ -fdump-lang-raw`). Read once per
/// process: it is data about the toolchain, not a gate.
let private cppReservedNameSets : Lazy<Map<string, System.Collections.Generic.HashSet<string>>> =
    lazy (
        let asm = System.Reflection.Assembly.GetExecutingAssembly()
        let sets = System.Collections.Generic.Dictionary<string, System.Collections.Generic.HashSet<string>>()
        for resource in [ "CppReservedNames.txt"; "CppReservedNames.linux.txt" ] do
          use s =
            match asm.GetManifestResourceStream resource with
            | null -> Blade.Failure.internalError "C++ names" $"the {resource} resource is missing from Blade.dll"
            | s -> s
          use r = new System.IO.StreamReader(s)
          let mutable cur : System.Collections.Generic.HashSet<string> | null = null
          let mutable atEnd = false
          while not atEnd do
            match r.ReadLine() with
            | null -> atEnd <- true
            | line ->
            let t = line.Trim()
            if t.StartsWith "[" && t.Contains "]" then
                let section = t.Substring(1, t.IndexOf ']' - 1)
                let set =
                    match sets.TryGetValue section with
                    | true, s -> s
                    | _ -> System.Collections.Generic.HashSet<string>(System.StringComparer.Ordinal)
                cur <- set
                sets[section] <- set
            elif t <> "" && not (t.StartsWith "#") then
                match cur with
                | null -> ()
                | cur -> for w in t.Split([| ' ' |], System.StringSplitOptions.RemoveEmptyEntries) do cur.Add w |> ignore
        sets |> Seq.map (fun kv -> kv.Key, kv.Value) |> Map.ofSeq)

let private reservedIn (section: string) (s: string) : bool =
    match Map.tryFind section (cppReservedNameSets.Force()) with
    | Some h -> h.Contains s
    | None -> false

/// Is `s` a name of nested_array_utilities, which the runtime hoists with a
/// using-directive? No value, callable, type or constructor of the program is
/// spelled so (valueSpellingReserved moves it), so in emitted C++ an
/// unqualified `s(` that is no member access calls the runtime's function.
let isHoistedRuntimeName (s: string) : bool = reservedIn "runtimeNamespaceNames" s

/// Names the emitter itself writes UNQUALIFIED into every scope it emits user
/// names into (the print pass's `cout << .. << endl`, the `^` operator's
/// `pow(..)`), and the prefixes of its runtime entry points and scaffolding
/// (`blade_member_init_i64`, `__blade_t0` of the timing scaffold).
let private emitterScopeNames = Set.ofList [ "cout"; "endl"; "pow" ]
let private emitterReservedPrefix (s: string) = Blade.CodeGenEmitterNames.emitterReservedPrefix s

/// Would a LOCAL VALUE (a parameter, a capture) spelled `s` meet a
/// declaration or a macro of the emitted TU? An object-like macro expands at
/// every use; a function-like one only before `(`, i.e. for a function-typed
/// value that is called.
let private valueSpellingReserved (functionValued: bool) (s: string) : bool =
    reservedIn "objectMacros" s
    || (functionValued && reservedIn "functionMacros" s)
    || reservedIn "globalValueNames" s || reservedIn "runtimeNamespaceNames" s
    // a namespace name (std, blade_rt): a declaration at namespace scope redeclares it
    || reservedIn "namespaceNames" s
    || emitterScopeNames.Contains s || emitterReservedPrefix s

/// Would a module BINDING spelled `s` meet one? Besides the value rule, for a
/// binding a callable may read (`namespaceScope`): the C library functions of
/// the global namespace. A binding is a local of main(), where it may shadow
/// them, until a file-scope function reads it; then its declaration stands at
/// namespace scope and redeclares the function (`double time;`, and on glibc
/// `double gamma;`: BL9002).
let private bindingSpellingReserved (functionValued: bool) (namespaceScope: bool) (s: string) : bool =
    valueSpellingReserved functionValued s
    || (namespaceScope && (reservedIn "globalFunctions" s || Set.contains s cppLibraryGlobals))

/// Would a name declared at NAMESPACE scope -- a user function, a type, a
/// constructor -- spelled `s` meet one? Besides the value rule: the
/// global functions ordinary lookup finds beside it (and `main`), and -- when
/// an argument may have a class type (`adl`) -- every named namespace's
/// functions, which argument-dependent lookup brings in: `apply(add, t)` over a
/// tuple `t` called std::apply (r = 3.0 for 30.0, gap G252).
let private callableSpellingReserved (adl: bool) (s: string) : bool =
    valueSpellingReserved true s
    || reservedIn "globalFunctions" s || Set.contains s cppLibraryGlobals || s = "main"
    || (adl && reservedIn "namespaceFunctions" s)

/// The C++ name of a struct FIELD. Member scope hides every namespace-scope
/// name, so only a keyword or a macro moves (`new`, `EOF`), by one `_`. The rule
/// sees one field at a time and a struct may declare `new_` beside `new`: a field
/// that is a reserved word plus underscores moves too, which keeps the map
/// injective.
let fieldCppName (field: string) : string =
    let taken (s: string) =
        Set.contains s cppReservedWords || reservedIn "objectMacros" s || reservedIn "functionMacros" s
    let rec lengthen (s: string) = if taken s then lengthen (s + "_") else s
    if taken field || taken (field.TrimEnd '_') then lengthen (field + "_") else field

/// `s`, lengthened with `_` past every spelling of the census.
let private lengthenPast (census: Set<string>) (s: string) : string =
    if not (census.Contains s) then s
    else
        let mutable r = s + "_"
        while census.Contains r do r <- r + "_"
        r

/// A name the emitter MINTS (a body local, a renamed parameter) that keeps its
/// spelling unless the program spells it too (gap G252: `let __v3 = 10.0` read
/// inside a function whose own local is `__v3` read 6.0 for 13.0).
let avoidUserSpelled (s: string) : string =
    lengthenPast (emission ()).Names.UserSpellingCensus.Value s

/// The C++ name of the body-local / temporary for IR id `id`: `__v<id>`, unless
/// the program spells that.
let localVarName (id: IRId) : string = avoidUserSpelled $"__v{id}"

/// THE HOLE OF A PREFIX FAMILY (borrow round, lane x3). Where the emitter forms
/// a name as a fixed PREFIX before a binding's emitted spelling `s` (the flat
/// sweep's pool pointer `__fp_<s>`, a CUDA device pointer `__blade_d_<s>`, a
/// range holder `__range<i>_<s>`, a transpose's loop variable `__t<s>_<d>`), the
/// same prefix also begins names the emitter mints WITHOUT a binding (`__fp_cells`,
/// `__blade_d_out`, `__range<i>_r<id>`, `__tup_<id>`): `taken` says which spellings
/// of the hole would meet one of those. The hole is `s` itself, unless its core
/// (`s` without trailing underscores) is taken: then `s_`. The map is injective
/// (two spellings with one core are escaped or kept together) and never yields a
/// taken spelling that ends in a letter or digit, so the family and the fixed names
/// are disjoint by construction; a program whose bindings take no such spelling
/// emits what it emitted before.
let prefixFamilyHole (taken: string -> bool) (s: string) : string =
    if taken (s.TrimEnd '_') then s + "_" else s

/// A `<$>` stage as the stages it applies, innermost first (lane x3). THE CLASS:
/// a stage is a callable (a lambda, a named function, an operator section), a
/// composition `f >> g` (f, then g), or a binding of a composition
/// (`let nd = neg >> dbl`, StageCompositions), nested to any depth. A kernel
/// slot takes a callable, which a composition value is not: the composition
/// is applied as its stages in order, the law `(f >> g) <$> c = g <$> (f <$> c)`.
/// A binding reached again through its own value (no let table builds one) is
/// kept whole.
let expandStage (ctx: CodeGenContext) (w: IRExpr) : IRExpr list =
    // WALKER: spine -- expands a <$> stage through compositions and StageCompositions bindings; default [w] = "one callable stage", safe because the kernel slot then resolves it as a callable (an unresolvable one is refused there)
    let rec go (seen: Set<IRId>) (w: IRExpr) =
        match w with
        | IRCompose (f, g) -> go seen f @ go seen g
        | IRVar (id, _) when not (seen.Contains id) ->
            (match Map.tryFind id ctx.StageCompositions with
             | Some c -> go (seen.Add id) c
             | None -> [ w ])
        | _ -> [ w ]
    go Set.empty w

/// The holder of an apply operand range's run-time bounds for the output spelled
/// `s`: `__range<i>_<s>` (CodeGenCuda.materializeApplyOperands), never a bare
/// range binding's holder `__range<i>_r<id>` or its bound names
/// `__range<i>_r<id>__rb_...` (CodeGenBinding): an output spelled `r<digits>`,
/// alone or before a `__` suffix, takes the escaped hole.
let rangeHolderName (i: int) (s: string) : string =
    let bareRangeWord (w: string) =
        w.Length > 1 && w[0] = 'r'
        && (let rest = w.Substring 1
            let digits = match rest.IndexOf "__" with -1 -> rest | k -> rest.Substring(0, k)
            digits <> "" && Seq.forall System.Char.IsDigit digits)
    $"__range{i}_{(prefixFamilyHole bareRangeWord s)}"

/// THE C++ NAME TABLE OF ONE PROGRAM (gap G252), installed per program assembly
/// (after `beginEmission`). It returns the module with its CALLABLES
/// renamed at IR level (Name only: SourceName, which frames and diagnostics
/// print, is kept; call sites resolve by id through VarNames, so the rename is
/// total), installs the RAW-keyed rename table of the BINDINGS
/// (`sanitizeCppName`), and the census of the program's spellings that the
/// emitter's minted names avoid (`avoidUserSpelled`, `localVarName`). A program
/// with no collision and no reserved spelling emits what it emitted before.
///   CALLABLES: a callable moves (`<name>_`, lengthened) when its spelling is
///   reserved (`callableSpellingReserved`), is a binding's spelling plus a
///   generated suffix (`a_extents` beside an array `a`), equals a binding's spelling (a
///   generated `walk__arrow1` beside `let walk__arrow1`), or equals another
///   callable's with a different id (a generated arrow instance / HM clone /
///   lifted lambda beside a user function of that name, a qualified `Lib.f`
///   beside `Lib__f`): the user-written one (Name = SourceName) keeps it.
///   TYPES and CONSTRUCTORS: named first, at namespace scope; a keyword, a
///   reserved spelling or an emitter name moves (`typeCppName`, `ctorCppName`).
///   Callables, bindings, parameters and captures then move off a type's name
///   (`let lat` beside `type lat`).
///   BINDINGS: the generated-suffix rule (`generatedSuffixAtRisk`); a reserved
///   spelling (`bindingSpellingReserved`); then, per emitted spelling shared by several bindings
///   (`Lib.a` and `Lib__a`; a keyword `auto` emitted `auto_` beside a user
///   `auto_`), the binding whose raw spelling IS the emitted one keeps it and
///   the others move.
///   PARAMETERS and CAPTURES: a reserved or keyword spelling moves at IR level
///   (they were emitted raw).
let installCppNameTable (modul: IRModule) : IRModule =
    let rec plainScalar (t: IRType) =
        match t with
        | Tagged inner -> plainScalar inner
        | IRTScalar (ETInt32 | ETInt64 | ETNat32 | ETNat64 | ETFloat32 | ETFloat64 | ETBool | ETUnit) | IRTNat _ | IRTUnit -> true
        | _ -> false
    let rec functionValued (t: IRType) =
        match t with
        | IRTUnitAnnotated (inner, _) -> functionValued inner
        | FuncElem _ -> true
        | _ -> false
    let bindingRaws =
        modul.Bindings |> List.map _.Name |> List.filter (fun n -> not (n.StartsWith "_(")) |> List.distinct
    let typeNames, ctorNames =
        let spelled = List.map Blade.Types.TypeOrigins.cppName >> List.distinct
        modul.Types
        |> List.map (function
            | IRTDStruct (n, _) | IRTDAlias (n, _) | IRTDIndexType (n, _) | IRTDEnumIdx (n, _, _) -> n
            | IRTDVariant (n, _) -> n)
        |> spelled,
        modul.Types
        |> List.collect (function IRTDVariant (_, vs) -> List.map fst vs | _ -> [])
        |> spelled
    let mutable census =
        seq {
            yield! typeNames
            yield! ctorNames
            for n in bindingRaws do yield n; yield baseCppName n
            for f in modul.Functions do
                yield f.Name; yield baseCppName f.Name
                for p in f.Params do yield p.Name; yield baseCppName p.Name
                for c in f.Captures do yield c.Name; yield baseCppName c.Name }
        |> Set.ofSeq
    // a fresh spelling is itself neither taken nor reserved (BLADE_RR_STR moved to
    // BLADE_RR_STR_ met another macro: the diff review, Codex 067cb140)
    // THE EMITTER'S OWN NAMES (lane x4, CodeGenEmitterNames): a spelling of the
    // program that is an OPEN emitter name moves like a reserved one (a user
    // `__fk` read inside the flat sweep read the sweep's index `__fk`). A word
    // the emitter puts in a binding-name hole (`__dc<v>_a`) is a spelling of this
    // program: a module binding, a function, a parameter or a capture (raw or
    // emitted, every module), or an internal `__` spelling -- the emitted name
    // of every body local (`__v<id>`), match variable and tuple temporary.
    let programWord (w: string) = census.Contains w || w.StartsWith "__"
    let emitterName (s: string) = Blade.CodeGenEmitterNames.isEmitterName programWord s
    let reservedAny (s: string) = Set.contains s cppReservedWords || callableSpellingReserved true s || emitterName s
    // A spelling under an emitter PREFIX (blade_x, __blade_t0) cannot leave it by
    // lengthening (the diff review, Codex 067cb140 round 4: an endless loop), so it
    // is moved under u_ first; the other reserved sets are finite.
    // Nor may a fresh spelling be the BASE of a program spelling plus a generated
    // suffix (`blade_a` moved to `u_blade_a_` brings `u_blade_a__extents`, which a
    // user binding may spell: the diff review, round 5, Codex 00f0ebe8). Each
    // lengthening outgrows a finite census, so the loop terminates.
    let suffixTaken (r: string) =
        census |> Set.exists (fun n -> n.StartsWith (r + "_") && generatedNameSuffix (n.Substring r.Length))
    // A member of an emitter family that ends in a word hole (`__af_<word>`, lane
    // x4) stays one under every lengthening: it too moves under u_, where no
    // emitter name begins. Past such members a spelling ending in `_` meets only
    // finite sets.
    let fresh (s: string) =
        let s = if emitterReservedPrefix s then "u_" + s else s
        let rec settle (s: string) =
            let mutable r = lengthenPast census (s + "_")
            while not (Blade.CodeGenEmitterNames.isWordTailMember r) && (reservedAny r || suffixTaken r) do
                r <- lengthenPast census (r + "_")
            if Blade.CodeGenEmitterNames.isWordTailMember r then settle ("u_" + s) else r
        let r = settle s
        census <- census.Add r
        r
    // TYPES and CONSTRUCTORS.
    let movedAtNamespaceScope (names: string list) =
        names
        |> List.choose (fun n -> if reservedAny n then Some (n, fresh n) else None)
        |> Map.ofList
    let typeRenames = movedAtNamespaceScope typeNames
    let ctorRenames = movedAtNamespaceScope ctorNames
    (emission ()).Names.TypeRenames.Value <- typeRenames
    (emission ()).Names.CtorRenames.Value <- ctorRenames
    let typeSpellings =
        let final (moved: Map<string, string>) = List.map (fun n -> moved |> Map.tryFind n |> Option.defaultValue n)
        Set.ofList (final typeRenames typeNames @ final ctorRenames ctorNames)
    // CALLABLES.
    let bindingSpellings = bindingRaws |> List.map baseCppName |> Set.ofList
    let keptOfGroup =
        modul.Functions
        |> List.groupBy (fun f -> baseCppName f.Name)
        |> List.choose (fun (_spelling, fs) ->
            match fs |> List.distinctBy _.Id with
            | [] | [_] -> None
            | many ->
                let keep = many |> List.sortBy (fun f -> (if f.Name = f.SourceName then 0 else 1), f.Id) |> List.head
                Some (many |> List.filter (fun f -> f.Id <> keep.Id) |> List.map _.Id))
        |> List.concat |> Set.ofList
    let callableNames = System.Collections.Generic.Dictionary<IRId, string>()
    for f in modul.Functions do
        if not (callableNames.ContainsKey f.Id) then
            let s = baseCppName f.Name
            let adl =
                (f.Params |> List.exists (fun p -> not (plainScalar p.Type)))
                || (f.Captures |> List.exists (fun c -> not (plainScalar c.Type)))
            // a callable spelled as a binding's name plus a GENERATED suffix: the
            // binding's generated name (an array `a` declares `a_extents` in main)
            // shadows the file-scope function at its calls (the wave-end review,
            // F5: `function a_extents(k: Int64)` beside `let a = [1.0, 2.0]`, BL9002)
            let besideGenerated =
                bindingSpellings |> Set.exists (fun b -> b <> s && s.StartsWith (b + "_") && generatedNameSuffix (s.Substring b.Length))
            if callableSpellingReserved adl s || emitterName s || typeSpellings.Contains s || bindingSpellings.Contains s || keptOfGroup.Contains f.Id || besideGenerated then
                callableNames[f.Id] <- fresh s
    // BINDINGS.
    // The bindings a callable names, in its body, the extents its types carry or
    // its captures, and what those bindings' own values name (a deferred map is
    // evaluated in the body that reads it): a superset of the bindings
    // CodeGen.computeModuleCaptureHoistIds declares at namespace scope, which is
    // decided only after this table is installed.
    let readByCallable =
        let namesOf (e: IRExpr) =
            e :: Blade.Optimize.embeddedExtentExprs e |> List.map collectVarRefsIR |> Set.unionMany
        let byId = modul.Bindings |> List.map (fun b -> b.Id, b) |> Map.ofList
        let rec close (seen: Set<IRId>) (frontier: Set<IRId>) =
            let next = Set.difference (frontier |> Set.filter byId.ContainsKey) seen
            if next.IsEmpty then seen
            else
                close (Set.union seen next)
                    (next |> Seq.collect (fun id -> Blade.Optimize.bindingPayload modul byId[id]) |> Seq.map namesOf |> Set.unionMany)
        lazy (
            modul.Functions
            |> List.map (fun f -> Set.union (namesOf f.Body) (f.Captures |> List.map _.Id |> Set.ofList))
            |> Set.unionMany
            |> close Set.empty)
    let mayStandAtNamespaceScope (b: IRBinding) =
        let s = baseCppName b.Name
        (reservedIn "globalFunctions" s || Set.contains s cppLibraryGlobals) && (readByCallable.Force ()).Contains b.Id
    let renames = System.Collections.Generic.Dictionary<string, string>(System.StringComparer.Ordinal)
    for raw in generatedSuffixAtRisk bindingRaws do renames[raw] <- fresh (baseCppName raw)
    for b in modul.Bindings do
        let s = baseCppName b.Name
        if not (b.Name.StartsWith "_(") && not (renames.ContainsKey b.Name)
           && (bindingSpellingReserved (functionValued b.Type) (mayStandAtNamespaceScope b) s || emitterName s || typeSpellings.Contains s) then
            renames[b.Name] <- fresh s
    let emitted (raw: string) = match renames.TryGetValue raw with | true, t -> t | _ -> baseCppName raw
    for (spelling, raws) in bindingRaws |> List.groupBy emitted do
        if raws.Length > 1 then
            let keep = match raws |> List.tryFind (fun r -> r = spelling) with Some r -> r | None -> List.min raws
            for r in raws do
                if r <> keep then renames[r] <- fresh spelling
    // PARAMETERS and CAPTURES (emitted raw): a keyword or reserved spelling moves.
    let rawSpellings =
        seq {
            yield! bindingRaws
            for f in modul.Functions do
                for p in f.Params do yield p.Name
                for c in f.Captures do yield c.Name }
        |> Set.ofSeq
    let valueMoves = System.Collections.Generic.Dictionary<string, string>(System.StringComparer.Ordinal)
    let localSpelling (functionValuedName: bool) (name: string) =
        if name.Contains '.' then name
        else
            let moved () =
                match valueMoves.TryGetValue name with
                | true, t -> Some t
                | _ ->
                    let t =
                        if valueSpellingReserved functionValuedName name || emitterName name || typeSpellings.Contains name then fresh name
                        else
                            // a keyword: its `_` spelling, unless the program spells that too
                            let b = baseCppName name
                            if rawSpellings.Contains b || reservedAny b then fresh b else b
                    valueMoves[name] <- t
                    Some t
            if Set.contains name cppReservedWords || valueSpellingReserved functionValuedName name || emitterName name || typeSpellings.Contains name then
                (moved ()).Value
            else name
    let mutable anyChanged = false
    let functions =
        modul.Functions |> List.map (fun f ->
            let name = match callableNames.TryGetValue f.Id with | true, n -> n | _ -> f.Name
            let ps = f.Params |> List.map (fun p -> let n = localSpelling (functionValued p.Type) p.Name in if n = p.Name then p else { p with Name = n })
            let cs = f.Captures |> List.map (fun c -> let n = localSpelling (functionValued c.Type) c.Name in if n = c.Name then c else { c with Name = n })
            let changed =
                name <> f.Name
                || List.exists2 (fun (a: IRParam) (b: IRParam) -> a.Name <> b.Name) ps f.Params
                || List.exists2 (fun (a: CaptureInfo) (b: CaptureInfo) -> a.Name <> b.Name) cs f.Captures
            if not changed then f
            else
                anyChanged <- true
                { f with Name = name; Params = ps; Captures = cs })
    (emission ()).Names.UserNameRenames.Value <- (renames |> Seq.map (fun kv -> kv.Key, kv.Value) |> Map.ofSeq)
    // The census of the program's FINAL spellings the minted names avoid. A
    // lowering temporary named `__v<id>` after its own id is the emitter's own
    // name, not a user spelling.
    let userSpellings =
        seq {
            for b in modul.Bindings do
                if b.Name <> $"__v{b.Id}" && not (b.Name.StartsWith "_(") then yield emitted b.Name
            for f in functions do
                yield baseCppName f.Name
                for p in f.Params do if p.Name <> $"__v{p.VarId}" then yield p.Name
                for c in f.Captures do if c.Name <> $"__v{c.Id}" then yield c.Name }
        |> Set.ofSeq
    (emission ()).Names.UserSpellingCensus.Value <- userSpellings
    if not anyChanged then modul else { modul with Functions = functions }


// Type Inference Helper (for code generation)

// Capture computation and match-case usage checks call IR.collectVarRefsIR,
// the canonical ExprShape-based collector.

/// Struct-fields registry for `IRFieldAccess` type resolution. Forwards to
/// IR.fs's AsyncLocal cache (the same registry the lift pass populates), so
/// both population points (liftInlineFormsModule, genModule) fill one cache
/// from the same module's Types.
let setCodegenStructFieldsCache (types: IRTypeDef list) = IR.setStructFieldsCache types

// CompoundIndexForm, classifyCompoundIndexTuple, synthSlotId* live in IR.fs
// beside the canonical typeOf; they resolve here via `open Blade.IR`.

/// Thin alias of the canonical derivation in IR.typeOf (shared with the lift
/// pass, so codegen and lift can't diverge on an expression's type). Kept
/// under this name to avoid churning ~90 call sites.
let inferExprType (expr: IRExpr) : IRType = IR.typeOf expr

// C++ Type Mapping

/// Install the program's text index aliases (Names.TextIndexAliases), from the
/// type declarations of every module.
let installTextIndexAliases (modules: IRModule list) : unit =
    (emission ()).Names.TextIndexAliases.Value <-
        modules
        |> List.collect (_.Types)
        |> List.choose (function
            | IRTDEnumIdx (name, _, values) when EnumValue.underlyingElemType values = ETString -> Some (Blade.Types.TypeOrigins.cppName name)
            | _ -> None)
        |> Set.ofList

/// Convert a primitive ElemType enum value to C++ type string.
/// Use this only when you have a raw `ElemType` value (e.g., from
/// promoteElemType). For array element types post-B2, use `elemTypeToCpp`
/// which takes the full IRType.
let primTypeToCpp = function
    | ETInt32 -> "int32_t"
    | ETInt64 -> "int64_t"
    | ETNat32 -> "uint32_t"
    | ETNat64 -> "uint64_t"
    | ETFloat32 -> "float"
    | ETFloat64 -> "double"
    | ETComplex64 -> "std::complex<float>"
    | ETComplex128 -> "std::complex<double>"
    | ETBool -> "bool"
    | ETUnit -> "void"
    | ETString -> "std::string"

/// Get rank (total dimensions) from array type
let arrayRank (arr: IRArrayType) =
    arr.IndexTypes |> List.sumBy (_.Rank)

// ---------------------------------------------------------------------------
// Array-SHAPE predicates: which C++ wrapper an array type is spelled as.
//
// Defined HERE, above the irTypeToCpp/elemTypeToCpp recursion group, because
// `cppArrayTypeStr` joins that group (it must call elemTypeToCpp) and every
// signature-rendering site inside it -- notably arrowSlotTypeForFuncSig, which
// renders std::function<> slots -- has to reach the SAME wrapper decision the
// declaration sites use. They were previously declared below the group, which
// forced arrowSlotTypeForFuncSig to hardcode `Array<T, N>` and silently
// disagree with the ragged/compound/sparse declaration wrappers.
// ---------------------------------------------------------------------------

/// Detect whether an IRArrayType is RAGGED -- any index in the ragged family
///   - __raggedidx           : a ragged literal's inner dimension
///   - __group_member        : a group_by result's inner dimension
///   - __raggedidx_opaque    : opaque RaggedIdx<_> (kernel param / sub-array)
/// All share the property that the array shape carries a per-row lengths
/// companion at codegen time.
let isRaggedArrayType (arrTy: IRArrayType) : bool =
    arrTy.IndexTypes |> List.exists (fun idx -> isRaggedFamilyKind idx.IxKind)

/// A rank-1 value whose single axis is a RAGGED-FAMILY inner dimension: a
/// peeled/indexed row of a ragged literal (__raggedidx*), a DepIdx-allocated
/// array (__depidx_inner), or a group_by result (__group_member). All three
/// share the same runtime row shape -- a pointer plus a per-row length --
/// and are represented as `RaggedRow<T>` when bound (`.len`, operator[]).
/// This is the ONE predicate for "does this rank-1 operand carry its length
/// inline as .len rather than via .extents", used consistently by the
/// sub-view binding emission, reduce (both forms), IRExtent, and print, so
/// the accessor never disagrees with the declared type.
let isRaggedRowType (arrTy: IRArrayType) : bool =
    arrTy.IndexTypes.Length = 1 && isRaggedRowKind (arrTy.IndexTypes[0].IxKind)


/// Detect whether an IRArrayType represents a DepIdx array -- outer Idx plus an
/// inner record whose Extent is a function of the outer iteration index
/// (the `__depidx_inner` tag on a non-first index). Once allocated it has the
/// same `_lens`/`_offsets`/row-pointer runtime layout as ragged, so iteration
/// predicates treat both as "has row-lengths companion" via `isRaggedArrayType
/// OR isDepIdxArrayType`; genArrayLiteral keeps a separate branch since lens
/// come from the formula, not literal structure.
let isDepIdxArrayType (arrTy: IRArrayType) : bool =
    arrTy.IndexTypes |> List.exists (fun idx ->
        idx.IxKind = IxKDepInner)

/// Detect whether an IRArrayType is a CompoundIdx<mask> array -- a masked
/// product space (formalism 4.5), tabulated at runtime, rendered as
/// `Compound<T, RANK>`, accessed by whole-tuple gather. Matches the
/// `__compoundidx` tag by EXACT equality, NOT a prefix test:
/// `__compoundidx_dynamic` is the unrelated group_by compound-key index and
/// must not be rendered as Compound<T,RANK>.
let isCompoundArrayType (arrTy: IRArrayType) : bool =
    arrTy.IndexTypes |> List.exists (fun idx ->
        idx.IxKind = IxKCompound)

/// Detect whether an IRArrayType is a SparseIdx<keys> array -- an explicit
/// valid-tuple enumeration (formalism 3.5) rendered as `Sparse<T, RANK>`,
/// accessed by whole-tuple hash lookup. Twin of isCompoundArrayType over the
/// sparse kind.
let isSparseArrayType (arrTy: IRArrayType) : bool =
    arrTy.IndexTypes |> List.exists (fun idx ->
        idx.IxKind = IxKSparse)

/// Does this array type DECLARE as `RaggedRow<T>` in C++? THE single predicate
/// for that spelling: `cppArrayTypeStr` (every declaration position, including
/// std::function<> slots via arrowSlotTypeForFuncSig) and the grouped/ragged
/// peel's row bindings both call it, so a peeled row's declared type can never
/// drift from the signature it is passed to. The peel sites used to inline
/// this test, which is exactly how they drifted.
///
/// KNOWN GAP -- deliberately NARROWER than `isRaggedRowType`: a rank-1
/// `IxKGroupMember` row (a peeled `group_by` row) is a ragged ROW at every
/// ACCESSOR site (`.len`, via isRaggedRowType in reduce/prodsum/IRExtent/print)
/// but still DECLARES as `Array<T,1>` here. Widening this to `isRaggedRowType`
/// is the correct end state, and it makes `method_for(grouped) <@> lambda(g)
/// -> f(g)` (unannotated param, ragged-annotated callee) compile -- but it
/// then breaks ABSTRACT-ARITY callees: a `function f(t: T^1)` is zonk-closed
/// to a deduced-rank `Array<T,1>` (IxKPlain), and HM monomorphization learns
/// only ELEMENT bindings (`unifyParamWithArg`'s ArrayElem arm, keyed by
/// infer-var id), so it can never adopt the argument's ragged SHAPE. Widening
/// therefore needs monomorphization to specialize on array shape -- a new
/// binding channel plus an IxKind component in `canonTypeKey`. The pins that
/// fail if it is widened alone: tests/corpus/sql-group-by/029 and
/// tests/corpus/functions/068.
let declaresAsRaggedRow (arrTy: IRArrayType) : bool =
    (isRaggedArrayType arrTy || isDepIdxArrayType arrTy)
    && arrTy.IndexTypes.Length = 1

/// The TRAIL argument of a compound or sparse wrapper with `trailing` trailing
/// axes, and the initializer of its extents: written for two or more only (one
/// axis's extent is the wrapper's stride).
let tabulatedTrailArg (trailing: int) : string = if trailing >= 2 then $", {trailing}" else ""
let tabulatedTrailInit (extents: string list) : string =
    if extents.Length >= 2 then ", {{ " + String.concat ", " extents + " }}" else ""
/// The extents initializer of a wrapper shaped as the wrapper `source` is.
let tabulatedTrailOf (source: string) (at: IRArrayType) : string =
    if at.IndexTypes.Length > 2 then $", {source}.trailing_extents" else ""

/// Is an array of this type one block of cells in row-major order, every length its axis's own? That is the array
/// that needs no table of row pointers (flatRows). Not a packed (symmetric, antisymmetric, orbit), ragged, keyed or
/// grouped one; the grid a per-group fold leaves is one, though its first axis is the groups'.
let isRowMajorDense (arr: IRArrayType) : bool =
    not (isCompoundArrayType arr || isSparseArrayType arr || isRaggedArrayType arr || isDepIdxArrayType arr || declaresAsRaggedRow arr)
    && arr.IndexTypes |> List.forall (fun ix -> ix.Symmetry = SymNone && ix.IxKind <> IxKGroupMember)

/// Convert an IRType in array-element position to a C++ type string.
/// Dispatches via active patterns:
///   - PrimElem / AnyPrimElem: render the primitive (with units erased).
///   - NamedElem: render the struct/sum's name. Codegen for nominal-typed
///     element arrays is still future work (the `promote<T, k>` template
///     handles them at the C++ level, but Blade-side support for
///     constructing/operating on them is incomplete).
///   - InferElem: codegen-time error. Should never reach here if typecheck
///     and zonking did their job.
///   - InvalidElem: hard error -- these types have no value-level meaning.
///   - PolyElem: not implemented; specialization should have replaced it.
///   - Other (FuncElem, ArrayElem, TupleElem): delegate to irTypeToCpp,
///     which already renders these correctly. Codegen for arrays-of-these
///     is future work but the type system stops blocking them.
let rec elemTypeToCpp (ty: IRType) : string =
    match ty with
    // Tagged element types must route through irTypeToCpp BEFORE the
    // AnyPrimElem catch, because AnyPrimElem extracts the inner primitive
    // (e.g., int64) which loses the typedef alias name. irTypeToCpp's
    // IRTIdxTagged arm renders IRefNamed as the alias unconditionally.
    | IRTIdxTagged _ -> irTypeToCpp ty
    | AnyPrimElem et -> primTypeToCpp et
    | NamedElem "String" -> "std::string"
    | NamedElem name -> typeCppName name
    | InferElem id ->
        let cell = exprWarningsCell ()
        cell.Value <- cell.Value @
            [$"elemTypeToCpp: unresolved type variable T?{id} in element position"]
        $"BLADE_UNRESOLVED_ELEM_TYPE_{id}"
    | PolyElem (_, var) ->
        let cell = exprWarningsCell ()
        cell.Value <- cell.Value @
            [$"elemTypeToCpp: PolyElem<{var}> in element position is not yet implemented"]
        "BLADE_NOT_IMPLEMENTED_POLY_ELEM"
    | InvalidElem ->
        let cell = exprWarningsCell ()
        cell.Value <- cell.Value @
            [$"elemTypeToCpp: invalid type in element position: {Blade.IRPrint.ppIRType ty}"]
        "BLADE_INVALID_ELEM_TYPE"
    | _ ->
        // FuncElem / ArrayElem / TupleElem / other: delegate to irTypeToCpp.
        irTypeToCpp ty

/// Convert IR type to C++ type string. Mutually recursive with
/// `elemTypeToCpp` because the array element type is itself an IRType.
and irTypeToCpp = function
    | IRTScalar et -> primTypeToCpp et
    | IRTTuple ts ->
        // Array-shaped elements render as the WRAPPER form (Array<T, N>),
        // not the raw promote<>::type pointer: a std::tuple is a value
        // boundary exactly like a function signature (which already uses
        // the wrapper via arrowSlotTypeForFuncSig), and the wrapper's
        // implicit conversion to the raw pointer means a raw-element tuple
        // silently DROPS extents when a wrapper flows in -- anything
        // downstream needing `.extents` (auto-print, loop bounds) then
        // breaks. arrowSlotTypeForFuncSig delegates non-array elements
        // back to irTypeToCpp, so scalar/nested-tuple elements render as
        // before.
        $"""std::tuple<{(ts |> List.map arrowSlotTypeForFuncSig |> String.concat ", ")}>"""
    | IRTUnit -> "void"
    | IRTLoop lt ->
        match lt.Kind with
        | LKMethod -> "BLADE_ERROR_METHOD_LOOP_TYPE"
        | LKObject -> "BLADE_ERROR_OBJECT_LOOP_TYPE"
    | IRTComputation t -> irTypeToCpp t  // Computation<T> erases to T at runtime
    | IRTPoly (base', _) -> 
        // After monomorphization, IRTPoly should not reach codegen.
        // If it does, fall back to the base type.
        irTypeToCpp base'
    | IRTNat _ -> "size_t"
    | IRTIdxTagged (inner, idxRef) ->
        // Parallel to IRTUnitAnnotated: tag is a typecheck-time invariant,
        // erased at codegen. For IRefNamed, render the typedef alias
        // unconditionally -- a `using <name> = ...;` is emitted alongside
        // the type declaration, so the alias is in scope. For IRefAnon
        // there's no alias to use; render the inner type directly.
        match idxRef with
        // Compound-inner halo window: the param is a POINTER into the
        // materialized compound index's contiguous rank_to_tuple table at the
        // center cell, so w(o) neighbor reads are param-local pointer
        // arithmetic -- valid inside lifted standalone kernel functions where
        // no nest-scope alias could reach. Currently rank-1 masks only (array size 1).
        | IRefNamed name when name.StartsWith("__halowin|c:") -> "const std::array<size_t, 1>*"
        // Internal ("__"-prefixed) tags -- e.g. a dense halo window -- are
        // compiler-synthesized and have no `using` alias, so they must
        // erase to the raw inner type rather than leaking the tag as a C++
        // type name. User aliases (no "__") render their emitted typedef.
        | IRefNamed name when name.StartsWith("__") -> irTypeToCpp inner
        // A position in 32 bits (`Nat32<I>`) is no `I`, which is 64 bits wide: its arithmetic wraps at 32 (G825).
        | IRefNamed _ when inner = IRTScalar ETInt32 -> irTypeToCpp inner
        | IRefNamed name ->
            (match inner with
             | IRTScalar (ETInt64 | ETInt32 | ETNat32 | ETNat64)
                 when Set.contains (Blade.Types.TypeOrigins.cppName name) (emission ()).Names.TextIndexAliases.Value ->
                 irTypeToCpp inner
             | _ -> typeCppName name)
        | IRefAnon _ -> irTypeToCpp inner
        // The `Base<_>` wildcard names no index type, so there is no `using`
        // alias to render -- erase to the inner type, same as IRefAnon.
        | IRefAny -> irTypeToCpp inner
    | IRTDist _ ->
        // Dist<r, tau> is erased at lowering (a Dist value lowers to the tuple
        // of its packed cumulant component arrays); reaching codegen means
        // the erasure was skipped.
        let cell = exprWarningsCell ()
        cell.Value <- cell.Value @ ["irTypeToCpp: IRTDist reached codegen -- Dist erasure was skipped at lowering"]
        "BLADE_ERROR_DIST_TYPE"
    | IRTNamed "String" -> "std::string"  // Blade String -> C++ std::string
    // Named types (structs, etc.) use their name directly -- a non-main
    // module's IDENTITY `A.P` through the one sanitizer (D11), `A__P`.
    | IRTNamed name -> typeCppName name
    | IRTInfer n ->
        let cell = exprWarningsCell ()
        cell.Value <- cell.Value @ [$"unresolved type variable _{n} reached codegen"]
        $"BLADE_UNRESOLVED_TYPE_{n}"
    | IRTUnitAnnotated (inner, _) -> irTypeToCpp inner  // Units erase at codegen
    | IRTGroupKeys _ -> "void*"  // GroupKeys is an opaque runtime structure
    | IRTArrow (slots, result, identity) ->
        // Three shapes possible:
        //   - all-SVal (incl. empty = nullary): std::function<RetType(Arg1, Arg2, ...)>,
        //     with array-typed slots rendered as the WRAPPER form (Array<T,N>) via
        //     arrowSlotTypeForFuncSig, matching genFuncDef's ArrayElem branch.
        //   - all-SIdx/SIdxVirt, non-empty: array-shaped arrow, renders as the raw
        //     `promote<elem, rank>::type` pointer -- what indexing an Array<T,N>/
        //     Ragged<T> via operator[] returns (`let row = arr(i)` needs this, not
        //     the wrapper, which is reserved for allocation sites and signatures).
        //   - mixed slot kinds: not yet expressible by language surface; sentinel.
        let isAllSVal = slots |> List.forall (_.IsSVal)
        let isAllStored = slots |> List.forall (_.IsSIdx)
        let isAllVirtual = slots |> List.forall (_.IsSIdxVirt)
        if isAllSVal then
            let paramTypes =
                slots |> List.map (function
                    | SVal t -> arrowSlotTypeForFuncSig t
                    | _ -> raise (Blade.Diagnostics.BladeDiagnosticException (Blade.Diagnostics.Codes.iceCodegen "unreachable -- guarded by isAllSVal")))
            let paramList = String.concat ", " paramTypes
            $"std::function<{(arrowSlotTypeForFuncSig result)}({paramList})>"
        elif (isAllStored || isAllVirtual) && not slots.IsEmpty then
            // Reconstruct an IRArrayType view for rendering
            let indexTypes =
                slots |> List.map (function
                    | SIdx i | SIdxVirt i -> i
                    | _ -> raise (Blade.Diagnostics.BladeDiagnosticException (Blade.Diagnostics.Codes.iceCodegen "unreachable")))
            let arr = {
                ElemType = result
                IndexTypes = indexTypes
                IsVirtual = isAllVirtual
                Identity = identity
            }
            if flatRows () && arrayRank arr >= 2 && isRowMajorDense arr then denseRowsType (elemTypeToCpp arr.ElemType) (arrayRank arr)
            else $"promote<{(elemTypeToCpp arr.ElemType)}, {arrayRank arr}>::type"
        else
            let cell = exprWarningsCell ()
            cell.Value <- cell.Value @ ["IRTArrow with mixed slot kinds reached codegen (no language construct produces these yet)"]
            "BLADE_UNSUPPORTED_ARROW_TYPE"

/// Render an array type as its C++ type string. Five cases:
///   * CompoundIdx<mask> -> `Compound<T, RANK>` (RANK = mask dimensionality).
///   * SparseIdx<keys>   -> `Sparse<T, RANK>` (RANK = key tuple arity).
///   * Rank-1 ragged/dep-idx -> `RaggedRow<T>` (a peeled-row slice; kernel-side
///     peeling of a 2D ragged's inner dim, never a source-level annotation --
///     rank-1 ragged at the source level is malformed, `__error_ragged_no_prior`).
///   * Rank >= 2 ragged/dep-idx -> `Ragged<T>` (full multi-row container).
///   * Otherwise -> `Array<T, N>`.
/// The rank-1 case matters because `Ragged<T>::operator[]` returns `RaggedRow<T>`,
/// not `T`: a lambda whose param IS a peeled row must declare the row type
/// directly so `g[0]` resolves to the element.
///
/// THE single wrapper chooser. Every site that spells an array type in a
/// DECLARATION position -- function params and returns, captures, and
/// std::function<> slots via arrowSlotTypeForFuncSig -- goes through here, so
/// a signature can never disagree with the peel/binding that feeds it. Lives
/// in this recursion group (rather than below it, where it used to) precisely
/// so arrowSlotTypeForFuncSig can reach it.
and cppArrayTypeStr (arr: IRArrayType) : string =
    if isCompoundArrayType arr then
        // Compound<T, RANK>: a masked product space. RANK is the mask's
        // dimensionality, carried on the compound index type's Rank (a generic
        // "dimensions spanned" -- a rank here, not a symmetric arity). Read off
        // the compound index type directly rather than via arrayRank so that a
        // future surrounding-dims form would not fold extra axes into RANK.
        let rank =
            arr.IndexTypes
            |> List.tryFind (fun idx -> idx.IxKind = IxKCompound)
            |> Option.map (_.Rank)
            |> Option.defaultValue (arrayRank arr)
        $"Compound<{(elemTypeToCpp arr.ElemType)}, {rank}{tabulatedTrailArg (arr.IndexTypes.Length - 1)}>"
    elif isSparseArrayType arr then
        // Sparse<T, RANK>: an explicit key enumeration. RANK is the key tuple
        // arity, carried on the sparse index type's Rank -- same read-off
        // discipline as the compound arm above.
        let rank =
            arr.IndexTypes
            |> List.tryFind (fun idx -> idx.IxKind = IxKSparse)
            |> Option.map (_.Rank)
            |> Option.defaultValue (arrayRank arr)
        $"Sparse<{(elemTypeToCpp arr.ElemType)}, {rank}{tabulatedTrailArg (arr.IndexTypes.Length - 1)}>"
    elif declaresAsRaggedRow arr then
        // Rank-1 peeled row: carries its length inline as `.len`. Shared with
        // the peel's row bindings via `declaresAsRaggedRow` (see its doc for
        // the IxKGroupMember gap).
        $"RaggedRow<{(elemTypeToCpp arr.ElemType)}>"
    elif isRaggedArrayType arr || isDepIdxArrayType arr then
        // Rank >= 2 ragged/dep-idx container. A grouped array
        // ([__group_outer; __group_member]) deliberately does NOT land here:
        // group_by materializes a row-pointer skeleton (`Array<T*, 1>`), not
        // a Ragged<T>, and that representation is unchanged.
        $"Ragged<{(elemTypeToCpp arr.ElemType)}>"
    elif isRowMajorDense arr then denseType (elemTypeToCpp arr.ElemType) (arrayRank arr)
    else
        $"Array<{(elemTypeToCpp arr.ElemType)}, {arrayRank arr}>"

/// Render a type for use inside a std::function<...> signature. Array types
/// render as the WRAPPER form to match function declarations at the call
/// boundary; everything else delegates to `irTypeToCpp`. Without this,
/// std::function<> templates would use the raw-pointer form
/// (`promote<T, N>::type`), mismatching genFuncDef's wrapper-form return type
/// and blocking `funcs[i] = arrayReturningFunc;` assignments.
///
/// Delegates to `cppArrayTypeStr` rather than hardcoding `Array<T, N>`: a
/// std::function<> slot is a DECLARATION position, and a
/// ragged/DepIdx/compound/sparse param must be spelled with the same wrapper
/// its function declaration uses or the assignment `std::function<...> f =
/// namedFn;` has no viable conversion. This previously hardcoded the dense
/// form, so passing a `function f(row: Array<T like RaggedIdx<_>>)` as a
/// kernel emitted `std::function<R(Array<T,1>)>` against a declared
/// `R f(RaggedRow<T>)` -- a g++ type mismatch at the forwarding call.
and arrowSlotTypeForFuncSig (ty: IRType) : string =
    match ty with
    | ArrayElem arr -> cppArrayTypeStr arr
    | _ -> irTypeToCpp ty

/// The array that leading subscripts leave of a stored one, as an expression: `rows` is what they select, `extents` the
/// lengths of the axes left.
let blockView (left: IRArrayType) (rows: string) (extents: string) : string =
    if flatRows () && arrayRank left >= 2 && isRowMajorDense left then
        $"nested_array_utilities::dense_view<{elemTypeToCpp left.ElemType}, {arrayRank left}>({rows}, {extents})"
    else $"{cppArrayTypeStr left}{{ {rows}, {extents} }}"
/// ... declared as `name`.
let blockDecl (left: IRArrayType) (name: string) (rows: string) (extents: string) : string =
    if flatRows () && arrayRank left >= 2 && isRowMajorDense left then $"auto {name} = {blockView left rows extents};"
    else $"{cppArrayTypeStr left} {name} = {{ {rows}, {extents} }};"

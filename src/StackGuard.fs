// THE STACK GUARD (TAILCALLS-OFF; the decisions round of 2026-11-30, K23 condition (b)).
//
// The compiler walks a program by recursion: one or more native frames per nesting level of the source
// (the parser's precedence ladder, the inference chain, lowering, the IR walkers, the C++ and LLVM
// generators, the static evaluator). Blade.exe is built with F# tail calls OFF (Blade.fsproj,
// <Tailcalls>false</Tailcalls>), so a hand-off that used to reuse its caller's frame now pushes one of its
// own. .NET cannot catch a stack overflow: the process dies with 0xC00000FD and a raw trace. So every
// recursive entry that walks USER-SIZED structure asks, at its head, whether a safe margin of stack is
// left (RuntimeHelpers.TryEnsureSufficientExecutionStack: the runtime's own question, a compare against
// the thread's stack limit, no allocation) and, when it is not, raises the coded diagnostic BL7006 at the
// innermost span the site knows, through the one exception every driver entry already turns into a
// normal diagnostic (Diagnostics.BladeDiagnosticException): the CLI verbs, `ide serve`, the REPL and the
// test harness's in-process compile. The REPL and `ide serve` survive it like any other rejected input.
//
// THE FLOOR, NOT THE CEILING: the compiler runs on a 256 MB stack (Runtime.largeStackBytes, the one place
// that number lives), so ordinary large programs never come near this guard; it is what stands between a
// pathological program and a dead process. The interpreter's twin is a run-time panic, BL8017, raised
// in Interp/Core.fs (a user's own unbounded recursion is the PROGRAM's stack, not the compiler's).
//
// RULES FOR NEW CODE (CLAUDE.md "Working on the compiler"):
//   - a recursion over user-sized structure (expressions, statements, declarations, arms, elements)
//     calls `StackGuard.check "<phase>" <span>` at its head: one line, noSpan when no span is at hand;
//   - a catch-all (`with _ ->`) around such a recursion swallows the guard's exception too: let it
//     through (`with ex when not (StackGuard.isTooDeep ex) -> ...`); an analysis that may abstain wraps
//     itself in `abstainWhenTooDeep` instead (Deduce does);
//   - grep TAILCALLS-OFF for every site whose stack use grows with user input.
//
// WHERE TO LOOK WHEN A RAW OVERFLOW COMES BACK. A walker only needs a guard if it spends MORE stack per
// level than the guarded phase that walked the same depth before it (the parser for most shapes; for a
// left-associative chain, which the parser builds by a loop, the first tree walker). The repeated block of
// the "Stack overflow." trace names it. Two kinds of recursion cannot carry a guard: the F#-generated
// structural Equals / CompareTo / GetHashCode of Expr, TypedExpr and IRExpr (the IL scan of the base build
// put them among the largest `tail.` users), and a catch-all that swallows BL7006 and walks on; both
// recurse per level of a deep tree.
module Blade.StackGuard

open System.Runtime.CompilerServices
open Blade.Ast
open Blade.Diagnostics

/// The diagnostic code of a compiler-side nesting overflow.
[<Literal>]
let Code = "BL7006"

/// The PROGRAM's twin (BL8017): the sentence the interpreter's panic and `blade run`'s report of a
/// compiled program's 0xC00000FD exit share.
[<Literal>]
let programOverflowMessage = "the program overflowed its stack: unbounded or very deep recursion"

/// The BL7006 diagnostic: `what` ("expression", "declaration list", ...) nests too deeply for the
/// compiler, in `phase`, at `span` (noSpan when the site knows none).
let diagnostic (what: string) (phase: string) (span: Span) : Diagnostic =
    mkError Code PhBackend span $"this {what} nests too deeply for the compiler ({phase})"
    |> withNote "help: bind an inner part to a name (`let t = ...`) and use the name, or split the chain into shorter steps"

// THE TRIP LEDGER: every guard trip that nobody has ANSWERED yet, by its number, with the thread it was
// raised on.
//
// MODULE-LEVEL MUTABLE STATE, against the style rule, because the property it serves is a property of the
// whole process: a BL7006 can be raised on one thread and swallowed there by a catch-all that answers a
// fallback fact (a default type, "nothing writes", "not found") -- there are about two hundred `with _ ->`
// in src -- and the compile then goes on with a fact nobody proved. A compile unit (`compileUnit`, at every
// driver entry and both back ends' entries) notes the trip number at its start and refuses with BL7006 at its
// end when the ledger still holds a trip raised after that. Process-wide, not per thread: the compiler has
// parallel sections, and a per-thread ledger would miss a trip on a worker.
//
// AN ANSWER REMOVES EXACTLY THE TRIPS IT ANSWERS: a listed abstention removes the trips raised on ITS OWN
// thread since ITS OWN start, nothing else. (The first form of this ledger compared two process-wide counts,
// trips against abstentions; an abstention landing in another compile's window, or a whole-unit abstention
// counting a neighbour's trip as its own, could then hide that neighbour's swallowed trip. A count cannot say
// WHICH trip was answered; an entry can.) So a compile running CONCURRENTLY in the same process (the corpus
// harness runs tests in parallel) may see a pathological neighbour's unanswered trip and refuse too -- a false
// refusal, never a false acceptance (fail closed). A trip that reaches a compile unit stays in the ledger: the
// unit reports it, and an enclosing unit must refuse too. Trips are rare (only programs at the edge of the
// stack make them); past 4,096 entries the ledger is cleared and the floor moves up, and a unit that started
// below the floor is refused, because the record that could clear it is gone.
//
// THE LISTED ABSTENTIONS (the only sites allowed to swallow a BL7006 and go on): `abstainWhenTooDeep`
// (Deduce's deduce* entries: an analysis that only ever adds facts answers "no claim"), and the LLVM lane's
// emitter declining a program too deep for it (EmitLlvm.tryEmitProgramNamed, through `abstainSince`: the C++
// lane then answers in a compile unit of its own). TypeCheckInfer.trialChecks lets BL7006 through rather than
// abstaining.
//
// INTERNAL FAILURES SHARE THE LEDGER (K17). An internal failure (`Failure.internalError`: the compiler
// contradicted itself, BL9001) is recorded here before it is raised, for the same reason as a trip: a
// catch-all that swallows it and takes a fallback would compile on a fact nobody proved. The same rules hold
// -- a compile unit refuses with a swallowed one, an escaping one propagates to the driver as before and stays
// in the ledger, and a concurrent unit in the same process may see a neighbour's unanswered entry and refuse
// too (fail closed). Each entry keeps its own diagnostic, so an answer can tell the two kinds apart: the
// stack-guard abstentions (`abstainWhenTooDeep`) answer trips only, `abstainOnInternal` answers internal
// failures only, and the LLVM lane's whole-unit `abstainSince` answers both (it declines, and the C++ lane
// answers in a compile unit of its own).
/// [0] the number of the last trip, [1] the floor (see above). An array, so Interlocked can take a cell's address.
let private ledgerCounts : int64[] = Array.zeroCreate 2
let private tripLedger = System.Collections.Concurrent.ConcurrentDictionary<int64, struct (int * Diagnostic)>()

/// Record `d` in the ledger (a trip, or an internal failure about to be raised: `Failure.internalError`).
let record (d: Diagnostic) : unit =
    let n = System.Threading.Interlocked.Increment(&ledgerCounts[0])
    if tripLedger.Count > 4096 then
        System.Threading.Interlocked.Exchange(&ledgerCounts[1], n) |> ignore
        tripLedger.Clear()
    tripLedger[n] <- struct (System.Environment.CurrentManagedThreadId, d)

/// Raise BL7006, recorded in the ledger. Out of line, so a guarded site stays one call and one branch.
[<MethodImpl(MethodImplOptions.NoInlining)>]
let trip (what: string) (phase: string) (span: Span) : unit =
    let d = diagnostic what phase span
    record d
    raise (BladeDiagnosticException d)

/// The ledger's position at the start of a compile unit or of an abstaining analysis: the number of the last
/// trip raised so far.
[<Struct>]
type Mark = { Trips: int64 }

let mark () : Mark = { Trips = System.Threading.Interlocked.Read(&ledgerCounts[0]) }

/// Answer (remove from the ledger) the entries raised on THIS thread since `m` whose diagnostic `which` admits.
let private answerOwnSince (m: Mark) (which: Diagnostic -> bool) : unit =
    let me = System.Environment.CurrentManagedThreadId
    for KeyValue (n, struct (thread, d)) in tripLedger do
        if n > m.Trips && thread = me && which d then tripLedger.TryRemove n |> ignore

/// Is `d` a trip of this guard?
let private isTrip (d: Diagnostic) = d.Code = Code

/// Is `d` an internal failure (the one reader, `Codes.kindOf`)?
let private isInternalDiagnostic (d: Diagnostic) = Codes.kindOf d = InternalFailure

/// A trip since `m` that nobody answered: the diagnostic of the first such trip, else None. A mark below the
/// floor answers a span-less BL7006: its records were cleared.
let swallowedSince (m: Mark) : Diagnostic option =
    if m.Trips < System.Threading.Interlocked.Read(&ledgerCounts[1]) then
        Some (diagnostic "program" "a guarded phase" noSpan)
    else
        let mutable first = System.Int64.MaxValue
        let mutable found = None
        for KeyValue (n, struct (_, d)) in tripLedger do
            if n > m.Trips && n < first then
                first <- n
                found <- Some d
        found

/// Is `ex` the guard's own exception? For a catch-all around a guarded recursion, which must let it
/// through: `with ex when not (StackGuard.isTooDeep ex) -> ...`.
let isTooDeep (ex: exn) : bool =
    match ex with
    | BladeDiagnosticException d -> d.Code = Code
    | _ -> false

/// For an ANALYSIS that may abstain (a deduction that only ever adds facts): run `f`, and answer
/// `fallback ()` -- its abstention -- when a guarded recursion inside it ran out of stack, instead of
/// refusing a program the analysis was never required to understand. The abstention gives up everything
/// `f` did, so it answers every trip this thread raised inside `f`.
let abstainWhenTooDeep (f: unit -> 'T) (fallback: unit -> 'T) : 'T =
    let m = mark ()
    try f () with ex when isTooDeep ex -> answerOwnSince m isTrip; fallback ()

/// Is `ex` an internal failure (BL9xxx, `Codes.kindOf`)? With `isTooDeep`, what a catch-all must let
/// through: `with ex when not (Failure.mustSurface ex) -> ...`.
let isInternal (ex: exn) : bool =
    match ex with
    | BladeDiagnosticException d -> isInternalDiagnostic d
    | _ -> false

/// For a PROBE that may legitimately abstain when its callee fails internally (the model is
/// `abstainWhenTooDeep`): run `f`, and answer `fallback d` when an internal failure `d` escapes it. The
/// abstention gives up everything `f` did, so it answers every internal failure this thread raised inside
/// `f`. EVERY USE IS A LISTED ABSTENTION: say at the site why the fallback is correct whatever the callee's
/// contradiction was (the K17 report lists them).
let abstainOnInternal (f: unit -> 'T) (fallback: Diagnostic -> 'T) : 'T =
    let m = mark ()
    try f ()
    with BladeDiagnosticException d when isInternalDiagnostic d ->
        answerOwnSince m isInternalDiagnostic
        fallback d

/// A listed abstention that gives up a whole unit of work started at `m` (the LLVM lane's emitter
/// declining): the trips and internal failures this thread raised since `m` are answered now. One raised
/// on another thread stays, and the enclosing compile unit refuses.
let abstainSince (m: Mark) : unit = answerOwnSince m (fun _ -> true)

/// ONE COMPILE UNIT (a driver entry, a back end's entry): run `f`; a BL7006 raised out of it, or one raised
/// inside it and swallowed by a catch-all that is not a listed abstention, is answered by `onTooDeep d`
/// instead of `f`'s result (see the ledger note above). So is an internal failure swallowed inside it; one
/// that ESCAPES `f` propagates unchanged to the caller's driver arm, as every exception did before K17.
let compileUnit (f: unit -> 'r) (onTooDeep: Diagnostic -> 'r) : 'r =
    let m = mark ()
    let r =
        try Ok (f ())
        with BladeDiagnosticException d when d.Code = Code -> Error d
    match r with
    | Error d -> onTooDeep d
    | Ok v ->
        match swallowedSince m with
        | Some d -> onTooDeep d
        | None -> v

/// Run `f` at a DECLARATION: a BL7006 raised inside it with no span (the IR-side guards know none) is re-raised
/// at `span`, the declaration being processed (`IR.declSpanOf` its binding). The per-declaration loops of the
/// back ends and the optimizer driver call it; a trip with a span keeps its own.
let inline at (span: Span) ([<InlineIfLambda>] f: unit -> 'T) : 'T =
    try f ()
    with BladeDiagnosticException d when d.Code = Code && d.Span.StartLine = 0 && span.StartLine > 0 ->
        raise (BladeDiagnosticException { d with Span = span })
/// `at` whose span is computed only when a span-less BL7006 arrives (a whole-module stage, which names its
/// best candidate declaration then: IR.deepestDeclarationSpan).
let atWith (span: unit -> Span) (f: unit -> 'T) : 'T =
    try f ()
    with BladeDiagnosticException d when d.Code = Code && d.Span.StartLine = 0 ->
        let s = span ()
        raise (BladeDiagnosticException (if s.StartLine > 0 then { d with Span = s } else d))
/// Is a safe margin of stack left on this thread?
let inline sufficient () : bool = RuntimeHelpers.TryEnsureSufficientExecutionStack()

/// The guard at the head of a recursion over a nested EXPRESSION.
let inline check (phase: string) (span: Span) : unit =
    if not (RuntimeHelpers.TryEnsureSufficientExecutionStack()) then trip "expression" phase span

/// `check` whose span is BUILT only when the guard trips (a site whose span would otherwise cost an
/// allocation per call, such as the parser's head-token span).
let inline checkWith (phase: string) ([<InlineIfLambda>] span: unit -> Span) : unit =
    if not (RuntimeHelpers.TryEnsureSufficientExecutionStack()) then trip "expression" phase (span ())

/// The guard at the head of a recursion over something else (`what`: "declaration list",
/// "statement list", "match", ...).
let inline checkWhat (what: string) (phase: string) (span: Span) : unit =
    if not (RuntimeHelpers.TryEnsureSufficientExecutionStack()) then trip what phase span

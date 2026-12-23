// IDE side-channels for the type checker (AsyncLocal, reset at the top of
// every typeCheck call): BL4010 pin suggestions, the WarningLog/DeducedFacts
// re-exports of TypeEnv's channels, and per-function deduction results for
// `ide check --json`. Plus the small tuple-arity helpers that historically
// sat beside them at the top of TypeCheck.fs.
module Blade.TypeCheckIde

open Blade.Ast
open Blade.IR
open Blade.IRLoopStructure
open Blade.IRStorage
open Blade.IRLift
open Blade.IRMono
open Blade.IRPrint
open Blade.IRValidate
open Blade.Types
open Blade.TypedAst
open Blade.Unify
open Blade.TypeEnv
open Blade.Zonk

/// IDE side-channel for stage-3/4 confirm-and-pin suggestions (BL4010): the
/// structured twin of the plain-string warning the CLI prints. Each entry is
/// (message, kernel span) so editor tooling can render a ghost annotation at
/// the kernel and offer the one-click pin. Reset at the top of typeCheck,
/// recorded at buildApplyInfo's suggestion site. AsyncLocal, like IdePartial
/// (defined near typeCheck below); lives at the file head because its writer
/// (buildApplyInfo) precedes typeCheck in the compilation order.
module PinSuggestions =
    let internal slot = new System.Threading.AsyncLocal<(string * Span) list | null>()
    let reset () = slot.Value <- []
    let add (msg: string) (span: Span) = slot.Value <- (msg, span) :: (match slot.Value with null -> [] | v -> v)
    let get () : (string * Span) list =
        match slot.Value with null -> [] | v -> List.rev v

/// The TOP-LEVEL WIDTH of a parameter's WRITTEN type annotation, in nodes of
/// the pack's spine (docs/plan-tuples-vs-arg-packs.md 6c). `Tuple<k>` is the
/// width-only spelling; a fully written `(T1, ..., Tk)` says the same thing
/// with the element types filled in, so both count k -- that is what turns
/// 3.6's M6 (a tuple-annotated kernel param) from a miscompile into the main
/// path. Everything else is width 1. Nesting INSIDE the annotation is not
/// counted: `((A,B),(C,D))` is width 2, not 4 (diagnostics/062).
///
/// Deliberately over the SURFACE `TypeExpr`, not over the lowered `IRType`:
/// both spellings lower to `IRTTuple`, but so does an UNANNOTATED param the
/// moment a tuple-typed row unifies into it. Reading widths off the lowered
/// type would therefore make pack widths inference-dependent, which is exactly
/// the ordering cliff 5.1 rules out (kernel bodies are inferred before their
/// params are bound). Ruling 1: tuple-ness is always written.
let declaredTupleWidth (t: TypeExpr option) : int option =
    match t with
    | Some (TyTupleWidth n) when n >= 2 -> Some n
    | Some (TyTuple ts) when ts.Length >= 2 -> Some ts.Length
    | _ -> None

/// `let (a, b, c) = <2-tuple>` -- the pattern's leaf count matches NEITHER the
/// scrutinee's top-level width NOR its flattened leaf count, so there is no
/// reading under which every name gets a component.
///
/// Every destructuring site used to fall back to the structural list and let
/// FRESH INFERENCE VARIABLES cover the overflow ("Fall back to structural, let
/// fresh vars handle overflow"). Measured consequence: `blade check` says OK
/// and `g++` then rejects `std::get<2>` applied to a `std::tuple<double,
/// double>`. Shared by all four destructuring sites (`DeclLet`, `let static`,
/// block `StmtLet`, expression position) so they cannot drift.
///
/// A `Poly` pack is refused (its forms are `head :: tail` and `args[k]`).
/// Deliberately silent for every other NON-tuple scrutinee: a struct,
/// or a type still unresolved at this point is somebody else's judgement, and
/// answering here would turn inference order into a diagnostic.
///
/// A pattern matches the value's TOP-LEVEL width (design-finding note 7: a
/// nested value is destructured by a nested pattern, `let (a, b), (c, d) =
/// ((1, 2), (3, 4))`). A join is typed flat (IR.joinTupleType, owner ruling
/// 2026-12-20), so its legs are its top-level components like any tuple's.
let tupleDestructureArityError (env: TypeEnv) (pats: Pattern list) (valueTy: IRType) : TypeError option =
    match env.Shared.Subst.Resolve valueTy with
    | IRTTuple ts ->
        let flat = IR.flattenTupleLeaves (IRTTuple ts)
        if pats.Length = ts.Length then None
        else
            let shape =
                ts |> List.mapi (fun i t ->
                    match env.Shared.Subst.Resolve t with
                    | IRTTuple cs -> "(" + String.concat ", " (cs |> List.mapi (fun j _ -> "x" + string i + string j)) + ")"
                    | _ -> "x" + string i)
                |> String.concat ", "
            let nestedNote =
                if flat.Length <> ts.Length
                then " Its components are tuples themselves: destructure them with a nested pattern, `let " + shape + " = ...`."
                else ""
            Some (PatternErr ($"this `let` binds {pats.Length} names, but the value is a {ts.Length}-tuple. A tuple pattern names each top-level component once.{nestedNote}"))
    // A Poly PACK is not a tuple: `let (head, tail) = args` reached IR
    // validation as a dangling reference (BL6001). The pack forms are the
    // cons pattern and structural indexing.
    | IRTPoly _ ->
        Some (PatternErr "a `Poly` pack does not destructure with a tuple pattern: write `let head :: tail = args` (the first element and the REMAINING pack), or index an element with `args[k]`.")
    | _ -> None

/// THE LEAVES OF A TUPLE PATTERN, at any depth: one (name, path, type) per
/// bound name, in binding order. `path` is the structural projection from the
/// value to the leaf, outermost first (`((a, b), c)` binds `a` at [0; 0]), and
/// the type is EXACTLY the type of the component the name stands at -- a leaf
/// of a nested pattern is typed like any other binding of that component
/// (design-finding note 7: every leaf of a nested pattern used to take a
/// fresh variable that zonked to Float64).
///
/// Shared by every destructuring site (top-level `let`, `let static`, a block
/// statement, a `let` in expression position), so the four cannot drift. A
/// wildcard or a literal binds nothing but still covers its component, so a
/// leaf after it keeps its own path.
///
/// The value side reads the same path: Lowering projects a sub-binding by
/// chaining one structural projection per step (DSTupleAt), never by a flat
/// leaf count.
///
/// The pattern matches the value's structure at every depth: its width is the
/// value's top-level width, and a nested sub-pattern meets its component the
/// same way (a component that is not a tuple of that width is an error). A
/// value whose type is still open binds each name at a fresh variable along
/// the pattern's own paths (nothing to read yet; the arity judgment above is
/// silent on it too).
let tuplePatternLeaves (env: TypeEnv) (pats: Pattern list) (valueTy: IRType)
                       : Result<(string * int list * IRType) list, TypeError> =
    let where (path: int list) = List.rev path |> List.map string |> String.concat "."
    let rec leavesOf (path: int list) (p: Pattern) (compTy: IRType option)
                     : Result<(string * int list * IRType) list, TypeError> =
        match p.Kind with
        | PatternKind.PatVar n ->
            let ty = match compTy with Some t -> env.Shared.Subst.Resolve t | None -> env.Shared.Subst.Fresh()
            Ok [ (n, List.rev path, ty) ]
        | PatternKind.PatWildcard | PatternKind.PatLit _ -> Ok []
        | PatternKind.PatTyped (inner, _) -> leavesOf path inner compTy
        | PatternKind.PatTuple subs ->
            match compTy |> Option.map env.Shared.Subst.Resolve with
            | Some (IRTTuple ts) when ts.Length = subs.Length ->
                seqLeaves path subs (ts |> List.map Some)
            | Some (IRTTuple ts) ->
                Error (PatternErr ($"the nested pattern at component {where path} names {subs.Length} components, but that component is a {ts.Length}-tuple. A nested pattern matches its component's own width."))
            | Some (IRTInfer _) | None ->
                seqLeaves path subs (subs |> List.map (fun _ -> None))
            | Some other ->
                Error (PatternErr ($"the nested pattern at component {where path} is a tuple pattern, but that component is not a tuple (it is {ppIRType other}). Bind it to one name instead."))
        | _ ->
            Error (PatternErr "a pattern nested in a `let` tuple pattern is a name, `_`, or another tuple pattern; bind the component to a name and destructure it in its own `let`.")
    and seqLeaves (path: int list) (subs: Pattern list) (tys: IRType option list) =
        List.zip subs tys
        |> List.mapi (fun i (p, t) -> leavesOf (i :: path) p t)
        |> List.fold (fun acc r ->
            match acc, r with
            | Ok xs, Ok ys -> Ok (xs @ ys)
            | (Error _ as e), _ -> e
            | _, (Error _ as e) -> e) (Ok [])
    match env.Shared.Subst.Resolve valueTy with
    | IRTTuple ts when ts.Length = pats.Length ->
        seqLeaves [] pats (ts |> List.map Some)
    | IRTTuple _ -> Ok []
    | _ -> seqLeaves [] pats (pats |> List.map (fun _ -> None))

/// Fourth family member -- see `TypeEnv.WarningLog` for the storage and why it
/// has to live down there (its only writer is `emitWarning`, and TypeEnv cannot
/// reference upward). Re-exported here so that
/// `Blade.TypeCheck.{PinSuggestions, IdePartial, WarningLog}` is the ONE
/// namespace a drain site reads.
module WarningLog =
    let reset () = Blade.TypeEnv.WarningLog.reset ()
    let get () : Blade.Diagnostics.Diagnostic list = Blade.TypeEnv.WarningLog.get ()

/// Fifth family member -- storage in `TypeEnv.DeducedFacts` (Zonk writes to it
/// too, and Zonk cannot reference TypeCheck). Re-exported for the same
/// one-namespace reason as WarningLog.
module DeducedFacts =
    let reset () = Blade.TypeEnv.DeducedFacts.reset ()
    let get () : (Blade.TypeEnv.DeducedFact * Span) list = Blade.TypeEnv.DeducedFacts.get ()
/// IDE side-channel for the deduction RESULTS themselves -- the structured twin
/// of PinSuggestions' prose. The per-function tables (FuncDeducedPairs,
/// PackDeducedComm) and the rank pins live in the TypeEnv/Subst local to
/// checkProgram and are gone when it returns, so `ide check --json` records
/// them here as they are computed: named functions by name, lambda kernels by
/// source span. Reset alongside PinSuggestions; AsyncLocal like IdePartial.
module IdeDeductions =
    /// One lambda-kernel instantiation at the apply seam: kernel span, param
    /// names, adjacent-pair parities (n-1 entries), declared where-clause
    /// conjuncts (comm/anticomm, rendered), and per-param cell ranks.
    type KernelInfo = {
        KSpan: Span
        KParams: string list
        KParities: Blade.Deduce.Parity list
        KDeclared: string list
        KRanks: (string * int) list
    }
    let internal pairs = new System.Threading.AsyncLocal<(string * (string list * Blade.Deduce.Parity list)) list | null>()
    let internal packs = new System.Threading.AsyncLocal<(string * (string * Blade.Deduce.Parity)) list | null>()
    let internal kernels = new System.Threading.AsyncLocal<KernelInfo list | null>()
    /// One declared symmetry claim and its verdict (see ClaimVerdicts below).
    type ClaimInfo = {
        CSpan: Span
        /// The kernel or function the claim is written on (`<kernel>` for a lambda).
        COwner: string
        /// The clause as written, `comm(a, b)` / `anticomm(x, y)`.
        CClaim: string
        /// PROVED / REFUTED / CONSISTENT / UNEVALUATED / LICENCE.
        CVerdict: string
        CReason: string
    }
    let internal claims = new System.Threading.AsyncLocal<ClaimInfo list | null>()
    /// Uses of a `let static` name the checker replaced by its value (binder id and
    /// the name's span): the typed tree no longer holds them.
    let internal staticUses = new System.Threading.AsyncLocal<(Blade.Types.IRId * Span) list | null>()
    let reset () =
        staticUses.Value <- []
        pairs.Value <- []
        packs.Value <- []
        kernels.Value <- []
        claims.Value <- []
    let addPairs (funcName: string) (paramNames: string list) (ps: Blade.Deduce.Parity list) =
        pairs.Value <- (funcName, (paramNames, ps)) :: (match pairs.Value with null -> [] | v -> v)
    let addPack (funcName: string) (packParam: string) (p: Blade.Deduce.Parity) =
        packs.Value <- (funcName, (packParam, p)) :: (match packs.Value with null -> [] | v -> v)
    let addKernel (info: KernelInfo) =
        kernels.Value <- info :: (match kernels.Value with null -> [] | v -> v)
    let internal read (slot: System.Threading.AsyncLocal<'a list | null>) =
        match slot.Value with null -> [] | v -> List.rev v
    let getPairs () = read pairs
    let getPacks () = read packs
    let getKernels () = read kernels
    let addClaim (info: ClaimInfo) =
        claims.Value <- info :: (match claims.Value with null -> [] | v -> v)
    let getClaims () = read claims
    let addStaticUse (id: Blade.Types.IRId) (span: Span) =
        staticUses.Value <- (id, span) :: (match staticUses.Value with null -> [] | v -> v)
    let getStaticUses () = read staticUses

/// The VERDICT on each declared symmetry claim (`where comm(...)` /
/// `where anticomm(...)`, a pack's included; formalism 4, deep review 2 rows
/// L12 / L13): PROVED by deduction (the parity tables), REFUTED by a concrete
/// counterexample (the claim is then a BL4013 error and never reaches a
/// plan), CONSISTENT (the counterexample evaluator ran at every sample and
/// found none -- evidence, not a proof), UNEVALUATED (the evaluator stopped
/// at a construct it does not run; the reason names it) or LICENCE (under
/// `reynolds`, where the clause is an iteration licence, not a claim about
/// the kernel). A CONSISTENT or UNEVALUATED claim is TRUSTED: its storage is
/// what it declares. One record per claim, to `blade plan` (rule
/// `symmetry-claim`) and to the `ide check` payload's `claims`.
module ClaimVerdicts =
    let proved = "PROVED"
    let refuted = "REFUTED"
    let consistent = "CONSISTENT"
    let unevaluated = "UNEVALUATED"
    let licence = "LICENCE"
    /// WHAT A VERDICT DOES (the owner's ruling of 2026-12-16, which softens
    /// decision 2 of deep review 2): only a claim that provably contradicts the
    /// code is refused -- REFUTED, BL4013. Everything else is accepted: a
    /// CONSISTENT claim silently (its line in `blade plan` says so), an
    /// UNEVALUATED one with the warning BL4023. This is the one place the
    /// choice lives.
    let warns (v: string) = v = unevaluated
    /// The reason of a claim whose value may read state earlier calls left (G447).
    let staleReason (name: string) =
        $"the value may depend on earlier calls: it reads `{name}` before the body has written the whole of it on every path, so it can return what earlier calls left there, and compact storage changes which calls happen and in what order"
    /// The plan rule the records carry.
    let rule = "symmetry-claim"
    /// Worst first: a group's verdict is the worst of its pairs'.
    let rank (v: string) =
        if v = refuted then 4
        elif v = unevaluated then 3
        elif v = consistent then 2
        elif v = licence then 1
        else 0
    /// A compiler-made copy of a declaration (`t__share1`,
    /// TypeCheckInferDecl's sharing copies) repeats its source's claim. Named
    /// by that suffix exactly: a user or module name with `__` in it
    /// (`Lib__f`) is a claim of its own.
    let isDeclCopy (owner: string) =
        System.Text.RegularExpressions.Regex.IsMatch(owner, "__share[0-9]+$")
    let record (span: Span) (owner: string) (claim: string) (verdict: string) (reason: string) =
      // A copy's source holds the record.
      if not (isDeclCopy owner) then
        IdeDeductions.addClaim { CSpan = span; COwner = owner; CClaim = claim; CVerdict = verdict; CReason = reason }
        Blade.Effects.Decisions.record
            { Rule = rule; Version = 1; Span = span
              Subject = $"{claim} on {owner}"
              Outcome = Blade.Effects.Applied
              Evidence = [ $"verdict: {verdict}"; $"reason: {reason}" ] }
    /// The warning on a claim that could not be checked.
    let warningText (owner: string) (claim: string) (reason: string) : string =
        let on, risk, dropped =
            if owner = "<fold kernel>" then
                "this fold kernel", "if it is false, a reordered fold returns a wrong value", "without it the fold runs in order, the ascending left fold"
            else
                (if owner = "<kernel>" then "this kernel" else $"`{owner}`"), "if it is false, half the output is read back wrong", "dense storage is always right"
        $"`where {claim}` on {on} could not be checked, so it is taken on trust: neither deduction proves it nor the counterexample evaluator can run the body ({reason}). Make sure it holds: {risk}. To have it checked, rewrite the construct the checker stops at; to do without it, drop the clause ({dropped}) or wrap the kernel in reynolds(...), which symmetrizes it."
    /// Record one claim's verdict, with its warning (BL4023) when `warns` says
    /// so. A compiler-made copy (`t__share1`) is its source's claim: neither
    /// recorded nor warned about twice.
    let recordVerdict (env: TypeEnv) (span: Span) (owner: string) (claim: string) (verdict: string) (reason: string) : unit =
        record span owner claim verdict reason
        if warns verdict && not (isDeclCopy owner) then emitWarning env "BL4023" span (warningText owner claim reason)
    /// The two kinds of proof. The parity tables prove a MIRROR-EXACT law:
    /// both orders of the body are the same floating-point computation. The
    /// ring normal form proves equality as polynomials: exact for (wrapping)
    /// integers, and for floats up to rounding, because it reassociates.
    let provedMirror = "mirror-exact (the parity tables: both orders are the same floating-point computation)"
    let provedRing = "equal as polynomials (the ring normal form: exact for integers; floats up to rounding)"
    let provedRational = "equal as rational functions (over one common denominator, wherever both are finite; floats up to rounding)"
    let provedCases = "equal by cases on the order of the parameters and the truth of the other conditions (exact for integers; for floats up to the sign of a zero)"
    /// The reason text of a proof of one pair.
    let rec proofText (k: Blade.Deduce.ProofKind) : string =
        match k with
        | Blade.Deduce.ProofMirror -> provedMirror
        | Blade.Deduce.ProofRing -> provedRing
        | Blade.Deduce.ProofRational -> provedRational
        | Blade.Deduce.ProofCases -> provedCases
        | Blade.Deduce.ProofTransposed inner ->
            let kind =
                match inner with
                | Blade.Deduce.ProofMirror -> "mirror-exact"
                | Blade.Deduce.ProofCases -> "equal by cases"
                | _ -> "equal as polynomials"
            $"the kernel is {kind} in its two cell parameters, so the result is its own transpose under the swap (the transposed law)"
    /// A pair's verdict, from the deduction and the evaluator's outcome.
    let ofOutcome (o: Blade.Deduce.SwapLawOutcome) : string * string =
        match o with
        | Blade.Deduce.LawRefuted _ -> refuted, "a counterexample"
        // SYNTACTIC: neither parameter occurs (never inferred from a count).
        | Blade.Deduce.LawNotRead -> proved, "the body does not read the pair"
        | Blade.Deduce.LawConsistent (0, _) -> unevaluated, "no sample completed"
        | Blade.Deduce.LawConsistent (n, reading) -> consistent, $"no counterexample at {n} evaluated sample(s){reading}"
        | Blade.Deduce.LawUnevaluated b -> unevaluated, $"the evaluator stops at {b}"
    /// THE VERDICT OF ONE CLAIMED PAIR, from its proof (if deduction found
    /// one) and the counterexample evaluator's outcome (None: not run, complex
    /// elements). A concrete counterexample OUTRANKS a proof: the claim is
    /// refused, the note saying deduction had claimed one (a defect to report).
    /// An anticomm proof covers the sign law, not the diagonal: without a
    /// diagonal the evaluator ran, it is not PROVED -- except where the law
    /// itself decides the diagonal (`polynomial`: the body is a division-free
    /// polynomial, Deduce.isDivisionFreePolynomial, so it is finite where
    /// the pair is equal, and there the proved law makes it its own negation).
    let decide (proof: Blade.Deduce.ProofKind option) (negate: bool) (polynomial: bool) (outcome: Blade.Deduce.SwapLawOutcome option)
               : Result<string * string, Blade.Deduce.LawWitness * string> =
        match outcome, proof with
        | Some (Blade.Deduce.LawRefuted ({ Failure = Blade.Deduce.SwapLawFails _ } as w)), Some k ->
            Error (w, $" (deduction had claimed a proof -- {proofText k} -- and a concrete counterexample outranks it: please report this)")
        // The diagonal is not what the sign-law proof covers: a plain refusal.
        | Some (Blade.Deduce.LawRefuted w), _ -> Error (w, "")
        | None, Some k ->
            if not negate then Ok (proved, proofText k)
            elif polynomial then Ok (proved, $"{proofText k}; the diagonal is zero by that law (a polynomial body is finite where the pair is equal, and there it equals its own negation)")
            else Ok (unevaluated, $"the sign law is proved ({proofText k}) but the diagonal is not evaluated: complex elements")
        | None, None -> Ok (unevaluated, "the evaluator stops at a complex element type")
        | Some o, Some k ->
            if not negate then Ok (proved, proofText k)
            else
                match o with
                | Blade.Deduce.LawUnevaluated b -> Ok (unevaluated, $"the sign law is proved ({proofText k}) but the diagonal is not evaluated: the evaluator stops at {b}")
                | Blade.Deduce.LawConsistent (0, _) -> Ok (unevaluated, $"the sign law is proved ({proofText k}) but no diagonal sample completed")
                | _ -> Ok (proved, proofText k)
        | Some o, None -> Ok (ofOutcome o)
    /// Combine per-pair (verdict, reason) results into the group's: the
    /// worst verdict, with the reasons of the pairs that carry it.
    let combine (pairs: (string * string * string) list) : string * string =
        match pairs with
        | [] -> proved, "no pair to check"
        | _ ->
            let worst = pairs |> List.maxBy (fun (_, v, _) -> rank v)
            let (_, wv, _) = worst
            let reasons =
                pairs |> List.filter (fun (_, v, _) -> v = wv)
                |> List.map (fun (pair, _, r) -> if pairs.Length = 1 then r else $"({pair}) {r}")
                |> List.distinct
            wv, String.concat "; " reasons


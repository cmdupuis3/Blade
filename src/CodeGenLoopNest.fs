// Loop-nest codegen: element-binding peel/streamed scaffolding, OpenMP
// pragma placement, the loop-nest core (genLoopNest and the flat-
// elementwise and BLAS/LAPACK dispatch), runtime-header deployment,
// tracked-allocation bookkeeping, and array-literal/scalar bindings.
module Blade.CodeGenLoopNest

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
open Blade.CodeGenState
open Blade.CodeGenExprSupport
open Blade.CodeGenExpr

/// Convert IRExpr to C++ using context
let exprToCppCtx (ctx: CodeGenContext) (expr: IRExpr) : string =
    exprToCpp ctx.VarNames expr

/// Is this call, an ARGUMENT of another, an array its caller owns once a let
/// names it? The guards of a let's registration (site 3): a FreshPool callee and
/// an owning sparse array, a dense one with no symmetry (allocated with
/// `nullptr`), or a ragged one of one pool (ownsReturnedRagged).
/// `fresh` judges a callee: the installed facts, or those under construction.
let private isFreshCallArgumentWith (fresh: IRCallable -> bool) (arg: IRExpr) : bool =
    match arg with
    | IRApp (f, _, _) when resolveCallable f |> Option.exists fresh ->
        let ty = inferExprType arg
        (match ty with
         | ArrayElem at when isTwoLevelRagged at -> returnsRaggedPoolWith fresh f
         | ArrayElem at -> isFreeableKeyedArrayType at || isPlainDensePool ty || packedOwnedType ty
         | _ -> false)
    | _ -> false

/// ... or one the call may have made (gap G964), which a let frees when it did.
/// A choice with calls for arms is one as well, whether the caller owns it on every arm
/// or on some (gap G1107).
let private isFreshCallArgument (arg: IRExpr) : bool =
    isFreshCallArgumentWith returnsFreshPool arg || (mayBeNewCall arg).IsSome
    || (match arg, inferExprType arg with
        | (IRIf _ | IRMatch _), (ArrayElem at as ty) ->
            choosesReturnedRagged arg || ((isFreeableKeyedArrayType at || isPlainDensePool ty) && returnsFreshChoice arg)
        | _ -> false)

/// The call whose array a named or returned row is read off (`let w = f()(1)`, gap
/// G627; `function g() = f()(1)`, gap G716), when its caller owns that array: such
/// a row is a view into storage no let names, so the call moves to a let of its own
/// (hoistFreshPoolCallArgs) wherever a statement binds or returns one.
let private rowOfFreshCall (fresh: IRCallable -> bool) (e: IRExpr) : IRExpr option =
    match e with
    | IRIndex ((IRApp (f, _, _) as call), idxs, _)
            when isFreshCallArgumentWith fresh call
                 && (rowDestPlanOf f).IsNone
                 && not (idxs |> List.exists _.IsIRTuple)
                 && (match stripUnits (inferExprType e) with ArrayElem _ -> true | _ -> false) -> Some call
    | _ -> None

/// Does `e` hold such an argument anywhere?
let private holdsFreshCallArguments (e: IRExpr) : bool =
    e |> existsIRExpr (fun n ->
        match n with
        | KeptCall _ -> false
        | IRApp (_, args, _) -> args |> List.exists isFreshCallArgument
        | _ -> false)

/// The operands of `e` that every evaluation of `e` evaluates, once each and in
/// this order, with `e` rebuilt over new ones (gap G655). A conditional gives its
/// condition only, and `&&` / `||` their left operand: the rest may not run. A
/// fold gives its operand and seed when nothing in it writes. None for a form not
/// listed (a product sum, whose guard trusts a literal extent unless an operand
/// names a parameter; a compact or keyed read, which may stop early).
let private eagerOperands (writes: IRExpr -> bool) (e: IRExpr) : (IRExpr list * (IRExpr list -> IRExpr)) option =
    let first (x: IRExpr) (rebuild: IRExpr -> IRExpr) =
        Some ([ x ], fun kids -> rebuild (List.exactlyOne kids))
    let every () = let (ExprShape shape) = e in Some shape
    match e with
    | IRBinOp (mode, (IRAnd | IROr as op), l, r, loc) -> first l (fun l' -> IRBinOp (mode, op, l', r, loc))
    | IRIf (c, t, f) -> first c (fun c' -> IRIf (c', t, f))
    // a call under an explicit `|> compute` runs where the statement does
    | IRCompute (IRApp (f, _, _) as call) when not f.IsIRObjectFor -> first call IRCompute
    | IRMatch (scrutinee, cases) -> first scrutinee (fun s' -> IRMatch (s', cases))
    | IRApp _ | IRBinOp _ | IRUnaryOp _ | IRTuple _ | IRTupleProj _ | IRFieldAccess _
    | IRComplex _ | IRFma _ | IRStructLit _ | IRArrayLit _ -> every ()
    | IRIndex (a, _, _) ->
        (match inferExprType a with
         | ArrayElem at as ty when isFreeableDenseArrayType at && not (hasRealSymmetry (buildSymmVec ty)) -> every ()
         | _ -> None)
    | IRReduce (a, k, None) when not (writes e) -> first a (fun a' -> IRReduce (a', k, None))
    | IRReduce (a, k, Some seed) when not (writes e) ->
        Some ([ a; seed ],
              function
              | [ a'; seed' ] -> IRReduce (a', k, Some seed')
              | _ -> Blade.Failure.unreachable "fresh call arguments" "a fold's operand and seed in, as many out")
    | _ -> None

/// Does `e` assign a whole array to a name (`g = t`)? An owned move or a copy in
/// place is planned for the expression block it stands in, so a block that has one
/// keeps its form.
let private assignsWholeArrays (e: IRExpr) : bool =
    e |> existsIRExpr (fun n ->
        match n with
        | IRAssign (IRVar _, v) -> not (Blade.Optimize.holdsNoStorage (inferExprType v))
        | _ -> false)

/// Does evaluating the arm `e` make an array that a call it runs takes as an
/// argument (`total(make())`, bare or below other operands, or in a let of the
/// arm's block)? What a nested conditional may leave out does not count: its own
/// arms are asked. No is the safe answer: the arm is then rendered in place as it
/// was (a leak).
let rec private makesCallArguments (e: IRExpr) : bool =
    StackGuard.check "fresh call arguments of an arm" Blade.Ast.noSpan
    match e with
    | IRLet (_, v, b) -> makesCallArguments v || makesCallArguments b
    | IRAssign (_, v) -> makesCallArguments v
    | _ ->
        match e, eagerOperands exprMayWrite e with
        | KeptCall call, _ -> makesCallArguments call
        | IRApp (_, args, _), _ when args |> List.exists isFreshCallArgument -> true
        | _, Some (operands, _) -> operands |> List.exists makesCallArguments
        | _, None -> false

/// THE ARMS OF AN EXPRESSION THAT NEED STATEMENTS (gap G591): the arms of its
/// `if`s, `match`es, scalar guards and scalar choices that compute an array
/// guard, or a `<$>` stage over an array, on the way to a SCALAR
/// (`1.0 + (if p then tot(guard(q, a)) else 0.0)`; IRLift.armNeedsStatements).
/// The array may be evaluated only where its arm is taken, so it cannot move
/// ahead of the statement, and a C++ conditional has no room for it: each such
/// arm is rendered as statements inside a lambda called in its place. (`p && r`
/// is an `if` here: the lift makes it one when `r` needs a let.) Each arm
/// comes with the names in scope there. An arm that holds storage is left out
/// (nothing would own the array after the branch): the array guard in it is
/// refused where it is rendered.
///
/// AN ARM WHOSE CALLS TAKE NEW ARRAYS IS ONE TOO (gap G681): `if p then
/// total(make()) else 0.0`. As statements the arm names `make`'s array and frees
/// it at its own end, in the branch that made it; in place it leaked. So is the
/// right operand of `&&` / `||`, and an arm that is itself a call returning a
/// dense array: the arguments are freed, the result leaves the arm as it did.
/// Only inside a function or loop body, whose frames free anything at all.
///
/// AN ARM THAT ONLY STORES (`if p then { acc = reduce(a <|> b, (+)) }`) is one when
/// it holds any node no C++ expression renders: the flat text of
/// `renderUnitStmts` has no more room for it than an expression has. Not when it
/// stores a whole array (its value would need an owner past the arm) or holds a
/// `break` or a pool event of the loop around it, which a lambda would cut off.
let private storingArmNeedsStatements (a: IRExpr) : bool =
    (Blade.IRLift.armNeedsStatements a || existsIRExpr isNonExpressionNode a)
    && not (assignsWholeArrays a)
    && not (a |> existsIRExpr (fun n -> n.IsIRBreakIf || n.IsIRBeginPoolScope || n.IsIRReleasePools || n.IsIRReplayRow))

let internal statementArmsOf (names: Map<IRId, string>) (e: IRExpr) : (IRExpr * Map<IRId, string>) list =
    let ownsArguments =
        not (emission ()).Tables.AllocScopeStack.Value.IsEmpty && holdsFreshCallArguments e
    if not ownsArguments && not (Blade.IRLift.armNeedsStatements e) && not (isUnitValue e && existsIRExpr isNonExpressionNode e) then [] else
    let found = System.Collections.Generic.List<IRExpr * Map<IRId, string>>()
    // Collects the conditional arms on the way down; every other node hands its
    // children on (childrenOf), so nothing is skipped.
    let rec go (names: Map<IRId, string>) (e: IRExpr) : unit =
        let arm (names: Map<IRId, string>) (a: IRExpr) =
            let ty = inferExprType a
            let noStorage = Blade.Optimize.holdsNoStorage ty
            let arrayCall () =
                match a, stripUnits ty with
                | IRApp (f, _, _), ArrayElem at -> not f.IsIRObjectFor && isFreeableDenseArrayType at
                // (and a tuple or a struct whose arrays the call makes: they leave the arm)
                | (KeptCall (IRApp (f, _, _)) | IRApp (f, _, _)), (IRTTuple _ | IRTNamed _) -> (match freshReturnOf f with FreshMembers _ | LentMembers _ -> true | _ -> false)
                | _ -> false
            if isUnitValue a then
                (if storingArmNeedsStatements a then found.Add (a, names) else go names a)
            elif ((noStorage && Blade.IRLift.armNeedsStatements a)
                   || (ownsArguments && (noStorage || arrayCall ()) && makesCallArguments a && not (assignsWholeArrays a))) then found.Add (a, names)
            else go names a
        match e with
        | IRIf (c, t, f) ->
            go names c
            arm names t
            arm names f
        | IRMatch (s, cases) ->
            go names s
            for c in cases do
                // the binders' names as renderMatchExpr declares them
                let names' = patternBoundIds c.Pattern |> Set.fold (fun m id -> Map.add id $"__match_{id}" m) names
                c.Guard |> Option.iter (arm names')
                arm names' c.Body
        | IRGuard (c, b) ->
            go names c
            arm names b
        | IRChoice (l, r) ->
            arm names l
            arm names r
        | IRBinOp (_, (IRAnd | IROr), l, r, _) ->
            go names l
            arm names r
        | IRLet (id, v, b) ->
            go names v
            go (Map.add id (localVarName id) names) b
        | e -> childrenOf e |> List.iter (go names)
    go names e
    List.ofSeq found

/// `e` without the arms rendered as statements of their own: what the
/// statement around them reads. An arm forces its own reads, where it runs. (An
/// arm that is one for its calls' arguments alone, gap G681, keeps its reads with
/// the statement, as when it was rendered in place.)
let internal outsideStatementArms (names: Map<IRId, string>) (e: IRExpr) : IRExpr =
    match statementArmsOf names e |> List.filter (fst >> Blade.IRLift.armNeedsStatements) with
    | [] -> e
    | arms ->
        e |> rewriteTopDown (fun n ->
            if arms |> List.exists (fun (a, _) -> obj.ReferenceEquals (a, n)) then ValueSome (IRLit IRLitUnit) else ValueNone)

/// The return type of a statement arm's lambda. An array's is the wrapper its call
/// returns, whichever that is.
let internal statementArmType (ty: IRType) : string =
    match stripUnits ty with
    | ArrayElem _ -> "auto"
    | _ -> irTypeToCpp ty

/// `e` as C++ text, each of its statement arms as `renderArm` renders it.
let internal exprToCppWithArms (renderArm: Map<IRId, string> -> IRExpr -> string) (names: Map<IRId, string>) (e: IRExpr) : string =
    match statementArmsOf names e with
    | [] -> exprToCpp names e
    | arms -> exprToCppCore (arms |> List.map (fun (a, scope) -> (a, renderArm scope a))) names e

/// The same for a statement (an `if` or `match` of writes).
let internal renderUnitStmtsWithArms (renderArm: Map<IRId, string> -> IRExpr -> string) (names: Map<IRId, string>) (e: IRExpr) : string =
    renderUnitStmts (statementArmsOf names e |> List.map (fun (a, scope) -> (a, renderArm scope a))) names e

/// Statements that end in a `return`, as a lambda called in place. The lines are
/// joined onto one when none of them holds `//` or a directive; otherwise each
/// keeps its own line (a lambda may span lines), so neither an emitter comment
/// (`// flat elementwise: ...`, `...;  // private-memo v1: ...`) nor a string
/// literal holding `//` swallows the rest of the expression (g++ "expected ':'
/// before ';'", BL9002). Nothing is cut out of a line.
let internal calledLambda (retTy: string) (lines: string list) : string =
    if lines |> List.exists (fun l -> l.Contains "//" || l.TrimStart().StartsWith "#") then
        let body = lines |> List.map (fun l -> l.TrimEnd()) |> String.concat "\n"
        $"[&]() -> {retTy} {{\n{body}\n}}()"
    else
        $"""[&]() -> {retTy} {{ {String.concat " " (lines |> List.map (fun l -> l.Trim()))} }}()"""

/// Render an IRExpr with a contains-substitution map active. Intended for a
/// mask renderer that walks its predicate, hoists builds for each hoistable
/// contains, builds the substitution map, and then calls this function to
/// produce the predicate's C++ string with `set.count(...)` substituted for
/// each hoisted IRContains node.
///
/// With an empty substitution this is byte-identical to `exprToCpp`.
///
/// The substitution propagates through every renderer in the rec group:
/// `exprToCppCore`, `exprToCppWithVarCore`, `genApplyCombinatorExpr`, and
/// `materializeInlineForm`. That means a contains nested inside a method_for
/// kernel inside a mask predicate gets the same treatment as a contains
/// directly in the predicate. NOT YET WIRED UP: every current caller of
/// `materializeInlineForm` / `genApplyCombinatorExpr` (the binding-level
/// entry points) passes `emptySubst`; a future mask renderer would populate
/// a real subst map when materializing a mask whose predicate carries probes.
let exprToCppWithSubst (subst: SubstMap) (names: Map<IRId, string>) (expr: IRExpr) : string =
    exprToCppCore subst names expr

// Loop Nest Code Generation

// ---------------------------------------------------------------------------
// CLOSED-FORM ENUMERABLE DOMAINS AS AN AFFINE NEST (docs/plans/structural/06,
// bench gap G4). A `range<R>` over a `static struct` whose conjuncts are linear
// carries `IRSparseKeys (SkDomain plan)`. Its ONE loop level is rendered as r
// nested `for`s -- field k over [max(lower forms), min(upper forms)], the ends
// affine in the outer fields -- with the level's own counter `__iL` (the cell's
// lex rank, which IS its storage offset in the sparse-shaped output) declared
// in the OUTERMOST init and stepped in the INNERMOST. One opening line, one
// closing brace: every nest emitter that renders a level through
// genForLoopHeader gets the nest unchanged, and kernel params bind the FIELD
// VALUES (`__iL_dk`) -- never an unhash of a key table, never a box scan.
// ---------------------------------------------------------------------------

/// The plan when this level iterates a closed-form domain through a VIRTUAL
/// `range<R>` element. A level driven only by a materialized domain array keeps
/// its flat walk over the compact buffer (`R.data[__iL]`), which is already
/// O(card) and needs no coordinates.
let domainPlanOfLevel (level: LoopIndexBinding) : DomainPlan option =
    match level.Extent with
    | IRSparseKeys (SkDomain plan)
        when level.Elements |> List.exists _.Virtual.IsVirtualRange -> Some plan
    | _ -> None

/// The C++ name of field k's loop variable at this level.
let domainFieldVar (level: LoopIndexBinding) (k: int) : string = $"{level.IndexName}_d{k}"

/// One affine form `c + sum a_j x_j` over the field variables, written the way
/// a reader writes it (`__i0_d0 - 2LL`, not `(-2LL) + 1LL * __i0_d0`).
let domainAffineCpp (fieldVar: int -> string) (f: DomainAffine) : string =
    let parts =
        f.Coefs
        |> List.mapi (fun n (j, a) ->
            let v = fieldVar j
            let mag = abs a
            let body = if mag = 1L then v else $"{mag}LL * {v}"
            if n = 0 then (if a < 0L then "-" + body else body)
            else (if a < 0L then " - " + body else " + " + body))
        |> String.concat ""
    (match parts, f.Const with
     | "", c -> $"{c}LL"
     | p, 0L -> p
     | p, c when c < 0L -> $"{p} - {-c}LL"
     | p, c -> $"{p} + {c}LL") |> Blade.CodeGenExprSupport.domainQuotientCpp f.Divisor

/// A level's end: the MAX of its lower forms, the MIN of its upper forms.
let domainBoundCpp (fieldVar: int -> string) (isLower: bool) (b: DomainBound) : string =
    let fn = if isLower then "std::max<int64_t>" else "std::min<int64_t>"
    // Constant forms fold to their tightest one at plan time; affine forms stay.
    let consts, affine = b |> List.distinct |> List.partition _.Coefs.IsEmpty
    let constForm =
        match consts with
        | [] -> []
        | cs -> [ { Divisor = 1L; Const = (if isLower then cs |> List.map _.Const |> List.max else cs |> List.map _.Const |> List.min); Coefs = [] } ]
    match (constForm @ affine) |> List.map (domainAffineCpp fieldVar) with
    | [] -> if isLower then "INT64_MIN" else "INT64_MAX"
    | [ one ] -> one
    | first :: rest -> rest |> List.fold (fun acc t -> $"{fn}({acc}, {t})") first

/// The single-line header of a domain level: r nested `for`s, each hoisting its
/// upper end into `__iL_ek`, the counter carried from the outermost init to the
/// innermost step when `withCounter` (a fold has no output to address and
/// leaves it out, which keeps the innermost loop in OpenMP canonical form).
let genDomainLoopHeaderWith (withCounter: bool) (level: LoopIndexBinding) (plan: DomainPlan) : string =
    let r = plan.Levels.Length
    let v = domainFieldVar level
    plan.Levels
    |> List.mapi (fun k lvl ->
        let lo = domainBoundCpp v true lvl.Lo
        let hi = domainBoundCpp v false lvl.Hi
        let e = $"{level.IndexName}_e{k}"
        let counterInit = if withCounter && k = 0 then $", {level.IndexName} = 0" else ""
        let counterStep = if withCounter && k = r - 1 then $", ++{level.IndexName}" else ""
        $"for (int64_t {v k} = {lo}, {e} = {hi}{counterInit}; {v k} <= {e}; ++{v k}{counterStep})")
    |> String.concat " "
    |> fun s -> s + " {"

let genDomainLoopHeader (level: LoopIndexBinding) (plan: DomainPlan) : string =
    genDomainLoopHeaderWith true level plan

/// WALKED READS. A loop over a key set (`range<Band>`, `range<SparseIdx<keys>>`)
/// that reads an array STORED over the same key set, at the very coordinates the
/// loop is at, needs no lookup: the cell's place is the loop's own position. This
/// lists those reads in `kernel` with the array's C++ name. (`b((i, j))` over a
/// band otherwise checks the prefix, loads the row's run and checks the last
/// coordinate for every cell, and no run of the fold vectorizes.)
///
/// Same set: both index types carry the key list or the domain plan the compiler
/// itself has, so equality is equality of those. Keys and masks known only at run
/// time are left alone: their variable may have been given another value between
/// the array and the loop. A kernel that may write keeps its lookups, since it
/// may rebind the array. Trailing axes keep them too.
let walkedReads (level: LoopIndexBinding) (kernel: IRExpr) (names: Map<IRId, string>) : (IRExpr * string) list =
    if not (Blade.CodeGenState.walkedReadsEnabled ()) then [] else
    let sameKeys (stored: IRExpr) =
        match stored, level.Extent with
        | IRSparseKeys (SkStatic a), IRSparseKeys (SkStatic b) -> a = b
        | IRSparseKeys (SkDomain a), IRSparseKeys (SkDomain b) -> a = b
        | _ -> false
    let walked =
        level.Elements
        |> List.choose (fun e -> match e.Virtual with VirtualRange None -> Some (e.RankComponent, e.ParamVarId) | _ -> None)
        |> List.distinct |> List.sort
    match level.Extent with
    | IRSparseKeys (SkStatic _ | SkDomain _)
        when not walked.IsEmpty && (walked |> List.map fst) = [ 0 .. walked.Length - 1 ] && not (exprMayWrite kernel) ->
        let ids = walked |> List.map snd
        let atWalk coords =
            List.length coords = ids.Length
            && List.forall2 (fun c id -> match c with IRVar (v, _) -> v = id | _ -> false) coords ids
        let found = ResizeArray<IRExpr * string>()
        iterIRExpr (fun e ->
            match e with
            | IRIndex (IRVar (arr, ArrayElem { IndexTypes = [ ix ] }), [ IRTuple coords ], _)
                when ix.IxKind = IxKSparse && ix.Rank = ids.Length && sameKeys ix.Extent && atWalk coords ->
                (match Map.tryFind arr names with
                 | Some name -> found.Add ((e, name))
                 | None -> ())
            | _ -> ()) kernel
        List.ofSeq found
    | _ -> []

let private recordWalkedReads (subject: string) (reads: (IRExpr * string) list) (how: string) : unit =
    match reads |> List.map snd |> List.distinct with
    | [] -> ()
    | arrays ->
        recordCodegenDecision "walked-reads" subject Blade.Effects.Applied
            [ $"""{String.concat ", " arrays}: stored over the key set the loop walks and read at its own key: {how}, no key lookup""" ]

/// The walked reads of a nest whose levels carry their position counters (the
/// counter of a key-set level is the cell's place in storage).
let walkedReadSubst (codeGen: LoopNestCodeGen) (names: Map<IRId, string>) : SubstMap =
    codeGen.Bindings
    |> List.collect (fun level ->
        let reads = walkedReads level codeGen.KernelExpr names
        recordWalkedReads codeGen.OutputName reads "by the loop's position"
        reads |> List.map (fun (e, arr) -> (e, $"{arr}.data[{level.IndexName}]")))

/// The walked reads of a domain fold, whose innermost run carries no counter: each
/// array read there gets a pointer to its row, `<arr>__row[last coordinate]`, set
/// above the run. The declarations take the outer fields' loop variables.
let walkedRowSubst (subject: string) (level: LoopIndexBinding) (plan: DomainPlan) (kernel: IRExpr) (names: Map<IRId, string>) : SubstMap * string list =
    if not (Blade.Types.domainRowsTabulated plan) then (emptySubst, []) else
    let reads = walkedReads level kernel names
    let last = plan.Levels.Length - 1
    let rowOf (arr: string) = avoidUserSpelled $"{arr}__row"
    let outer = [ for k in 0 .. last - 1 -> domainFieldVar level k ] |> String.concat ", "
    recordWalkedReads subject reads "through a pointer to its row"
    (reads |> List.map (fun (e, arr) -> (e, $"{rowOf arr}[{domainFieldVar level last}]")),
     reads |> List.map snd |> List.distinct
     |> List.map (fun arr -> $"const auto* BLADE_RESTRICT {rowOf arr} = {arr}.data + {arr}.idx->row_shift({outer});"))

/// The LICENSED fold over a closed-form domain, as C++ statements (unindented,
/// one block): the walk `order` chooses (domainFoldOrder) with the licence
/// spent as `omp simd reduction` on the innermost run, the nest carrying no
/// cell counter so that run stays in OpenMP canonical form. `rows` are the row
/// pointers of its walked reads (walkedRowSubst), declared above that run.
///
/// `threaded` (bench gap G31: a `where omp` fold kernel, threads emitted, the
/// licence live) wraps the nest in one explicit team with PRIVATE partials and
/// a FIXED-ORDER combine, Path B's discipline: the OUTERMOST enumerated
/// variable (k on a diagonal walk, the first field otherwise) is cut into
/// contiguous per-thread blocks, and when the team outnumbers its trips the
/// innermost run of every outer value is cut instead -- so a 3-diagonal band
/// still splits across 8 threads. Partials combine in thread order after the
/// region: for a given team size the value is a fixed function of the data,
/// run to run. The outermost level's bounds are constants by construction
/// (nothing encloses it), which is what lets it be partitioned up front.
///
/// `jam` > 1 (a diagonal walk only) takes that many diagonals in one inner run, each with a sum of its own.
/// Neighbouring diagonals share every row but the first and last few, so the run loads x(i) once for all of
/// them, and the sums no longer wait for one chain of additions: g++ keeps one vector accumulator per
/// reduction variable whatever the machine could have in flight. The rows only some of the group has are
/// folded one diagonal at a time, as are the diagonals left over.
let genDomainFoldCpp (level: LoopIndexBinding) (plan: DomainPlan) (order: DomainFoldOrder) (jam: int)
        (name: string) (elemStr: string) (opStr: string) (threaded: bool)
        (prelude: string list) (rows: string list) (peels: string list) (bodyExpr: string) : string list =
    let v = domainFieldVar level
    let plus (c: int64) = if c = 0L then "" elif c < 0L then $" - {-c}LL" else $" + {c}LL"
    // (variable, lower end, upper end) per nesting level, the outermost's
    // constant ends, and the statements that open the innermost body.
    let levels, outerLo, outerHi, innerPost =
        match order with
        | DomainDiagonalOrder dg ->
            let kv = $"{level.IndexName}_k"
            [ (kv, $"{dg.KLo}LL", $"{dg.KHi}LL")
              (v 0, $"std::max<int64_t>({dg.ILo}LL, {kv}{plus dg.JLo})", $"std::min<int64_t>({dg.IHi}LL, {kv}{plus dg.JHi})") ],
            dg.KLo, dg.KHi, [ $"const int64_t {v 1} = {v 0} - {kv};" ]
        | DomainLexOrder _ ->
            let lv0 = List.head plan.Levels
            let zeros = Array.zeroCreate<int64> plan.Levels.Length
            (plan.Levels |> List.mapi (fun k lvl -> (v k, domainBoundCpp v true lvl.Lo, domainBoundCpp v false lvl.Hi))),
            Blade.Types.domainLower lv0.Lo zeros, Blade.Types.domainUpper lv0.Hi zeros, []
    let r = levels.Length
    let acc = if threaded then "__dacc" else name
    let pad (d: int) (s: string) = String.replicate d "    " + s
    let body (d: int) =
        (innerPost @ peels |> List.map (pad d)) @ [ pad d $"{acc} = {acc} {opStr} {bodyExpr};" ]
    // The nest from level `k` down, at depth `d`.
    let rec nest (k: int) (d: int) : string list =
        let (var, lo, hi) = levels[k]
        let e = $"{level.IndexName}_e{k}"
        let isOuter = k = 0 && threaded
        if k = r - 1 then
            let header =
                if isOuter then
                    [ pad d $"BLADE_OMP_SIMD_REDUCTION({opStr}:{acc})"
                      pad d $"for (int64_t {var} = __olo; {var} < __ohi; ++{var}) {{" ]
                elif threaded then
                    [ pad d $"int64_t {var}_lo = {lo};"
                      pad d $"int64_t {e} = {hi};"
                      pad d $"if (!__byOuter && {e} >= {var}_lo) {{ const int64_t __s = {var}_lo, __len = {e} - __s + 1; {var}_lo = __s + (__len * __rt) / __rnt; {e} = __s + (__len * (__rt + 1)) / __rnt - 1; }}"
                      pad d $"BLADE_OMP_SIMD_REDUCTION({opStr}:{acc})"
                      pad d $"for (int64_t {var} = {var}_lo; {var} <= {e}; ++{var}) {{" ]
                else
                    [ pad d $"const int64_t {e} = {hi};"
                      pad d $"BLADE_OMP_SIMD_REDUCTION({opStr}:{acc})"
                      pad d $"for (int64_t {var} = {lo}; {var} <= {e}; ++{var}) {{" ]
            (rows |> List.map (pad d)) @ header @ body (d + 1) @ [ pad d "}" ]
        else
            let header =
                if isOuter then pad d $"for (int64_t {var} = __olo; {var} < __ohi; ++{var}) {{"
                else pad d $"for (int64_t {var} = {lo}, {e} = {hi}; {var} <= {e}; ++{var}) {{"
            [ header ] @ nest (k + 1) (d + 1) @ [ pad d "}" ]
    // The diagonals [kFrom, kEnd) in groups of `jam`; `whole` is a C++ condition under which a thread owns
    // complete diagonals (a run cut among threads is not jammed).
    let jammed (dg: DomainDiagonal) (kFrom: string) (kEnd: string) (whole: string option) (d: int) : string list =
        let kv, iv = $"{level.IndexName}_k", v 0
        let lo (k: string) = $"std::max<int64_t>({dg.ILo}LL, {k}{plus dg.JLo})"
        let hi (k: string) = $"std::min<int64_t>({dg.IHi}LL, {k}{plus dg.JHi})"
        let firstOfGroup, lastOfGroup = $"{kv}0", $"{kv}0 + {jam - 1}LL"
        let sum q = $"__gsum{q}"
        let ident = if opStr = "*" then $"static_cast<{elemStr}>(1)" else $"static_cast<{elemStr}>(0)"
        let cell (d: int) (into: string) =
            ($"const int64_t {v 1} = {iv} - {kv};" :: peels |> List.map (pad d)) @ [ pad d $"{into} = {into} {opStr} {bodyExpr};" ]
        let sums = [ 0 .. jam - 1 ] |> List.map sum
        [ pad d $"for (int64_t {kv}0 = {kFrom}; {kv}0 < {kEnd}; ) {{"
          // the rows every diagonal of the group has: the last one's first row to the first one's last
          pad (d + 1) $"const int64_t __glo = {lo lastOfGroup}, __ghi = {hi firstOfGroup};"
          pad (d + 1) $"""const bool __group = {(match whole with Some w -> w + " && " | None -> "")}{kv}0 + {jam}LL <= {kEnd} && __glo <= __ghi;"""
          pad (d + 1) $"for (int64_t __gk = 0; __gk < (__group ? {jam}LL : 1LL); ++__gk) {{"
          pad (d + 2) $"const int64_t {kv} = {kv}0 + __gk;"
          pad (d + 2) $"int64_t __from = {lo kv};"
          pad (d + 2) $"int64_t __to = {hi kv};" ]
        @ (match whole with
           | Some w -> [ pad (d + 2) $"if (!{w} && __to >= __from) {{ const int64_t __s = __from, __len = __to - __s + 1; __from = __s + (__len * __rt) / __rnt; __to = __s + (__len * (__rt + 1)) / __rnt - 1; }}" ]
           | None -> [])
        @ [ // a group's own rows in front of the shared run and behind it; without a group the whole run, once
            pad (d + 2) "for (int __side = 0; __side < (__group ? 2 : 1); ++__side) {"
            pad (d + 3) "const int64_t __a = __side == 0 ? __from : __ghi + 1;"
            pad (d + 3) "const int64_t __b = __group && __side == 0 ? __glo - 1 : __to;"
            pad (d + 3) $"BLADE_OMP_SIMD_REDUCTION({opStr}:{acc})"
            pad (d + 3) $"for (int64_t {iv} = __a; {iv} <= __b; ++{iv}) {{" ]
        @ cell (d + 4) acc
        @ [ pad (d + 3) "}"
            pad (d + 2) "}"
            pad (d + 1) "}"
            pad (d + 1) "if (__group) {"
            pad (d + 2) ($"{elemStr} " + (sums |> List.map (fun s -> $"{s} = {ident}") |> String.concat ", ") + ";")
            pad (d + 2) $"""BLADE_OMP_SIMD_REDUCTION({opStr}:{String.concat ", " sums})"""
            pad (d + 2) $"for (int64_t {iv} = __glo; {iv} <= __ghi; ++{iv}) {{" ]
        @ (sums |> List.indexed |> List.collect (fun (q, s) ->
            [ pad (d + 3) $"{{ const int64_t {kv} = {kv}0 + {q}LL;" ] @ cell (d + 4) s @ [ pad (d + 3) "}" ]))
        @ [ pad (d + 2) "}"
            pad (d + 2) (sums |> List.map (fun s -> $"{acc} = {acc} {opStr} {s};") |> String.concat " ")
            pad (d + 1) "}"
            pad (d + 1) $"{kv}0 += __group ? {jam}LL : 1LL;"
            pad d "}" ]
    let walk (d: int) : string list =
        match order with
        | DomainDiagonalOrder dg when jam > 1 ->
            if threaded then jammed dg "__olo" "__ohi" (Some "__byOuter") d
            else jammed dg $"{dg.KLo}LL" $"{dg.KHi + 1L}LL" None d
        | _ -> nest 0 d
    if not threaded then
        [ "{" ] @ (prelude |> List.map (pad 1)) @ walk 1 @ [ "}" ]
    else
        (ompApiUsedCell ()).Value <- true
        let ident = if opStr = "*" then $"static_cast<{elemStr}>(1)" else $"static_cast<{elemStr}>(0)"
        [ "{" ]
        @ [ pad 1 $"const int64_t __dlo = {outerLo}LL, __dn = {outerHi - outerLo + 1L}LL;"
            pad 1 "int __dT = blade_omp_get_max_threads();"
            pad 1 "if (__dT < 1) __dT = 1;"
            pad 1 $"{elemStr}* __dpart = new {elemStr}[__dT];"
            pad 1 $"for (int __t = 0; __t < __dT; ++__t) __dpart[__t] = {ident};"
            pad 1 "BLADE_OMP_PARALLEL_NUM_THREADS(__dT)"
            pad 1 "{"
            pad 2 "const int __rnt = blade_omp_get_num_threads();"
            pad 2 "const int __rt = blade_omp_get_thread_num();"
            pad 2 (if r = 1 then "const bool __byOuter = true;" else "const bool __byOuter = __dn >= (int64_t)__rnt;")
            pad 2 "const int64_t __olo = __byOuter ? __dlo + (__dn * __rt) / __rnt : __dlo;"
            pad 2 "const int64_t __ohi = __byOuter ? __dlo + (__dn * (__rt + 1)) / __rnt : __dlo + __dn;"
            // The thread's walk runs in a BY-VALUE closure: inside the outlined
            // region every captured array is a reference into shared memory, so
            // g++ re-read `x.data` through it per cell and turned the run's
            // contiguous loads into emulated gathers (vpextrq + vmovsd; band mt8
            // 1.9 ms against 0.7 ms serial). A per-thread copy of each captured
            // Array header (pointer + extents, never the pool) keeps them in
            // registers. `mutable`: a called wrapper may take an `Array&`. The
            // fold kernel writes no capture (BL4005 refuses a captured write in
            // an omp body), so the copies are read-only in effect.
            pad 2 $"const {elemStr} __dacc = [=]() mutable -> {elemStr} {{"
            pad 3 $"{elemStr} __dacc = {ident};" ]
        // (inside: a pointer the closure held would be read again per cell, as `x.data` was)
        @ (prelude |> List.map (pad 3))
        @ walk 3
        @ [ pad 3 "return __dacc;"
            pad 2 "}();"
            pad 2 "if (__rt < __dT) __dpart[__rt] = __dacc;"
            pad 1 "}"
            pad 1 $"for (int __t = 0; __t < __dT; ++__t) {name} = {name} {opStr} __dpart[__t];"
            pad 1 "delete[] __dpart;"
            "}" ]

/// `blade plan` / comment text for a plan's bounds: `i in [0, 10], j in
/// [max(0, i - 2), min(10, i + 2)]` in the struct's own field names.
let domainPlanSummary (plan: DomainPlan) : string =
    let names = plan.Levels |> List.map _.Field |> Array.ofList
    let v k = names[k]
    let ends isLower (b: DomainBound) =
        let s = (domainBoundCpp v isLower b).Replace("std::max<int64_t>", "max").Replace("std::min<int64_t>", "min")
        System.Text.RegularExpressions.Regex.Replace(s, @"(\d)LL\b", "$1")
    plan.Levels
    |> List.map (fun lvl -> $"{lvl.Field} in [{ends true lvl.Lo}, {ends false lvl.Hi}]")
    |> String.concat ", "

/// Generate the element binding expression for a single array at a loop level
/// Returns (cppCode, newPeeledName) where newPeeledName is used for subsequent levels
///
/// `rawRowPeel`: when true, a
/// peel that leaves exactly ONE dimension is emitted as a raw
/// `T* BLADE_RESTRICT row = parent.data[i];` instead of the `Array<T,1>` wrapper.
/// The caller (`restrictPeelSites`) is what establishes the precondition: the
/// peeled local must be consumed EXCLUSIVELY by a deeper scalar-leaf peel
/// (`row[j]`), whose rendered text is byte-identical for a wrapper and a raw
/// pointer. Never set for a local that escapes as an `Array<T,1>` value (fiber
/// kernels, `.extents[0]` intrinsic bounds, streamed binds, captures).
///
/// Soundness of the qualifier itself: every kernel output is a fresh
/// `allocate<>`/`allocate_strict<>` pool, so no written pointer ever aliases a
/// read row; read/read aliasing (`f(A, A)`) is permitted under restrict.
let genElementBindingPeel (rawRowPeel: bool) (level: LoopIndexBinding) (elem: ElementBinding) (currentName: string)
    : string * string =
    match elem.Virtual with
    | VirtualRange offset when
        (level.Extent.IsIRCompoundMask) &&
        (match elem.SlotTag with Some t when t.StartsWith "__halowin|" -> true | _ -> false) ->
        // halo<CompoundIdx<m>>: the kernel param is a POINTER into the
        // materialized compound index's contiguous rank_to_tuple table at the
        // CENTER cell (ordinal i + start). Body reads w(o) then step it by a
        // signed subscript (IRHaloUnhash: `w[(o)][0]`) -- param-local, so the
        // reads survive kernel lifting to a standalone function. The interior
        // bound shrink is on the loop header (StrictOffset).
        let centerExpr =
            match offset with
            | None -> level.IndexName
            | Some (IRLit (IRLitInt n)) -> $"({level.IndexName} + {(int64LiteralToCpp n)})"
            | Some off -> $"({level.IndexName} + {(exprToCpp Map.empty off)})"
        let code =
            $"const std::array<size_t, 1>* {elem.ParamName} = &{elem.ArrayName}_cidx->rank_to_tuple[{centerExpr}];"
        (code, elem.ParamName)
    | VirtualRange _ when (domainPlanOfLevel level).IsSome ->
        // range<R> over a closed-form static-struct domain: the level is the
        // affine nest genDomainLoopHeader renders, and each kernel param binds
        // its FIELD's loop variable -- the coordinate itself, no key table.
        (sprintf "int64_t %s = %s;" elem.ParamName (domainFieldVar level elem.RankComponent), elem.ParamName)
    | VirtualRange _ when (match level.Extent with IRCompoundMask _ | IRSparseKeys _ -> true | _ -> false) ->
        // range<CompoundIdx<m>> / range<SparseIdx<keys>>: ONE loop level over
        // the present cells (compound: lex order; sparse: given key order); each
        // kernel param binds one COORDINATE of the current cell's tuple via
        // the materialized index's O(1) unhash (rank_to_tuple lookup). The
        // index variable `<name>_cidx` is emitted by the caller's
        // materialization step (genCompoundIndexFromMask) before the nest.
        // Offsets are not meaningful on a masked product space; TypeCheck
        // never produces one for a compound range slot.
        let code = $"int64_t {elem.ParamName} = {elem.ArrayName}_cidx->unhash({level.IndexName})[{elem.RankComponent}];"
        (code, elem.ParamName)
    | VirtualRange offset ->
        // range<I>: kernel param gets the loop index, plus offset if present.
        //
        // MULTI-RANK SLOTS LAND HERE TOO: a level of range<SymIdx<r,N>> /
        // range<AntisymIdx<r,N>> (or of any triangular nest) counts in its
        // left-justified row, so the param is the ABSOLUTE canonical
        // coordinate -- the loop counter plus the levels it is measured from
        // plus the strict step, the expression the RealArray arm's case (1)
        // builds (docs/formalism.md 7.3: the kernel receives the canonical
        // tuple i1 <= ... <= ir, strict for AntisymIdx). A plain level has no
        // dependencies and no strict step, so its param is the counter.
        // Interp.Loops.peelElement and EmitLlvm.applyToArr bind the same value.
        //
        // The binding must be int64_t, NOT size_t: the param is Int64-typed in
        // Blade (and the standalone lambda signature), and a size_t binding
        // makes negative intermediates wrap unsigned before any Float64
        // conversion -- 0.5 * (i - 1) at i=0 came out as 0.5 * 2^64-1.
        // Same signedness rule for the unhash and reverse arms above/below.
        let counter =
            let depParts = level.BoundDependencies |> List.map (sprintf "__i%d")
            let offsetParts = if level.StrictOffset > 0 then [string level.StrictOffset] else []
            match depParts @ offsetParts with
            | [] -> level.IndexName
            | shifts -> $"""({level.IndexName} + {(String.concat " + " shifts)})"""
        let valueExpr =
            match offset with
            | None -> counter
            | Some (IRLit (IRLitInt n)) -> $"({counter} + {(int64LiteralToCpp n)})"
            | Some off -> $"({counter} + {(exprToCpp Map.empty off)})"
        let code = $"int64_t {elem.ParamName} = {valueExpr};"
        (code, elem.ParamName)
    | VirtualReverse ->
        // reverse<I>: kernel param gets (extent - 1 - i)
        let extentStr =
            match level.Extent with
            | IRLit (IRLitInt n) -> string n
            | _ -> $"{elem.ArrayName}.extents[{elem.DimIndex}]"
        let code = $"int64_t {elem.ParamName} = ({extentStr} - 1 - {level.IndexName});"
        (code, elem.ParamName)
    | RealArray when level.FusedRank.IsSome ->
        // Arc 1 fused JOINT level (see IRLoopStructure.fuseJointSLevels): this single loop
        // level spans the argument's whole plain-dense S-block (d dims), so the
        // grouped triangular iteration ranges over whole argument index tuples --
        // the joint symmetry, the only one an identity group licenses
        // (docs/formalism.md section 12.4). The loop var is left-justified-relative
        // under triangular chaining, so component 0 first shifts it to the
        // ABSOLUTE compound coordinate p (deps + strict offset, mirroring the
        // dense arm's case 1) and binds it once per (level, array); every
        // component then decodes its per-dim coordinate row-major
        //   coord_rc = (p / prod_{j>rc} n_j) % n_rc
        // (matching lex enumeration and the storage bijection) and peels
        // exactly one dimension of the array.
        let d = level.FusedRank.Value
        let rc = elem.RankComponent
        let extAt j = $"{elem.ArrayName}.extents[{j}]"
        let strideAfter k =
            if k >= d - 1 then "1"
            else [k + 1 .. d - 1] |> List.map extAt |> String.concat " * "
        let pAbs = $"__p{level.Level}_a{elem.ArrayPosition}"
        let pAbsDecl =
            if rc = 0 then
                let depParts = level.BoundDependencies |> List.map (sprintf "__i%d")
                let offsetParts = if level.StrictOffset > 0 then [string level.StrictOffset] else []
                let sum =
                    match depParts @ offsetParts with
                    | [] -> level.IndexName
                    | shifts -> $"""{level.IndexName} + {(String.concat " + " shifts)}"""
                $"size_t {pAbs} = {sum}; "
            else ""
        let coordName = $"{pAbs}_c{rc}"
        let coordExpr =
            if d = 1 then pAbs
            elif rc = 0 then $"{pAbs} / ({(strideAfter 0)})"
            elif rc = d - 1 then sprintf "%s %% %s" pAbs (extAt rc)
            else sprintf "(%s / (%s)) %% %s" pAbs (strideAfter rc) (extAt rc)
        let levelsConsumed = rc + 1
        let resultRank = elem.ArrayRank - levelsConsumed
        let elemTypeStr = elemTypeToCpp elem.ArrayElemType
        let newName = $"{currentName}__{level.IndexName}_{rc}"
        let peel =
            if resultRank <= 0 then
                $"{elemTypeStr} {newName} = {currentName}[{coordName}];"
            elif rawRowPeel then
                // resultRank = 1 and every consumer is `newName[j]`: drop the
                // wrapper for a restrict-qualified row pointer.
                $"{elemTypeStr}* BLADE_RESTRICT {newName} = {currentName}.data[{coordName}];"
            else
                rowView elemTypeStr resultRank newName currentName coordName
        let code = $"{pAbsDecl}size_t {coordName} = {coordExpr}; {peel}"
        (code, newName)
    | RealArray when (match level.Extent with IRCompoundMask _ | IRSparseKeys _ -> true | _ -> false) ->
        // Tabulated (compound/sparse) axis: peel the present-cell index `r` against the COMPACT
        // buffer (.data), not the dense .extents grid. A compound axis has no
        // bound-dependency / strict shifts (it is its own group) and the compound
        // level is the array's first level, so the index is just the loop var.
        // With no trailing dims (all-dims mask, resultRank <= 0) this is the
        // scalar leaf data[r]; with a trailing dim it yields the trailing ROW
        // (data + r*trailing_stride), a base pointer where only the peel of the
        // trailing level reads it (rawRowPeelSites), else an array. Ragged trailing (variable
        // per-cell extent) needs a cell_offset table and is not yet emitted.
        let levelsConsumed = elem.RankComponent + 1
        let resultRank = elem.ArrayRank - levelsConsumed
        let elemTypeStr = elemTypeToCpp elem.ArrayElemType
        let r = level.IndexName
        let newName = $"{currentName}__{r}"
        let code =
            if resultRank <= 0 then
                $"{elemTypeStr} {newName} = {currentName}.data[{r}];"
            // several trailing axes: the block, peeled as an array of rows is
            elif resultRank >= 2 then
                $"auto {newName} = nested_array_utilities::block_at({currentName}, {r});"
            elif not rawRowPeel then
                $"Array<{elemTypeStr}, 1> {newName} = {{ {currentName}.data + {r} * {currentName}.trailing_stride, &{currentName}.trailing_stride }};"
            else
                $"{elemTypeStr}* BLADE_RESTRICT {newName} = {currentName}.data + {r} * {currentName}.trailing_stride;"
        (code, newName)
    | RealArray ->
        // After indexing once, remaining rank decreases
        let levelsConsumed = elem.RankComponent + 1  // How many levels of this array consumed so far
        let resultRank = elem.ArrayRank - levelsConsumed
        let elemTypeStr = elemTypeToCpp elem.ArrayElemType
        
        // Array index into THIS level, distinguished by whether the array has
        // already been peeled (sliced) at an outer level:
        //  (1) ORIGINAL array (currentName == elem.ArrayName): still flat, so
        //      the index is the ABSOLUTE coordinate = loop var + sum of
        //      bound-dependency vars + strict offset (producer-style flat
        //      read, e.g. A[__i1 + __i0]).
        //  (2) ALREADY-SLICED sub-array: each outer peel already consumed its
        //      index via `data[__ik]`, so the within-row index is the LOCAL
        //      loop var alone -- re-adding dependency vars double-counts the
        //      outer index and reads out of bounds (the compact-symmetric
        //      elementwise-read bug: sym____i0[__i1 + __i0] should be
        //      sym____i0[__i1]).
        //      StrictOffset is likewise dropped: a peeled row of a
        //      strict-packed array is ALREADY diagonal-free (build_skeleton
        //      seeds each antisym child at `i + lastIndex + 1` and shortens
        //      the row to match, so the 0-based loop var IS the slot); adding
        //      the strict offset would walk one cell past the row's canonical
        //      span, off the pool's end on the last row. (canon_left_justify,
        //      cpp:863, uses p[k] - p[k-1] - 1 for strict; this is that
        //      expression left-justified.)
        let isSliced = currentName <> elem.ArrayName
        let arrayIndex =
            if isSliced then level.IndexName   // outer index + strictness baked into the row
            else
            let depParts = level.BoundDependencies |> List.map (sprintf "__i%d")
            let offsetParts = if level.StrictOffset > 0 then [string level.StrictOffset] else []
            match depParts @ offsetParts with
            | [] -> level.IndexName
            | shifts -> $"""{level.IndexName} + {(String.concat " + " shifts)}"""
        
        let newName = $"{currentName}__{level.IndexName}"
        let code =
            if resultRank <= 0 then
                // Scalar leaf: peel returns the element value directly.
                $"{elemTypeStr} {newName} = {currentName}[{arrayIndex}];"
            elif rawRowPeel then
                // resultRank = 1 and the ONLY consumer is the deeper
                // scalar-leaf peel `newName[__ik]` -- which renders identically
                // against a raw pointer and against the wrapper's operator[].
                // Dropping the wrapper hands g++ a restrict-qualified row and,
                // with the output row hoisted the same way, a provable
                // no-alias pair.
                $"{elemTypeStr}* BLADE_RESTRICT {newName} = {currentName}.data[{arrayIndex}];"
            else
                // Sub-array peel: construct a wrapper so the sub still
                // carries shape information (.extents shifted one level
                // deeper). The wrapper's data pointer comes from indexing
                // the parent's data; the extents pointer is parent's
                // extents+1. Indexing transparency works through operator[].
                rowView elemTypeStr resultRank newName currentName arrayIndex
        (code, newName)

/// `BLADE_DIRECT_ROWS` (rule `direct-rows`): does the peel of `elem` at the nest's INNERMOST level read its row as a run
/// of the pool, `A.data[0] + i * A.extents[1]`, instead of loading the row's pointer from the row table?
///
/// Why: a kernel that takes a short row (the coordinates of a point) has no loop of its own, so the nest's innermost
/// loop is the one to vectorize. A pointer loaded per iteration makes every read of the row a gather through a
/// gathered pointer, which g++ does not do; with the run it is a strided load.
///
/// Why it is the same address: every plain dense array is one pool in row-major order (nested_array_utilities.hpp,
/// `pool_base`), and so is every block that an outer peel leaves. `ElementBinding.RowsAreRuns` is the proof that this
/// axis and the row's are plain. The table that has holes is the window of a streamed source, whose nests run as a slab
/// (`MpiSlab`): the caller asks for none there. `extents` and not the declared length: the array knows its own.
let directRowCandidate (level: LoopIndexBinding) (elem: ElementBinding) : bool =
    elem.RowsAreRuns && level.FusedRank.IsNone

/// A candidate, with the switch on.
let directRowPeel (level: LoopIndexBinding) (elem: ElementBinding) : bool =
    directRowCandidate level elem && Blade.OptimizeGates.directRowsEnabled ()

/// The text of that peel, from the text of the ordinary one's parts.
let genDirectRowPeel (level: LoopIndexBinding) (elem: ElementBinding) (currentName: string) : string * string =
    let shifts =
        if currentName <> elem.ArrayName then []   // a peeled block: its index is the loop variable alone (genElementBindingPeel)
        else (level.BoundDependencies |> List.map (sprintf "__i%d")) @ (if level.StrictOffset > 0 then [string level.StrictOffset] else [])
    let index = String.concat " + " (level.IndexName :: shifts)
    let newName = $"{currentName}__{level.IndexName}"
    ($"Array<{(elemTypeToCpp elem.ArrayElemType)}, 1> {newName} = {{ {(denseBlockAddress currentName 2 [index])}, {currentName}.extents + 1 }};",
     newName)

/// `blade plan`'s line for the operands `directRowCandidate` found in one nest.
let recordDirectRows (subject: string) (arrays: string list) : unit =
    let names = arrays |> List.map (sprintf "`%s`") |> String.concat ", "
    if arrays.IsEmpty then ()
    elif Blade.OptimizeGates.directRowsEnabled () then
        recordCodegenDecision "direct-rows" subject Blade.Effects.Applied
            [ $"the innermost loop reads the rows of {names} as runs of the pool, not through the row table: strided loads, which can vectorize" ]
    else
        recordCodegenDecision "direct-rows" subject (Blade.Effects.Declined "disabled by BLADE_DIRECT_ROWS")
            [ $"the innermost loop loads each row's pointer of {names} from the row table" ]

/// Wrapper-preserving entry point. Kept as the public name so out-of-module
/// callers (unit tests) are unaffected; the in-module nest emitters call
/// `genElementBindingPeel` with the analysed flag.
let genElementBindingNew (level: LoopIndexBinding) (elem: ElementBinding) (currentName: string)
    : string * string =
    genElementBindingPeel false level elem currentName

/// The set of `(nest level index, ArrayPosition)` sites whose peel may drop
/// the `Array<T,1>` wrapper for a raw `T* BLADE_RESTRICT` row pointer. Qualifies
/// only when the emission context PROVES the peeled local is consumed
/// exclusively via `name[subscript]`:
///   1. the peel leaves exactly one dimension (`resultRank = 1`), and
///   2. the chain successor (same ArrayPosition, higher RankComponent, at this
///      level or deeper) is a RealArray peel bottoming out at a SCALAR leaf
///      (`name[__ik]`) -- every level of a real-array chain shares the SAME
///      `ParamVarId`, so the successor's name overwrites this one in
///      `paramFinalNames` and the intermediate never reaches the kernel body,
///   3. no level up to and including this one is a tabulated (compound/sparse)
///      axis -- that arm's peel emits `parent.data + ...`, whose parent must
///      stay a wrapper.
///
/// Elements sharing `(ArrayName, RankComponent)` at one level emit the SAME
/// C++ declaration name (`f(A, A)` dedup via `declaredNames`), so the decision
/// is per-group and granted only when every member qualifies -- else two
/// positions would emit two DIFFERENT declarations of one name (redeclaration
/// error).
///
/// `tabulatedHeads`: the head level of a compound or sparse array with one
/// trailing axis qualifies by 1 and 2 as well (its row is a raw pointer into the
/// compact buffer); any other consumer gets the row as an `Array<T,1>`.
let private rawPeelSites (tabulatedHeads: bool) (bindings: LoopIndexBinding list) : Set<int * int> =
    let arr = List.toArray bindings
    let n = arr.Length
    let isTabulated (b: LoopIndexBinding) =
        match b.Extent with IRCompoundMask _ | IRSparseKeys _ -> true | _ -> false
    let isReal (e: ElementBinding) = e.Virtual.IsRealArray
    let chainEligible (li: int) (e: ElementBinding) =
        if not (isReal e) then false
        elif e.ArrayRank - (e.RankComponent + 1) <> 1 then false
        elif [ for lj in 0 .. li do
                 for e2 in arr[lj].Elements do
                   if e2.ArrayPosition = e.ArrayPosition && e2.RankComponent <= e.RankComponent then
                     yield isTabulated (arr[lj]) && not (tabulatedHeads && lj = li && e.RankComponent = 0) ] |> List.exists id then false
        else
            let successors =
                [ for lj in li .. n - 1 do
                    for e2 in arr[lj].Elements do
                      if e2.ArrayPosition = e.ArrayPosition && e2.RankComponent > e.RankComponent then
                        yield (arr[lj], e2) ]
            match successors with
            | [ (b2, e2) ] ->
                isReal e2
                && e2.RankComponent = e.RankComponent + 1
                && e2.ArrayRank - (e2.RankComponent + 1) <= 0
                && not (isTabulated b2)
            | _ -> false
    seq {
        for li in 0 .. n - 1 do
            for (_, grp) in arr[li].Elements |> List.groupBy (fun e -> (e.ArrayName, e.RankComponent)) do
                if grp |> List.forall (chainEligible li) then
                    for e in grp do yield (li, e.ArrayPosition)
    } |> Set.ofSeq

let restrictPeelSites = rawPeelSites false
/// restrictPeelSites and the heads of tabulated arrays: what a nest's peels ask.
let rawRowPeelSites = rawPeelSites true

/// Streamed-source element binding: the source is a `alias.stream` provider
/// read -- NO materialized array exists, so instead of peeling, accumulate
/// this level's ABSOLUTE site coordinate, and at the FIBER level (exactly
/// one trailing axis remaining) emit the provider's in-nest fiber read into
/// this element's dedicated buffer plus a rank-1 wrapper bind (the same
/// `Array<T,1>` shape a fiber peel would produce, so the kernel body is
/// untouched). Returns (lines, Some wrapperName at the fiber level, updated
/// accumulated site coordinates).
let genElementBindingStreamed (level: LoopIndexBinding) (elem: ElementBinding) (spec: ProviderReadSpec) (accSites: string list)
    : string list * string option * string list =
    let fiberGen =
        match Blade.ProviderRegistry.tryFind spec.Provider with
        | Some p ->
            (match p.GenStreamFiber with
             | Some g -> g
             | None -> raise (Blade.Diagnostics.BladeDiagnosticException (Blade.Diagnostics.Codes.backendLimit Blade.Ast.noSpan ($"provider '{spec.Provider}' does not support streamed reads (variable '{spec.VarName}')"))))
        | None -> raise (Blade.Diagnostics.BladeDiagnosticException (Blade.Diagnostics.Codes.backendLimit Blade.Ast.noSpan ($"provider '{spec.Provider}' is not registered")))
    let litExtents =
        spec.VarType.IndexTypes
        |> List.collect (fun ix -> List.replicate ix.Rank ix.Extent)
        |> List.map (fun e ->
            match e with
            | IRLit (IRLitInt n) -> n
            | _ -> raise (Blade.Diagnostics.BladeDiagnosticException (Blade.Diagnostics.Codes.backendLimit Blade.Ast.noSpan ($"streamed variable '{spec.VarName}' requires literal extents"))))
    let elemTypeStr = elemTypeToCpp elem.ArrayElemType
    let bufName = $"{elem.ArrayName}_fb_p{elem.ArrayPosition}"
    let emitFiber (sites: string list) (newName: string) : string list =
        fiberGen spec.FilePath spec.VarName elem.ArrayName bufName sites spec.VarType
        @ [ $$"""Array<{{elemTypeStr}}, 1> {{newName}} = { {{bufName}}, {{elem.ArrayName}}_fiber_ext };""" ]
    match elem.Virtual with
    | RealArray when level.FusedRank.IsSome ->
        // Fused joint level (identity-group comm over multi-dim sites): keep
        // the absolute-compound-coordinate shift and the row-major per-dim
        // decode, but with LITERAL extents (there is no array to consult),
        // and replace the chained peels with coordinate accumulation.
        let d = level.FusedRank.Value
        let rc = elem.RankComponent
        let strideAfter k =
            if k >= d - 1 then 1L
            else [k + 1 .. d - 1] |> List.fold (fun acc j -> acc * litExtents[j]) 1L
        let pAbs = $"__p{level.Level}_a{elem.ArrayPosition}"
        let pAbsDecl =
            if rc = 0 then
                let depParts = level.BoundDependencies |> List.map (sprintf "__i%d")
                let offsetParts = if level.StrictOffset > 0 then [string level.StrictOffset] else []
                let sum =
                    match depParts @ offsetParts with
                    | [] -> level.IndexName
                    | shifts -> $"""{level.IndexName} + {(String.concat " + " shifts)}"""
                [ $"size_t {pAbs} = {sum};" ]
            else []
        let coordName = $"{pAbs}_c{rc}"
        let coordExpr =
            if d = 1 then pAbs
            elif rc = 0 then $"{pAbs} / {strideAfter 0}UL"
            elif rc = d - 1 then sprintf "%s %% %dUL" pAbs (litExtents[rc])
            else sprintf "(%s / %dUL) %% %dUL" pAbs (strideAfter rc) (litExtents[rc])
        let coordDecl = $"size_t {coordName} = {coordExpr};"
        let resultRank = elem.ArrayRank - (rc + 1)
        let sites' = accSites @ [coordName]
        if resultRank <= 0 then
            raise (Blade.Diagnostics.BladeDiagnosticException (Blade.Diagnostics.Codes.backendLimit Blade.Ast.noSpan ($"streamed variable '{spec.VarName}': elementwise consumption is not stream-eligible -- use a fiber kernel (rank-1 array parameter over the trailing axis) or bind with .read")))
        elif resultRank = 1 then
            let newName = $"{elem.ArrayName}__{level.IndexName}_{rc}"
            (pAbsDecl @ [coordDecl] @ emitFiber sites' newName, Some newName, sites')
        else
            (pAbsDecl @ [coordDecl], None, sites')
    | RealArray ->
        // Plain dense/triangular level: the ABSOLUTE coordinate (the source
        // is never sliced -- deps + strict offset always apply).
        let arrayIndex =
            let depParts = level.BoundDependencies |> List.map (sprintf "__i%d")
            let offsetParts = if level.StrictOffset > 0 then [string level.StrictOffset] else []
            match depParts @ offsetParts with
            | [] -> level.IndexName
            | shifts -> $"""{level.IndexName} + {(String.concat " + " shifts)}"""
        let resultRank = elem.ArrayRank - (elem.RankComponent + 1)
        let sites' = accSites @ [arrayIndex]
        if resultRank <= 0 then
            raise (Blade.Diagnostics.BladeDiagnosticException (Blade.Diagnostics.Codes.backendLimit Blade.Ast.noSpan ($"streamed variable '{spec.VarName}': elementwise consumption is not stream-eligible -- use a fiber kernel (rank-1 array parameter over the trailing axis) or bind with .read")))
        elif resultRank = 1 then
            let newName = $"{elem.ArrayName}__{level.IndexName}"
            (emitFiber sites' newName, Some newName, sites')
        else
            ([], None, sites')
    | _ ->
        raise (Blade.Diagnostics.BladeDiagnosticException (Blade.Diagnostics.Codes.backendLimit Blade.Ast.noSpan ($"streamed variable '{spec.VarName}': virtual/compound binding shapes are not stream-eligible")))

/// The emission state's `Tables.StreamBufDecls` (CppEmission, CodeGenState.fs).
let streamBufDeclsCell () : Set<string> ref = (emission ()).Tables.StreamBufDecls

/// Streamed inputs across a set of leaf nests: the streamed map restricted
/// to their inputs, plus the per-argument fiber destination buffer
/// declarations to emit before the (merged) nest -- skipping buffers already
/// declared earlier in this program. Shared by the single-leaf and fused
/// paths so buffer naming cannot drift.
///
/// Third result: the buffer names THIS call newly declared. Callers running
/// under a deterministic-deallocation scope register them there: a
/// declaration emitted inside a function/loop body is scope-local -- its
/// C++ name dies at the closing brace -- so the frame must both delete[] it
/// on scope exit (a loop-frame declaration re-executes its `new` every
/// iteration, making the per-iteration delete a recycle) and retire it from
/// the dedup set above, or a later nest in a DIFFERENT scope would skip the
/// declaration and reference an out-of-scope name. Main-top declarations
/// (no live frame) keep the program-lifetime status quo.
let streamedNestSetup (streamedArrays: Map<string, ProviderReadSpec>) (ind: string) (leafCgs: LoopNestCodeGen list) : Map<string, ProviderReadSpec> * string list * string list =
    let streamedMap =
        leafCgs
        |> List.collect (_.InputArrayNames)
        |> List.distinct
        |> List.choose (fun n -> Map.tryFind n streamedArrays |> Option.map (fun s -> (n, s)))
        |> Map.ofList
    let declared =
        if Map.isEmpty streamedMap then []
        else
            let cell = streamBufDeclsCell ()
            leafCgs
            |> List.collect (_.Bindings)
            |> List.collect (_.Elements)
            |> List.choose (fun e ->
                match Map.tryFind e.ArrayName streamedMap with
                | Some spec when e.ArrayRank - (e.RankComponent + 1) = 1 ->
                    let bufName = $"{e.ArrayName}_fb_p{e.ArrayPosition}"
                    if Set.contains bufName cell.Value then None
                    else
                        cell.Value <- Set.add bufName cell.Value
                        let elemCpp = elemTypeToCpp e.ArrayElemType
                        let fiberLen =
                            match (List.last spec.VarType.IndexTypes).Extent with
                            | IRLit (IRLitInt n) -> n
                            | _ -> raise (Blade.Diagnostics.BladeDiagnosticException (Blade.Diagnostics.Codes.backendLimit Blade.Ast.noSpan ($"streamed variable '{spec.VarName}' requires literal extents")))
                        Some ($"{ind}{elemCpp}* {bufName} = new {elemCpp}[{fiberLen}];", bufName)
                | _ -> None)
            |> List.distinct
    (streamedMap, declared |> List.map fst, declared |> List.map snd)

/// The dynamic schedule over the rows of `outer`: runs of rows where their number is a
/// literal, else single rows (a run-time bound is hoisted under a name this place does
/// not know).
let dynamicRowsPragma (outer: LoopIndexBinding) : string =
    match outer.Extent with
    | IRLit (IRLitInt n) when n > 0L -> $"BLADE_OMP_PARALLEL_FOR_DYNAMIC_ROWS({n})"
    | _ -> "BLADE_OMP_PARALLEL_FOR_DYNAMIC"

/// The fewest iterations the outer levels of a nest must have for its innermost level
/// to stay out of a collapse. With 128, a team of 16 threads is at most 9 / 8 out of
/// balance; the vector loop gained 1.3x where the cells are cheapest.
[<Literal>]
let private collapseRowsFloor = 128L

/// May the innermost level of this nest be left out of its collapse? A collapsed nest
/// has one counter for all its levels, from which g++ recomputes the inner ones, and the
/// loop over it is not vectorized ("unsupported use in stmt"). So a nest that would
/// collapse to its last level keeps that level as an ordinary loop when the levels outside
/// it are known to have collapseRowsFloor iterations.
let private collapseSparesInnermost (bindings: LoopIndexBinding list) : bool =
    let rectangular (b: LoopIndexBinding) = b.BoundDependencies.IsEmpty && b.StrictOffset = 0
    bindings.Length >= 2
    && Blade.OptimizeGates.collapseRowsEnabled ()
    && bindings |> List.forall (fun b -> rectangular b && b.IsParallel)
    && (let outer = bindings |> List.take (bindings.Length - 1)
        let counts = outer |> List.map (fun b -> match b.Extent with IRLit (IRLitInt n) -> Some (bigint n) | _ -> None)
        counts |> List.forall _.IsSome
        && (counts |> List.choose id |> List.fold (*) (bigint 1)) >= bigint collapseRowsFloor)

/// Decide the OpenMP pragma for a loop NEST, based on the bound structure of
/// its levels.
///
///   - RECTANGULAR leading levels (BoundDependencies empty AND StrictOffset =
///     0) that are also COLLAPSE-ELIGIBLE fuse into
///     `#pragma omp parallel for collapse(d)`, d = count of leading
///     rectangular+eligible levels (d >= 2 to be worth it) -- valuable for
///     short outer dimensions (a 3x3x3 nest exposes only 3 threads without
///     collapse, 27 with collapse(3)).
///   - TRIANGULAR levels (inner bound depends on outer indices, e.g. j < N -
///     i) are non-rectangular, so `collapse` is unsafe; only the OUTERMOST
///     loop is parallelized, with `schedule(dynamic)` since triangular work
///     is unbalanced across the outer index.
///
/// COLLAPSE-ELIGIBILITY is a real gate, not a formality: OpenMP 5.0 permits
/// intervening code between collapsed loop headers (Blade's per-level element
/// peels rely on this, and gcc compiles/threads it correctly -- verified
/// serial-identical across repeated 4-thread runs), but code with
/// cross-iteration side effects (an OMP API call, a batch boundary) is NOT
/// permitted and makes the level collapse-INELIGIBLE; see the
/// collapseEligible predicate below for the exact rule.
///
/// THE INNERMOST LEVEL STAYS OUT OF THE COLLAPSE when the levels outside it have
/// enough iterations of their own (collapseSparesInnermost).
///
/// Returns the pragma string (with trailing newline+indent) for the OUTERMOST
/// loop, or "" if the nest should not be parallelized. Inner loops never carry
/// a pragma. The decision is driven entirely by per-level bound structure
/// already present in the bindings -- no index-type tag is consulted, so new
/// index types get a sensible strategy from their bound shape automatically.
let genNestPragma (bindings: LoopIndexBinding list) (pragmaIndent: string) : string =
    match bindings with
    | [] -> ""
    | outer :: rest ->
        // BUILD KNOB. Every construct this function can return creates a TEAM,
        // so a serial-emission build returns "" from all of them -- the same
        // answer an unlicensed nest gets, which is the point: the nest is then
        // byte-identical to the one the same source without `omp` produces.
        // The decline is NOT silent: the caller's `ompSuppressedMarker` names
        // this knob (see `ompThreadsSuppressedReason`). See
        // `ompThreadEmissionEnabled` for why the licence stays in source.
        if not (ompThreadEmissionEnabled ()) then ""
        elif not outer.IsParallel then ""
        // a closed-form domain level's cell counter is sequential (pragmaLevelOf)
        elif (domainPlanOfLevel outer).IsSome then ""
        else
            // A level is "rectangular" iff its bound is independent of outer indices.
            let isRectangular (b: LoopIndexBinding) =
                b.BoundDependencies.IsEmpty && b.StrictOffset = 0
            // COLLAPSE-ELIGIBILITY GATE. Currently equals rectangularity, but is
            // a SEPARATE predicate by design: it is the single extension point
            // for the future "no inter-level injection" constraint (see header).
            // When a binding gains an inter-level-injection marker (batch
            // boundary, streaming stage), add that exclusion HERE -- e.g.
            //   isRectangular b && not b.HasInterLevelInjection
            // and the collapse prefix below will correctly stop before it.
            // A level must also be LICENSED by the `omp(a: n)` depth to join the
            // collapse: `n` is a per-argument permission ("up to n dimensions of
            // this argument may carry threads"), and collapse(d) threads all d
            // fused levels. Without this the depth was inert -- `omp(a: 1)` on a
            // 2-level nest emitted collapse(2), threading a dimension belonging
            // to an argument that granted nothing. IsParallel carries the
            // licence per level (IRStorage.buildLoopNestCodeGen).
            let collapseEligible (b: LoopIndexBinding) =
                isRectangular b && b.IsParallel
            // Collapse depth = length of the leading prefix that is BOTH
            // rectangular and collapse-eligible. (takeWhile stops at the first
            // level failing either condition -- that is the gate doing its job.)
            let fullDepth =
                bindings |> List.takeWhile collapseEligible |> List.length
            let collapseDepth = if collapseSparesInnermost bindings then fullDepth - 1 else fullDepth
            // Any triangular level anywhere below the outer loop means the
            // per-outer-iteration work is unbalanced (inner extents shrink with
            // the outer index), so dynamic scheduling is warranted.
            let hasTriangularBelow =
                rest |> List.exists (fun b -> not (isRectangular b))
            if collapseDepth >= 2 then
                // Perfect, collapse-eligible rectangular prefix of >=2 levels:
                // fuse them. (A collapsed rectangular prefix is balanced; static.)
                $"BLADE_OMP_PARALLEL_FOR_COLLAPSE({collapseDepth})\n{pragmaIndent}"
            elif hasTriangularBelow then
                // Outer loop rectangular (or single), but triangular work below:
                // parallelize the outer loop with dynamic schedule for balance.
                //
                // THE OUTER LOOP STAYS ASCENDING, AND THAT IS THE LOAD-BALANCING
                // CHOICE, NOT THE ABSENCE OF ONE. A performance audit proposed
                // emitting this level DESCENDING (`for (i = n; i-- > 0;)`) on the
                // theory that OpenMP hands out `schedule(dynamic)` chunks in
                // iteration order, so descending would be largest-chunk-first
                // (the LPT heuristic). That is backwards for the loop shape this
                // arm actually governs, and reversing would PESSIMIZE it:
                //
                //   * `genForLoopHeader` renders a triangular level as
                //     `for (__i1 = 0; __i1 < N - __i0; __i1++)` -- the bound
                //     SUBTRACTS the outer index. Work per outer iteration is
                //     therefore DECREASING in `__i0` (at rank 3: ~C(N-i, 2)).
                //     Ascending order already hands out the largest chunk first.
                //   * The makespan of dynamic list-scheduling is about
                //     `ideal + (duration of the LAST chunk started)`. Ascending
                //     ends on the 1-cell row; descending ends on the ~C(N,2)-cell
                //     row, i.e. it converts the audit's own good bound into the
                //     bad one it was trying to escape.
                //
                // Verified against emitted C++ for a rank-3 `comm(x, y, z)` nest
                // at N = 13: levels are `__i1 < 13 - __i0` and
                // `__i2 < 13 - __i1 - __i0`.
                //
                // (Independently, `for (i = n; i-- > 0;)` is not an OpenMP
                // canonical loop form -- the test-expr must be `var op b` and
                // there must be an incr-expr -- so that spelling could not carry
                // this pragma at all. Any future descending experiment needs a
                // signed counter or a reversed-index body, and needs a REASON,
                // which the analysis above says does not exist for this shape.)
                // (a run of rows a claim where the row count is a literal)
                $"{dynamicRowsPragma outer}\n{pragmaIndent}"
            else
                // Outer loop parallel, remaining work balanced (rectangular or
                // none): plain static parallel for.
                $"BLADE_OMP_PARALLEL_FOR\n{pragmaIndent}"

/// The pragma of a nest is recorded with what became of its innermost level, when the
/// whole nest was a candidate for one collapse (see collapseSparesInnermost).
let nestPragmaNote (bindings: LoopIndexBinding list) : string =
    match bindings |> List.tryHead with
    | Some outer when outer.IsParallel && bindings.Length >= 2 && ompThreadEmissionEnabled ()
                      && bindings |> List.forall (fun b -> b.BoundDependencies.IsEmpty && b.StrictOffset = 0 && b.IsParallel) ->
        if collapseSparesInnermost bindings then
            "; the innermost level stays out of the collapse, so it vectorizes (BLADE_COLLAPSE_ROWS)"
        elif not (Blade.OptimizeGates.collapseRowsEnabled ()) then "; every level collapsed: BLADE_COLLAPSE_ROWS is off"
        else $"; every level collapsed: the outer levels alone are not known to have {collapseRowsFloor} iterations"
    | _ -> ""

/// Position (index into `bindings`) of the level that should carry the nest's
/// pragma: the OUTERMOST LICENSED one, which is not always level 0.
///
/// `omp(a: n)` licenses levels of argument `a`, and the argument owning the
/// outermost level need not be the one carrying the clause -- `omp(b: 1)` where
/// `b` owns level 1 licenses an INNER level and nothing outside it. Emitting at
/// level 0 there would thread a dimension the user never granted; emitting
/// nothing would silently ignore a clause they did write. So the pragma moves
/// inward to the first licensed level. Each outer iteration then opens a team
/// over that loop -- correct, because the licence is a statement about which
/// dimensions may be threaded, not about where the team is created.
///
/// Returns None when no level is licensed (no clause, or a clause covering
/// nothing), in which case the nest is serial.
let pragmaLevelOf (bindings: LoopIndexBinding list) : int option =
    // A closed-form domain level is a whole affine nest carrying ONE sequential
    // cell counter; a parallel-for over its outer field would race on it, so
    // it is never a pragma level (the omp census marker then says the licence
    // found no level to spend on).
    bindings |> List.tryFindIndex (fun b -> b.IsParallel && (domainPlanOfLevel b).IsNone)

/// Explain, IN THE GENERATED C++, why a nest whose kernel asked for OpenMP is
/// nonetheless emitted serial.
///
/// Parallelism is opt-in, so "no pragma" is the correct and expected output for
/// the vast majority of nests -- which is exactly why a DROPPED `omp(...)` clause
/// is invisible: the emitted code for "never asked" and "asked, couldn't honour"
/// is byte-identical. Suppression is legitimate in the cases below, but silent
/// suppression is not: a user who wrote `where omp(...)` and got serial code has
/// no way to tell which happened. The marker costs one comment line and lands
/// where someone debugging this actually looks.
///
/// Returns [] when the kernel never requested omp (the common case) or when the
/// pragma was in fact emitted.
let ompSuppressedMarker (requested: bool) (pragmaEmitted: bool) (reason: string)
                        (markerIndent: string) : string list =
    if requested && not pragmaEmitted then
        [ markerIndent + "// " + ompSuppressedPhrase reason ]
    else []

/// THE PATH B TEAM PROLOGUE, shared by every chunked fold region (the
/// single-fold chunk plan and its row-slot form in `genLoopNestStreamed`, and
/// the threaded reduction join in `CodeGenFusion.genFusedLoopNestStreamedWith`,
/// bench gap G7), so the partition, team sizing and empty-range rules cannot
/// drift between them:
///   * the outermost extent `bound` hoisted once into `rn`;
///   * the requested team `tVar` = omp_get_max_threads, bounded by the extent
///     (never more threads than indices) and by 1 from below;
///   * an empty range opens NO region (the caller's seeded accumulators are
///     the value);
///   * the range partitioned with the ACTUAL team size the runtime handed back
///     (`num_threads` is a request) through `blade_fold::chunk_lo` -- the ONE
///     function every Path B site spells.
/// Opens three scopes (block / non-empty guard / parallel region); the body
/// continues at `depth + 3`. `beforeRegion` lands inside the non-empty guard
/// (shared allocations), `inRegion` after the chunk bounds (private state).
/// `pathBTeamClose` closes the three scopes.
let pathBTeamOpen (depth: int) (rn: string) (tVar: string) (bound: string)
                  (beforeRegion: string list) (inRegion: string list) : string list =
    let ind n = String.replicate n "    "
    [ ind depth + "{"
      ind (depth + 1) + $"const size_t {rn} = {bound};"
      ind (depth + 1) + $"int {tVar} = blade_omp_get_max_threads();"
      ind (depth + 1) + $"if ((size_t){tVar} > {rn}) {tVar} = (int){rn};"
      ind (depth + 1) + $"if ({tVar} < 1) {tVar} = 1;"
      ind (depth + 1) + $$"""if ({{rn}} > 0) {""" ]
    @ (beforeRegion |> List.map (fun s -> ind (depth + 2) + s))
    @ [ ind (depth + 2) + $"BLADE_OMP_PARALLEL_NUM_THREADS({tVar})"
        ind (depth + 2) + "{"
        ind (depth + 3) + "const int __rnt = blade_omp_get_num_threads();"
        ind (depth + 3) + "const int __rt = blade_omp_get_thread_num();"
        ind (depth + 3) + $"const size_t __rlo = blade_fold::chunk_lo({rn}, (size_t)__rt, (size_t)__rnt);"
        ind (depth + 3) + $"const size_t __rhi = blade_fold::chunk_lo({rn}, (size_t)__rt + 1, (size_t)__rnt);" ]
    @ (inRegion |> List.map (fun s -> ind (depth + 3) + s))

/// The epilogue matching `pathBTeamOpen`, called with the REGION BODY's depth:
/// `inRegionTail` (each worker publishing its partials) at that depth, the
/// region closed, `afterRegion` (the fixed ascending-chunk combine, frees)
/// inside the non-empty guard, then the guard and the block closed.
let pathBTeamClose (depth: int) (inRegionTail: string list) (afterRegion: string list) : string list =
    let ind n = String.replicate n "    "
    (inRegionTail |> List.map (fun s -> ind depth + s))
    @ [ ind (depth - 1) + "}" ]
    @ (afterRegion |> List.map (fun s -> ind (depth - 1) + s))
    @ [ ind (depth - 2) + "}"
        ind (depth - 3) + "}" ]

/// Pragma (or decline marker) for the ROW LOOP of the ragged / grouped peels --
/// `tryRaggedPeel` and `tryGroupedZipPeel` in `genApplyCombinator`.
///
/// WHY THIS IS NOT `genNestPragma`. That function takes a `LoopIndexBinding list`
/// and picks collapse-vs-dynamic from per-level bound structure. The peels build
/// no bindings at all -- they bypass the loop-nest builder PRECISELY BECAUSE the
/// inner extent is ragged (per row, from an offsets table or a `lens[]` load) and
/// no `LoopIndexBinding` can describe it. Handed a single synthesized binding,
/// `genNestPragma`'s `rest` is empty, so `hasTriangularBelow` is always false and
/// it can only ever return a plain `parallel for`: it structurally cannot express
/// "one level, data-dependent imbalance", which is the entire shape here.
/// Synthesizing a dummy binding (11 fields, including an `IRExpr` extent and a
/// `SymcomState`) to extract a string this function returns in one line would be
/// a fragile lie about the nest's structure.
///
/// `schedule(dynamic)` for the same reason `genNestPragma`'s triangular arm uses
/// it: per-iteration work is proportional to the row length, and group/row lengths
/// are DATA -- arbitrarily uneven, so a static split hands one thread the long
/// rows. Unlike the triangular case the imbalance is not even monotone in `__g`,
/// so there is no ascending/descending ordering argument to make instead; dynamic
/// is the only schedule that says anything true about this shape.
///
/// NEVER SILENT WHEN THE KERNEL ASKED. The `else` branch is a marker, not `[]`,
/// because "requested but licensed nothing" is REACHABLE: `Parser.parseOmpArgs`
/// accepts any `TokInt`, so `omp(g: 0)` parses and yields `IsOmpParallel = true`
/// with a maximum depth of 0. Returning `[]` there would recreate exactly the
/// silent-drop this function exists to fix.
///
/// The decline reasons are DISTINCT STRINGS, and the knob comes first -- the same
/// order `genLoopNestStreamed` and `genFusedLoopNestStreamed` use -- so a
/// `grep "[omp]"` census over generated code can tell a knob decline from an
/// emission-shape decline from a licence decline without reading the source.
///
/// `rows` is the C++ text of the loop's bound: a thread claims runs of rows
/// (blade_omp_row_chunk), so that many short rows do not cost a claim each.
///
/// `blocker` is "this particular emission cannot be threaded whatever the licence
/// says", carrying its own reason: a streamed provider source, or a row pool that
/// only iteration 0 can allocate. An OPTION rather than a bool so a new blocker
/// arrives with its explanation attached and cannot silently reuse a wrong one.
let peelRowPragma (rows: string) (requested: bool) (licensed: bool) (blocker: string option)
                  (ind: string) : string list =
    if licensed && blocker.IsNone && ompThreadEmissionEnabled () then
        let pragma = $"BLADE_OMP_PARALLEL_FOR_DYNAMIC_ROWS({rows})"
        recordOmpConstruct "" pragma "peeled ragged / grouped row loop, a run of rows a claim"
        [ ind + pragma ]
    else
        let reason =
            if not (ompThreadEmissionEnabled ()) then ompThreadsSuppressedReason ()
            else
                match blocker with
                | Some r -> r
                | None -> "the omp(...) licence covers no level of the peeled row loop"
        ompSuppressedMarker requested false reason ind

/// Does this kernel body lower to something containing a LOOP of its own?
///
/// The nest machinery sees loop LEVELS; a body's own iteration is invisible to
/// it, because every construct below lowers to an IIFE (or an inline
/// materialization) that hides a `for` inside an expression position. That gap
/// is what made `BLADE_IVDEP` land on innermost headers whose bodies contain a
/// loop -- see `ivdepEligible`. Vectorization is a statement about the loop's
/// own iterations; a loop whose body is itself a loop cannot be vectorized by
/// any compiler, so the pragma there is dead text that READS like the
/// optimization already happened.
///
/// Deliberately a whole-subtree walk over `ExprShape`, not a hand-listed set of
/// positions: a construct that hides a loop is disqualifying wherever it sits
/// (a `prodsum` under an `if`, inside a `let` value, in a call argument), and
/// the generic walker cannot silently miss a variant the way a hand-maintained
/// match arm can.
///
/// CONSERVATIVE BY CONSTRUCTION: false negatives cost only a missed
/// (pre-existing) opportunity, so the list is the constructs that ALWAYS emit a
/// loop -- the two reduction intrinsics, the membership scan, and a nested
/// combinator application, which materializes a whole nest.
let rec kernelBodyContainsInnerLoop (e: IRExpr) : bool =
    match e with
    // `[&]() { ... for (__pt) ... }()`  -- CodeGen `IRProdSum` / `reduceBound`.
    | IRProdSum _ | IRReduce _ | IRReduceCompute _
    // `[&]() { for (...) if (== x) return true; ... }()` -- `IRContains` scan.
    | IRContains _
    // A nested apply/compose materializes an entire loop nest in place.
    | IRApplyCombinator _ | IRComposeApply _ -> true
    | ExprShape (children, _) -> children |> List.exists kernelBodyContainsInnerLoop

// --- The vector width of a map's loop (BLADE_VECTOR_WIDTH) -----------------
//
// g++ prefers 256-bit vectors on every Intel CPU. On one with two 512-bit
// units a map gains from the wide form (bench/notes/perf-review-2026-12-26.md, section 16), but
// not every loop does: one that walks an array across its rows gathers its
// cells, which 512 bits made 1.75 times slower (bench tensorop). So the width
// is asked for loop by loop, here, and blade_portability.hpp decides whether
// the target takes it. Maps only: a map's values do not depend on the width.

/// The fewest cells of a loop worth 512-bit vectors. Measured on Emerald
/// Rapids (bench/micro/vectors/width_len.cpp): 7 cells lose up to 36%, 29 and
/// more never lose beyond 6%.
let wideLoopMinCells = 64L

/// The cells of `cpp` in 64 bytes, for the types the width was measured on.
/// (Public: the recurrence loops, rendered in CodeGenBinding, ask it too.)
let wideLanesOf (cpp: string) : int option =
    match cpp with
    | "double" | "int64_t" -> Some 8
    | "float" | "int32_t" -> Some 16
    | _ -> None

/// Does `body` read arrays at unit stride only (or at a place fixed in the
/// loop), when `inner` are the variables that move with the innermost loop? A
/// subscript that moves on any axis but the last walks across rows; a last
/// subscript read from an array is a gather. A called function is followed
/// into its body. False when unsure.
let rec private readsAtUnitStride (vectorMath: bool) (fuel: int) (inner: Set<IRId>) (body: IRExpr) : bool =
    StackGuard.check "unit-stride reads of a loop body" Blade.Ast.noSpan
    let moves (e: IRExpr) = not (Set.isEmpty (Set.intersect inner (collectVarRefsIR e)))
    let rec readsAnArray (e: IRExpr) =
        match e with
        | IRIndex _ | IRCurry _ | IRApp _ -> true
        | ExprShape (children, _) -> children |> List.exists readsAnArray
    match body with
    | IRLet (id, value, rest) ->
        readsAtUnitStride vectorMath fuel inner value
        && readsAtUnitStride vectorMath fuel (if moves value then Set.add id inner else inner) rest
    | IRIndex (arr, idxs, _) when not idxs.IsEmpty ->
        let last = List.last idxs
        let leading = List.take (idxs.Length - 1) idxs
        not (moves arr)
        && not (leading |> List.exists moves)
        && not (moves last && readsAnArray last)
        && (arr :: idxs) |> List.forall (readsAtUnitStride vectorMath fuel inner)
    | IRCurry (arr, index, _) -> not (moves arr || moves index)
    | IRApp (f, args, _) ->
        (args |> List.forall (readsAtUnitStride vectorMath fuel inner))
        && (match resolveCallable f with
            | Some c when fuel > 0 && c.Params.Length = args.Length ->
                let moving = List.zip c.Params args |> List.filter (fun (_, a) -> moves a) |> List.map (fun (p, _) -> p.VarId)
                readsAtUnitStride vectorMath (fuel - 1) (Set.union inner (Set.ofList moving)) c.Body
            | _ -> not (args |> List.exists moves))
    | IRMatch _ | IRTupleDecons _ | IRPolyIndex _ -> false
    // (a check the compiler proved away is a literal `true`, and g++ drops it)
    | IRConstraintCheck (IRLit (IRLitBool true), _, _, _) -> true
    // A check that may fail keeps the loop scalar at any width; asking for one all the
    // same changed how g++ compiled the loops around it (bench tensorop, 12% slower).
    | IRConstraintCheck _ -> false
    // A function of the math library keeps the loop scalar unless it has a vector
    // form (blade_vecmath.h: Float64, 4 and 8 lanes). The ones listed are instructions.
    | IRUnaryOp (IRMath name, _) when not (List.contains name [ "sqrt"; "abs"; "floor"; "ceil"; "round"; "trunc"; "sign" ] || vectorMath && List.contains (mathBaseName name) vectorMathFunctions) -> false
    | IRBinOp (_, IRMath2 name, _, _, _) when name <> "min" && name <> "max" && not (vectorMath && List.contains name vectorMathFunctions) -> false
    // `^` by a whole literal is multiplications; by a float it is libm's pow; between integers a loop
    | IRBinOp (_, IRCaret, _, exponent, _)
        when (match exponent with IRLit (IRLitInt _) -> false | _ -> true)
             && not (vectorMath && (match scalarElemOf (inferExprType exponent) with Some (ETFloat64 | ETFloat32) -> true | _ -> false)) -> false
    | ExprShape (children, _) -> children |> List.forall (readsAtUnitStride vectorMath fuel inner)

/// May a loop of this many lanes call the vector math functions (`readsAtUnitStride`)?
let private vectorMathAt (lanes: int) : bool = lanes = 8 && Blade.OptimizeGates.vectorMathEnabled ()

/// Is a fold's term a loop of its own: does `e`, followed into the functions it
/// calls, traverse an array -- a fold, a product sum, a map applied or computed?
let rec private traversesAnArray (fuel: int) (e: IRExpr) : bool =
    StackGuard.check "traversals in a fold's term" Blade.Ast.noSpan
    match e with
    | IRReduce _ | IRReduceCompute _ | IRProdSum _ | IRApplyCombinator _ | IRComposeApply _ | IRCompute _ -> true
    | IRApp (f, args, _) ->
        args |> List.exists (traversesAnArray fuel)
        || traversesAnArray fuel f
        || (match resolveCallable f with
            | Some c when fuel > 0 -> traversesAnArray (fuel - 1) c.Body
            // out of fuel: unknown, and the single accumulator is right for any term
            | Some _ -> true
            | None -> false)
    | ExprShape (children, _) -> children |> List.exists (traversesAnArray fuel)

/// May a licensed fold of these terms take the interleaved chains of
/// blade_fold::terms (gap G1158)? The chains are vectors of accumulators where
/// the terms run as vectors, and independent additions where a term is a few
/// operations. A term that is a loop of its own is neither: it is a large scalar
/// body, which the routine writes at each of its three or four loops and calls,
/// around 32 stored accumulators and their 31 closing additions. Measured on
/// bench/rvsearch, a sum of 200 terms that are each a sum of three products with
/// a three-term product sum: 7 cycles a term slower than the single accumulator
/// the fold takes otherwise, 8% of the program.
let termsSuitChains (kernel: IRExpr) : bool = not (traversesAnArray 6 kernel)

/// The lanes a map's innermost loop asks for: `cells` its literal length,
/// `elemCpp` the type it stores, `level` its nest level (None for the flat
/// sweep, whose operands are read at the loop's own counter). Recorded for
/// `blade plan` under `vector-width v1`.
let wideLanesFor (output: string) (elemCpp: string) (cells: int64 option) (level: LoopIndexBinding option) (kernel: IRExpr) : int option =
    let verdict =
        match Knobs.vectorWidthMode () with
        | Knobs.Width256 -> Error "BLADE_VECTOR_WIDTH=256"
        | Knobs.Width512 -> Error "BLADE_VECTOR_WIDTH=512 asks for the whole program"
        | Knobs.WidthAuto ->
            let whole (e: ElementBinding) = e.Virtual.IsRealArray && e.ArrayRank - (e.RankComponent + 1) > 0
            match wideLanesOf elemCpp, cells with
            | None, _ -> Error $"cells of type {elemCpp}"
            | _, None -> Error "the length of the loop is not known when the program is compiled"
            | _, Some n when n < wideLoopMinCells -> Error $"{n} cells, under {wideLoopMinCells}"
            | Some lanes, Some _ ->
                match level with
                | Some b when b.Elements |> List.exists whole -> Error "the loop hands whole rows to its kernel"
                // A `let` of the kernel is rendered as an immediately called `[&]` lambda, which takes the
                // counter's address. Under `omp simd` g++ then keeps the counter in an array of one cell a lane
                // and does not vectorize the loop at all; under `ivdep` it does (measured: 5.35 against 2.82 ms).
                | _ when kernel |> existsIRExpr (_.IsIRLet) -> Error "the kernel binds a name"
                | _ ->
                    let inner =
                        match level with
                        | Some b -> b.Elements |> List.filter (fun e -> not e.Virtual.IsRealArray) |> List.map (_.ParamVarId) |> Set.ofList
                        | None -> Set.empty
                    if readsAtUnitStride (vectorMathAt lanes) 6 inner kernel then Ok lanes
                    else Error "a read that is not at unit stride, a check that may fail, a library function without an 8-lane form, or a call that cannot be followed"
    if Blade.Effects.Decisions.active () then
        let outcome, evidence =
            match verdict with
            | Ok lanes -> Blade.Effects.Applied, [ $"512-bit vectors asked for ({lanes} cells of {elemCpp}), on a target with AVX512-BF16; unit-stride reads" ]
            | Error why -> Blade.Effects.Declined why, []
        Blade.Effects.Decisions.record
            { Rule = "vector-width"; Version = 1; Span = Blade.Ast.noSpan; Subject = output; Outcome = outcome; Evidence = evidence }
    match verdict with
    | Ok lanes -> Some lanes
    | Error _ -> None

/// The same choice for a recurrence's cell loop, whose body is a chain of lets that ends in the store: a row written in
/// place (`SliceCells`) or the interior of a front (`FrontInteriors`). The planner proved its iterations independent; this
/// asks only whether wide vectors pay. `cells` is the loop's length, for a front the mean one.
let wideCellLoop (subject: string) (vid: IRId) (cells: int64) (chain: (IRId * IRExpr) list) : int option =
    let moves (inner: Set<IRId>) e = not (Set.isEmpty (Set.intersect inner (collectVarRefsIR e)))
    let stored =
        match List.tryLast chain with
        | Some (_, IRAssign (IRIndex _ as target, _)) -> Some (irTypeToCpp (inferExprType target))
        | _ -> None
    let verdict =
        match Knobs.vectorWidthMode (), stored with
        | Knobs.Width256, _ -> Error "BLADE_VECTOR_WIDTH=256"
        | Knobs.Width512, _ -> Error "BLADE_VECTOR_WIDTH=512 asks for the whole program"
        | Knobs.WidthAuto, None -> Error "the loop does not end in the store of one cell"
        | Knobs.WidthAuto, Some elemCpp ->
            match wideLanesOf elemCpp with
            | None -> Error $"cells of type {elemCpp}"
            | Some _ when cells < wideLoopMinCells -> Error $"{cells} cells, under {wideLoopMinCells}"
            | Some lanes ->
                let mutable inner = Set.singleton vid
                let mutable ok = true
                for (id, value) in chain do
                    match value with
                    | IRAssign (target, v) -> ok <- ok && readsAtUnitStride (vectorMathAt lanes) 6 inner target && readsAtUnitStride (vectorMathAt lanes) 6 inner v
                    | v ->
                        ok <- ok && readsAtUnitStride (vectorMathAt lanes) 6 inner v
                        if moves inner v then inner <- Set.add id inner
                if ok then Ok (lanes, elemCpp)
                else Error "a read that is not at unit stride, a check that may fail, a library function without an 8-lane form, or a call that cannot be followed"
    match verdict with
    | Ok (lanes, elemCpp) ->
        recordCodegenDecision "vector-width" subject Blade.Effects.Applied
            [ $"512-bit vectors asked for ({lanes} cells of {elemCpp}), on a target with AVX512-BF16; the cells of a recurrence's step, {cells} a loop" ]
        Some lanes
    | Error why ->
        recordCodegenDecision "vector-width" subject (Blade.Effects.Declined why) [ $"the cells of a recurrence's step, {cells} a loop" ]
        None

/// The arrays a counted loop writes and those it only reads, by id, when its cells do not depend on each other as
/// long as the written arrays share no storage with any other one: every statement is a scalar `let` or a store
/// `a(v)` at the loop's own counter, every read of a written array is `a(v)` too, all arrays are plain and rank 1,
/// and nothing in the body may fail, write elsewhere or call. The caller tests the storage at run time.
let independentCells (vid: IRId) (chain: (IRId * IRExpr) list) (final: IRExpr) : (IRId list * IRId list) option =
    let plainRow (t: IRType) =
        match IR.stripUnits t with
        | ArrayElem { IndexTypes = [ ix ]; IsVirtual = false; ElemType = et } ->
            ix.IxKind = IxKPlain && ix.Rank = 1 && ix.Symmetry = SymNone && (Blade.IRTotality.scalarElem et).IsSome
        | _ -> false
    let atCounter (e: IRExpr) = match e with IRVar (v, _) -> v = vid | _ -> false
    let written = chain |> List.choose (function (_, IRAssign (IRIndex (IRVar (a, _), [ _ ], _), _)) -> Some a | _ -> None) |> List.distinct
    let read = System.Collections.Generic.HashSet<IRId>()
    let stored (a: IRId) = not (isDeferredCaptureMarker a) && not (isDeferredUnstored a) && (memoSlotOf a).IsNone
    // WALKER: whitelist -- pure scalar arithmetic over plain rank-1 reads; default false = "not independent", safe because the loop then keeps its ordinary form
    let rec pure' (e: IRExpr) : bool =
        StackGuard.check "independence of a loop's cells" Blade.Ast.noSpan
        match e with
        | IRLit _ -> true
        | IRVar (_, t) -> (Blade.IRTotality.scalarElem t).IsSome
        | IRIndex (IRVar (a, t), [ at ], _) when plainRow t && stored a ->
            (if List.contains a written then atCounter at else read.Add a |> ignore; pure' at)
        // (an integer quotient or power may stop the program)
        | IRBinOp (IRElementwise, (IRDiv | IRMod | IRCaret), l, r, _) ->
            (Blade.IRTotality.scalarElem (inferExprType e) |> Option.exists Blade.IRTotality.isFloat) && pure' l && pure' r
        | IRBinOp (IRElementwise, _, l, r, _) -> pure' l && pure' r
        | IRUnaryOp (IRMath ("lgamma" | "digamma"), _) -> false
        | IRUnaryOp ((IRNeg | IRNot | IRMath _), x) -> pure' x
        | IRIf (c, t, f) -> pure' c && pure' t && pure' f
        | _ -> false
    let ok =
        not written.IsEmpty && final = IRLit IRLitUnit
        && chain |> List.forall (fun (_, v) ->
            match v with
            | IRAssign (IRIndex (IRVar (a, t), [ at ], _), rhs) -> atCounter at && plainRow t && stored a && pure' rhs
            | IRAssign _ -> false
            | v -> (Blade.IRTotality.scalarElem (inferExprType v)).IsSome && pure' v)
    if ok then Some (written, List.ofSeq read) else None

// --- Check replay (BLADE_CHECK_REPLAY, plan rule `check-replay v1`) ---------
//
// A run-time check leaves the loop when it fails, and a loop with a second exit
// stays scalar. A map's cells are independent and its output is a fresh array
// that no reader sees before the map is done, so a block of cells may be
// computed twice: first in vectors with quiet twins of the checking operations
// (blade_runtime.hpp, `blade_quiet`), which set a flag where the operation
// would have failed; then, only if the flag is set, by the loop as written.
//
// WHAT MUST NOT CHANGE is which failure the program reports: the first failing
// cell's, in order. The quiet pass itself must therefore not be able to fail.
// Two proofs: the rendered body names no operation of blade_rt once the twins
// stand in it (every inline check is spelled there, `blade_rt::panic` too), and
// every function it calls passes IRTotality's audit.

/// The checking operations that have a quiet twin of the same name.
let private quietTwins = [ "f2i64"; "f2i32"; "f2in64"; "f2in32"; "idiv64"; "idiv32"; "imod64"; "imod32"; "nan_test" ]

/// Cells of a block: in L1 with its operands, and short enough that a replay is cheap.
let private replayBlockCells = 512L

/// Integer `/` and `%` by a literal other than 0 and -1 cannot fail, which
/// IRTotality does not know: an addition stands for them in the audited copy.
let rec internal withoutLiteralDivisions (e: IRExpr) : IRExpr =
    StackGuard.check "literal divisions of a called function" Blade.Ast.noSpan
    match e with
    | IRBinOp (mode, (IRDiv | IRMod), a, (IRLit (IRLitInt n) as b), loc) when n <> 0L && n <> -1L ->
        IRBinOp (mode, IRAdd, withoutLiteralDivisions a, b, loc)
    | ExprShape (children, rebuild) -> rebuild (children |> List.map withoutLiteralDivisions)

/// Ok when no function that `body` calls can fail.
let private calleesCannotFail (body: IRExpr) : Result<unit, string> =
    let resolve (f: IRExpr) = resolveCallable f |> Option.map (fun c -> { c with Body = withoutLiteralDivisions c.Body })
    let rec calls (e: IRExpr) =
        match e with
        | IRApp (f, args, _) -> f :: (args |> List.collect calls)
        | ExprShape (children, _) -> children |> List.collect calls
    calls body
    |> List.fold (fun acc f ->
        match acc, resolve f with
        | Error _, _ -> acc
        | Ok (), Some c -> Blade.IRTotality.auditCallable resolve (fun _ -> None) (fun _ -> false) c [] |> Result.mapError (fun why -> $"`{c.Name}`: {why}")
        | Ok (), None -> Error "a call that cannot be followed") (Ok ())

/// COMPLEX PRODUCTS (G1244). libgcc's Complex128 product recovers an infinity where both parts of the naive product
/// come out NaN, behind a branch and a call, so a loop over one stays scalar. The naive product differs in those cells
/// alone. When every such NaN is sure to reach the cell the map stores, the block runs with naive products, its OUTPUT is
/// searched for a NaN, and the block runs again as written if it holds one. True where the kernel is a tree of `+`, `-`,
/// `*`, negation, conj and the two parts over its products: each gives NaN for a (NaN, NaN) operand. An `if`, a
/// comparison, a quotient of complex numbers or abs can lose it. A subtree without such a product is a leaf, whatever it is.
let rec private nanReachesOutput (e: IRExpr) : bool =
    StackGuard.check "complex products of a kernel" Blade.Ast.noSpan
    let elemOf (x: IRExpr) = try scalarElemOf (typeOf x) with ex when not (Blade.Failure.mustSurface ex) -> None
    // (a call's own body keeps the exact product: only what this kernel's text spells is swapped)
    let holdsProduct (x: IRExpr) = x |> existsIRExpr (function IRBinOp (_, IRMul, _, _, _) as m -> elemOf m = Some ETComplex128 | _ -> false)
    let doubles (x: IRExpr) = match elemOf x with Some (ETFloat64 | ETComplex128) -> true | _ -> false
    not (holdsProduct e)
    || (match e with
        | IRBinOp (_, (IRAdd | IRSub | IRMul), a, b, _) -> doubles e && nanReachesOutput a && nanReachesOutput b
        // by a real number, componentwise
        | IRBinOp (_, IRDiv, a, b, _) -> doubles e && nanReachesOutput a && elemOf b = Some ETFloat64 && not (holdsProduct b)
        | IRUnaryOp ((IRNeg | IRConj | IRReal | IRImag), a) -> nanReachesOutput a
        // a product bound to a name has to be read by the operations above on the way to the value
        | IRLet (id, value, body) -> nanReachesOutput value && nanReachesOutput body && (not (holdsProduct value) || handsOn id body)
        | _ -> false)
/// Does the value of `e` hold a NaN whenever the variable `id` does?
// WALKER: whitelist -- as nanReachesOutput; default false = "may lose it"
and private handsOn (id: IRId) (e: IRExpr) : bool =
    match e with
    | IRVar (v, _) -> v = id
    | IRBinOp (_, (IRAdd | IRSub | IRMul), a, b, _) -> handsOn id a || handsOn id b
    | IRUnaryOp ((IRNeg | IRConj), a) -> handsOn id a
    | IRLet (_, _, body) -> handsOn id body
    | _ -> false

/// The stop of the first NaN test in `text`, with its sentence and place; None where it holds none.
let nanStopOf (text: string) : string option =
    if not (text.Contains "blade_rt::nan_test(") then None
    else
        let m = System.Text.RegularExpressions.Regex.Match (text, ", (\"a NaN would [^\"]*\", (?:\"(?:[^\"\\\\]|\\\\.)*\"|nullptr), -?\\d+)\\)")
        Some (if m.Success then $"blade_rt::nan_stop({m.Groups[1].Value});" else "blade_rt::nan_stop(\"a NaN would be stored in an array\", nullptr, 0);")

/// The loop `for (index = 0; index < bound; index++) { body }` of a map into
/// the fresh array `output`, as replayed blocks; None: it stays as written.
/// `threaded`: the blocks are shared out to a team.
let replayedLoop (output: string) (kernel: IRExpr) (lanes: int option) (threaded: bool) (index: string) (bound: string) (body: string list) (indent: int) : string list option =
    let text = String.concat "\n" body
    let quiet =
        quietTwins |> List.fold (fun (t: string) name -> t.Replace ($"blade_rt::{name}(", $"blade_quiet::{name}(__bad, ")) text
    // complex products: no flag in the loop, a search of what it stored
    let product, naive = "blade_arith::c128_mul(", "blade_quiet::c128_mul("
    let complexProducts = text.Contains product
    let quiet = quiet.Replace (product, naive)
    let lastLine = body |> List.filter (fun l -> l.Trim() <> "") |> List.tryLast |> Option.defaultValue ""
    let stored = System.Text.RegularExpressions.Regex.Match(lastLine, "^\\s*(\\w+)\\[" + index + "\\] = ")
    if quiet = text then None
    else
        let verdict =
            if not (Blade.OptimizeGates.checkReplayEnabled ()) then Error "disabled by BLADE_CHECK_REPLAY"
            elif quiet.Contains "blade_rt::" then Error "the body holds a check without a quiet twin"
            elif quiet.Contains "for (" || kernelBodyContainsInnerLoop kernel then Error "the body holds a loop of its own"
            elif exprMayWrite kernel then Error "the kernel may write"
            elif (memoHotBody text).IsSome then Error "the body fills a private memo slot"
            elif complexProducts && not stored.Success then Error "a complex product whose cell the loop does not store by its own counter"
            elif complexProducts && not (nanReachesOutput kernel) then Error "a complex product whose NaN may not reach the output (it stands under an `if`, a comparison, a quotient or a call)"
            else calleesCannotFail kernel
        if Blade.Effects.Decisions.active () then
            let outcome, evidence =
                match verdict with
                | Ok () -> Blade.Effects.Applied, [ (if complexProducts then $"blocks of {replayBlockCells} cells in vectors, complex products without the recovery of infinities; a block whose output holds a NaN runs again as written"
                                                               else $"blocks of {replayBlockCells} cells in vectors with a failure flag; a flagged block runs again as written") ]
                | Error why -> Blade.Effects.Declined why, []
            Blade.Effects.Decisions.record
                { Rule = "check-replay"; Version = 1; Span = Blade.Ast.noSpan; Subject = output; Outcome = outcome; Evidence = evidence }
        match verdict with
        | Error _ -> None
        | Ok () ->
            let i0 = String.replicate indent "    "
            let i1 = i0 + "    "
            let shifted (t: string) = t.Split '\n' |> Array.toList |> List.map (fun l -> i1 + l.TrimStart ())
            let header = $"for (size_t {index} = __qb; {index} < __qe; {index}++) {{"
            let quietPragma = match lanes with Some n -> $"BLADE_OMP_SIMD_QUIET_WIDE({n})" | None -> "BLADE_OMP_SIMD_QUIET"
            Some (
                [ i0 + "// check replay: quiet twins in vectors, and a block that raised the flag again as written" ]
                @ (if threaded then [ i0 + "BLADE_OMP_PARALLEL_FOR" ] else [])
                @ [ i0 + $"for (size_t __qb = 0; __qb < {bound}; __qb += {replayBlockCells}) {{"
                    i1 + $"const size_t __qe = {bound} - __qb < {replayBlockCells} ? {bound} : __qb + {replayBlockCells};"
                    i1 + "int64_t __bad = 0;"
                    i1 + quietPragma
                    i1 + header ]
                @ shifted quiet
                @ [ i1 + "}" ]
                @ (if complexProducts then [ i1 + $"__bad |= blade_quiet::holds_nan({stored.Groups[1].Value} + __qb, __qe - __qb);" ] else [])
                @ [ i1 + "if (BLADE_UNLIKELY(__bad != 0)) {"
                    i1 + header ]
                @ shifted text
                @ [ i1 + "}" ]
                // (a NaN of the first run stops the program also where the second run, rounded another way, meets none)
                @ (match nanStopOf text with Some stop -> [ i1 + $"if (__bad & 2) {stop}" ] | None -> [])
                @ [ i1 + "}"
                    i0 + "}" ])

/// The pragma `plain` in its 512-bit form (blade_portability.hpp), or as it is.
let widenPragma (lanes: int option) (plain: string) : string =
    match lanes, plain with
    | Some n, ("BLADE_IVDEP" | "BLADE_OMP_SIMD" | "BLADE_OMP_PARALLEL_FOR_SIMD" | "BLADE_OMP_PARALLEL_FOR") -> $"{plain}_WIDE({n})"
    | _ -> plain

/// Generate a for-loop header (no pragma; pragmas are nest-level, see
/// genNestPragma, and are prepended only at the outermost level by the caller).
/// Bounds are computed as: extent - sum of all dependency indices
/// Array names that are compound in this loop nest: those carrying an
/// IRCompoundMask binding. A sibling binding referencing the same array with a
/// non-mask Extent is that compound's trailing dim (bound = trailing_stride).
let compoundArrayNamesOf (bindings: LoopIndexBinding list) : Set<string> =
    bindings
    |> List.choose (fun b -> match b.Extent with IRCompoundMask _ | IRSparseKeys _ -> Some b.ExtentArrayRef | _ -> None)
    |> Set.ofList

/// The holder name of a fold's range operand, else the bare `__range<i>`.
let reduceRangeName (i: int) (arr: IRExpr) : string =
    match (emission ()).Handoffs.ReduceRangeHolders.TryGetValue arr with
    | true, n -> n
    | _ -> $"__range{i}"

/// The C++ expression for a loop level's (un-subtracted) upper bound. Shared
/// by genForLoopHeader (the `for` header renderer) and the MPI-dense slab
/// prologue (which needs the OUTERMOST level's extent to compute per-rank
/// [lo, hi) bounds) -- factored so the two can never drift.
let genLoopBoundExpr (compoundArrays: Set<string>) (binding: LoopIndexBinding) : string =
    match binding.Extent with
    | IRLit (IRLitInt n) -> string n
    // A closed-form domain driver's cardinality is the plan's count, known at
    // compile time -- and the fold path builds no `_cidx` index to read it off.
    | IRSparseKeys (SkDomain plan) when (domainPlanOfLevel binding).IsSome -> string plan.Card
    // A compound axis iterates its present cells, so its bound is the
    // runtime cardinality of the compact index, not a dense .extents entry.
    // (The compound level carries IRCompoundMask as its Extent; ExtentArrayRef
    // is the compound array's name -> `<arr>.idx->cardinality`.) A VIRTUAL
    // compound source (range<CompoundIdx<m>>) has no Compound value to hang
    // `.idx` off; its bound is the standalone materialized index
    // `<name>_cidx->cardinality` (see genCompoundIndexFromMask).
    // IRSparseKeys rides the same arm: a sparse axis also iterates its
    // cardinality, its virtual driver uses the same `_cidx` name suffix, and
    // the Sparse wrapper exposes the same `.idx->cardinality` shape.
    | IRCompoundMask _ | IRSparseKeys _ ->
        let isVirtualCompound =
            binding.Elements
            |> List.exists (fun e ->
                e.ArrayName = binding.ExtentArrayRef &&
                (e.Virtual.IsVirtualRange))
        if isVirtualCompound
        then $"{binding.ExtentArrayRef}_cidx->cardinality"
        else $"{binding.ExtentArrayRef}.idx->cardinality"
    // A compound array's trailing dim has no dense .extents; a single
    // trailing extent is the compact buffer's trailing_stride, one of several
    // stands in the wrapper's own table (its level counts the present cells
    // first). A literal trailing extent already took the IRLit arm above, so
    // this catches a NON-literal one, where `.extents[dim]` would reference a
    // member the Compound layout does not have.
    | _ when Set.contains binding.ExtentArrayRef compoundArrays ->
        match binding.Elements |> List.tryFind (fun e -> e.ArrayName = binding.ExtentArrayRef) with
        | Some e when e.ArrayRank > 2 -> $"{binding.ExtentArrayRef}.trailing_extents[{e.RankComponent - 1}]"
        | _ -> $"{binding.ExtentArrayRef}.trailing_stride"
    // Arc 1 fused JOINT level: the axis spans the array's first d dense
    // dims; its bound is the product of those extents. A literal product
    // was already folded to IRLit by IRLoopStructure.fuseJointSLevels (first arm); this
    // renders the runtime form.
    | _ when binding.FusedRank.IsSome ->
        [0 .. binding.FusedRank.Value - 1]
        |> List.map (sprintf "%s.extents[%d]" binding.ExtentArrayRef)
        |> String.concat " * "
    | _ -> $"{binding.ExtentArrayRef}.extents[{binding.ExtentDimRef}]"

/// The header of a plain level (no closed-form domain) whose un-subtracted
/// bound is spelled `extentStr`: genLoopBoundExpr's text, or the constant the
/// nest read it into (hoistNestBounds).
let internal genForLoopHeaderTo (extentStr: string) (binding: LoopIndexBinding) : string =
    // Compute bound subtraction from dependencies
    let subtraction =
        if binding.BoundDependencies.IsEmpty && binding.StrictOffset = 0 then ""
        else
            let depParts = binding.BoundDependencies |> List.map (sprintf "__i%d")
            let offsetParts = if binding.StrictOffset > 0 then [string binding.StrictOffset] else []
            depParts @ offsetParts |> String.concat " - " |> sprintf " - %s"

    $"for (size_t {binding.IndexName} = 0; {binding.IndexName} < {extentStr}{subtraction}; {binding.IndexName}++) {{"

let genForLoopHeader (compoundArrays: Set<string>) (binding: LoopIndexBinding) : string =
    match domainPlanOfLevel binding with
    | Some plan -> genDomainLoopHeader binding plan
    | None -> genForLoopHeaderTo (genLoopBoundExpr compoundArrays binding) binding

/// THE RUN-TIME BOUNDS OF A NEST, READ ONCE ABOVE IT. `__i0 < xs.extents[0]`
/// is a load, and a body that stores Int64 cells may (as far as g++ can prove)
/// store the extent itself, so the bound was re-read every step and the loop
/// never vectorized. Returns the declarations to emit above the outermost
/// header -- never between two levels, where a `collapse` construct admits no
/// statement -- and each hoisted level's constant.
///
/// Only the array's OWN extent (genLoopBoundExpr) is hoisted: what a triangular
/// level subtracts from it (the outer counters, the strict step) stays in its
/// header. The extent does not change during the nest:
///   * its text reads members of an array bound before the nest
///     (`InputArrayNames`), never a name a level declares;
///   * an extents table is written when its array is made, so only rebinding the
///     array itself (`xs = e`) could move the bound, and a kernel that may
///     write anything outside itself keeps the read in its header. So does a
///     fold whose fold kernel may write: `FoldOmpDecline` names that reason,
///     and any other reason it holds only costs the hoist. A JOINED nest runs
///     every leaf's kernel inside `nest`'s one header, so each of `bodies` is
///     asked; a nest of its own is its one body.
/// A member read cannot fail and has no effect, so reading an inner level's
/// extent when the outer level has no trips is not observable. A literal bound
/// is no load; a level whose range the caller owns (an MPI / segment slab, a
/// thread's chunk) and a closed-form domain level read no bound here.
let internal hoistNestBounds (nest: LoopNestCodeGen) (bodies: LoopNestCodeGen list) (compoundArrays: Set<string>) (outerRangeIsCallers: bool)
                            : string list * Map<int, string> =
    let runTime =
        nest.Bindings |> List.indexed |> List.choose (fun (k, b) ->
            if (k = 0 && outerRangeIsCallers) || (domainPlanOfLevel b).IsSome
               || not (List.contains b.ExtentArrayRef nest.InputArrayNames) then None
            else
                let bound = genLoopBoundExpr compoundArrays b
                match System.Int64.TryParse bound with
                | true, _ -> None
                | _ -> Some (k, bound))
    let invariant () =
        bodies |> List.forall (fun cg ->
            not (exprMayWrite cg.KernelExpr)
            && (cg.FoldWrapper.IsNone || cg.FoldOmpDecline.IsNone))
    if runTime.IsEmpty || not (invariant ()) then ([], Map.empty)
    else declareLoopBounds runTime

/// `Float64(i)` / `Float32(i)` of a loop counter, through Int32. AVX2 converts
/// packed Int32 to floating point and has no packed Int64 conversion, so the
/// plain spelling can keep the loop scalar. Returns the casts of the nest's
/// kernel to respell (SubstMap, by reference).
///
/// Only the kernel parameter bound to the counter itself qualifies, never a
/// position computed from it, and only where its whole range is proved inside
/// Int32: a level of literal extent n binds counter + outer counters + strict
/// step, a coordinate in [0, n) (genForLoopHeader subtracts exactly those from
/// the bound), plus a literal range start; reverse<I> binds n - 1 - counter.
/// A parameter some other level binds too is left alone.
///
/// The value is the same bit for bit: the narrowing is exact, and each
/// conversion rounds the same integer once, to nearest even. To Float64 both
/// are exact; to Float32 an integer past 2^24 rounds, alike from either width.
let counterCastSubst (codeGen: LoopNestCodeGen) (names: Map<IRId, string>) : SubstMap =
    let fits (n: int64) (start: int64) =
        n > 0L && n <= int64 System.Int32.MaxValue
        && start >= int64 System.Int32.MinValue && start <= int64 System.Int32.MaxValue - (n - 1L)
    let bounded, other =
        codeGen.Bindings
        |> List.collect (fun b -> b.Elements |> List.map (fun e ->
            let ok =
                match b.Extent, e.Virtual with
                | _ when b.FusedRank.IsSome -> false
                | IRLit (IRLitInt n), (VirtualRange None | VirtualReverse) -> fits n 0L
                | IRLit (IRLitInt n), VirtualRange (Some (IRLit (IRLitInt start))) -> fits n start
                | _ -> false
            (e.ParamVarId, ok)))
        |> List.partition snd
    let ids = Set.difference (bounded |> List.map fst |> Set.ofList) (other |> List.map fst |> Set.ofList)
    if ids.IsEmpty then emptySubst
    else
        let casts = ResizeArray<IRExpr * string>()
        iterIRExpr (fun e ->
            match e with
            | IRUnaryOp (IRCast ((ETFloat64 | ETFloat32) as et, _), (IRVar (id, ty) as i))
                when ids.Contains id && scalarElemOf ty = Some ETInt64 ->
                    casts.Add((e, $"static_cast<{primTypeToCpp et}>(static_cast<int32_t>({exprToCpp names i}))"))
            | _ -> ()) codeGen.KernelExpr
        List.ofSeq casts

// ---------------------------------------------------------------------------
// FLAT-POOL WRITES FOR CANONICAL COMPACT FILL NESTS
// ---------------------------------------------------------------------------
// docs/plans/plan-simplex-blocked-compute.md section 0b, finding 2, is the
// measurement this implements. A compact fill nest used to reach its output row
// through the ALLOCATION-TIME ILIFFE SKELETON (`__orow = A[__i0][__i1]`), which
// costs one pointer dereference per level per loop ENTRY. Those dereferences
// amortize over the innermost run, and a simplex's innermost run is short and
// gets shorter as rank rises (mean trip count ~ n/r), so the skeleton measured
// 1.07x at rank 3 and 1.53x at rank 4 against hand-erased C++ twins that write
// the flat pool directly -- same loops, same kernel, only the addressing
// changed.
//
// The replacement is the SAME closed form the llvm lane emits
// (`EmitLlvm.emitSimplexSerialR` over `SimplexBlocksCore.prefixTerm`, which is
// property-pinned equal to `rankOfCoords` at ranks 1-5). Level k contributes
//
//     strict:     C(n-lo,   m+1) - C(n-lo-s,   m+1)
//     symmetric:  C(n-lo+m, m+1) - C(n-lo-s+m, m+1)      (m = r-k-1)
//
// where `lo` is the level's canonical floor and `s` its STORAGE coordinate --
// which is exactly the loop counter, because the nest already iterates storage
// coordinates (`for (__i1 = 0; __i1 < n - __i0; ...)`; genForLoopHeader renders
// the floor as the bound subtraction). Every term is invariant under the levels
// inside it, so each hoists to its own level and the nest pays O(1) per cell at
// any rank. At the LAST level m = 0 and the term degenerates to the loop
// counter itself -- which is why the innermost run stays affine and
// pool-contiguous, and why the store is still `__orow[__i(r-1)] = ...` with
// BLADE_IVDEP intact.
//
// CLOSED FORM, NOT A RUNNING CURSOR. The canonical nest visits the pool in
// order, so a running `*cur++` would be exact and cost no arithmetic at all --
// and it measured the same (1.54 vs 1.57 ns/cell at rank 4, inside the noise).
// A cursor makes the rows serially dependent; the closed form leaves them
// independent, so it is the one that composes with the
// `#pragma omp parallel for schedule(dynamic)` this nest already puts on its
// outer level. Free parallelism beats a rounding error.
//
// SCOPE: the fill's WRITE POINTER, and nothing else. The skeleton is still
// allocated, and every other consumer -- lazy canonical reads, printing,
// deallocation, BLAS/CUDA streaming -- still goes through it.

/// `C(x, m)` over a C++ `size_t` expression, as the unclamped falling factorial
/// `x(x-1)...(x-m+1) / m!` (folded to a literal when `x` is one).
///
/// UNCLAMPED IS SOUND HERE, which is not self-evident: `SimplexBlocksCore.binom`
/// answers 0 for x < m, and so does this product, because one of its first m
/// factors is then exactly zero and a zero factor annihilates the unsigned
/// wraparound in the factors after it. Every evaluation point the plan below
/// emits has x >= 0 (`compactFlatWritePlan` argues each one), so the emitted
/// arithmetic and the F# reference agree on every cell the nest visits.
/// Overflow is out of reach for the same reason it is in the llvm lane: the
/// pool has to fit in memory, which bounds the falling factorial by m! times
/// the pool cardinality.
let private cppFallingBinom (x: string) (m: int) : string =
    if m <= 0 then "1"
    else
        match System.Int64.TryParse x with
        | true, v -> string (Blade.SimplexBlocksCore.binom v m)
        | _ ->
            let factors =
                [ for j in 0 .. m - 1 -> if j = 0 then x else $"({x} - {j})" ]
                |> String.concat " * "
            let mutable f = 1L
            for j in 2 .. m do f <- f * int64 j
            if f = 1L then factors else $"({factors}) / {f}"

/// The emitted pieces of a canonical compact fill nest's flat-pool write.
type CompactFlatWrite = {
    /// Hoisted once, just outside the nest: the contiguous pool underneath the
    /// skeleton that `allocate<>` built.
    PoolDecl: string
    /// Lines to emit inside loop level k's body, for k = 0 .. r-2, keyed by
    /// level. The innermost level has no entry: its term IS its loop counter.
    Hoists: Map<int, string list>
    /// Replaces the skeleton row walk at the innermost row-hoist site.
    RowDecl: string
}

/// Build the closed-form flat-write plan for `codeGen`, or None when the nest is
/// not a canonical compact fill -- in which case the caller keeps the skeleton
/// row walk, which is correct for every shape.
///
/// The gate is deliberately narrow; each clause is a fact the closed form needs:
///  1. ONE compact group spanning the WHOLE array (`IndexTypes = [ix]`,
///     `ix.Rank = r`). A mixed shape (a dense axis beside a compact group)
///     addresses through a Horner chain over groups that this does not spell,
///     so it keeps the skeleton. `classifyOutputStorage` is consulted too, so
///     the plan and the ALLOCATOR cannot disagree about the layout.
///  2. A COMPILE-TIME extent, equal at every level. A compact group has one
///     extent by construction; requiring the literal is what lets the outermost
///     binomial fold to a constant and keeps the hoisted polynomials cheap.
///  3. The nest IS the canonical simplex the formula describes: level k's bound
///     subtracts exactly the outer counters 0..k-1 plus `k` for a strict group,
///     i.e. its canonical floor is `sum(outer counters) + k*strict`. A
///     reordered, fused or slabbed nest fails this and keeps the skeleton.
///
/// Hermitian rides the symmetric arm: it shares the packed upper triangle
/// (`buildSymmVec` groups it with SymSymmetric) and differs only in the
/// conjugate-on-swap READ, which this does not touch.
let compactFlatWritePlan (codeGen: LoopNestCodeGen) (outRowName: string)
                         : CompactFlatWrite option =
    match codeGen.OutputType with
    | ArrayElem at ->
        let r = List.length codeGen.Bindings
        // (1) one whole-array compact group, agreeing with the allocator.
        let strictOpt =
            match at.IndexTypes, classifyOutputStorage codeGen.OutputType with
            | [ ix ], AllocSymmetric when ix.Rank = r && r >= 2 ->
                (match ix.Symmetry with
                 | SymSymmetric | SymHermitian -> Some false
                 | _ -> None)
            | [ ix ], AllocAntisymmetric when ix.Rank = r && r >= 2 ->
                (match ix.Symmetry with SymAntisymmetric -> Some true | _ -> None)
            | _ -> None
        // (2) one compile-time extent, shared by every level.
        let ns =
            codeGen.Bindings
            |> List.map (fun b -> match b.Extent with IRLit (IRLitInt v) -> Some v | _ -> None)
        let nOpt =
            match ns with
            | Some n0 :: _ when n0 > 0L && ns |> List.forall (fun e -> e = Some n0) -> Some n0
            | _ -> None
        match strictOpt, nOpt with
        | Some strict, Some n ->
            let sInc = if strict then 1 else 0
            // (3) the bounds ARE the canonical floors the formula assumes.
            let canonical =
                codeGen.Bindings
                |> List.mapi (fun k b ->
                    b.FusedRank.IsNone
                    && b.StrictOffset = k * sInc
                    && Set.ofList b.BoundDependencies = Set.ofList [ 0 .. k - 1 ])
                |> List.forall id
            if not canonical then None
            else
                let elemCpp = elemTypeToCpp at.ElemType
                let tag = sanitizeCppName codeGen.OutputName
                let poolName = $"__opool_{tag}"
                let hiName k = $"__ohi_{tag}_{k}"
                let endName k = $"__oend_{tag}_{k}"
                let offName k = $"__ooff_{tag}_{k}"
                let names = codeGen.Bindings |> List.map (_.IndexName)
                // Level 0's upper evaluation point is the pool's own cardinality
                // argument -- `n + (r-1)` symmetric, `n` strict -- and it is a
                // literal, so `C(., r)` folds and level 0 costs one subtraction
                // plus one polynomial.
                let hi0 = n + (if strict then 0L else int64 (r - 1))
                let hoists =
                    [ for k in 0 .. r - 2 ->
                        let m1 = r - k        // = m + 1, the binomial's lower argument
                        let hiHere = if k = 0 then string hi0 else hiName k
                        let lines =
                            [ // `hi_k = n + d_k - lo_k`, and `d` falls by one per
                              // level exactly as `lo` climbs by one under
                              // strictness, so `hi_k = lowEnd_{k-1} - 1` in BOTH
                              // classes: one chain, no per-class arithmetic. It is
                              // evaluated only inside level k's body, which runs
                              // only when level k has a trip -- precisely when
                              // this is positive.
                              if k > 0 then
                                  yield $"const size_t {(hiName k)} = {(endName (k - 1))} - 1;"
                              // `lowEnd_k = n + d_k - i_k >= d_k + 1 >= 1`: an
                              // absolute coordinate never reaches the extent.
                              yield $"const size_t {(endName k)} = {hiHere} - {(List.item k names)};"
                              yield sprintf "const size_t %s = %s(%s) - (%s);"
                                        (offName k)
                                        (if k = 0 then "" else offName (k - 1) + " + ")
                                        (cppFallingBinom hiHere m1)
                                        (cppFallingBinom (endName k) m1) ]
                        (k, lines) ]
                    |> Map.ofList
                Some { PoolDecl =
                         $"{elemCpp}* {poolName} = nested_array_utilities::pool_base({codeGen.OutputName}.data);"
                       Hoists = hoists
                       RowDecl =
                         $"{elemCpp}* BLADE_RESTRICT {outRowName} = {poolName} + {(offName (r - 2))};" }
        | _ -> None
    | _ -> None

// Generate complete loop nest as C++ code
// Tracks peeled names across levels and generates element bindings for all arrays at each level

// permutations / permSign moved to ReynoldsCore.fs (shared term-plan core).

// `isCommutativeOp` / `isAssociativeOp` / `foldKernelBuiltinOp` /
// `foldReorderLicensed` -- the parallel-fold reorder LICENCE -- are defined
// with the BLADE_FP_REASSOC gate near the top of this file: the expression-form
// reduce (`renderReduceExpr`) has to consult the same licence before it may
// reassociate, and F# is order-dependent. One licence predicate, one answer.

// `ompReductionOperator` -- the `reduction(<op>:acc)` operator for a builtin
// fold body -- is defined with the BLADE_FP_REASSOC gate near the top of this
// file too, because the knob's `omp simd reduction` form reads it through
// `fpReassocSimdOp`, which lives with the rest of that machinery, and F# is
// order-dependent. Path A below and the knob name the SAME operator table on
// purpose: one table, one answer, whichever construct spends it.

// `foldLaneCount` -- the lane count Path B's flat form uses below -- is defined
// with the BLADE_FP_REASSOC gate near the top of this file, because the
// `prodsum` IIFE emitter in `exprToCppCore` reads it too and F# is
// order-dependent. One definition, one evaluation order.

/// Flatten nested applications of the same commutative+associative op into a list of operands.
/// E.g. (a * b) * c -> [a; b; c]
// WALKER: spine -- flattens a chain of ONE commutative-associative op at one mode into operands; default [expr] = "an operand, not this op", safe because each operand is rendered whole by the caller
let rec flattenAssocOp (mode: IRBinOpMode) (op: IRBinOp) (expr: IRExpr) : IRExpr list =
    match expr with
    | IRBinOp (m, o, l, r, _) when o = op && m = mode ->
        flattenAssocOp mode op l @ flattenAssocOp mode op r
    | _ -> [expr]

/// Reynolds term identity: the canonical form of a kernel body under one
/// parameter permutation. Two permutations merge into one coefficient-
/// weighted term EXACTLY when their canonical forms are structurally equal,
/// so the form must be injective up to the normalizations that are
/// bit-exact:
///
///   * a variable the name map names becomes a marker carrying that NAME
///     (the permutation's renaming); every other node keeps its full
///     structure, payload included -- the recursion is `mapIRExpr`, the
///     ExprShape fold, so no variant is keyed by anything less than itself.
///     (The old string key ended in a catch-all keyed by the node's hash,
///     which ignored the name map: every permutation of a `contains`,
///     `reduce`, `prodsum`, ... body got the same key and distinct terms
///     merged -- `reynolds(lambda(x, y) -> if contains(S, x) ...)` summed
///     2*g(x,y) instead of g(x,y) + g(y,x).)
///   * float literals by BIT PATTERN (structural `=` calls 0.0 and -0.0 equal);
///     string literals escaped so no literal can spell a marker;
///   * the two operands of an ELEMENTWISE `+`, `*`, `==`, `!=` sorted: IEEE
///     `a+b` and `b+a` are the same bits, so this is exact (likewise fma's two
///     factors, and a two-operand prodsum over same-typed operands -- see the
///     arms below). Not an OUTER op (`x [+] y` is the transpose of `y [+] x`)
///     and not a complex product (its two cross products round differently
///     under FP contraction). `&&` / `||` are NOT sorted: they
///     short-circuit, and `p(y) && p(x)` evaluates a different operand first
///     than `p(x) && p(y)` -- merging them would drop an evaluation (and any
///     abort it raises);
///   * an associative `+` / `*` chain is FLATTENED (operands sorted across the
///     whole chain) only where reassociation is exact or licensed: integer and
///     Bool chains (two's-complement wrap is associative) always, float chains
///     only under an EXPLICIT BLADE_FP_REASSOC=1 (`fpReassocExplicitOptIn`:
///     this merge is not a source licence, so the 2026-10-17 fast default does
///     not reach it). `(x + y) + z` and `x + (y + z)` are
///     different float values, so merging them unlicensed would be exactly the
///     reassociation that gate exists to withhold.
///
/// Shared by codegen, the interpreter (Interp/Loops.fs) and the LLVM emitter,
/// so every lane computes the same term plan by construction.
let canonicalKey (nameMap: Map<int, string>) (expr: IRExpr) : IRExpr =
    let reassoc = fpReassocExplicitOptIn ()
    let rec exactScalar (t: IRType) =
        match t with
        | IRTScalar (ETInt32 | ETInt64 | ETNat32 | ETNat64 | ETBool) -> true
        | Tagged inner -> exactScalar inner
        | _ -> false
    let chainExact (e: IRExpr) =
        reassoc
        || (try exactScalar (typeOf e) with _ -> false)
    // A complex product is NOT bit-symmetric: `(a+bi)(c+di)` rounds ad+bc and
    // cb+da as different fused products under -ffp-contract=fast.
    let complexOperand (e: IRExpr) =
        let rec isComplex (t: IRType) =
            match t with
            | IRTScalar (ETComplex64 | ETComplex128) -> true
            | Tagged inner -> isComplex inner
            | ArrayElem at -> isComplex at.ElemType
            | _ -> false
        match e with
        | IRBinOp (_, _, l, r, _) -> (try isComplex (typeOf l) || isComplex (typeOf r) with _ -> true)
        | _ -> true
    // Two array operands with the same element type and structurally equal,
    // non-opaque extents at every axis (identity records may differ: two
    // kernel parameters over the same index space carry distinct ids).
    let sameExtents (a: IRExpr) (b: IRExpr) =
        try
            match typeOf a, typeOf b with
            | ArrayElem at, ArrayElem bt ->
                at.ElemType = bt.ElemType
                && at.IndexTypes.Length = bt.IndexTypes.Length
                && List.forall2 (fun (ia: IRIndexType) (ib: IRIndexType) ->
                        extentsAgree ia.Extent ib.Extent
                        && (match ia.Extent with IROpaqueExtent -> false | _ -> true))
                       at.IndexTypes bt.IndexTypes
            | _ -> false
        with _ -> false
    let marker (tag: string) (s: string) = IRLit (IRLitString ("\u0001" + tag + ":" + s))
    let sortOperands (xs: IRExpr list) = List.sortWith compare xs
    let rebuildChain mode op (xs: IRExpr list) =
        xs |> List.reduce (fun l r -> IRBinOp (mode, op, l, r, SrcLoc.Nowhere))
    // The name map is consulted on the ORIGINAL ids, before any rewrite, so
    // chain typing (typeOf) sees the real operands.
    let keyed =
        expr |> mapIRExpr (fun n ->
            match n with
            | IRVar (id, _) ->
                (match Map.tryFind id nameMap with
                 | Some name -> marker "var" name
                 | None -> n)
            | IRLit (IRLitFloat f) -> marker "f64" (string (System.BitConverter.DoubleToInt64Bits f))
            | IRLit (IRLitFloat32 f) -> marker "f32" (string (System.BitConverter.SingleToInt32Bits f))
            | IRLit (IRLitString s) -> IRLit (IRLitString ("\u0002" + s))
            | _ -> n)
    // Commutative normalization runs over the keyed tree, bottom-up, so a
    // parent sorts children that are already canonical. Chain exactness is
    // judged on the matching ORIGINAL node (same shape, walked in lockstep).
    let rec norm (orig: IRExpr) (k: IRExpr) : IRExpr =
        let (ExprShape (oKids, _)) = orig
        let (ExprShape (kKids, rebuild)) = k
        let k' =
            match kKids with
            | [] -> k
            | _ -> rebuild (List.map2 norm oKids kKids)
        match k' with
        | IRBinOp (IRElementwise as mode, op, _, _, _) when (op = IRAdd || op = IRMul) && chainExact orig ->
            flattenAssocOp mode op k' |> sortOperands |> rebuildChain mode op
        | IRBinOp (IRElementwise as mode, op, l, r, _)
            when (op = IRAdd || op = IREq || op = IRNeq || (op = IRMul && not (complexOperand orig))) ->
            (match sortOperands [l; r] with
             | [a; b] -> IRBinOp (mode, op, a, b, SrcLoc.Nowhere)
             | _ -> k')
        // fma(a, b, c) = a*b + c with ONE rounding: a*b is b*a exactly.
        | IRFma (a, b, c) ->
            (match sortOperands [a; b] with
             | [a'; b'] -> IRFma (a', b', c)
             | _ -> k')
        // prodsum(x, y) = sum_t x(t)*y(t): each product commutes exactly and
        // the summation order is the same, so the two-operand form is
        // symmetric bit for bit. Only when both operands provably have the
        // SAME extents: the emitter takes the trip count from the FIRST
        // operand, so swapping operands of different extents would change
        // the loop. (Three or more operands multiply left to right -- not
        // sorted.)
        | IRProdSum [x; y] ->
            (match orig with
             | IRProdSum [ox; oy] when sameExtents ox oy ->
                 IRProdSum (sortOperands [x; y])
             | _ -> k')
        | _ -> k'
    norm expr keyed

// RANK-RAISING MAP: a kernel body that IS an array literal of scalars.
//
// `A <@> lambda(t) -> [f(t), g(t)]` deduces a rank+1 output, and the emitter
// allocates it with the trailing literal extents already in `<name>_extents`
// (that part was always right). What had no path was the ROW VALUE: the body
// is inlined at the write site as a C++ *expression*, and an array literal has
// no expression form -- it needs an extents table, an allocate and per-cell
// stores, which are statements. exprToCpp's catch-all therefore fired and
// spliced a refusal into the row slot.
//
// Rendering it as an allocating IIFE would work and be wrong: it puts a heap
// allocation + a pool copy + a free in the innermost loop of what is otherwise
// a flat store. The row's cells are known statically and the destination is a
// contiguous span, so the literal writes STRAIGHT INTO the output pool -- no
// temporary, no copy, no free. That is what makes this shape usable as the
// per-row output of a multi-accumulator join, which is the reason it exists.
//
// The helper answers the one question the emitter needs: what are this
// literal's leaf expressions, in row-major (storage) order?

/// Leaves of a (possibly nested) array literal, row-major, when EVERY leaf is
/// a scalar. `None` for a non-literal body, for a leaf that is itself
/// array-valued (the row-typed-element literal is a different construction --
/// see `inferArrayLitType`'s `rowTypedElemArr` branch -- and does not flatten
/// to a fixed cell count here), and for a ragged nest (rows of differing
/// width, whose leaves would not tile the destination row).
// WALKER: whitelist -- the scalar leaves of a rectangular array literal; default = type test: array / tuple / unit leaf -> None ("not a scalar cell"), safe because the row-write emitter then keeps the generic copy path; a scalar leaf is one cell
let rec arrayLitScalarLeaves (e: IRExpr) : IRExpr list option =
    match e with
    | IRArrayLit (es, _) when not es.IsEmpty ->
        let subs = es |> List.map arrayLitScalarLeaves
        if subs |> List.exists Option.isNone then None
        else
            let got = subs |> List.map Option.get
            // Rectangular only: sub-literals must all contribute the same
            // number of cells (a scalar element contributes exactly one).
            let widths = got |> List.map List.length |> List.distinct
            if widths.Length > 1 then None else Some (List.concat got)
    | IRArrayLit _ -> None
    | _ ->
        match inferExprType e with
        | ArrayElem _ -> None
        | IRTTuple _ | IRTUnit -> None
        | _ -> Some [e]

/// Static cell count of an array type's axes `[first .. last]` (inclusive),
/// when every one of them has a literal extent. `None` otherwise -- a runtime
/// extent cannot be matched against a literal's fixed leaf count, and neither can
/// a count past Int32 (G619).
let staticCellsOfAxes (at: IRArrayType) (first: int) (last: int) : int option =
    let axes = at.IndexTypes |> List.indexed |> List.filter (fun (i, _) -> i >= first && i <= last)
    if axes.Length <> last - first + 1 then None
    else
        let ns =
            axes |> List.map (fun (_, ix) ->
                match ix.Extent with
                | IRLit (IRLitInt n) when n > 0L -> Some n
                | _ -> None)
        if ns |> List.exists Option.isNone then None
        else
            let limit = int64 System.Int32.MaxValue
            // (the running product stops at the limit, so it cannot wrap)
            let cells = ns |> List.map Option.get |> List.fold (fun acc n -> if acc > limit || n > limit then limit + 1L else acc * n) 1L
            if cells > limit then None else Some (int cells)

/// Reynolds kernel codegen result: C++ expression + dedup statistics.
type ReynoldsResult = {
    CppExpr: string
    TotalPerms: int
    UniqueTerms: int
}

/// Generate the kernel expression string, applying Reynolds permutation sum if needed.
/// For non-Reynolds kernels, just returns `exprToCpp nameMap kernelExpr`.
/// For Reynolds kernels, generates the sum over all permutations of the kernel parameters,
/// deduplicating structurally equivalent permutations via canonical keys.

/// SCALAR PRE-READS (G429). A captured scalar reaches a kernel through a
/// reference (a `[&]` closure, a `T&` parameter). Read only in an arm of an
/// `if` / `match`, or right of `&&` / `||`, it is a CONDITIONAL load, which
/// g++ cannot turn into a masked one, so the loop stays scalar. Reading it once
/// before the loop changes no value when the kernel writes nothing: a scalar
/// read cannot fail, and nothing in the loop can change the cell. Returns the
/// local declarations to emit before the loop and the name map that reads them.
/// Only a plain emitted name of a scalar number or Bool is taken (a deferred
/// value's marker, a memo slot or any spelled expression keeps its own read).
/// `nest` numbers the local's name: 0 in a form that declares it inside its own
/// brace, the compilation's next number for a nest emitted without one.
let internal scalarPreReads (nest: unit -> int) (codeGen: LoopNestCodeGen) (names: Map<int, string>) : string list * Map<int, string> =
    let body =
        match resolveCallable codeGen.KernelExpr with
        | Some c -> c.Body
        | None -> codeGen.KernelExpr
    let conditional =
        let mutable ids = Set.empty
        let take (e: IRExpr) = ids <- Set.union ids (collectVarRefsIR e)
        iterIRExpr (fun e ->
            match e with
            | IRIf (_, a, b) -> take a; take b
            | IRMatch (_, _) -> take e
            | IRBinOp (_, (IRAnd | IROr), _, b, _) -> take b
            | _ -> ()) body
        ids
    let candidates =
        codeGen.Captures |> List.choose (fun c ->
            let scalar =
                match stripUnits c.Type with
                | IRTScalar ((ETFloat64 | ETFloat32 | ETInt64 | ETInt32 | ETNat32 | ETNat64 | ETBool) as et) -> Some (irTypeToCpp (IRTScalar et))
                | _ -> None
            match scalar with
            | Some cpp when conditional.Contains c.Id && not (isDeferredCaptureMarker c.Id) ->
                let spelled = Map.tryFind c.Id names |> Option.defaultValue c.Name
                let plain =
                    spelled <> "" && not (System.Char.IsDigit spelled[0])
                    && spelled |> Seq.forall (fun ch -> ch = '_' || System.Char.IsLetterOrDigit ch)
                if plain then Some (c.Id, cpp, spelled) else None
            | _ -> None)
        |> List.distinctBy (fun (id, _, _) -> id)
    if candidates.IsEmpty || exprMayWrite codeGen.KernelExpr then ([], names)
    else
        let nestNo = nest ()
        (candidates |> List.map (fun (id, cpp, spelled) -> $"{cpp} __cap{id}_{nestNo} = {spelled};"),
         candidates |> List.fold (fun m (id, _, _) -> Map.add id $"__cap{id}_{nestNo}" m) names)

let genKernelExprWithReynolds
    (kernelExpr: IRExpr)
    (kernelParams: IRParam list)
    (hasReynolds: bool)
    (isAntisymmetric: bool)
    (nameMap: Map<int, string>)
    (paramFinalNames: Map<int, string>) : ReynoldsResult =
    if hasReynolds && kernelParams.Length >= 2 then
        // A `<$>` / `@>>` stack over the map is the envelope's POST stage,
        // applied to the sum below (IR.composeFunctorWrappers, R20); the
        // permutations sum the TERM.
        let (kernelExpr, post) = splitReynoldsPost kernelExpr
        let n = kernelParams.Length
        let paramCppNames =
            kernelParams |> List.map (fun p ->
                Map.tryFind p.VarId paramFinalNames
                |> Option.defaultValue ($"__p{p.VarId}"))
        // Name map for a permutation: each kernel param's VarId maps to the
        // C++ name of the parameter it is permuted to (layered over nameMap).
        let permNameMap (perm: int list) =
            kernelParams |> List.mapi (fun i p ->
                (p.VarId, paramCppNames[perm[i]]))
            |> List.fold (fun acc (vid, name) -> Map.add vid name acc) nameMap
        // Enumerate + dedup the permutation terms (canonical key normalizes
        // commutative ops). The plan is rendering-independent, so a future IR
        // interpreter can reuse the exact enumeration/dedup/ordering.
        let plan = reynoldsTermPlan n isAntisymmetric (fun perm -> canonicalKey (permNameMap perm) kernelExpr)
        let totalPerms = plan.TotalPerms
        let uniqueTerms = plan.Terms.Length
        // Build the sum expression with multiplicity coefficients
        let formatTerm coeff expr =
            match isAntisymmetric with
            | true ->
                if abs coeff = 1 then
                    if coeff > 0 then expr else $"(-{expr})"
                else $"({coeff} * {expr})"
            | false ->
                if coeff = 1 then expr else $"({coeff} * {expr})"
        let sumExpr =
            plan.Terms |> List.mapi (fun i (coeff, perm) ->
                let expr = exprToCpp (permNameMap perm) kernelExpr
                let term = formatTerm coeff expr
                if i = 0 then term
                elif isAntisymmetric && coeff < 0 then
                    $" - {(formatTerm (abs coeff) expr)}"
                else $" + {term}")
            |> String.concat ""
        let cppExpr =
            if plan.Terms.IsEmpty then
                "0.0"  // Complete cancellation (e.g. antisymmetrization of symmetric kernel)
            else
                $"({sumExpr})"
        // The post stage, once per cell on the summed value: its parameter
        // names the sum directly when it reads it once, else one local holds
        // it (an immediately-invoked lambda, so the sum is evaluated once).
        let cppExpr =
            match post with
            | None -> cppExpr
            | Some p ->
                let sumId = p.Params.Head.VarId
                let reads = ref 0
                iterIRExpr (fun e -> match e with IRVar (v, _) when v = sumId -> reads.Value <- reads.Value + 1 | _ -> ()) p.Body
                if reads.Value <= 1 then
                    exprToCpp (Map.add sumId cppExpr nameMap) p.Body
                else
                    let local = $"__rsum{sumId}"
                    $"([&](const auto {local}) {{ return {(exprToCpp (Map.add sumId local nameMap) p.Body)}; }})({cppExpr})"
        { CppExpr = cppExpr; TotalPerms = totalPerms; UniqueTerms = uniqueTerms }
    else
        { CppExpr = exprToCpp nameMap kernelExpr; TotalPerms = 1; UniqueTerms = 1 }

/// Compact output subscript for a compound-output loop nest. The present-cell
/// axis (the IRCompoundMask binding) contributes r*trailing_stride; a trailing
/// binding contributes the dense within-cell offset. Mirrors the read-side
/// addressing in genElementBindingNew (data + r*stride, then [t]); several
/// trailing dims are row-major. All-dims (no trailing) -> .data[r].
let compoundOutputSubscript (bindings: LoopIndexBinding list) (outName: string) : string =
    let isComp (b: LoopIndexBinding) = match b.Extent with IRCompoundMask _ | IRSparseKeys _ -> true | _ -> false
    match bindings |> List.tryFind isComp with
    | None -> ""
    | Some cb ->
        match bindings |> List.filter (isComp >> not) with
        | [] -> $".data[{cb.IndexName}]"
        | [tb] -> $".data[{cb.IndexName} * {outName}.trailing_stride + {tb.IndexName}]"
        | tb :: tbs ->
            let bound = genLoopBoundExpr (compoundArrayNamesOf bindings)
            let offset = tbs |> List.fold (fun acc b -> $"({acc}) * {bound b} + {b.IndexName}") tb.IndexName
            $".data[{cb.IndexName} * {outName}.trailing_stride + {offset}]"

/// The trailing extents of such an output, outermost first.
let compoundOutputTrailing (bindings: LoopIndexBinding list) : string list =
    bindings
    |> List.filter (fun b -> match b.Extent with IRCompoundMask _ | IRSparseKeys _ -> false | _ -> true)
    |> List.map (genLoopBoundExpr (compoundArrayNamesOf bindings))

/// The cells per present compound cell of such an output, when another
/// operand's axes are among them (the outer product of a filtered array with a
/// dense one), or the kernel consumes some of the compound's own; None = the
/// compound operand's own trailing stride.
let compoundOutputStride (bindings: LoopIndexBinding list) (compoundName: string) : string option =
    let isComp (b: LoopIndexBinding) = match b.Extent with IRCompoundMask _ | IRSparseKeys _ -> true | _ -> false
    let trailing = bindings |> List.filter (isComp >> not)
    let consumed =
        bindings |> List.exists (fun b ->
            isComp b && b.Elements |> List.exists (fun e ->
                e.Virtual.IsRealArray && e.ArrayName = compoundName && e.ArrayRank - 1 > trailing.Length))
    if bindings |> List.exists isComp && (consumed || trailing |> List.exists (fun b -> b.ExtentArrayRef <> compoundName)) then
        match trailing |> List.map (genLoopBoundExpr (compoundArrayNamesOf bindings)) with
        | [] -> Some "1"
        | bounds -> Some (String.concat " * " bounds)
    else None

/// A segment caller owns these windows; no global Array alias exists. The
/// certificate is tied to the final kernel and exact scalar peel sites.
type internal Rank1WindowReads = private {
    Kernel: IRExpr
    Bindings: LoopIndexBinding list
    Reads: (IRExpr * IRExpr * int64 * string) list
    Peels: (ElementBinding * string) list
}

/// Pure, complete admission before any source sentinel is masked or rendered.
/// The closed scalar grammar also refuses array escapes and hidden side forms.
let internal certifyRank1WindowReads (cg: LoopNestCodeGen) (kind: string)
                                    (sources: (IRId * string * ProviderReadSpec * string) list)
                                    (reachLo: int64) (reachHi: int64) (start: int64)
                                    (sideTypes: IRType list) : Result<Rank1WindowReads, string> =
    let scalar ty =
        let rec go = function
            | IRTScalar (ETFloat64 | ETFloat32 | ETInt64 | ETInt32 | ETNat32 | ETNat64 | ETBool) -> true
            | Tagged t -> go t
            | _ -> false
        go ty
    let literal = function IRLit (IRLitInt n) -> n >= 0L | _ -> false
    // Only passive scalar/plain-index types: no dependent/sparse/ragged side
    // tables or hidden executable extents. Identities/tags are provenance.
    let rec passiveType = function
        | IRTScalar _ -> true
        | IRTUnitAnnotated (t, _) -> passiveType t
        | IRTIdxTagged (t, tag) ->
            passiveType t && (match tag with IRefAnon (_, e) -> literal e | _ -> true)
        | IRTArrow (slots, result, _) ->
            passiveType result && (slots |> List.forall (function
                | SIdx ix | SIdxVirt ix ->
                    ix.Rank = 1 && ix.Symmetry = SymNone && ix.IxKind = IxKPlain
                    && ix.Dependencies.IsEmpty && literal ix.Extent
                | SVal _ -> false))
        | _ -> false
    let literalExtents ty =
        passiveType ty && (Blade.Optimize.irTypeExtentExprs ty |> List.forall literal)
    let sourceIds = sources |> List.map (fun (id, _, _, _) -> id) |> Set.ofList
    let mutable reads = []
    let mutable peels = []
    let mutable why = None
    let refuse msg = if why.IsNone then why <- Some msg
    let types = sideTypes @ [cg.OutputType] @ (cg.KernelParams |> List.map (_.Type))
                @ (cg.Captures |> List.map (_.Type))
                @ (sources |> List.map (fun (_, _, s, _) -> mkArrayLike s.VarType))
    if types |> List.exists (literalExtents >> not) then refuse "nonliteral type/extent payload"
    if cg.HasReynolds || cg.FoldWrapper.IsSome || cg.FoldChunk.IsSome || cg.ShareDecl.IsSome then
        refuse "Reynolds, fold or shared-value form"
    match cg.OutputType with
    | ArrayElem at when arrayRank at = 1 && scalar at.ElemType
                        && isFreeableDenseArrayType at && not at.IsVirtual -> ()
    | _ -> refuse "requires a dense rank-one scalar-cell output"
    let level =
        match cg.Bindings with
        | [b] when b.FusedRank.IsNone && b.BoundDependencies.IsEmpty && b.StrictOffset = 0
                   && b.Level = 0 && b.ExtentDimRef = 0 ->
            if not (b.Elements |> List.forall (fun e -> scalar e.ArrayElemType && literalExtents e.ArrayElemType)) then
                refuse "unsupported operand element type"
            match sources with
            | (_, _, s, _) :: _ ->
                match s.VarType.IndexTypes with
                | [ix] ->
                    match ix.Extent, b.Extent with
                    | IRLit (IRLitInt n), IRLit (IRLitInt m)
                        when bigint m = bigint n - (bigint reachHi - bigint reachLo) && m >= 0L -> ()
                    | _ -> refuse "loop extent disagrees with the certified window geometry"
                | _ -> refuse "unsupported source rank"
            | [] -> refuse "no rank-one source evidence"
            Some b
        | _ -> refuse "requires one unshifted dense loop level"; None
    for c in cg.Captures do
        // A normal `let A` may be reassignable in its enclosing scope. Its
        // capture descriptor is allowed ONLY because the complete body proof
        // below consumes every A occurrence as a read, never forwards/writes it.
        if not (sourceIds.Contains c.Id) && (c.IsMutable || not (scalar c.Type)) then
            refuse "unsupported mutable/array capture"
    for (_, vn, spec, win) in sources do
        if spec.VarType.IsVirtual then refuse "virtual source storage is not certified"
        match spec.VarType.IndexTypes with
        | [ix] when ix.Rank = 1 && ix.Symmetry = SymNone && ix.IxKind = IxKPlain
                    && ix.Dependencies.IsEmpty && scalar spec.VarType.ElemType ->
            match ix.Extent with
            | IRLit (IRLitInt n) when n >= 0L -> ()
            | _ -> refuse "requires a checked static source extent"
        | _ -> refuse "requires plain dense rank-one source storage"
        match kind, level with
        | "elementwise", Some b ->
            let sites = b.Elements |> List.filter (fun e -> e.ArrayName = vn)
            if sites.IsEmpty then refuse "streamed operand has no scalar peel"
            for e in sites do
                if e.Virtual <> RealArray || e.ArrayRank <> 1 || e.RankComponent <> 0 || e.DimIndex <> 0 then
                    refuse "unsupported streamed operand peel"
                else peels <- (e, win) :: peels
        | "stencil", Some b ->
            match b.Elements, cg.KernelParams with
            | [e], [p] when e.ParamVarId = p.VarId ->
                match e.Virtual with
                | VirtualRange (Some (IRLit (IRLitInt s))) when s = start -> ()
                | VirtualRange None when start = 0L -> ()
                | _ -> refuse "unsupported halo center binding"
            | _ -> refuse "requires one dense halo window parameter"
        | _ -> refuse "unsupported rank-one segment form"
    // Bounds/offsets are kept as Int64. IRAccess.Offset's int conversion is
    // deliberately NOT used as evidence for a potentially huge literal.
    let signedOffset = function
        | IRLit (IRLitInt n) -> Some n
        | NegIntLit n when n <> System.Int64.MinValue -> Some (-n)
        | _ -> None
    let windowMatches w =
        match level, cg.KernelParams with
        | Some b, [p] ->
            let sameParam =
                match w with
                | IRVar (id, _) -> id = p.VarId
                | IRParam (nm, idx, _) -> nm = p.Name && idx = p.Index
                | _ -> false
            sameParam && Blade.IRAccess.denseHaloTagOf w = (b.Elements |> List.tryHead |> Option.bind (_.SlotTag))
            && (Blade.IRAccess.denseHaloTagOf w).IsSome
        | _ -> false
    // WALKER: whitelist -- certifies a streamed segment's kernel body (literals, scalar vars / params, elementwise ops, if, let, certified halo reads, capture-free scalar callees); default false = "uncertified", safe because the caller then refuses the segment form
    let rec body (ids: Set<IRId>) (paramNames: Set<string>) (visiting: Set<IRId>) e =
        let go = body ids paramNames visiting
        match e with
        | IRLit (IRLitInt _ | IRLitFloat _ | IRLitFloat32 _ | IRLitBool _) -> true
        | IRVar (id, ty) -> ids.Contains id && not (sourceIds.Contains id) && scalar ty && literalExtents ty
        | IRParam (nm, _, ty) -> paramNames.Contains nm && scalar ty && literalExtents ty
        | IRBinOp (IRElementwise, _, a, b, _) -> go a && go b
        | NanTested _ -> false
        | IRUnaryOp (_, a) -> go a
        | IRIf (c, a, b) -> go c && go a && go b
        | IRLet (id, v, b) -> go v && body (ids.Add id) paramNames visiting b
        | IndexOfNamed (aid, ty, [IRBinOp (IRElementwise, IRAdd, w, off, _)], _)
            when kind = "stencil" && sourceIds.Contains aid && windowMatches w && literalExtents ty ->
            match signedOffset off, sources |> List.tryFind (fun (id, _, _, _) -> id = aid) with
            | Some o, Some (_, _, _, win) when o >= reachLo && o <= reachHi ->
                reads <- (e, w, o, win) :: reads
                true
            | _ -> false
        | IRApp (f, args, ret) when scalar ret && literalExtents ret ->
            match resolveCallable f with
            | Some cl when cl.Captures.IsEmpty && not (visiting.Contains cl.Id)
                           && cl.Params.Length = args.Length && scalar cl.RetType && literalExtents cl.RetType
                           && (cl.Params |> List.forall (fun p -> scalar p.Type && literalExtents p.Type))
                           && (Blade.Optimize.embeddedExtentExprs cl.Body |> List.forall literal) ->
                (args |> List.forall go)
                && body (cl.Params |> List.map (_.VarId) |> Set.ofList)
                        (cl.Params |> List.map (_.Name) |> Set.ofList) (visiting.Add cl.Id) cl.Body
            | _ -> false
        | _ -> false
    let ids = (cg.KernelParams |> List.map (_.VarId)) @ (cg.Captures |> List.map (_.Id)) |> Set.ofList
    let names = cg.KernelParams |> List.map (_.Name) |> Set.ofList
    if not (body ids names Set.empty cg.KernelExpr) then
        refuse "uncertified source read, escape, callee or scalar expression"
    // Callee bodies cannot consume this caller's reference-keyed substitutions.
    // Only capture-free scalar callees were accepted above; require all halo
    // recipes to belong to the final rendered tree, not a callee body.
    let nodes = ResizeArray<IRExpr>()
    iterIRExpr (fun node -> nodes.Add node) cg.KernelExpr
    if reads |> List.exists (fun (node, _, _, _) -> not (nodes |> Seq.exists (fun n -> obj.ReferenceEquals(n, node)))) then
        refuse "a callee contains a streamed load"
    let extentRoots = Blade.Optimize.embeddedExtentExprs cg.KernelExpr
    if extentRoots |> List.exists (function IRLit (IRLitInt n) when n >= 0L -> false | _ -> true) then
        refuse "nonliteral embedded type/extent payload"
    if kind = "stencil" && reads.IsEmpty then refuse "no certified halo loads"
    match why with
    | Some msg -> Error msg
    | None -> Ok { Kernel = cg.KernelExpr; Bindings = cg.Bindings; Reads = reads; Peels = peels }

/// Per-emission proof for exactly two plain scalar zip operands. Only this
/// module constructs it; the segment owner consumes the same checked value.
type internal Rank2BandPeels = private {
    FinalCodeGen: LoopNestCodeGen
    OuterNames: Map<int, string>
    Sources: (IRId * string * ProviderReadSpec * string) list
    CapacityRows: int64
    Columns: int64
    OuterPeels: (ElementBinding * string) list
    FinalParams: Map<int, string>
    Callees: (IRExpr * IRCallable) list
}

/// The certificate's early exit (K17): a failed check of tryCertifyRank2BandPeels,
/// with its decline text. Control flow, never a failure: the function answers it
/// as its Error.
exception private Rank2BandDecline of string

/// Nonadmission is an ordinary I1 fallback, never a new language refusal.
/// Metadata is loaded for this compile-time check, not pinned as an immutable
/// source version. The ordinary provider still loads/validates in its own path.
let internal tryCertifyRank2BandPeels (info: ApplyInfo) (cg: LoopNestCodeGen)
                                    (sources: (IRId * string * ProviderReadSpec * string) list)
                                    (runs: int64 list) (names: Map<int, string>)
                                    : Result<Rank2BandPeels, string> =
    let decline why = raise (Rank2BandDecline why)
    try
        let require condition why = if not condition then decline why
        let f64 = IRTScalar ETFloat64
        let literal = function IRLit (IRLitInt n) when n > 0L -> Some n | _ -> None
        let plain (ix: IRIndexType) =
            ix.Rank = 1 && ix.Kind = SDimension && ix.Symmetry = SymNone
            && ix.IxKind = IxKPlain && ix.Dependencies.IsEmpty && ix.Tag.IsNone
            && (literal ix.Extent).IsSome
        let dense (at: IRArrayType) =
            not at.IsVirtual && at.ElemType = f64 && at.IndexTypes.Length = 2
            && (at.IndexTypes |> List.forall plain) && isFreeableDenseArrayType at
        require (cg.MpiSlab && cg.Captures.IsEmpty && cg.KernelParams.Length = 2
                 && cg.InputArrayNames.Length = 2 && cg.SpeedupFactor = 1L && cg.OutputSymmVec = [1; 2]
                 && not cg.HasReynolds && not cg.IsAntisymmetric && not cg.OmpRequested
                 && cg.FoldWrapper.IsNone && cg.FoldChunk.IsNone && cg.ShareDecl.IsNone
                 && cg.RowEpilogue.IsNone && cg.FlatEpilogue.IsNone && cg.CompactRowEpilogue.IsNone
                 && cg.FoldOmpDecline.IsNone)
                "requires the final ordinary capture-free scalar zip renderer"
        require (info.IsCoIteration && info.Arrays.Length = 2 && info.ArrayTypes.Length = 2
                 && info.Identities.Length = 2 && info.SharedIndexTypes.Length = 2
                 && info.KernelInputRanks = [0; 0] && info.KernelOutputRank = 0
                 && info.KernelTDims.IsEmpty && info.SDimsPerArray = [2; 2]
                 && info.SymcomStates = [SCNeither; SCNeither; SCNeither; SCNeither]
                 && info.TriangularLevels = [false; false; false; false] && not info.HasReynolds
                 && info.SpeedupFactor = 1L && info.ReynoldsSpeedup = 1L
                 && info.OutputType = cg.OutputType)
                "unsupported zip metadata"
        match info.Loop with
        | IRMethodFor loop ->
            require (loop.Arrays = info.Arrays && loop.ArrayTypes = info.ArrayTypes
                     && loop.Identities = info.Identities && loop.SDimsPerArray = [2; 2]
                     && loop.TotalSDims = 4 && loop.SharedIndexTypes = info.SharedIndexTypes)
                    "method_for payload differs from the zip"
        | _ -> decline "requires direct method_for zip provenance"
        let output =
            match cg.OutputType with
            | ArrayElem at when dense at && at.Identity.IsNone
                                && at.IndexTypes = info.SharedIndexTypes -> at
            | _ -> decline "requires the exact plain shared output axes"
        let n = (literal (output.IndexTypes[0].Extent)).Value
        let m = (literal (output.IndexTypes[1].Extent)).Value
        // Conservative for supported 32/64-bit targets: bounds provider int
        // narrowing, all padded chunk strides/bytes, size_t and ptrdiff_t,
        // window/output cells and the retained owned output row skeleton.
        let fitsBytes cells = cells > 0I && cells * 8I <= bigint System.Int32.MaxValue
        require (fitsBytes (bigint n * bigint m) && fitsBytes (bigint n))
                "shape/allocation exceeds conservative checked arithmetic"
        require (sources.Length >= 1 && sources.Length <= 2
                 && (sources |> List.map (fun (id, _, _, _) -> id) |> List.distinct).Length = sources.Length
                 && (sources |> List.map (fun (_, vn, _, _) -> vn) |> List.distinct).Length = sources.Length)
                "ambiguous source identities"
        let mutable edge = None
        for sourceIndex, (id, vn, spec, win) in List.indexed sources do
            require (Map.tryFind id names = Some vn && vn <> cg.OutputName
                     && win = $"{cg.OutputName}__win{sourceIndex}"
                     && spec.Provider = "zarr" && spec.Streamed && not spec.AllowMissing
                     && System.IO.Path.IsPathFullyQualified spec.FilePath
                     && System.IO.Directory.Exists spec.FilePath
                     && spec.Window.IsNone && spec.MaskName.IsNone && spec.MaskType.IsNone
                     && dense spec.VarType && spec.VarType.IndexTypes = info.SharedIndexTypes)
                    "source capability/type does not match the final zip"
            let store = Blade.ZarrProvider.load spec.FilePath
            let meta =
                Blade.ZarrProvider.tryFindArray store spec.VarName
                |> Option.defaultWith (fun () -> decline "source metadata is absent")
            require (store.Version = 2 && meta.Version = 2 && meta.Blade.IsNone
                     && meta.Codec = Blade.ZarrProvider.CodecIdentity
                     && meta.Dtype.Code = "f8" && meta.Dtype.ByteSize = 8
                     && meta.Dtype.Elem = ETFloat64 && meta.Dtype.IsFloat
                     && meta.Shape = [n; m] && meta.Chunks.Length = 2
                     && (meta.Chunks |> List.forall (fun c -> c > 0L && c <= int64 System.Int32.MaxValue))
                     && fitsBytes (meta.Chunks |> List.fold (fun a c -> a * bigint c) 1I))
                    "requires representable local v2 identity Float64 chunks"
            let k = meta.Chunks.Head
            require (edge.IsNone || edge = Some k) "source chunk edges differ"
            edge <- Some k
        let k = edge.Value
        let w = min n k
        require (fitsBytes (bigint w * bigint m) && runs.Length >= 2 && runs.Head = 0L && List.last runs = n)
                "invalid run capacity/endpoints"
        for lo, hi in List.pairwise runs do
            // No new boundary table or unchecked lo+K arithmetic.
            require (lo >= 0L && lo < n && hi > lo && hi <= n
                     && lo % k = 0L && bigint hi = min (bigint n) (bigint lo + bigint k))
                    "run descriptor differs from the physical chunk grid"
        let sourceForPosition pos =
            match info.Arrays[pos] with
            | IRVar (id, ty) ->
                let (_, vn, spec, win) =
                    sources |> List.tryFind (fun (sid, _, _, _) -> sid = id)
                    |> Option.defaultWith (fun () -> decline "operand has no streamed source evidence")
                require (ty = mkArrayLike spec.VarType && info.ArrayTypes[pos] = spec.VarType
                         && cg.InputArrayNames[pos] = vn
                         && info.Identities[pos] = AIDVariable vn)
                        "operand identity/type/name differs"
                vn, win
            | _ -> decline "requires direct streamed operands"
        let operands = [sourceForPosition 0; sourceForPosition 1]
        require ((operands |> List.map fst |> List.distinct) = (sources |> List.map (fun (_, vn, _, _) -> vn)))
                "ordered/deduplicated sources differ"
        let outer, inner =
            match cg.Bindings with
            | [a; b] -> a, b
            | _ -> decline "requires exactly two final levels"
        for level, binding in List.indexed cg.Bindings do
            require (binding.Level = level && binding.Extent = output.IndexTypes[level].Extent
                     && binding.ExtentArrayRef = cg.InputArrayNames.Head && binding.ExtentDimRef = level
                     && binding.BoundDependencies.IsEmpty && binding.StrictOffset = 0
                     && binding.FusedRank.IsNone && not binding.IsParallel && binding.State = SCNeither
                     && binding.Elements.Length = 2)
                    "unsupported final bounds or extra peel sites"
        require (outer.IndexName <> inner.IndexName && outer.IndexName <> "" && inner.IndexName <> "")
                "ambiguous loop coordinates"
        let restrictSites = restrictPeelSites cg.Bindings
        let mutable peels = []
        let mutable finalParams = Map.empty
        for pos in 0..1 do
            let p = cg.KernelParams[pos]
            let vn, win = operands[pos]
            require (p.Type = f64 && p.Index = pos
                     && (cg.KernelParams |> List.filter (fun q -> q.VarId = p.VarId)).Length = 1
                     && not (sources |> List.exists (fun (id, _, _, _) -> id = p.VarId)))
                    "ambiguous/non-Float64 scalar parameter"
            let site level (binding: LoopIndexBinding) =
                let e = binding.Elements[pos]
                require (e.ArrayPosition = pos && e.ArrayName = vn && e.ParamName = p.Name
                         && e.ParamVarId = p.VarId && e.ArrayRank = 2 && e.ArrayElemType = f64
                         && e.RankComponent = level && e.DimIndex = level
                         && e.Virtual = RealArray && e.SlotTag.IsNone)
                        "final peel identity/provenance differs"
                e
            let a = site 0 outer
            site 1 inner |> ignore
            require (restrictSites.Contains (0, pos)) "outer row is not consumed by exactly one scalar successor"
            peels <- peels @ [(a, win)]
            finalParams <- Map.add p.VarId ($"{vn}__{outer.IndexName}__{inner.IndexName}") finalParams
        let flags (f: IRCallable) =
            not f.IsStatic && not f.IsArityPoly && f.ArityParam.IsNone && f.Parallelism.IsEmpty
            && not f.IsOmpParallel && not f.IsCudaKernel && not f.IsMpiParallel
            && not f.IsCommutative && f.CommGroups.IsEmpty && f.AntisymGroups.IsEmpty
            && f.Captures.IsEmpty && f.RetType = f64
            && (f.Params |> List.forall (fun p ->
                p.Type = f64 && not (sources |> List.exists (fun (id, _, _, _) -> id = p.VarId))))
            && (f.Params |> List.map (_.VarId) |> List.distinct).Length = f.Params.Length
            && (f.Params |> List.map (_.Name) |> List.distinct).Length = f.Params.Length
            && (f.Params |> List.mapi (fun i p -> p.Index = i) |> List.forall id)
        let mutable callees = []
        // WALKER: whitelist -- certifies a Float64 zip kernel body (float literals, params, locals, + - * /, negation, let, flagged Float64 callees); default false = "uncertified", safe because require then refuses the form
        let rec body (kparams: IRParam list) (locals: Set<IRId>) (visiting: Set<IRId>) e =
            let go = body kparams locals visiting
            match e with
            | IRLit (IRLitFloat _) -> true
            | IRVar (id, ty) ->
                ty = f64 && ((kparams |> List.exists (fun p -> p.VarId = id)) || locals.Contains id)
                && not (sources |> List.exists (fun (sid, _, _, _) -> sid = id))
            | IRParam (nm, i, ty) -> ty = f64 && (kparams |> List.exists (fun p -> p.Name = nm && p.Index = i))
            | IRBinOp (IRElementwise, (IRAdd | IRSub | IRMul | IRDiv), a, b, _) ->
                typeOf e = f64 && go a && go b
            | IRUnaryOp (IRNeg, a) -> typeOf e = f64 && go a
            | IRLet (id, value, rest) ->
                not (locals.Contains id) && not (kparams |> List.exists (fun p -> p.VarId = id))
                && not (sources |> List.exists (fun (sid, _, _, _) -> sid = id))
                && typeOf e = f64 && go value && body kparams (locals.Add id) visiting rest
            | IRApp (f, args, ret) when ret = f64 ->
                match resolveCallable f with
                | Some cl when flags cl && not (visiting.Contains cl.Id) && args.Length = cl.Params.Length ->
                    let referenceMatches =
                        match f with
                        | IRVar (id, ty) -> id = cl.Id && ty = mkFuncArrow (cl.Params |> List.map (_.Type)) cl.RetType
                        | _ -> false
                    callees <- (f, cl) :: callees
                    referenceMatches && (args |> List.forall go)
                    && body cl.Params Set.empty (visiting.Add cl.Id) cl.Body
                | _ -> false
            | _ -> false
        require (body cg.KernelParams Set.empty Set.empty cg.KernelExpr
                 && (Blade.Optimize.embeddedExtentExprs cg.KernelExpr).IsEmpty)
                "uncertified scalar body/capture/type payload"
        match resolveKernel info.Kernel with
        | Some rk ->
            let referenceMatches =
                match info.Kernel with
                | IRVar (id, ty) -> id = rk.Callable.Id && ty = mkFuncArrow (cg.KernelParams |> List.map (_.Type)) f64
                | _ -> false
            require (flags rk.Callable && rk.Callable.Params = cg.KernelParams
                     && referenceMatches && obj.ReferenceEquals(rk.Callable.Body, cg.KernelExpr))
                    "kernel metadata/body differs from the final scalar renderer"
            callees <- (info.Kernel, rk.Callable) :: callees
        | None -> decline "unresolved kernel"
        Ok {
            FinalCodeGen = cg
            OuterNames = names
            Sources = sources
            CapacityRows = w
            Columns = m
            OuterPeels = peels
            FinalParams = finalParams
            Callees = callees
        }
    with
    | Rank2BandDecline why -> Error why
    | ex when not (Blade.Failure.mustSurface ex) -> Error ex.Message

/// Checked owner contract: only the same ordered source windows/capacity can
/// consume this certificate after its renderer succeeded.
let internal rank2BandOwnsWindows (plan: Rank2BandPeels)
                                 (outputName: string) (sources: (string * ProviderReadSpec) list) (capacity: int64) =
    outputName = plan.FinalCodeGen.OutputName && capacity = plan.CapacityRows
    && sources = (plan.Sources |> List.map (fun (_, vn, spec, _) -> vn, spec))
    && (plan.Sources |> List.mapi (fun k (_, _, _, win) -> win = $"{outputName}__win{k}") |> List.forall id)

let private rank2BandStillValid (plan: Rank2BandPeels) (cg: LoopNestCodeGen) (names: Map<int, string>)
                                (streamed: Map<string, ProviderReadSpec>) =
    obj.ReferenceEquals(plan.FinalCodeGen, cg) && plan.OuterNames = names
    && (plan.Sources |> List.forall (fun (id, vn, _, _) -> Map.tryFind id names = Some vn && not (streamed.ContainsKey vn)))
    && (plan.Callees |> List.forall (fun (expr, cl) ->
        match resolveCallable expr with Some now -> obj.ReferenceEquals(now, cl) | None -> false))

/// THE CAPTURED ARRAYS A FOLD'S CELL READS THROUGH A POINTER. A simd reduction keeps its partials in memory of
/// its own, which g++ does not prove apart from a captured array's header, so it reads `x.data` again in every
/// cell and turns contiguous loads into gathers. A captured plain rank-1 array that the kernel only subscripts
/// is therefore read through its pool pointer: per array its id, the pointer's name and its declaration, which
/// belongs INSIDE the team (a pointer the region captures would be shared memory again). `isStored` answers
/// false for a name that is no Array here (a streamed variable); `own` are the kernel's parameters.
let capturedCellPointers (isStored: string -> bool) (own: Set<IRId>) (nameMap: Map<IRId, string>) (kernelExpr: IRExpr) (tag: string option) : (IRId * string * string) list =
    // by array: its type, how often the kernel names it, and how often as the array of a full subscript
    let uses = System.Collections.Generic.Dictionary<IRId, int>()
    let reads = System.Collections.Generic.Dictionary<IRId, IRType * int>()
    iterIRExpr (function
        | IRVar (v, _) -> uses[v] <- (match uses.TryGetValue v with | true, n -> n + 1 | _ -> 1)
        | IRIndex (IRVar (v, t), [ _ ], _) -> reads[v] <- (match reads.TryGetValue v with | true, (t, n) -> (t, n + 1) | _ -> (t, 1))
        | _ -> ()) kernelExpr
    let inExtents = lazy (Blade.Optimize.embeddedExtentExprs kernelExpr |> List.map collectVarRefsIR |> Set.unionMany)
    [ for KeyValue (id, (t, n)) in reads do
        match IR.stripUnits t, Map.tryFind id nameMap with
        | ArrayElem { IndexTypes = [ ix ]; IsVirtual = false; ElemType = et }, Some name
            when ix.IxKind = IxKPlain && ix.Rank = 1 && ix.Symmetry = SymNone
                 && isStored name && not (own.Contains id)
                 // (a deferred array or a memoized one has no pool of its own under that name)
                 && not (isDeferredCaptureMarker id) && not (isDeferredUnstored id) && (memoSlotOf id).IsNone
                 && uses[id] = n && not (inExtents.Value.Contains id) -> (id, name, et)
        | _ -> () ]
    |> List.sortBy (fun (id, _, _) -> id)
    |> List.mapi (fun k (id, name, et) ->
        let ptr = match tag with Some tag -> $"__rcap{k}_{tag}" | None -> $"__rcap{k}"
        (id, ptr, $"const {irTypeToCpp et}* const {ptr} = {name}.data;"))

/// The fold team's prologue of genLoopNestStreamedCore (the G35 row slots or Path B): the region is opened and
/// `depth` advances by 3; the ChunkSimd restrict aliases rename their operand positions.
let private openNestFoldTeam (codeGen: LoopNestCodeGen) (streamed: Map<string, ProviderReadSpec>) (foldChunk: FoldChunkPlan option)
        (rowSlotsLive: bool) (rowSlots: (int64 * int64) option) (compoundArrays: Set<string>)
        (fcRn: string) (fcT: string) (fcSlot: string) (fcPart: string) (fcHad: string) (fcAcc: string) (fcHas: string)
        (cellPointers: string list) (ind: int -> string) (lines: string list) (depth: int) (currentNames: Map<int, string>) =
    let mutable lines = lines
    let mutable depth = depth
    let mutable currentNames = currentNames
    match foldChunk with
    // G35 prologue: the same team sizing and the same partition as Path B,
    // but no private accumulator -- one slot per outer index, written by the
    // index's owner. Three scopes open (block / non-empty guard / parallel
    // region), closed by the epilogue, exactly like Path B's. BLOCK comments:
    // nothing here may swallow a following statement if the lines are joined.
    | Some plan when rowSlotsLive ->
        let (rows, cells) = rowSlots.Value
        recordOmpConstruct codeGen.OutputName "omp parallel num_threads(T) + serial ascending outer chain"
            $"threaded complete rows (repro): {rows} outer indices partitioned per thread (Path B partition), each index's whole fold on one thread into its slot; the outer chain serial afterwards ({cells} inner fold steps)"
        let outerBound = genLoopBoundExpr compoundArrays (List.head codeGen.Bindings)
        (ompApiUsedCell ()).Value <- true
        (foldLanesUsedCell ()).Value <- true
        lines <- lines @ [
            ind depth + "/* reduce over computation: threaded complete rows (repro) -- each row's fold on one thread into its slot, the outer chain serial after the region */" ]
            @ pathBTeamOpen depth fcRn fcT outerBound
                [ $"{plan.ElemCpp}* {fcSlot} = new {plan.ElemCpp}[{fcRn}];" ] []
        depth <- depth + 3
    | Some plan ->
        // M14 (gap G25): the form inside each chunk, decided by the producer.
        let chunkPhrase =
            match plan.ChunkForm with
            | ChunkSimd op -> $"omp simd reduction({op}) within each chunk"
            | ChunkSerial why -> $"serial within each chunk: {why}"
            | ChunkRowSlots _ -> "threaded complete rows"
        recordOmpConstruct codeGen.OutputName "omp parallel num_threads(T) + fixed-order combine"
            $"comm-licensed parallel fold: outer level chunked per thread (Path B), {chunkPhrase}"
        let outerBound = genLoopBoundExpr compoundArrays (List.head codeGen.Bindings)
        (ompApiUsedCell ()).Value <- true
        // The partition is blade_fold::chunk_lo (blade_fold_lanes.hpp): the ONE
        // function every Path B site spells, so this nest's chunks coincide
        // with the materialized fold's and the threaded vector arm's.
        (foldLanesUsedCell ()).Value <- true
        // ChunkSimd: the chunk's rank-1 real-array operands are read through
        // restrict pool aliases (the vectorizer cannot otherwise prove the
        // sweep dependence-free behind the Array struct's subscript -- the
        // same aliases the serial licensed form uses), and the accumulator is
        // seeded with the operator's identity so the reduction clause has a
        // private copy to start from. Read-only sharing is permitted under
        // restrict, `zip(x, x)` included.
        let simdAliases =
            match plan.ChunkForm with
            | ChunkSimd _ ->
                (List.head codeGen.Bindings).Elements
                |> List.filter (fun e ->
                    e.Virtual.IsRealArray && e.ArrayRank = 1
                    && (match e.SlotTag with Some t -> not (t.StartsWith "__halowin") | None -> true)
                    && not (Map.containsKey e.ArrayName streamed))
                |> List.map _.ArrayName
                |> List.distinct
                |> List.mapi (fun i nm -> (nm, $"__rsrc{i}_{plan.Tag}"))
            | ChunkSerial _ | ChunkRowSlots _ -> []
        for (nm, alias) in simdAliases do
            for e in (List.head codeGen.Bindings).Elements do
                if e.ArrayName = nm && e.Virtual.IsRealArray && e.ArrayRank = 1
                   && (match e.SlotTag with Some t -> not (t.StartsWith "__halowin") | None -> true) then
                    currentNames <- Map.add e.ArrayPosition alias currentNames
        let accSeed =
            match plan.ChunkForm with
            | ChunkSimd "*" -> "1"
            | ChunkSimd _ -> "0"
            | ChunkSerial _ | ChunkRowSlots _ -> $"{plan.ElemCpp}()"
        lines <- lines @ [
            ind depth + "// reduce over computation: comm-licensed parallel fold, outer level chunked" ]
            @ pathBTeamOpen depth fcRn fcT outerBound
                ([ $"{plan.ElemCpp}* {fcPart} = new {plan.ElemCpp}[{fcT}];"
                   // Zero-initialized: it marks which slots a thread actually wrote, so
                   // the combine is correct for ANY team size the runtime hands back
                   // (num_threads is a request -- see the flat path's note) and skips a
                   // chunk whose inner nest contributed nothing.
                   $"bool* {fcHad} = new bool[{fcT}]();" ]
                 @ (simdAliases |> List.map (fun (nm, alias) ->
                        $"const {plan.ElemCpp}* BLADE_RESTRICT {alias} = {nm}.data;")))
                // ChunkSerial: value-initialized, never READ before __rhas turns
                // true (the initializer only keeps -Wmaybe-uninitialized quiet).
                // ChunkSimd: the operator's identity, the reduction's seed.
                ([ $"{plan.ElemCpp} {fcAcc} = {accSeed};"
                   $"bool {fcHas} = false;" ] @ cellPointers)
        depth <- depth + 3
    | None -> ()
    (lines, depth, currentNames)

/// The row epilogues of genLoopNestStreamedCore's nest: the canonical compact fill, the hot-row fold (and its
/// per-cell chain), the compact row classes -- each admitted or declined, its prelude lines appended.
let private planNestRowEpilogues (codeGen: LoopNestCodeGen) (streamed: Map<string, ProviderReadSpec>) (outRowDecl: string option) (outRowName: string)
        (ompLastLevel: int) (pragmaLevel: int option) (ind: int -> string) (depth: int) (lines: string list) =
    let mutable lines = lines
    // CANONICAL COMPACT FILL: write the flat pool through the closed-form
    // offsets instead of walking the Iliffe skeleton (see compactFlatWritePlan
    // for the math and the gate; plan-simplex-blocked-compute.md section 0b
    // finding 2 for the measurement). Declined outright when the nest carries a
    // MULTI-LEVEL `collapse` -- the per-level hoists are statements BETWEEN loop
    // headers, which g++ rejects inside a collapsed prefix ("loop not permitted
    // in intervening code in OpenMP loop body"). No compact nest can reach that
    // case today (level 1 of a simplex is triangular, so genNestPragma's
    // collapse prefix stops at 1 and the nest gets `schedule(dynamic)` on level
    // 0 alone), which is exactly why the guard is cheap to keep honest.
    let compactFlat =
        if outRowDecl.IsNone || ompLastLevel > (defaultArg pragmaLevel 0) then None
        else compactFlatWritePlan codeGen outRowName
    match compactFlat with
    | Some plan -> lines <- lines @ [ind depth + plan.PoolDecl]
    | None -> ()
    // HOT-ROW FOLD SCHEDULING (Blade.Optimize.planHotRowFolds): the consumer's
    // per-row fold runs behind each produced row, inside this nest's
    // outermost loop. Only the plain materializing nest admits it: no fold
    // accumulator, no slab / segment / tile substitution of the outer level
    // (the row sums would cover one rank's rows while Allgatherv restores the
    // whole array), no streamed source, no shared-value leaf, a hoisted output
    // row (the rank-2 epilogue reads the row through that restrict pointer),
    // and no `collapse` pragma spanning level 0 and 1 (OpenMP forbids
    // intervening code inside a collapsed prefix). A declined site publishes
    // nothing, and the consumer keeps the two-pass form.
    let hotRow =
        match codeGen.RowEpilogue with
        | Some ep when codeGen.FoldWrapper.IsNone && not codeGen.MpiSlab && codeGen.ShareDecl.IsNone
                       && Map.isEmpty streamed && List.length codeGen.Bindings >= 2
                       && outRowDecl.IsSome && compactFlat.IsNone
                       && not (pragmaLevel = Some 0 && ompLastLevel > 0) ->
            Some ep
        | _ -> None
    // B2r (round-2 cell epilogues): the row's fold advanced per cell inside
    // the inner level (CellStep), when the epilogue offers it and this nest's
    // form admits it: exactly one cell loop per row (rank 2), a plain
    // rectangular inner level, and that loop NOT threaded (a threaded cell
    // loop must finish the row before its ordered chain runs). A refusal is
    // recorded and the epilogue's ordinary Body is rendered instead.
    let cellStep =
        match hotRow with
        | Some ep when ep.CellStep.IsSome ->
            let inner = List.last codeGen.Bindings
            if List.length codeGen.Bindings <> 2 then
                ep.OnCellStepDeclined "the producer nest is not one cell loop per row"; None
            elif ompLastLevel >= 1 || pragmaLevel = Some 1 then
                ep.OnCellStepDeclined "the cell loop is threaded (its row must finish before the ordered chain runs)"; None
            elif not inner.BoundDependencies.IsEmpty || inner.StrictOffset <> 0 || (domainPlanOfLevel inner).IsSome then
                ep.OnCellStepDeclined "the cell loop is not a plain rectangular sweep"; None
            else ep.CellStep
        | _ -> None
    match hotRow with
    | Some ep ->
        lines <- lines @ [ ind depth + $"// hot-row fold: `{ep.RowSumName}` holds the row fold of each row of `{codeGen.OutputName}`, computed right after the row is produced (Blade.Optimize.planHotRowFolds)" ]
        if cellStep.IsSome then
            lines <- lines @ [ ind depth + $"// cell epilogue: each row's fold advances on each cell right behind its store (`{ep.ChainName}`, register-consume), same +0 seed, same ascending order, same products" ]
        for l in ep.Prelude do lines <- lines @ [ind depth + l]
    | None -> ()
    let cellBlock =
        match hotRow, cellStep with
        | Some ep, Some _ when ep.ChainBlock > 0L -> Some ep.ChainBlock
        | _ -> None
    // COMPACT ROW CLASSES (Blade.Optimize.planCompactRowClasses): the orbit
    // fold's per-row class partials behind each packed row. The compact
    // flat-write twin of the hot-row admission above: a rank-2 compact pool
    // written through the hoisted row pointer (`compactFlat`), and none of
    // the forms that would split or reorder the outer level. A declined site
    // publishes nothing; the consumer keeps the orbit-class pass.
    let compactRow =
        match codeGen.CompactRowEpilogue with
        | Some ep when hotRow.IsNone && codeGen.FoldWrapper.IsNone && not codeGen.MpiSlab && codeGen.ShareDecl.IsNone
                       && Map.isEmpty streamed && List.length codeGen.Bindings = 2
                       && compactFlat.IsSome
                       && not (pragmaLevel = Some 0 && ompLastLevel > 0) ->
            Some ep
        | Some ep ->
            recordCodegenDecision "compact-row-classes" "" (Blade.Effects.Declined "the producer is not emitted by the plain compact row nest (sliced, streamed, fused-fold or collapsed form)") [ $"orbit fold of `{codeGen.OutputName}`" ]
            ep.OnDeclined ()
            None
        | None -> None
    match compactRow with
    | Some ep -> for l in ep.Prelude do lines <- lines @ [ind depth + l]
    | None -> ()
    (lines, compactFlat, hotRow, cellStep, cellBlock, compactRow)

/// Why the nest's licensed level, when it is not the outermost, stays serial: its one region is too short (G430).
let private innerLevelShort (codeGen: LoopNestCodeGen) : string option =
    match pragmaLevelOf codeGen.Bindings with
    | Some level when level > 0 && codeGen.FoldWrapper.IsNone ->
        let extents = codeGen.Bindings |> List.skip level |> List.map (fun b -> match b.Extent with IRLit (IRLitInt n) -> Some n | _ -> None)
        if extents |> List.forall Option.isSome 
        then
            regionShort (extents |> List.choose id |> List.fold (fun acc n -> acc * float n) 1.0) [ codeGen.KernelExpr ]
            |> Option.map (fun why -> "a team would open on every pass of the loops outside this level: " + why)
        else None
    | _ -> None

/// The census marker of a requested-but-suppressed pragma at a nest's outer level (genLoopNestStreamedCore).
let private nestSuppressedMarker (codeGen: LoopNestCodeGen) (pragmaLevel: int option) (nestKernelWrites: bool) (foldChunk: FoldChunkPlan option)
        (rowSlotsLive: bool) (ind: int -> string) (depth: int) (isOuter: bool) : string list =
    if isOuter then
        let reason =
            // The BUILD KNOB is reported FIRST when it is what declined:
            // with serial emission on, every other reason is unreachable
            // as an explanation (the nest would have been serial anyway),
            // and naming the knob is what tells a reader that the same
            // source built without it WOULD be threaded.
            if not (ompThreadEmissionEnabled ()) then ompThreadsSuppressedReason ()
            elif codeGen.FoldWrapper.IsSome && codeGen.FoldOmpDecline.IsSome then
                codeGen.FoldOmpDecline.Value
            elif codeGen.FoldWrapper.IsSome then
                "fold accumulates into a shared scalar, which is not race-safe"
            elif nestKernelWrites then
                "the kernel may write storage outside itself (G41: a writing producer keeps an ordered loop)"
            elif codeGen.Bindings |> List.exists (fun b -> (domainPlanOfLevel b).IsSome) then
                "a closed-form domain nest carries one sequential cell counter and has no thread-level form yet"
            elif (innerLevelShort codeGen).IsSome then (innerLevelShort codeGen).Value
            else "the omp(...) depth licenses no level of this nest"
        // "Emitted" means the nest gets a pragma SOMEWHERE, not
        // necessarily at this level -- an inner-licensed nest is
        // parallelized and must not be reported as serial. A Path B
        // fold nest counts as emitted: the parallel region is the
        // prologue above, not a `for` pragma on any level.
        // A MAP licence the fold turned into a chunk plan (bench gap
        // G27) is reported by the FoldChunk lines below when the plan
        // is dead, so it is excluded here -- one census line per drop.
        ompSuppressedMarker (codeGen.OmpRequested && codeGen.FoldChunk.IsNone)
                            (pragmaLevel.IsSome || foldChunk.IsSome) reason (ind depth)
        // A Path B fold nest requested omp through `FoldChunk`, not
        // through `OmpRequested` (which the fold path leaves unset), so
        // a knob-suppressed chunk plan would otherwise vanish without a
        // trace. This is the census line for exactly that case.
        @ (if codeGen.FoldChunk.IsSome && not (ompThreadEmissionEnabled ())
           then [ ind depth + $"// {(ompSuppressedPhrase (ompThreadsSuppressedReason ()))}" ]
           // The row-slot form SPENDS the request (a live team), so
           // a repro build that took it has no drop to report.
           elif codeGen.FoldChunk.IsSome && not (fpReassocEnabled ()) && not rowSlotsLive
           then [ ind depth + $"// {(ompSuppressedPhrase (fpReproReason ()))}" ]
           else [])
    else []

/// The loop header of one nest level (genLoopNestStreamedCore).
let private nestLevelHeader (codeGen: LoopNestCodeGen) (foldChunk: FoldChunkPlan option) (bound: string) (lastBindingIdx: int)
        (cellBlock: int64 option) (isOuter: bool) (bidx: int) (binding: LoopIndexBinding) : string =
    // A closed-form domain level is its own affine nest; it is never
    // chunked (chunkable excludes it) and never MPI-sliced.
    match domainPlanOfLevel binding with
    | Some plan -> genDomainLoopHeader binding plan
    | None ->
    if isOuter && codeGen.MpiSlab then
        sprintf "for (size_t %s = __blade_mpi_lo_%s; %s < __blade_mpi_hi_%s; %s++) {"
            binding.IndexName codeGen.OutputName
            binding.IndexName codeGen.OutputName
            binding.IndexName
    // Path B: the outermost level iterates this thread's chunk
    // [__rlo, __rhi) of [0, extent). Same substitution shape as the MPI
    // slab above; inner levels are untouched, so a triangular inner nest
    // runs exactly as it would serially for each outer index owned here.
    elif isOuter && foldChunk.IsSome then
        $"for (size_t {binding.IndexName} = __rlo; {binding.IndexName} < __rhi; {binding.IndexName}++) {{"
    // B2r mini-blocks (epi_blk_r > 0): the cell loop walks the block
    // [__cbk, __cbe) that the strip-mine loop opened just above it.
    elif bidx = lastBindingIdx && cellBlock.IsSome then
        $"for (size_t {binding.IndexName} = __cbk; {binding.IndexName} < __cbe; {binding.IndexName}++) {{"
    else genForLoopHeaderTo bound binding

/// The element bindings of one nest level (genLoopNestStreamedCore): the peel lines appended, the operand
/// positions' current names, the kernel parameters' final names and the streamed sites advanced.
let private genNestLevelPeels (streamed: Map<string, ProviderReadSpec>) (windowReads: Rank1WindowReads option) (bandPeels: Rank2BandPeels option)
        (restrictSites: Set<int * int>) (directRows: bool) (ind: int -> string) (depth: int) (levelIdx: int) (binding: LoopIndexBinding)
        (lines: string list) (currentNames: Map<int, string>) (paramFinalNames: Map<int, string>) (streamSites: Map<int, string list>) =
    let mutable lines = lines
    let mutable currentNames = currentNames
    let mutable paramFinalNames = paramFinalNames
    let mutable streamSites = streamSites
    // Generate element bindings for all arrays at this level. Zipping an
    // array WITH ITSELF puts two operand slots on the same (array, index):
    // both peel to the byte-identical declaration, so an identical
    // (name, code) pair is emitted once (the second slot's params resolve
    // to the first slot's binding via paramFinalNames below); the second
    // `double A____i0 = A[__i0];` was a g++ redeclaration error.
    let mutable declaredNames : Map<string, string> = Map.empty
    for elem in binding.Elements do
        match Map.tryFind elem.ArrayName streamed with
        | Some sspec ->
            // Streamed source: no array to peel -- accumulate the site
            // coordinate; at the fiber level this emits the provider
            // read + the rank-1 wrapper the kernel body consumes.
            let acc = Map.tryFind elem.ArrayPosition streamSites |> Option.defaultValue []
            let (codeLines, fiberBound, acc') = genElementBindingStreamed binding elem sspec acc
            streamSites <- Map.add elem.ArrayPosition acc' streamSites
            for c in codeLines do
                lines <- lines @ [ind depth + c]
            (match fiberBound with
             | Some fname ->
                 currentNames <- Map.add elem.ArrayPosition fname currentNames
                 paramFinalNames <- Map.add elem.ParamVarId fname paramFinalNames
             | None -> ())
        | None ->
            let currentName =
                Map.tryFind elem.ArrayPosition currentNames
                |> Option.defaultValue elem.ArrayName
            let rawRow = Set.contains (levelIdx, elem.ArrayPosition) restrictSites
            let (code, newName) =
                match windowReads |> Option.bind (fun p -> p.Peels |> List.tryFind (fun (e, _) -> obj.ReferenceEquals(e, elem))) with
                | Some (_, win) ->
                    let newName = $"{currentName}__{binding.IndexName}"
                    ($"{(elemTypeToCpp elem.ArrayElemType)} {newName} = {win}[static_cast<size_t>(static_cast<int64_t>({binding.IndexName}) - static_cast<int64_t>(__w_lo))];", newName)
                | None ->
                    match bandPeels |> Option.bind (fun p -> p.OuterPeels |> List.tryFind (fun (e, _) -> obj.ReferenceEquals(e, elem))) with
                    | Some (_, win) ->
                        let newName = $"{currentName}__{binding.IndexName}"
                        let columns = bandPeels.Value.Columns
                        ($"double* BLADE_RESTRICT {newName} = {win} + static_cast<size_t>(static_cast<int64_t>({binding.IndexName}) - static_cast<int64_t>(__w_lo)) * {columns}UL;", newName)
                    | None when directRows && directRowPeel binding elem -> genDirectRowPeel binding elem currentName
                    | None -> genElementBindingPeel rawRow binding elem currentName
            if Map.tryFind newName declaredNames <> Some code then
                lines <- lines @ [ind depth + code]
            declaredNames <- Map.add newName code declaredNames
            currentNames <- Map.add elem.ArrayPosition newName currentNames
            // Record mapping for kernel body
            match elem.Virtual with
            | VirtualRange _ | VirtualReverse ->
                paramFinalNames <- Map.add elem.ParamVarId elem.ParamName paramFinalNames
            | RealArray ->
                paramFinalNames <- Map.add elem.ParamVarId newName paramFinalNames
    (lines, currentNames, paramFinalNames, streamSites)

/// Pair each return leaf with its ownership proof, keeping conditions and
/// let initializers in their original positions. Only a direct FreshPool call
/// can own a leaf: a named array, view or unproved call always carries false.
/// The pair is emitter-local, consumed once by nestRowWriteLines; it is never
/// stored in Blade storage or passed to user code. Its Array wrapper has no
/// destructor, so an owned row's copy is followed by exactly one free.
/// None keeps the existing uniform-fresh / uniform-borrowed emission.
let private mixedRowOwnership (body: IRExpr) : IRExpr option =
    // WALKER: spine -- preserves lets and if arms and pairs their return leaves with a proof; default false ownership keeps unknown forms borrowed, so nestRowWriteLines never frees an unproved leaf
    let rec pair (e: IRExpr) : IRExpr * bool * bool =
        StackGuard.check "row ownership" Blade.Ast.noSpan
        match e with
        | IRLet (id, value, rest) ->
            let tagged, fresh, borrowed = pair rest
            IRLet (id, value, tagged), fresh, borrowed
        | IRIf (cond, a, b) ->
            let ta, fa, ba = pair a
            let tb, fb, bb = pair b
            IRIf (cond, ta, tb), fa || fb, ba || bb
        | leaf ->
            let fresh =
                match leaf, inferExprType leaf with
                | IRApp _, (ArrayElem at as ty) ->
                    rowValueIsFresh leaf && not (exprMayRetain leaf)
                    && isFreeableDenseArrayType at && not at.IsVirtual
                    && classifyOutputStorage ty = AllocDense
                    && not (hasRealSymmetry (buildSymmVec ty))
                    && Blade.Optimize.holdsNoStorage at.ElemType
                | _ -> false
            IRTuple [ leaf; IRLit (IRLitBool fresh) ], fresh, not fresh
    let tagged, fresh, borrowed = pair body
    if fresh && borrowed then Some tagged else None

/// Is the row an array-valued kernel yields a form of the kernel's own block
/// (`lambda(row) -> sort(row, key)`, which the lift binds: `let r = sort(..) in r`;
/// gap G267)? The form allocates the row, the block hands it out under its one name,
/// and the row write below copies it and is its last reader. Only the storage its
/// free releases: dense, plain, the row's rank and cell type. A run-time shape's
/// table is not freed (nothing here says whether the row owns it).
let private kernelRowIsOwnForm (codeGen: LoopNestCodeGen) (elemStr: string) (rowRank: int) : bool =
    match codeGen.KernelExpr with
    | IRLet (r, form, IRVar (r', _)) when r = r' && not codeGen.HasReynolds && not codeGen.IsAntisymmetric ->
        let ty = inferExprType form
        isStatementShaped form && isFreshPoolFormWith (fun _ -> false) form
        && (match ty with
            | ArrayElem at ->
                isFreeableDenseArrayType at && not at.IsVirtual
                && classifyOutputStorage ty = AllocDense
                && not (hasRealSymmetry (buildSymmVec ty))
                && arrayRank at = rowRank && elemTypeToCpp at.ElemType = elemStr
            | _ -> false)
    | _ -> false

// ARRAY-VALUED KERNEL RETURN (stage S3, manifestation M-C1). When the
// kernel returns an array, the output type carries the kernel's
// T-dimensions after the iterated ones, so `arrayRank > nest depth` and the
// per-iteration product is a whole ROW, not a cell. `out[i] = <call>` (what
// the pre-S3 emitter wrote) assigns an `Array<T,m>` wrapper into a slot the
// C++ side types as a scalar or a row pointer -- the shape that compiled,
// ran, and printed `[[], []]`.
//
// Instead: evaluate the row once, copy its pool into the output pool at the
// row's offset, and free it when the callee owned it. The destination is
// computed from `<name>_extents` -- the SAME table the allocation used, now
// carrying the trailing T-dims -- rather than from a chained `out[i][j]`
// subscript, so it is one formula for any inner rank and needs nothing from
// the wrapper's operator[] typing.
//
// Gated to DENSE rectangular outputs: the flat row-major offset below is
// exact only when no axis is packed. A symmetric/compound/sparse output
// with an array-valued kernel falls through to the old cell assignment,
// which the C++ compiler then rejects -- loud, and out of scope here.
//
// FREEING is conditional on `rowValueIsFresh`, on the row being a form of the
// kernel's own block (kernelRowIsOwnForm), or on the selected leaf's
// proof from mixedRowOwnership when an if mixes owned and borrowed rows.
// A kernel that CONSTRUCTS its row (the S2 call form over a materializing
// body) hands back storage this
// call allocated, so not freeing it leaks one row per outer cell. A kernel
// that PASSES ITS INPUT ROW THROUGH (`lambda(r) -> r`) hands back a view of
// the operand -- freeing that would destroy the input. `NotFresh` (which is
// also what an unresolvable callee reads as) leaks rather than guesses,
// matching the surrounding block's rule 3.
let private nestRowWriteLines (codeGen: LoopNestCodeGen) (nameMap: Map<int, string>) (casts: SubstMap) (windowed: bool)
        (renderKernel: IRExpr -> ReynoldsResult) (reynoldsResult: Lazy<ReynoldsResult>) : string list option =
    match codeGen.OutputType with
    | ArrayElem at when codeGen.FoldWrapper.IsNone
                        && not (isCompoundArrayType at)
                        && not (isSparseArrayType at)
                        && not (hasRealSymmetry codeGen.OutputSymmVec)
                        && not (List.isEmpty codeGen.Bindings)
                        && arrayRank at > List.length codeGen.Bindings ->
        let rank = arrayRank at
        let outer = List.length codeGen.Bindings
        let extentsName = $"{codeGen.OutputName}_extents"
        let elemStr = elemTypeToCpp at.ElemType
        let innerCells =
            [ outer .. rank - 1 ] |> List.map (sprintf "%s[%d]" extentsName) |> String.concat " * "
        // Row-major flattening of the OUTER indices (inner indices are 0):
        // (((i0) * e1 + i1) * e2 + i2) ...
        let flatOuter =
            codeGen.Bindings
            |> List.mapi (fun i b -> (i, b.IndexName))
            |> List.fold (fun acc (i, nm) ->
                    if i = 0 then nm
                    else $"({acc}) * {extentsName}[{i}] + {nm}") ""
        let destination =
            [ $"const size_t __rowc = (size_t)({innerCells});"
              $"{elemStr}* __rowd = nested_array_utilities::pool_base({codeGen.OutputName}.data) + (({flatOuter}) * __rowc);" ]
        // A block that makes arrays and yields one by name, or a literal of numbers read
        // off them (`{ let r = ..; let s = sort(r, k); s }`, gap G710): its statements,
        // then `write` over the names of its lets, each of which frees what it allocated
        // by the rule of every block, tables included. `reads` is what that statement
        // reads: the lets judge it as they would the block's value, though it hands
        // nothing out.
        let blockLets =
            if windowed || codeGen.HasReynolds || codeGen.IsAntisymmetric then []
            else
                match Blade.IRLift.peelLetChain codeGen.KernelExpr |> fst with
                | lets when lets |> List.exists (fun (_, ty, _) -> match stripUnits ty with ArrayElem _ -> true | _ -> false) -> lets
                | _ -> []
        let blockRow (reads: IRExpr) (write: Map<int, string> -> string list) : string list =
            let names = blockLets |> List.fold (fun m (id, _, _) -> Map.add id (localVarName id) m) nameMap
            let last = IRLet (-1, reads, IRLit IRLitUnit)
            let text = renderUnitStmts ((last, String.concat " " (write names)) :: casts) nameMap (Blade.IRLift.wrapLets blockLets last)
            [ $"{{ {text} }}" ]
        // Literal row: store the cells directly, no temporary. Reynolds is
        // excluded -- symmetrizing a body means SUMMING its permuted
        // copies, and a per-cell sum of array literals is not what the
        // stores below write; that shape falls through to the generic arm.
        //
        // A BLOCK-bodied literal kernel -- scalar lets ahead of the array
        // literal (`lambda(w) -> { let x = ...; [x + y, x - y] }`, the
        // halo/segment shape) -- takes the same direct-store path: the
        // lets render as statements inside the row-write scope, visible
        // to the leaf stores. The shape check is PURE (no rendering), so
        // a declined shape leaves no sentinel side effect behind.
        let rec literalTailOf e = match e with IRLet (_, _, b) -> literalTailOf b | t -> t
        let literalLeaves =
            match literalTailOf codeGen.KernelExpr with
            | IRArrayLit _ as tail when not codeGen.HasReynolds ->
                match arrayLitScalarLeaves tail,
                      staticCellsOfAxes at outer (rank - 1) with
                // Leaf count MUST equal the destination row's cell count:
                // the output extents are deduced from the literal's shape,
                // so a disagreement means the deduction and the body have
                // drifted apart, and writing anyway would run off the row.
                | Some leaves, Some cells when leaves.Length = cells -> Some leaves
                | _ -> None
            | _ -> None
        // A row named rather than made where the block ends: a name, a row of a
        // dense array under a name, or an `if` of those. Nothing is freed but by
        // the lets, so whose the row is does not matter.
        // WALKER: whitelist -- the tail of a kernel block; default false = "may be a new array", safe because the row is then written as before
        let rec named (e: IRExpr) =
            match e with
            | IRVar _ -> true
            | IRIndex (IRVar (_, ty), ks, _) ->
                (match stripUnits ty with ArrayElem a -> isFreeableDenseArrayType a | _ -> false)
                && ks |> List.forall (fun k -> not k.IsIRTuple)
            | IRIf (_, a, b) -> named a && named b
            | _ -> false
        match literalLeaves, snd (Blade.IRLift.peelLetChain codeGen.KernelExpr) with
        | Some leaves, _ when not blockLets.IsEmpty ->
            Some (blockRow (IRTuple leaves) (fun names ->
                destination @ (leaves |> List.mapi (fun k leaf -> $"__rowd[{k}] = {exprToCppCore casts names leaf};"))))
        | None, value when not blockLets.IsEmpty && named value ->
            Some (blockRow (IRExtent (value, 0)) (fun names ->
                [ $"auto __rowv = {exprToCppCore casts names value};"
                  $"const {elemStr}* __rows = nested_array_utilities::pool_base(__rowv.data);" ]
                @ destination
                @ [ "for (size_t __rk = 0; __rk < __rowc; __rk++) __rowd[__rk] = __rows[__rk];" ]))
        | Some leaves, _ ->
            let subst = casts
            // Render the let prefix (empty for a bare literal body): each
            // non-unit value becomes a scoped local named __v<id> --
            // renderLetExpr's convention, so the leaves' IRVar references
            // resolve -- and unit values keep their statement form.
            // WALKER: spine -- renders the let prefix of a literal-row kernel body as scoped locals; default (nm, acc) = "end of the prefix", safe because literalTailOf proved the tail is the array literal whose leaves are stored next
            let rec renderLetPrefix nm acc e =
                match e with
                | IRLet (lid, v, b) ->
                    let nm' = Map.add lid ((localVarName lid)) nm
                    let lines =
                        if isUnitValue v then
                            match renderUnitStmts subst nm v with
                            | "" -> []
                            | s -> [$"    {s}"]
                        else [$"    {letDeclType lid v} {(localVarName lid)} = {(exprToCppCore subst nm v)};"]
                    renderLetPrefix nm' (acc @ lines) b
                | _ -> (nm, acc)
            let (leafMap, letLines) = renderLetPrefix nameMap [] codeGen.KernelExpr
            Some ([
                    "{"
                  ] @ letLines @ [
                    $"    const size_t __rowc = (size_t)({innerCells});"
                    $"    {elemStr}* __rowd = nested_array_utilities::pool_base({codeGen.OutputName}.data) + (({flatOuter}) * __rowc);"
                  ] @ (leaves |> List.mapi (fun k leaf ->
                            $"    __rowd[{k}] = {(exprToCppCore subst leafMap leaf)};"))
                    @ [ "}" ])
        | None, _ ->
        // The ordinary renderer handles the tagged spine too, retaining let
        // scopes, ordered effects, capture names and window substitutions.
        // Never attach an ownership bit to a Reynolds sum of several rows.
        let tagged =
            if codeGen.HasReynolds || codeGen.IsAntisymmetric then None
            else mixedRowOwnership codeGen.KernelExpr
        let rowFree = denseFree elemStr (rank - outer) "__rowv"
        let freeStmt = $"{rowFree};"
        let rowLines, freeLines =
            match tagged with
            | Some expr ->
                let pairName = avoidUserSpelled "__row_owned"
                ([ $"    auto {pairName} = {(renderKernel expr).CppExpr};"
                   $"    const auto& __rowv = std::get<0>({pairName});" ],
                 [ $"    if (std::get<1>({pairName})) {{ {freeStmt} }}" ])
            | None ->
                ([ $"    auto __rowv = {reynoldsResult.Value.CppExpr};" ],
                 if rowValueIsFresh codeGen.KernelExpr || kernelRowIsOwnForm codeGen elemStr (rank - outer) then
                     // (a run-time length's table comes with the row: returnsOwnTable)
                     let tableFree = if not codeGen.HasReynolds && rowValueOwnsTable codeGen.KernelExpr then " delete[] __rowv.extents;" else ""
                     // (the row is copied and freed right here: nothing else names it)
                     (emission ()).Tables.ScratchArrays.Add "__rowv" |> ignore
                     [ "    " + freeStmt + (if tableFree = "" then plainFreeMark "__rowv" else tableFree) ]
                 else [])
        Some ([ "{" ] @ rowLines @ [
                $"    const {elemStr}* __rows = nested_array_utilities::pool_base(__rowv.data);"
                $"    const size_t __rowc = (size_t)({innerCells});"
                $"    {elemStr}* __rowd = nested_array_utilities::pool_base({codeGen.OutputName}.data) + (({flatOuter}) * __rowc);"
                "    for (size_t __rk = 0; __rk < __rowc; __rk++) __rowd[__rk] = __rows[__rk];"
              ] @ freeLines @ [ "}" ])
    | _ -> None

/// The statements that write one row, with a `frame_pools` of the row's own around them when
/// a call of the kernel hands its arrays up (Facts.HandsUp): one row a cell of the loop, on
/// any thread, and the row is copied before the holder ends.
let private holdRowArrays (kernel: IRExpr) (write: unit -> string list option) : string list option =
    if (emission ()).Facts.HandsUp.Value.IsEmpty || inCudaDeviceDialect () || not (kernel |> existsIRExpr isHandUpCall) || not (blockKeepsNothing kernel) then write ()
    else
        let scope = (emission ()).Scope
        let outer = scope.FramePools
        let pools : FramePools option = Some { AnyShape = true; HandsUp = false; Shared = false; Holder = OtherHolder; Chain = Set.empty; BodyOpen = true; Held = Set.empty; Reports = [] }
        scope.FramePools <- pools
        let lines = try write () finally scope.FramePools <- outer
        settleFramePools pools
        match lines with
        | Some ls when ls |> List.exists (fun l -> containsIdentToken l "__fr_pools") ->
            Some ([ "{ nested_array_utilities::frame_pools __fr_held; auto* const __fr_pools = &__fr_held;" ] @ ls @ [ "}" ])
        | lines -> lines

// Generate kernel assignment (with Reynolds permutation sum if applicable).
// The shape of the assignment depends on output type:
//   - Array output: indexed slot assignment, `name[i][j]... = kernelBody;`.
//     Each loop binding contributes one bracketed index. This is the standard
//     case for `method_for(...) <@> kernel` returning a tensor.
//   - Scalar output: sum accumulation, `name += kernelBody;`. The loop nest
//     still iterates over input dimensions, but the kernel result is summed
//     into a scalar accumulator declared by the caller (genApplyCombinator).
//     Used when the function's return type is scalar even though the
//     `<@>` kernel produces a per-iteration value (the Cartesian-sum-reduce
//     pattern).
let private genNestKernelWrite (windowReads: Rank1WindowReads option) (codeGen: LoopNestCodeGen) (nameMap: Map<int, string>) (paramFinalNames: Map<int, string>)
        (outRowDecl: string option) (outRowName: string) (foldChunk: FoldChunkPlan option) (fcSlot: string) (foldAccName: string) (fcHas: string)
        (cellStep: (string -> string) option) (ind: int -> string) (depth: int) (lines: string list) : string list =
    let mutable lines = lines
    let outputIdx =
        match codeGen.OutputType with
        | IRTScalar _ -> ""
        // Tabulated (compound/sparse) output inherits the input's index: write
        // into the compact buffer (.data[r*stride + t]), not a dense [i][j] slot.
        | ArrayElem at when isCompoundArrayType at || isSparseArrayType at ->
            compoundOutputSubscript codeGen.Bindings codeGen.OutputName
        | _ ->
            codeGen.Bindings
            |> List.map (fun b -> $"[{b.IndexName}]")
            |> String.concat ""
    let assignOp =
        match codeGen.OutputType with
        | IRTScalar _ -> "+="
        | _ -> "="

    // The loop counters' casts to floating point (counterCastSubst). A Reynolds
    // sum renders each parameter under other parameters' names, and a certified
    // window renders through its own substitution: neither takes them.
    let casts =
        if codeGen.HasReynolds || windowReads.IsSome then emptySubst
        else counterCastSubst codeGen nameMap @ walkedReadSubst codeGen nameMap

    // LAZY, because rendering is not free of side effects: `exprToCpp`'s
    // refusal path appends to the expression-sentinel cell (which becomes an
    // `#error` in the translation unit) whether or not the caller keeps the
    // string. The literal-row arm below discards this value, and an eagerly
    // rendered array-literal body left a spurious `#error` behind in an
    // otherwise perfectly good program.
    let renderKernel kernelExpr =
        match windowReads with
        | Some p ->
            let subst =
                p.Reads |> List.map (fun (node, w, offset, win) ->
                    let center = exprToCpp nameMap w
                    node, $"{win}[static_cast<size_t>((static_cast<int64_t>({center}) + ({offset}LL)) - static_cast<int64_t>(__w_lo))]")
            { CppExpr = exprToCppWithSubst subst nameMap kernelExpr; TotalPerms = 1; UniqueTerms = 1 }
        | None when not casts.IsEmpty -> { CppExpr = exprToCppWithSubst casts nameMap kernelExpr; TotalPerms = 1; UniqueTerms = 1 }
        | None -> genKernelExprWithReynolds kernelExpr codeGen.KernelParams codeGen.HasReynolds codeGen.IsAntisymmetric nameMap paramFinalNames
    let reynoldsResult = lazy (renderKernel codeGen.KernelExpr)
    if codeGen.HasReynolds && reynoldsResult.Value.UniqueTerms < reynoldsResult.Value.TotalPerms then
        lines <- lines @ [ind depth + $"// Reynolds: {reynoldsResult.Value.UniqueTerms}/{reynoldsResult.Value.TotalPerms} perms unique (dedup {reynoldsResult.Value.TotalPerms / max 1 reynoldsResult.Value.UniqueTerms}x)"]
    // When the output row was hoisted, the write goes through the
    // restrict-qualified row pointer and only the innermost subscript remains.
    let (writeTarget, writeIdx) =
        match outRowDecl with
        | Some _ -> (outRowName, $"[{(List.last codeGen.Bindings).IndexName}]")
        | None -> (codeGen.OutputName, outputIdx)
    // (a row that calls hand up, gap G964, is freed once its cells are copied)
    let rowWriteLines : string list option =
        holdRowArrays codeGen.KernelExpr (fun () -> nestRowWriteLines codeGen nameMap casts windowReads.IsSome renderKernel reynoldsResult)
    // Lazy for `reynoldsResult`'s reason: `rowWriteLines`, when it fires, is
    // the whole write, and rendering this line anyway would re-enter the
    // kernel expression -- and its sentinel side effect -- for nothing.
    let assignLine = lazy (
        match codeGen.FoldWrapper, foldChunk with
        // Path B: accumulate into the THREAD-PRIVATE scalar, seeding it
        // from the chunk's first contributed value. The cell value is bound once
        // (the kernel expression can be a large Reynolds sum) and the branch is
        // loop-invariant after the first iteration.
        | Some wname, Some plan ->
            match plan.ChunkForm with
            // G35: the row's complete value into its own slot, indexed by the
            // outer level's loop counter (the nest is one level: the row
            // kernel's body is the whole fold, rendered as it is serially).
            | ChunkRowSlots _ ->
                $"{fcSlot}[{(List.head codeGen.Bindings).IndexName}] = {reynoldsResult.Value.CppExpr};"
            // ChunkSimd: the reduction statement in the `x = x op expr` shape
            // the clause requires, into the identity-seeded private copy.
            | ChunkSimd op -> $"{foldAccName} = {foldAccName} {op} {reynoldsResult.Value.CppExpr};"
            | ChunkSerial _ ->
            sprintf "{ %s __rv = %s; if (%s) %s = %s(%s, __rv); else { %s = __rv; %s = true; } }"
                plan.ElemCpp reynoldsResult.Value.CppExpr
                fcHas foldAccName wname foldAccName
                foldAccName fcHas
        // Fused fold: accumulate the kernel value through the fold-kernel
        // wrapper into the caller-declared scalar accumulator.
        | Some wname, None -> $"{codeGen.OutputName} = {wname}({codeGen.OutputName}, {reynoldsResult.Value.CppExpr});"
        | None, _ ->
            match cellStep with
            // B2r register-consume: the cell bound once (its own element
            // type), stored, then handed to the row's chain.
            | Some step ->
                let cellElem = match codeGen.OutputType with ArrayElem at -> elemTypeToCpp at.ElemType | _ -> "double"
                let stepText = step "__c"
                $"{{ const {cellElem} __c = {reynoldsResult.Value.CppExpr}; {writeTarget}{writeIdx} {assignOp} __c; {stepText} }}"
            | None -> $"{writeTarget}{writeIdx} {assignOp} {reynoldsResult.Value.CppExpr};")
    match rowWriteLines with
    | Some rw -> for l in rw do lines <- lines @ [ind depth + l]
    | None -> lines <- lines @ [ind depth + assignLine.Value]
    lines

/// The close of a hot-row nest (genLoopNestStreamedCore): the inner levels, then the row's fold on the
/// just-completed slice inside the outermost loop, then the outermost level.
let private closeNestHotRow (codeGen: LoopNestCodeGen) (cellStep: (string -> string) option) (cellBlock: int64 option) (outRowName: string)
        (ind: int -> string) (ep: RowEpilogue) (lines: string list) (depth: int) : string list * int =
    let mutable lines = lines
    let mutable depth = depth
    for _ in List.tail codeGen.Bindings do
        depth <- depth - 1
        lines <- lines @ [ind depth + "}"]
    // B2r mini-blocks: close the strip-mine loop around the cell loop.
    if cellBlock.IsSome then
        depth <- depth - 1
        lines <- lines @ [ind depth + "}"]
    let (elemStr, rank) =
        match codeGen.OutputType with
        | ArrayElem at -> (elemTypeToCpp at.ElemType, arrayRank at)
        | _ -> ("double", 2)
    let outerIdx = (List.head codeGen.Bindings).IndexName
    // Rank 2: the slice IS the hoisted output row, read through the
    // restrict pointer it was written through (any other access path to a
    // row written through a restrict pointer in the same scope would
    // violate the qualifier's contract). Rank >= 3: the slice is the
    // skeleton's leading entry, and the row pointer's scope (the level
    // r-2 body) has already closed.
    let view =
        if rank = 2 then $"Array<{elemStr}, 1> {ep.RowViewName} = {{ {outRowName}, {codeGen.OutputName}.extents + 1 }};"
        else rowView elemStr (rank - 1) ep.RowViewName codeGen.OutputName outerIdx
    lines <- lines @ [ ind depth + "{"
                       ind depth + "    " + view ]
    let epBody = if cellStep.IsSome then ep.ChainBody () else ep.Body ()
    for l in epBody do lines <- lines @ [ind depth + "    " + l]
    if cellStep.IsSome then
        let blocks = match cellBlock with Some r -> $"mini-blocks of {r}" | None -> "one fused loop"
        Blade.Optimize.recordCellEpilogue ep.Subject Blade.Effects.Applied
            [ $"row chain interleave ({blocks}): each row's prodsum(row, row) chain advances on each cell right behind its store (register-consume) into `{ep.ChainName}`, stored as the row's value"
              "strict-legal: the same products of the same stored values added in the same ascending order to the same +0; the outer combine is unchanged" ]
    lines <- lines @ [ ind depth + "}" ]
    depth <- depth - 1
    lines <- lines @ [ind depth + "}"]
    ep.OnEmitted ()
    (lines, depth)

/// The wrap split of this nest's innermost level (OptimizeWrapSplit.splitKernel), with its `blade plan` record.
/// The level is a plain counted one with a literal trip count, and one of its operands is the counter itself
/// (`range<I>`, `lo..hi`). `threaded`: the level carries the thread pragma, which then goes to the one long piece.
let internal planNestWrapSplit (codeGen: LoopNestCodeGen) (threaded: bool) : Blade.OptimizeWrapSplit.SplitPiece list option =
    let b = List.last codeGen.Bindings
    let counters =
        b.Elements |> List.choose (fun e ->
            match e.Virtual with
            | VirtualRange offset when (match e.SlotTag with Some t -> not (t.StartsWith "__halowin") | None -> true) ->
                let off = match offset with Some o -> Blade.IRPrint.tryEvalIntIR o | None -> Some 0L
                off |> Option.map (fun o -> (e.ParamVarId, o))
            | _ -> None)
    match b.Extent with
    | IRLit (IRLitInt n) when b.BoundDependencies.IsEmpty && b.StrictOffset = 0 && b.FusedRank.IsNone && (domainPlanOfLevel b).IsNone && not counters.IsEmpty ->
        let tries = counters |> List.map (fun (i, off) -> Blade.OptimizeWrapSplit.splitKernel i off n codeGen.KernelExpr)
        let subject = codeGen.OutputName
        (match tries |> List.tryPick (function Ok ps -> Some ps | Error _ -> None) with
         | Some ps when threaded && (ps |> List.filter _.Body.IsSome).Length <> 1 ->
            Blade.OptimizeWrapSplit.recordWrapSplit subject (Blade.Effects.Declined "a threaded loop with more than one long stretch") []
            None
         | Some ps when not (Blade.OptimizeWrapSplit.wrapSplitEnabled ()) ->
            Blade.OptimizeWrapSplit.recordWrapSplit subject (Blade.Effects.Declined "disabled by BLADE_WRAP_SPLIT") (Blade.OptimizeWrapSplit.describePieces ps)
            None
         | Some ps ->
            Blade.OptimizeWrapSplit.recordWrapSplit subject Blade.Effects.Applied (Blade.OptimizeWrapSplit.describePieces ps)
            Some ps
         | None ->
            (match tries with
             | Error why :: _ when why <> Blade.OptimizeWrapSplit.nothingToSplit -> Blade.OptimizeWrapSplit.recordWrapSplit subject (Blade.Effects.Declined why) []
             | _ -> ())
            None)
    | _ -> None

/// `lines` end with the innermost loop, still open: its header, the peels and the last `writeLines` lines, the
/// cell's write. That one loop becomes one loop a piece; the last piece's loop is left open in its place. The
/// annotation in front of the header (BLADE_IVDEP, a thread pragma) goes to the pieces that lost their wraps.
let private splitInnerLoop (codeGen: LoopNestCodeGen) (pieces: Blade.OptimizeWrapSplit.SplitPiece list) (writeLines: int)
        (lanesOf: IRExpr -> int option) (render: IRExpr -> string list) (pad: string) (lines: string list) : string list =
    let b = List.last codeGen.Bindings
    let headerOf (lo: int64) (hi: int64) = $"for (size_t {b.IndexName} = {lo}; {b.IndexName} < {hi}; {b.IndexName}++) {{"
    let whole = match b.Extent with IRLit (IRLitInt n) -> headerOf 0L n | _ -> ""
    match lines |> List.tryFindIndexBack (fun l -> l.EndsWith whole) with
    | Some at when whole <> "" ->
        let header = lines[at]
        let onHeader = header.Substring(0, header.Length - whole.Length)
        let annotated = at > 0 && lines[at - 1].TrimStart().StartsWith "BLADE_IVDEP"
        let before = List.truncate (if annotated then at - 1 else at) lines
        let annotation = if annotated then [ lines[at - 1] ] else []
        let tail = lines |> List.skip (at + 1)
        let (peels, write) = List.splitAt (tail.Length - writeLines) tail
        let one (last: bool) (p: Blade.OptimizeWrapSplit.SplitPiece) =
            match p.Body with
            | Some body ->
                // (the vector width is this piece's own question: without the remainders the answer may differ)
                let width (l: string) =
                    System.Text.RegularExpressions.Regex.Replace(l, @"BLADE_IVDEP(_WIDE\(\d+\))?", widenPragma (lanesOf body) "BLADE_IVDEP")
                (annotation |> List.map width) @ [ width onHeader + headerOf p.Lo p.Hi ] @ peels @ render body
            | None -> [ pad + headerOf p.Lo p.Hi ] @ peels @ write
            |> fun ls -> if last then ls else ls @ [ pad + "}" ]
        before @ (pieces |> List.mapi (fun k p -> one (k = pieces.Length - 1) p) |> List.concat)
    | _ -> Blade.Failure.internalError "C++ generator (wrap split)" "the innermost loop's header is not the plain counted one"

let private genLoopNestStreamedCore (windowReads: Rank1WindowReads option) (bandPeels: Rank2BandPeels option)
                                   (streamed: Map<string, ProviderReadSpec>) (codeGen: LoopNestCodeGen)
                                   (outerNames: Map<int, string>) (indent: int) : string list =
    match windowReads with
    | Some p when not (obj.ReferenceEquals(p.Kernel, codeGen.KernelExpr))
                  || not codeGen.MpiSlab
                  || p.Bindings.Length <> codeGen.Bindings.Length
                  || not (List.forall2 (fun a b -> obj.ReferenceEquals(a, b)) p.Bindings codeGen.Bindings) ->
        Blade.Failure.internalError "C++ generator (streamed window)" "rank-one window certificate belongs to a different kernel"
    | _ -> ()
    let ind n = String.replicate n "    "
    let mutable lines = []
    let mutable depth = indent

    // Track current peeled name for each array position
    let mutable currentNames : Map<int, string> =
        codeGen.InputArrayNames |> List.mapi (fun i n -> (i, n)) |> Map.ofList

    // Track final peeled name for each param VarId (for kernel body substitution).
    // A zero-level nest passes whole operands to its kernel: no element peel
    // runs to register their names. This occurs after a fused pipeline's
    // partial fold specializes to a rank-one input (its row is the whole
    // array). Bind those parameters directly to the already-evaluated inputs.
    // The same holds per OPERAND in a nest that does have levels (G141, lane G
    // item G2): `method_for(a, a) <@> prep` with `prep(whole: T^1, v)` peels
    // only the second operand, so the first parameter had no name and the
    // kernel call rendered it as `__v<id>` (undeclared, BL9002 at g++) with
    // every optimizer gate off. An operand position no level peels is passed
    // WHOLE (the kernel's parameter takes its full rank); the peel arms below
    // bind only the positions they peel.
    let mutable paramFinalNames : Map<int, string> =
        if codeGen.KernelParams.Length = codeGen.InputArrayNames.Length then
            let peeled =
                codeGen.Bindings |> List.collect (fun b -> b.Elements |> List.map _.ArrayPosition) |> Set.ofList
            List.zip codeGen.KernelParams codeGen.InputArrayNames
            |> List.indexed
            |> List.filter (fun (k, _) -> not (peeled.Contains k))
            |> List.map (fun (_, (p, name)) -> p.VarId, name)
            |> Map.ofList
        else Map.empty

    // Streamed sources: accumulated ABSOLUTE site coordinates per array
    // position (consumed by the fiber read at the S/T boundary).
    let mutable streamSites : Map<int, string list> = Map.empty

    // Generate nested loops with element bindings
    // Nest-level OpenMP pragma (collapse for rectangular, dynamic for triangular)
    // is prepended only at the outermost level.
    //
    // OpenMP thread-coverage instrumentation (test mode only): records the set
    // of distinct OpenMP threads that actually executed the outer parallel
    // region, and prints the count afterward. This empirically answers "did the
    // runtime distribute this generated loop across multiple threads?" -- the
    // ground-truth question, not a heuristic on pragma text. Race-free: each
    // thread writes ONLY its own slot in __omp_seen[], so no two threads touch
    // the same address. Gated behind ompTestModeEnabled() so user codegen is
    // never polluted.
    let ompInstrument = ompTestModeEnabled ()
    // Which level carries the nest's pragma (None = serial). Computed once: the
    // licence is a property of the nest, not of the level being emitted. Also
    // gates the coverage instrumentation -- which must follow the PRAGMA, not
    // level 0, since `omp(a: n)` can licence an inner level and leave the
    // outermost serial. Gating on the head binding would then instrument a nest
    // whose parallel region lives further in, and report it as never-threaded.
    //
    // The BUILD KNOB (`ompThreadEmissionEnabled`) forces this to None, which is
    // what makes a serial-emission build emit EXACTLY the unlicensed nest: no
    // pragma, `ompLastLevel = -1` so `BLADE_IVDEP` lands where it would have
    // without the clause, and no coverage instrumentation (there is no team to
    // observe). The dropped clause is reported by the marker below.
    // G41 (Codex findings 18 / 20): a kernel that may write storage outside
    // itself (an unresolved callback, a view of a captured array) gets no
    // team: its cells would race. Lowering refuses what it can prove; this is
    // the emitter's own veto, reported by the census marker below.
    let nestKernelWrites =
        codeGen.OmpRequested && codeGen.FoldWrapper.IsNone && exprMayWrite codeGen.KernelExpr
    let pragmaLevel =
        if codeGen.FoldWrapper.IsSome || not (ompThreadEmissionEnabled ()) || nestKernelWrites || (innerLevelShort codeGen).IsSome then None
        else pragmaLevelOf codeGen.Bindings
    // "This nest runs inside a parallel team", which gates the thread-coverage
    // instrumentation. A Path B fold nest qualifies without carrying a `for`
    // pragma on any level: its team is the explicit region opened below, and the
    // per-thread markers land in the innermost body exactly as they do for a
    // `parallel for` nest -- which is what lets `blade test omp-coverage` answer
    // "is the reduce's parallel region genuine" with ground truth instead of
    // pragma text.
    // (`ompThreadEmissionEnabled` guards the FoldChunk half for the same reason
    // it guards `pragmaLevel`: with the knob off no team is opened anywhere in
    // this nest, so there is nothing for the coverage instrumentation to see.)
    // The REPRO build (BLADE_FP_REPRO=1) drops the chunk plan too: Path B's
    // per-thread partials reassociate the fold, and that build keeps the serial
    // association of every fold. Same consumer-side drop as the threads knob.
    // EXCEPT the threaded complete-row form (ChunkRowSlots, bench gap G35),
    // the one chunk form that splits no chain: each outer index's whole fold
    // runs on one thread into its slot, and the outer chain runs serially
    // after the region. It is planned ONLY in the repro build, so it is exempt
    // from the last conjunct (and still dies with the threads knob).
    let rowSlots =
        match codeGen.FoldChunk with
        | Some { ChunkForm = ChunkRowSlots (rows, cells) } -> Some (rows, cells)
        | _ -> None
    let foldChunkLive =
        codeGen.FoldChunk.IsSome && ompThreadEmissionEnabled ()
        && (fpReassocEnabled () || rowSlots.IsSome)
    let outerIsParallel =
        pragmaLevel.IsSome || foldChunkLive
    // Path B: a comm-licensed fold nest. `pragmaLevel` stays None on
    // purpose -- a `parallel for` over the outer level would race on the shared
    // accumulator, which is exactly why folds were blanket-suppressed. What
    // replaces it is an explicit team with PRIVATE accumulators and a
    // fixed-order combine, emitted around the nest below. Names are tagged with
    // the fold binding so several folds can share one C++ scope.
    // The BUILD KNOB drops the chunk plan HERE, at the consumer, and nowhere
    // else: the region below is an explicit `#pragma omp parallel` calling
    // `omp_get_max_threads`/`omp_get_num_threads`, i.e. exactly the thread
    // machinery a serial-emission build must contain none of, and this is the
    // only place it is spent. The producer (`genReduceComputeBinding`'s
    // `chunkable`) deliberately still SETS the plan, because `FoldChunk.IsSome`
    // is read elsewhere as a FACT about the fold -- see the note there.
    // Without the plan the nest is the ordinary serial fold.
    let foldChunk = if foldChunkLive then codeGen.FoldChunk else None
    let fcTag = match foldChunk with Some p -> p.Tag | None -> ""
    let fcRn = $"__rn_{fcTag}"
    let fcT = $"__rT_{fcTag}"
    let fcPart = $"__rpart_{fcTag}"
    let fcHad = $"__rhad_{fcTag}"
    let fcAcc = $"__racc_{fcTag}"
    let fcHas = $"__rhas_{fcTag}"
    let fcSlot = $"__rslot_{fcTag}"
    let rowSlotsLive = foldChunk.IsSome && rowSlots.IsSome
    // The accumulator the nest body writes: the thread-private one under Path B,
    // the caller-declared shared scalar otherwise.
    let foldAccName = if foldChunk.IsSome then fcAcc else codeGen.OutputName
    // Unique region tag derived from the (unique) output name.
    let regionTag = codeGen.OutputName
    // The test-mode observation's locals carry the region tag: two
    // instrumented nests can share one C++ scope (several top-level folds in
    // `main`), and unsuffixed names were redeclarations (g++ error) there.
    let covSfx = "_" + (regionTag |> String.map (fun c -> if System.Char.IsLetterOrDigit c || c = '_' then c else '_'))
    let covMaxth = "__omp_maxth" + covSfx
    let covSeen = "__omp_seen" + covSfx
    let covTeam = "__omp_team" + covSfx
    // BLADE_WORKSPACE_CENSUS (PM06): open the site before the team, so every
    // pool a worker allocates inside it is counted against that worker.
    let wsCensus = workspaceCensusEnabled () && outerIsParallel
    if wsCensus then
        lines <- lines @ [ ind depth + "blade_rr::ws_site_begin(); /* workspace census (BLADE_WORKSPACE_CENSUS) */" ]
    if ompInstrument && outerIsParallel then
        lines <- lines @ [
            ind depth + "// [omp-coverage] thread observation (test mode)"
            ind depth + $"int {covMaxth} = blade_omp_get_max_threads();"
            ind depth + $"bool* {covSeen} = new bool[{covMaxth}]();"
            ind depth + $"int* {covTeam} = new int[{covMaxth}]();"
        ]

    let mutable atOuterLevel = true
    let lastBindingIdx = (List.length codeGen.Bindings) - 1
    let mutable bidx = 0
    let compoundArrays = compoundArrayNamesOf codeGen.Bindings
    // Path B prologue: hoist the outermost extent, size the team, and
    // open the explicit parallel region. Three scopes open here (block / non-
    // empty guard / parallel region) and are closed by the epilogue after the
    // nest, so `depth` advances by 3 before the first loop header.
    let cellPointers =
        match foldChunk with
        | Some { ChunkForm = ChunkSimd _ } when windowReads.IsNone ->
            capturedCellPointers (fun n -> not (Map.containsKey n streamed)) (codeGen.KernelParams |> List.map _.VarId |> Set.ofList)
                (withCaptureNames EnclosingNamesWin codeGen.Captures outerNames) codeGen.KernelExpr (Some fcTag)
        | _ -> []
    let (lines1, depth1, currentNames1) =
        openNestFoldTeam codeGen streamed foldChunk rowSlotsLive rowSlots compoundArrays fcRn fcT fcSlot fcPart fcHad fcAcc fcHas
            (cellPointers |> List.map (fun (_, _, decl) -> decl)) ind lines depth currentNames
    lines <- lines1
    depth <- depth1
    currentNames <- currentNames1
    // Which rank-1 input peels may drop the Array<T,1> wrapper for a
    // raw `BLADE_RESTRICT` row pointer (see restrictPeelSites for the proof
    // obligation). Streamed positions are handled by genElementBindingStreamed
    // and never consult this set -- their fiber bind IS an Array<T,1> value.
    let restrictSites = rawRowPeelSites codeGen.Bindings
    // The operands whose rows the innermost loop reads as runs of the pool (directRowPeel).
    let directRowNames =
        match List.tryLast codeGen.Bindings with
        | Some level when not codeGen.MpiSlab ->
            level.Elements
            |> List.filter (fun e -> directRowCandidate level e && not (Map.containsKey e.ArrayName streamed))
            |> List.map _.ArrayName |> List.distinct
        | _ -> []
    recordDirectRows codeGen.OutputName directRowNames
    // Hoist the innermost OUTPUT row as a raw `BLADE_RESTRICT` pointer
    // so the write target is provably distinct from every read row. Gated to
    // the shape the nest builder guarantees to be a scalar cell write:
    // a plain (non-tabulated) dense/compact array output whose rank is exactly
    // the nest depth, so `out[__i0]..[__i(n-2)]` is a `T*` row and the
    // innermost subscript is the only one left. Fold nests (scalar
    // accumulator), scalar outputs and compound/sparse outputs (flat `.data`
    // subscript) are excluded; nothing else about the nest changes.
    let outRowName = $"__orow_{(sanitizeCppName codeGen.OutputName)}"
    let outRowDecl : string option =
        match codeGen.OutputType with
        | ArrayElem at when codeGen.FoldWrapper.IsNone
                            && not (isCompoundArrayType at)
                            && not (isSparseArrayType at)
                            && List.length codeGen.Bindings >= 2
                            && arrayRank at = List.length codeGen.Bindings ->
            let prefix =
                codeGen.Bindings
                |> List.take (List.length codeGen.Bindings - 1)
                |> List.map (fun b -> $"[{b.IndexName}]")
                |> String.concat ""
            Some ($"{(elemTypeToCpp at.ElemType)}* BLADE_RESTRICT {outRowName} = {codeGen.OutputName}{prefix};")
        | _ -> None
    // `BLADE_IVDEP` (`#pragma GCC ivdep` under g++, nothing under cl/clang --
    // see cpp/blade_portability.hpp) on the innermost header, after the
    // row-peel restrict qualifiers: g++ 15.2 drops a restrict qualifier on a
    // BLOCK-SCOPE LOCAL (it only feeds restrict into its points-to solver for
    // function PARAMETERS), so
    // `ivdep` is the assertion GCC actually acts on, removing the runtime
    // alias check and scalar fallback from the vectorized loop.
    //
    // `ivdep` claims NO loop-carried dependence at all; every gate clause is load-bearing:
    //  1. `outRowDecl.IsSome` -- exactly one scalar cell written per iteration
    //     at the innermost loop variable (excludes fold/`+=`/compound writes).
    //  2. no omp coverage instrumentation -- its `__omp_seen` marker rewrites
    //     the same slot every iteration (a WAW chain); test-mode only.
    //  3. the kernel body contains no loop of its own. This clause is not about
    //     SOUNDNESS like the two above -- it is about the pragma being
    //     MEANINGFUL. A `prodsum` / `reduce` / `contains` body, or a nested
    //     combinator application, lowers to an IIFE with a `for` inside it, and
    //     the nest machinery cannot see that loop (it counts nest LEVELS). The
    //     emitted `ivdep` then sat on a loop whose body is a loop, which no
    //     compiler can vectorize -- inert text that reads, to anyone inspecting
    //     the emission, as though the vectorization had already happened. That
    //     misreading is exactly what a performance audit of these emitters
    //     reported. Declining costs nothing (the loop never vectorized) and the
    //     marker below says why, in the generated C++, where someone looking at
    //     this actually looks.
    //
    // Reads are unconstrained (inputs are distinct pools from the fresh
    // output, EmitCpp.fs:48-55). Fused nests are out of scope: every leaf
    // writes its own row, so clause 1 fails by construction there.
    let bodyHasInnerLoop = kernelBodyContainsInnerLoop codeGen.KernelExpr
    // 4. (G41, Codex re-re-review finding 15) the kernel WRITES nothing outside
    //    itself: a body that stores to captured storage (a counter, a shared
    //    cell) carries exactly the loop-carried memory dependence `ivdep`
    //    asserts away. A writer keeps the ordered loop.
    let ivdepEligible =
        outRowDecl.IsSome
        && not (ompInstrument && outerIsParallel)
        && not bodyHasInnerLoop
        && not (exprMayWrite codeGen.KernelExpr)
    // THE ONE LEVEL OF A RANK-1 NEST (gap G432). A map that takes its index
    // (`method_for(range<I>) <@> lambda(i) -> x(i) ..`, a zip with a range, a
    // halo) never reaches the flat path, and with no outer level it has no row to
    // hoist, so g++ guarded its vector loop by a run-time alias check. Its output
    // pool is the row: hoisted once above the header, in a scope that ends with
    // the loop (a qualifier's promise holds for the pointer's whole scope), and
    // the header takes `ivdep` under ivdepEligible's own clauses:
    //  1. the one write per iteration goes to the pool at the loop counter, a
    //     plain dense array the nest's caller has just made; no plan hands a
    //     nest a pool its kernel reads (pool reuse: "the reuser does not read
    //     the donor"; row destinations: the row is none of the operands);
    //  2-4. as above. What the kernel reads, and at which subscript (`x(i + 1)`,
    //     `x(p(i))`, a view), is no matter: it is another pool, and it is not
    //     written.
    // Not a level that carries a thread pragma (`ivdep` may not share its header,
    // and the pointer alone gains nothing), a domain's walk, a rank's slab or a
    // streamed operand. A body that reads a lazily filled slot (private memo) is
    // known only once it is rendered: it keeps the pointer unqualified and no
    // `ivdep`, for its first read writes the slot.
    let soleLevel =
        match codeGen.OutputType, codeGen.Bindings with
        | ArrayElem at, [ b ] ->
            codeGen.FoldWrapper.IsNone && foldChunk.IsNone && not codeGen.MpiSlab
            && windowReads.IsNone && bandPeels.IsNone && Map.isEmpty streamed
            && codeGen.RowEpilogue.IsNone && codeGen.CompactRowEpilogue.IsNone
            && (match at.IndexTypes with
                | [ ix ] -> ix.IxKind = IxKPlain && ix.Symmetry = SymNone && ix.Rank = 1
                | _ -> false)
            && (domainPlanOfLevel b).IsNone
            && not (ompInstrument && outerIsParallel)
            && not bodyHasInnerLoop
            && not (exprMayWrite codeGen.KernelExpr)
        | _ -> false
    let soleLevelOut = soleLevel && pragmaLevel.IsNone
    // Last nest level that belongs to the OpenMP construct. A `collapse(d)`
    // prefix FUSES its levels into one iteration space, and g++ then rejects a
    // pragma on any inner header of that prefix outright:
    //   error: loop not permitted in intervening code in OpenMP loop body
    //   error: not enough nested loops
    // (element peels between the headers are fine -- a PRAGMA is not.) The depth
    // is read back off the pragma the nest will actually emit rather than
    // re-derived, so this cannot drift from genNestPragma's collapse rule.
    // Levels strictly below this index are ordinary nested loops and may carry
    // ivdep; a `schedule(dynamic)` outer with a triangular inner collapses
    // nothing, so its inner levels stay eligible.
    let innermostLiteral =
        match List.tryLast codeGen.Bindings with
        | Some { Extent = IRLit (IRLitInt n); BoundDependencies = [] } -> Some n
        | _ -> None
    let outElemCpp = match codeGen.OutputType with ArrayElem at -> elemTypeToCpp at.ElemType | t -> irTypeToCpp t
    let wideLanes =
        lazy (wideLanesFor codeGen.OutputName outElemCpp innermostLiteral (List.tryLast codeGen.Bindings) codeGen.KernelExpr)
    let ompLastLevel =
        match pragmaLevel with
        | None -> -1
        | Some pl ->
            let txt = genNestPragma (List.skip pl codeGen.Bindings) ""
            // The macro spelling (blade_portability.hpp): BLADE_OMP_PARALLEL_FOR_COLLAPSE(d).
            let m = System.Text.RegularExpressions.Regex.Match(txt, @"_COLLAPSE\((\d+)\)")
            if m.Success then pl + int (m.Groups[1].Value) - 1 else pl
    let (lines2, compactFlat, hotRow, cellStep, cellBlock, compactRow) =
        planNestRowEpilogues codeGen streamed outRowDecl outRowName ompLastLevel pragmaLevel ind depth lines
    lines <- lines2
    // THE WRAP SPLIT (OptimizeWrapSplit, rule `wrap-split v1`): the innermost loop of a plain map of cells,
    // cut where a remainder of its counter wraps. A loop inside a collapsed prefix has to stay one loop.
    let wrapSplit =
        if (outRowDecl.IsNone && not soleLevel) || windowReads.IsSome || bandPeels.IsSome || not (Map.isEmpty streamed)
           || codeGen.FoldWrapper.IsSome || foldChunk.IsSome || codeGen.ShareDecl.IsSome || codeGen.MpiSlab || codeGen.HasReynolds
           || codeGen.RowEpilogue.IsSome || codeGen.CompactRowEpilogue.IsSome || compactFlat.IsSome || hotRow.IsSome || cellStep.IsSome
           || bodyHasInnerLoop || ompInstrument || exprMayWrite codeGen.KernelExpr
           || not (lastBindingIdx > ompLastLevel || lastBindingIdx = 0) then None
        else planNestWrapSplit codeGen pragmaLevel.IsSome
    // The run-time bounds, once, above the outermost header and its pragma.
    let (boundDecls, boundNames) = hoistNestBounds codeGen [ codeGen ] compoundArrays (codeGen.MpiSlab || foldChunk.IsSome)
    for d in boundDecls do lines <- lines @ [ind depth + d]
    // (the sole level's scope: its first lines are written once the body is)
    let soleLevelAt = lines.Length
    if soleLevelOut then depth <- depth + 1
    for binding in codeGen.Bindings do
        let levelIdx = bidx
        // Generate the loop header (pragma only on the outermost loop).
        // Fused-fold nests accumulate into shared scalars -- not race-safe
        // under a parallel-for -- so the pragma is suppressed entirely
        // (an omp `reduction(...)` clause is the future upgrade path).
        let isOuter = atOuterLevel
        // The pragma goes on the outermost LICENSED level, which `omp(a: n)`
        // does not force to be level 0 (see pragmaLevelOf). genNestPragma is
        // handed the suffix starting there, so its collapse/dynamic reasoning
        // runs over exactly the levels the pragma governs.
        let pragmaPrefix =
            if codeGen.FoldWrapper.IsNone && pragmaLevel = Some bidx
            then genNestPragma (List.skip bidx codeGen.Bindings) (ind depth) else ""
        recordOmpConstruct codeGen.OutputName pragmaPrefix ($"loop nest level {bidx} ({binding.IndexName})" + nestPragmaNote (List.skip bidx codeGen.Bindings))
        // Mark a requested-but-suppressed pragma at the outer level so the
        // dropped clause is visible rather than silent (see ompSuppressedMarker).
        let suppressedMarker = nestSuppressedMarker codeGen pragmaLevel nestKernelWrites foldChunk rowSlotsLive ind depth isOuter
        atOuterLevel <- false
        // MPI slab mode: the outermost level iterates this rank's slab
        // [__blade_mpi_lo_<out>, __blade_mpi_hi_<out>) -- bounds declared by
        // the slab prologue genApplyCombinator emitted before the nest.
        // Inner levels are untouched.
        let bound = Map.tryFind levelIdx boundNames |> Option.defaultWith (fun () -> genLoopBoundExpr compoundArrays binding)
        let header = nestLevelHeader codeGen foldChunk bound lastBindingIdx cellBlock isOuter bidx binding
        // Output row hoist: just outside the innermost header, re-taken per
        // outer iteration. The
        // flat-pool plan replaces the skeleton walk with `pool + <closed-form
        // offset>`; everything downstream (the `__orow[__i(r-1)]` store, the
        // restrict qualifier, BLADE_IVDEP) is unchanged, because the innermost
        // level's own term IS its loop counter at every rank.
        if bidx = lastBindingIdx then
            match compactFlat, outRowDecl with
            | Some plan, _ -> lines <- lines @ [ind depth + plan.RowDecl]
            | None, Some d -> lines <- lines @ [ind depth + d]
            | None, None -> ()
            // B2r: the row's chain, seeded +0 like the IIFE's `T __ps = 0`,
            // declared in the outer body (thread-private under a threaded
            // outer level), then the strip-mine loop when epi_blk_r > 0.
            match hotRow, cellStep with
            | Some ep, Some _ ->
                lines <- lines @ [ ind depth + $"{ep.ChainElem} {ep.ChainName} = 0;" ]
                match cellBlock with
                | Some r ->
                    lines <- lines @ [ ind depth + $"for (size_t __cbk = 0; __cbk < (size_t)({bound}); __cbk += {r}) {{"
                                       ind (depth + 1) + $"const size_t __cbe = __cbk + {r} < (size_t)({bound}) ? __cbk + {r} : (size_t)({bound});" ]
                    depth <- depth + 1
                | None -> ()
            | _ -> ()
        // `BLADE_IVDEP` must be the LAST thing before the `for`, and only
        // on a header the OpenMP construct does not own (see ompLastLevel).
        // It is the portable spelling -- cpp/blade_portability.hpp expands it
        // to `_Pragma("GCC ivdep")` under g++ and to nothing elsewhere (cl.exe
        // warns C4068 on it and clang does not implement it). `_Pragma` and not
        // `#pragma` because a `#pragma` line cannot come out of a macro, and
        // the emission site cannot `#ifdef` it: nothing may sit between the
        // annotation and its `for`.
        // Not under the B2r cell step: the loop then carries the row's ordered
        // chain, and `ivdep` is no place to make claims about a reduction.
        let ivdepPrefix =
            if ivdepEligible && bidx = lastBindingIdx && bidx > ompLastLevel && cellStep.IsNone
            then widenPragma (wideLanes.Force ()) "BLADE_IVDEP" + "\n" + ind depth else ""
        // Say IN THE GENERATED C++ that the vectorization annotation was
        // declined and why -- same rationale as `ompSuppressedMarker`, and the
        // same one-comment-line cost. This case only: the three SOUNDNESS
        // clauses are self-evident from the emitted code around them (a fold's
        // `+=`, the `__omp_seen` write are both visible), whereas "the body hides a loop" is precisely the fact the
        // emission cannot show, which is why the inert pragma read as a real one.
        let ivdepSuppressedMarker =
            if bodyHasInnerLoop && outRowDecl.IsSome
               && not (ompInstrument && outerIsParallel)
               && bidx = lastBindingIdx && bidx > ompLastLevel
            then [ ind depth + "// [ivdep] declined: kernel body contains an inner loop (prodsum/reduce/contains/nested apply), so this header cannot vectorize" ]
            else []
        // M14: the chunk's own `omp simd reduction` on the chunked outer loop
        // (a SIMD construct inside the explicit team; it opens no team).
        let chunkSimdPragma =
            match foldChunk with
            | Some plan when isOuter ->
                (match plan.ChunkForm with
                 | ChunkSimd op -> [ ind depth + $"BLADE_OMP_SIMD_REDUCTION({op}:{fcAcc})" ]
                 | ChunkSerial _ | ChunkRowSlots _ -> [])
            | _ -> []
        lines <- lines @ suppressedMarker @ ivdepSuppressedMarker @ chunkSimdPragma @ [ind depth + pragmaPrefix + ivdepPrefix + header]
        depth <- depth + 1
        // This level's share of the compact output's pool offset, hoisted here
        // because the term is invariant under every level inside it -- which is
        // what makes the addressing O(1) per cell instead of O(r). Levels
        // 0 .. r-2 only; the innermost term is its own loop counter and is spent
        // by the `__orow[...]` subscript.
        match compactFlat with
        | Some plan ->
            (match Map.tryFind levelIdx plan.Hoists with
             | Some hs -> lines <- lines @ (hs |> List.map (fun h -> ind depth + h))
             | None -> ())
        | None -> ()
        // Thread-coverage marker: record this thread as seen and the team size
        // it observes. Each thread writes ONLY its own slot (race-free). Team
        // size is captured per-slot (not a single guarded write) because
        // schedule(dynamic) does not guarantee any thread runs any iteration --
        // taking the max over slots afterward recovers the true team size.
        //
        // Placed inside the INNERMOST loop body (after ALL loop headers), not
        // the outer body: OpenMP `collapse(d)` requires the collapsed loops to
        // be perfectly nested with no intervening code (and OMP API calls are
        // explicitly forbidden between collapsed headers). Marking in the
        // innermost body is past any collapsed prefix and always legal. The
        // marker is idempotent (each thread re-sets its own slot to the same
        // values), so running it per innermost-iteration is harmless.
        if ompInstrument && outerIsParallel && bidx = lastBindingIdx then
            lines <- lines @ [
                ind depth + $"{{ int __tn = blade_omp_get_thread_num(); {covSeen}[__tn] = true; {covTeam}[__tn] = blade_omp_get_num_threads(); }}"
            ]
        bidx <- bidx + 1

        let (lines3, currentNames3, paramFinalNames3, streamSites3) =
            genNestLevelPeels streamed windowReads bandPeels restrictSites (levelIdx = lastBindingIdx && directRowNames <> []) ind depth levelIdx binding lines currentNames paramFinalNames streamSites
        lines <- lines3
        currentNames <- currentNames3
        paramFinalNames <- paramFinalNames3
        streamSites <- streamSites3

    match bandPeels with
    | Some p when paramFinalNames <> p.FinalParams ->
        Blade.Failure.internalError "C++ generator (streamed band)" "rank-two band certificate did not consume every final scalar peel"
    | _ -> ()
    // Build name map for kernel body from final peeled names
    // Start from outer scope, then overlay kernel params (kernel params take priority)
    let nameMap = paramFinalNames |> Map.fold (fun acc k v -> Map.add k v acc) outerNames
    // Captures are a FALLBACK, not an override: `c.Name` is the SOURCE-level
    // identifier, which is wrong whenever the captured binding was renamed on
    // emission (a block-local `let a = ...` inside a function body flattens to
    // `auto __v4 = ...`). `outerNames`/`paramFinalNames` already carry the
    // emitted spelling, so only fill in ids the enclosing scope doesn't know --
    // same precedence rule as `captureForwardName`.
    let nameMap =
        withCaptureNames EnclosingNamesWin codeGen.Captures nameMap
    let nameMap = cellPointers |> List.fold (fun m (id, ptr, _) -> Map.add id ptr m) nameMap

    let writeRow = if soleLevelOut then Some outRowName else outRowDecl
    let beforeWrite = lines.Length
    lines <- genNestKernelWrite windowReads codeGen nameMap paramFinalNames writeRow outRowName foldChunk fcSlot foldAccName fcHas cellStep ind depth lines
    let writeLines = lines.Length - beforeWrite
    if soleLevelOut then
        let (before, nest) = List.splitAt soleLevelAt lines
        let fillsASlot = (memoHotBody (String.concat "\n" nest)).IsSome
        let elem = match codeGen.OutputType with ArrayElem at -> elemTypeToCpp at.ElemType | t -> irTypeToCpp t
        let qualifier = if fillsASlot then "" else "BLADE_RESTRICT "
        let headerAt = nest |> List.findIndex (fun l -> l.TrimStart().StartsWith "for (")
        lines <-
            before
            @ [ ind indent + "{"
                ind (indent + 1) + $"{elem}* {qualifier}{outRowName} = {codeGen.OutputName}.data;" ]
            // (the pragma governs the next statement: on the header itself)
            @ (nest |> List.mapi (fun i l -> (i, l)) |> List.collect (fun (i, l) ->
                if i = headerAt && not fillsASlot then [ ind (indent + 1) + widenPragma (wideLanes.Force ()) "BLADE_IVDEP"; l ] else [ l ]))

    // The threaded sole level: the same facts, so its `parallel for` may ask for
    // wide vectors too. Not where the body fills a slot (known only now).
    if soleLevel && pragmaLevel.IsSome then
        let (before, nest) = List.splitAt soleLevelAt lines
        if (memoHotBody (String.concat "\n" nest)).IsNone then
            let plain = "BLADE_OMP_PARALLEL_FOR"
            match widenPragma (wideLanes.Force ()) plain with
            | wide when wide <> plain ->
                lines <- before @ (nest |> List.map (fun l -> if l.TrimStart().StartsWith (plain + "\n") then l.Replace (plain + "\n", wide + "\n") else l))
            | _ -> ()

    match wrapSplit with
    | Some pieces ->
        let render body = genNestKernelWrite windowReads { codeGen with KernelExpr = body } nameMap paramFinalNames writeRow outRowName foldChunk fcSlot foldAccName fcHas cellStep ind depth []
        let lanesOf body = wideLanesFor codeGen.OutputName outElemCpp innermostLiteral (List.tryLast codeGen.Bindings) body
        lines <- splitInnerLoop codeGen pieces writeLines lanesOf render (ind (depth - 1)) lines
    | None -> ()

    // Close all loops. Under the hot-row schedule the inner levels close
    // first, the row's fold runs on the just-completed slice inside the
    // outermost loop, then the outermost level closes.
    match hotRow with
    | Some ep ->
        let (lines4, depth4) = closeNestHotRow codeGen cellStep cellBlock outRowName ind ep lines depth
        lines <- lines4
        depth <- depth4
    | None ->
        match compactRow with
        | Some ep ->
            // Compact row classes: the packed row is complete once the inner
            // level closes; its class partials run on it through the row
            // pointer it was written through, still inside the outermost loop
            // (each row by the one thread that produced it).
            for _ in List.tail codeGen.Bindings do
                depth <- depth - 1
                lines <- lines @ [ind depth + "}"]
            let outerIdx = (List.head codeGen.Bindings).IndexName
            for l in ep.Body outRowName outerIdx do lines <- lines @ [ind depth + l]
            depth <- depth - 1
            lines <- lines @ [ind depth + "}"]
            ep.OnEmitted ()
        | None ->
            for _ in codeGen.Bindings do
                depth <- depth - 1
                lines <- lines @ [ind depth + "}"]
            // the sole level's loop, complete: header, body, closing brace
            // (a loop cut at its wraps is no longer one loop)
            if soleLevel && wrapSplit.IsNone then
                let (before, nest) = List.splitAt soleLevelAt lines
                match codeGen.Bindings, nest |> List.tryFindIndex (fun l -> l.Contains "for (") with
                | [ b ], Some at ->
                    let (opening, loop) = List.splitAt at nest
                    let isPragma (l: string) = l.TrimStart().StartsWith "BLADE_"
                    let body = loop |> List.skip 1 |> List.take (loop.Length - 2)
                    let bound = Map.tryFind 0 boundNames |> Option.defaultWith (fun () -> genLoopBoundExpr compoundArrays b)
                    (match replayedLoop codeGen.OutputName codeGen.KernelExpr (wideLanes.Force ()) pragmaLevel.IsSome b.IndexName bound body depth with
                     | Some blocks -> lines <- before @ (opening |> List.filter (isPragma >> not)) @ blocks
                     | None -> ())
                | _ -> ()
            if soleLevelOut then
                depth <- depth - 1
                lines <- lines @ [ind depth + "}"]

    // Path B epilogue: publish this thread's partial, close the region,
    // then combine in THREAD ORDER through the same wrapper -- a fixed order, so
    // a fixed OMP_NUM_THREADS reproduces bit-for-bit. Chunks that contributed
    // nothing (an outer index whose inner nest is empty) are skipped, and the
    // caller's seed -- already in the shared accumulator -- enters the fold first,
    // which is what makes this the serial left fold up to associativity.
    match foldChunk, codeGen.FoldWrapper with
    // G35 epilogue: close the region, then the OUTER chain exactly as the
    // serial walk runs it -- the caller's seed (already in the accumulator)
    // first, every slot in ascending index order through the same wrapper.
    // No partial combine: nothing here is a reassociation.
    | Some _, Some wname when rowSlotsLive ->
        lines <- lines @ pathBTeamClose depth []
            [ $"for (size_t __ri = 0; __ri < {fcRn}; __ri++) {codeGen.OutputName} = {wname}({codeGen.OutputName}, {fcSlot}[__ri]);"
              $"delete[] {fcSlot};" ]
        depth <- depth - 3
    | Some plan, Some wname ->
        // ChunkSimd: a one-level chunk contributed exactly when it was
        // non-empty (the identity seed is never published for an empty one).
        let hadExpr =
            match plan.ChunkForm with
            | ChunkSimd _ -> "(__rhi > __rlo)"
            | ChunkSerial _ | ChunkRowSlots _ -> fcHas
        lines <- lines @ pathBTeamClose depth
            [ $"{fcPart}[__rt] = {fcAcc};"
              $"{fcHad}[__rt] = {hadExpr};" ]
            [ $"for (int __rt = 0; __rt < {fcT}; __rt++) if ({fcHad}[__rt]) {codeGen.OutputName} = {wname}({codeGen.OutputName}, {fcPart}[__rt]);"
              $"delete[] {fcPart}; delete[] {fcHad};" ]
        depth <- depth - 3
    | _ -> ()

    // [omp-coverage] after the nest: report the parallel team size and the
    // number of threads that actually did work. The harness uses:
    //   - teamsz > 1               => a genuine parallel region was created
    //   - maxth > 1 && teamsz == 1 => ERROR: pragma not honored (serial region)
    //   - maxth > 1 && teamsz > 1 && distinct == 1 => WARNING: region parallel
    //                                but scheduler put all work on one thread
    //                                (an allowed scheduler choice, not a bug)
    //   - maxth == 1               => single-core context, correctly serial
    if ompInstrument && outerIsParallel then
        lines <- lines @ [
            ind depth + "{ int __omp_distinct = 0; int __omp_teamsz = 0;"
            ind depth + $"  for (int __t = 0; __t < {covMaxth}; __t++) {{"
            ind depth + $"    if ({covSeen}[__t]) __omp_distinct++;"
            ind depth + $"    if ({covTeam}[__t] > __omp_teamsz) __omp_teamsz = {covTeam}[__t];"
            ind depth + "  }"
            ind depth + $"  std::cout << \"[omp-coverage] region={regionTag} teamsz=\" << __omp_teamsz << \" distinct=\" << __omp_distinct << \" maxth=\" << {covMaxth} << std::endl;"
            ind depth + $"  delete[] {covSeen}; delete[] {covTeam}; }}"
        ]
    if wsCensus then
        lines <- lines @ [ ind depth + $"blade_rr::ws_site_end(\"{regionTag}\", blade_omp_get_max_threads()); /* workspace census */" ]

    lines

/// Count rectangular axes and canonical simplex groups, without walking
/// their cells. Groups must be contiguous and share the same base extent.
/// Double products are intentional: this is a scheduling estimate, not a
/// storage offset, and must not wrap size_t before comparison with the cutoff.
let nestTrips (bindings: LoopIndexBinding list) : string option =
    let compound = compoundArrayNamesOf bindings
    let bound = genLoopBoundExpr compound
    let rec groups remaining acc =
        match remaining with
        | [] -> Some (List.rev acc |> String.concat " * ")
        | first :: tail when first.BoundDependencies.IsEmpty && first.StrictOffset = 0
                             && first.FusedRank.IsNone && (domainPlanOfLevel first).IsNone ->
            let followers = tail |> List.takeWhile (fun b -> not b.BoundDependencies.IsEmpty)
            let group = first :: followers
            let strict = followers |> List.exists (fun b -> b.StrictOffset <> 0)
            let canonical =
                group |> List.mapi (fun k b ->
                    b.Level = first.Level + k && b.FusedRank.IsNone
                    && (domainPlanOfLevel b).IsNone && bound b = bound first
                    && b.StrictOffset = (if strict then k else 0)
                    && Set.ofList b.BoundDependencies = Set.ofList [ first.Level .. first.Level + k - 1 ])
                |> List.forall id
            if not canonical then None
            else
                let n = bound first
                let r = group.Length
                let count =
                    if r = 1 then $"(size_t)({n})"
                    else
                        let factors =
                            [ 0 .. r - 1 ] |> List.map (fun k ->
                                let delta = if strict then -k else k
                                $"(((double)({n}) + ({delta}.0)) / {k + 1}.0)")
                            |> String.concat " * "
                        let minN = if strict then r else 1
                        $"((double)({n}) < {minN}.0 ? 0.0 : ({factors}))"
                groups (tail |> List.skip followers.Length) (count :: acc)
        | _ -> None
    if bindings.IsEmpty then None else groups bindings []

/// "Is this nest long enough for a thread team?" as a C++ test, for a nest whose
/// length only the run knows (G430): the trips of its levels from `level` on (the
/// licensed one) times the work of one iteration, the rows its kernel receives
/// included. Canonical triangular groups use binomial counts (G503). None for
/// other dependent bounds, unpriced iterations, or a length already known here.
let nestLongEnough (codeGen: LoopNestCodeGen) (level: int) (bodies: IRExpr list) : string option =
    let levels = codeGen.Bindings |> List.skip level
    // An inner simplex depends on outer coordinates not yet in scope here.
    // nestTrips rejects that shape instead of counting a rectangular box.
    match (if codeGen.HasReynolds then None else nestTrips levels) with
    | None -> None
    | Some trips ->
        let compound = compoundArrayNamesOf codeGen.Bindings
        // A parameter that receives a plain dense row: its cells are the operand's trailing extents.
        let ranks =
            codeGen.Bindings |> List.collect _.Elements |> List.filter (_.Virtual.IsRealArray)
            |> List.map (fun e -> (e.ArrayPosition, (e.ArrayName, e.ArrayRank))) |> Map.ofList
        let rowCells =
            if codeGen.KernelParams.Length <> codeGen.InputArrayNames.Length then Map.empty
            else
                codeGen.KernelParams |> List.indexed |> List.choose (fun (i, p) ->
                    match stripUnits p.Type, Map.tryFind i ranks with
                    | ArrayElem row, Some (name, rank)
                        when not (compound.Contains name) && row.IndexTypes |> List.forall (fun ix -> ix.IxKind = IxKPlain && ix.Rank = 1 && ix.Symmetry = SymNone)
                             && rank > row.IndexTypes.Length ->
                        let dims = [ rank - row.IndexTypes.Length .. rank - 1 ]
                        Some (p.VarId, dims |> List.map (fun d -> $"{name}.extents[{d}]") |> String.concat " * ")
                    | _ -> None)
                |> Map.ofList
        runTimeLengthTest (level = 0) trips rowCells bodies

/// The test that sends a map nest to its threads or to its serial form. A fold
/// nest is tested where its accumulator is declared (CodeGenBinding.foldByLength).
let private nestLengthTest (streamed: Map<string, ProviderReadSpec>) (codeGen: LoopNestCodeGen) : string option =
    if codeGen.FoldWrapper.IsSome || codeGen.MpiSlab || codeGen.ShareDecl.IsSome || not streamed.IsEmpty
       || codeGen.RowEpilogue.IsSome || codeGen.FlatEpilogue.IsSome || codeGen.CompactRowEpilogue.IsSome
       || ompTestModeEnabled () || workspaceCensusEnabled () || exprMayWrite codeGen.KernelExpr
       // a short region of literal extents is serial already (innerLevelShort)
       || (innerLevelShort codeGen).IsSome then None
    else
    match pragmaLevelOf codeGen.Bindings with
    | None -> None
    | Some level ->
        // (a region whose every extent is literal was judged at compile time)
        let literal (b: LoopIndexBinding) = match b.Extent with IRLit (IRLitInt _) -> true | _ -> false
        if level > 0 && codeGen.Bindings |> List.skip level |> List.forall literal then None
        else nestLongEnough codeGen level [ codeGen.KernelExpr ]

/// The ordinary (no streamed sources) nest emitter -- every existing call
/// site goes through here; only genApplyCombinator's provider-aware paths
/// use genLoopNestStreamed directly.
let genLoopNestStreamed (streamed: Map<string, ProviderReadSpec>) (codeGen: LoopNestCodeGen) (outerNames: Map<int, string>) (indent: int) : string list =
    let nestNumber () =
        let cell = (emission ()).Handoffs.PreReadNests
        cell.Value <- cell.Value + 1
        cell.Value
    let (preReads, names) = scalarPreReads nestNumber codeGen outerNames
    let ind = String.replicate indent "    "
    (preReads |> List.map (fun d -> ind + d))
    @ (match nestLengthTest streamed codeGen with
       | None -> genLoopNestStreamedCore None None streamed codeGen names indent
       | Some test ->
           [ $"{ind}if ({test}) {{ /* long enough for a thread team (BLADE_OMP_MIN_LENGTH) */" ]
           @ genLoopNestStreamedCore None None streamed codeGen names (indent + 1)
           @ [ $"{ind}}} else {{" ]
           @ inSerialArm (fun () -> genLoopNestStreamedCore None None streamed codeGen names (indent + 1))
           @ [ $"{ind}}}" ])

/// Only the segment caller that certified the final body/peels supplies this.
let internal genLoopNestWindowed (plan: Rank1WindowReads) (streamed: Map<string, ProviderReadSpec>)
                                (codeGen: LoopNestCodeGen) (outerNames: Map<int, string>) (indent: int) : string list =
    genLoopNestStreamedCore (Some plan) None streamed codeGen outerNames indent

/// Stale proof is rejected before entering the mutating renderer. Callers may
/// then render the ordinary I1 route with all source owners still present.
let internal tryGenLoopNestRank2Band (plan: Rank2BandPeels) (streamed: Map<string, ProviderReadSpec>)
                                   (codeGen: LoopNestCodeGen) (outerNames: Map<int, string>) (indent: int)
                                   : Result<string list, string> =
    if not (rank2BandStillValid plan codeGen outerNames streamed) then
        Error "stale final rank-two band certificate"
    else Ok (genLoopNestStreamedCore None (Some plan) streamed codeGen outerNames indent)

let genLoopNest (codeGen: LoopNestCodeGen) (outerNames: Map<int, string>) (indent: int) : string list =
    genLoopNestStreamed Map.empty codeGen outerNames indent


// Flat-pool elementwise mode: when a materializing nest is INDEX-FREE
// ELEMENTWISE -- every operand read as a full-depth peel at the loop indices
// in order, nothing in the body mentions a loop index -- the nest collapses
// to ONE flat loop over the contiguous backing pools:
//
//     double* BLADE_RESTRICT __fp_out = pool_base(out.data);
//     const double* BLADE_RESTRICT __fp_A = pool_base(A.data);
//     BLADE_IVDEP                          // or: #pragma omp parallel for simd
//     for (size_t __fk = 0; __fk < N; __fk++)
//         __fp_out[__fk] = <body with A[coords] -> __fp_A[__fk]>;
//
// SOUNDNESS, three facts:
//  1. POOL CONTIGUITY: allocate<>/allocate_strict<> thread ONE offset through
//     ONE pool in DFS leaf order; ragged/gather pools are excluded (they fail
//     the literal-extent/IxKPlain gates and can never reach here).
//  2. VISIT ORDER == POOL ORDER: each level peels at the raw loop variable and
//     every bound equals the allocator's row length there, so the flat index
//     __fk is every operand's (and the output's) DFS pool offset alike.
//  3. PER-CELL EVALUATION IS UNCHANGED: the kernel expression is byte-identical;
//     only the leaf-read spelling changes (`__fp_A[__fk]` vs a per-iteration
//     local). Reads can't observe a write: the output pool is a fresh
//     allocation distinct from every input (EmitCpp.fs:48-55).
//
// The gate is deliberately CONSERVATIVE -- the nested fallback is always
// correct, so every uncertain shape returns None.

/// Binomial C(m, k) in int64, 0 when k < 0 or m < k (OrbRank.binomOrZero).
let internal flatBinom (m: int64) (k: int) : int64 = Blade.OrbRank.binomOrZero m k

/// One storage GROUP of a flat-eligible array: (rank, symmetry class, literal
/// extent). Two arrays whose group lists are structurally equal have
/// byte-identical pool layouts, which is exactly the agreement the flat rewrite
/// needs (spec gate 3 + gate 4 -- extents are part of the signature, so
/// "provably equal extents" is decided here rather than assumed; Blade's unify
/// does not compare extents).
type internal FlatGroup = { GRank: int; GSym: SymmetryClass; GExtent: int64 }

/// Project an array type into a flat-eligible shape signature, or None.
///
/// Refused outright: virtual arrays; any non-plain index KIND (compound,
/// sparse, ragged, dep, group, irreps, orbit -- none of which is a plain
/// contiguous skeleton the loop bounds describe); `__halowin`-prefixed tags
/// (a halo window's reads are offset from the loop index, so the flat index is
/// NOT the operand's pool offset); dependent extents; non-literal extents (only a
/// compile-time constant cell count is emitted); Hermitian and wreath classes
/// (Hermitian shares symmetric STORAGE but its mirror conjugates, and the
/// wreath pool is the section 4 iterated-binomial fold, not this product) -- both are
/// simply future work, not unsoundness.
let internal flatShapeSignature (arr: IRArrayType) : FlatGroup list option =
    if arr.IsVirtual then None else
    let groups =
        arr.IndexTypes
        |> List.map (fun ix ->
            // `__halowin`, not a blanket `__`: every OTHER reserved tag
            // (__orbidx / __compoundidx / __seq / __group_* / __sparseidx /
            // __raggedidx*) carries a non-plain IxKind and is already refused by
            // the `IxKind <> IxKPlain` test beside this one. The blanket form
            // therefore refused exactly one thing on tag grounds alone: the
            // anonymous range's `__anon` (Lowering.fs, TypeCheckInfer.fs), which
            // IS a plain contiguous skeleton -- so `x0 + dx * Float64(0..n)`,
            // the documented top-rung idiom, missed the flat path that the
            // identical `Float64(range<I>)` took. Same predicate shape as the
            // lane-parallel gate in CodeGenBinding.fs.
            let tagOk = match ix.Tag with Some t -> not (t.StartsWith "__halowin") | None -> true
            if ix.IxKind <> IxKPlain || not tagOk || not ix.Dependencies.IsEmpty then None
            else
                match ix.Extent with
                | IRLit (IRLitInt n) when n > 0L ->
                    (match ix.Symmetry with
                     | SymNone when ix.Rank = 1 -> Some { GRank = 1; GSym = SymNone; GExtent = n }
                     | SymSymmetric | SymAntisymmetric when ix.Rank >= 2 ->
                         Some { GRank = ix.Rank; GSym = ix.Symmetry; GExtent = n }
                     | _ -> None)
                | _ -> None)
    if groups |> List.forall Option.isSome && not groups.IsEmpty
    then Some (groups |> List.map Option.get)
    else None

/// Number of scalars in the pool of an array with this signature = the number
/// of leaves allocate<> emits = the number of iterations the nest runs.
///   dense axis (rank 1)      -> n
///   symmetric group rank r   -> C(n + r - 1, r)   (inclusive simplex)
///   antisymmetric group r    -> C(n, r)           (STRICT simplex: rows are
///                                                  SHORTENED, no dead diagonal)
/// Groups multiply: each is a contiguous block of dims and the skeleton nests
/// them left to right.
let internal flatCellCount (sg: FlatGroup list) : int64 =
    sg |> List.map (fun g ->
        match g.GSym with
        | SymNone -> g.GExtent
        | SymSymmetric -> flatBinom (g.GExtent + int64 g.GRank - 1L) g.GRank
        | SymAntisymmetric -> flatBinom g.GExtent g.GRank
        | _ -> 0L)
    |> Blade.OrbRank.cellsOrMax

/// Does the built nest iterate EXACTLY the space this signature describes, one
/// leaf per innermost iteration, in DFS order? Compares every loop level's
/// extent, bound dependencies and strict offset against what the allocator's
/// recurrence implies for the group the level belongs to.
///
/// Dependency LISTS are compared as SETS: the co-iteration builder emits
/// `[base .. level-1]` ascending while the outer-product builder emits the
/// `iminMap` chain descending. Both render as the same bound subtraction (a
/// sum), so set equality is the right identity here.
let internal flatNestMatchesSignature (sg: FlatGroup list) (bindings: LoopIndexBinding list) : bool =
    let expected =
        sg
        |> List.fold (fun (baseDim, acc) g ->
            let triangular = (g.GSym = SymSymmetric || g.GSym = SymAntisymmetric)
            let levels =
                [ for k in 0 .. g.GRank - 1 ->
                    let deps = if triangular && k > 0 then Set.ofList [ baseDim .. baseDim + k - 1 ] else Set.empty
                    let strict = if g.GSym = SymAntisymmetric then k else 0
                    (g.GExtent, deps, strict) ]
            (baseDim + g.GRank, acc @ levels)) (0, [])
        |> snd
    List.length expected = List.length bindings
    && List.forall2 (fun (i, n, deps, strict) (b: LoopIndexBinding) ->
            b.FusedRank.IsNone
            // Level IS the position: `expected` is indexed by position while
            // BoundDependencies name LEVELS, so a reordered nest would compare
            // the two against each other. (Both builders emit them in order;
            // this pins that rather than assuming it.)
            && b.Level = i
            && b.IndexName = $"__i{i}"
            && (match b.Extent with IRLit (IRLitInt e) -> e = n | _ -> false)
            && Set.ofList b.BoundDependencies = deps
            && b.StrictOffset = strict)
        (expected |> List.mapi (fun i (n, d, s) -> (i, n, d, s))) bindings

/// B1 (round-2 cell epilogues): the rank-1 flat producer with its consumer's
/// fold fused behind the stores, in the form `ep` names (decided per build by
/// CodeGenCuda.buildFlatEpilogue). `head` is the flat block's opening lines
/// (comment, `{`, the pool pointers, `__fp_cells`); the producer statement is
/// the SAME text the plain flat loop writes. That makes the stored cells the
/// same values under -ffp-contract=off (and in practice under fast, which
/// `blade test cell-epilogue` checks by raw bits), but it is not a proof
/// under fast contraction: strip-mining changes the context g++ contracts
/// in. Identical producer values are a PRECONDITION of the licensed forms'
/// bit identity, not a consequence of it. None = the plain flat
/// loop (the caller records nothing; the apply emitter's post-check records
/// the decline, so the consumer keeps the two-pass fold atomically).
///   FlatLanesSerial  P1: produce E cells, feed them (E / B whole blocks) from
///                    L1, ..., produce the tail, finish -> PartName
///   FlatLanesChunks  P1 per Path B chunk inside one team: thread t produces
///                    and feeds [chunk_lo(n,t,T), chunk_lo(n,t+1,T)); partials
///                    PartName[t] / HadName[t] for the consumer's thread-order
///                    combine (seed first, empty chunks skipped)
///   FlatChain        P2: one loop, each cell bound once, stored, then handed
///                    to the fold's ordered chain (no simd pragma: the chain is
///                    an in-order reduction; g++ vectorizes it as a fold-left)
let tryGenFlatEpilogueNest (ep: FlatEpilogue) (outName: string) (outPool: string) (outElem: string) (cellExpr: string) (cells: int64)
                           (allParallel: bool) (threadsOn: bool) (producerWrites: bool) (wide: int option) (pragmaMarker: string list)
                           (head: string list) (operandPools: string list) (indent: int) : string list option =
    let ind n = String.replicate n "    "
    let i1 = ind (indent + 1)
    let i2 = ind (indent + 2)
    let i3 = ind (indent + 3)
    // A7c (gap G69): the producer-input legs (attachEpilogueLegs). Their
    // declarations go before the sweep's scope (the join reads them after it);
    // a strict leg is its ascending chain over the operand cells, a licensed
    // leg its own lane state over the operand's blocks.
    let legPool (fl: FlatLeg) = List.item fl.OperandPos operandPools
    let legPreludes = ep.Legs |> List.collect (fun fl -> fl.Prelude |> List.map (fun l -> ind indent + l))
    let legLaneInits (i: string) =
        ep.Legs |> List.choose (fun fl ->
            fl.LaneK |> Option.map (fun k -> i + $"blade_fold::lane_state<{fl.ElemCpp}, {k}> {fl.StateName} = blade_fold::lane_init<{fl.ElemCpp}, {k}>();"))
    let legBlock (i: string) (lo: string) (hi: string) =
        ep.Legs |> List.collect (fun fl ->
            match fl.LaneK with
            | Some k -> [ i + $"blade_fold::feed_sum<{fl.ElemCpp}, {k}>({fl.StateName}, {legPool fl} + {lo}, {ep.Block / fl.LaneBlock});" ]
            | None ->
                let step = fl.ChainStep (legPool fl + "[__ek]")
                [ i + $"for (size_t __ek = {lo}; __ek < {hi}; __ek++) {step}" ])
    let legTail (i: string) =
        ep.Legs |> List.collect (fun fl ->
            match fl.LaneK with
            | Some k -> [ i + $"{fl.PartName} = blade_fold::finish_sum<{fl.ElemCpp}, {k}>({fl.StateName}, {legPool fl} + __cep_b, __fp_cells - __cep_b);" ]
            | None ->
                let step = fl.ChainStep (legPool fl + "[__ek]")
                [ i + $"for (size_t __ek = __cep_b; __ek < __fp_cells; __ek++) {step}" ])
    let legCellSteps = ep.Legs |> List.map (fun fl -> fl.ChainStep (legPool fl + "[__fk]"))
    let legNote (i: string) =
        if ep.Legs.IsEmpty then []
        else [ i + $"// A7c: {ep.Legs.Length} producer-input leg(s) ride this sweep (Blade.Optimize.producerEpilogueLegAdmission)" ]
    // G41 (finding 15): a producer that WRITES captured storage keeps an
    // ordered loop -- no `ivdep` (an omp-licensed producer cannot write: BL4005).
    let simdPragma = widenPragma wide (if allParallel then "BLADE_OMP_SIMD" elif producerWrites then "" else "BLADE_IVDEP")
    let feed = if ep.Square then "feed_sq" else "feed_sum"
    let finish = if ep.Square then "finish_sq" else "finish_sum"
    let st = $"blade_fold::lane_state<{ep.ElemCpp}, {ep.K}>"
    let nb = ep.Block / ep.LaneBlock
    let produceLoop (i: string) (lo: string) (hi: string) =
        [ i + simdPragma
          i + $"for (size_t __fk = {lo}; __fk < {hi}; __fk++)"
          i + $"    {outPool}[__fk] = {cellExpr};" ]
        |> List.filter (fun s -> s.Trim() <> "")
    match ep.Form with
    | FlatLanesSerial when not (allParallel && threadsOn) && ep.Block % ep.LaneBlock = 0L ->
        (foldLanesUsedCell ()).Value <- true
        if allParallel then
            recordOmpConstruct outName simdPragma "cell epilogue: the flat producer's blocks (omp simd), each fed into the fold's lane state"
        // G678: a sweep too short for one whole lane block (n < 2W, and a block
        // is K * W cells with K >= 4) is one produce loop, then the inline
        // chain over the stored cells: `finish(lane_init(), p, n)` is the
        // one-shot fold's bits, which at this length are the chain's. Every
        // licensed leg must be short in its own element type too.
        let short =
            let legCells =
                ep.Legs |> List.choose (fun fl -> fl.LaneK |> Option.map (fun _ -> shortFoldAdmission fl.ElemCpp (string cells)))
            shortFoldAdmission ep.ElemCpp (string cells) :: legCells
            |> List.tryFind Result.isError
            |> Option.defaultValue (Ok cells)
        recordShortFold outName (if ep.Square then VecSq else VecSum) short "the cell epilogue: the fold fed behind this producer's stores"
        match short with
        | Ok n ->
            let legChains =
                ep.Legs |> List.collect (fun fl ->
                    match fl.LaneK with
                    | Some _ -> [ i1 + $"{fl.PartName} = {shortFoldCall fl.ElemCpp n VecSum [ legPool fl ]};" ]
                    | None ->
                        let step = fl.ChainStep (legPool fl + "[__ek]")
                        [ i1 + $"for (size_t __ek = 0; __ek < __fp_cells; __ek++) {step}" ])
            Some (
                [ ind indent + $"{ep.ElemCpp} {ep.PartName};   // cell epilogue: the fold's partial, an inline chain over the cells stored below" ]
                @ legPreludes
                @ head
                @ pragmaMarker
                @ legNote i1
                @ produceLoop i1 "0" "__fp_cells"
                @ [ i1 + $"{ep.PartName} = {shortFoldCall ep.ElemCpp n (if ep.Square then VecSq else VecSum) [ outPool ]};" ]
                @ legChains
                @ [ ind indent + "}" ])
        | Error _ ->
        Some (
            [ ind indent + $"{ep.ElemCpp} {ep.PartName};   // cell epilogue: the fold's lane-tree partial, fed behind the stores below" ]
            @ legPreludes
            @ head
            @ pragmaMarker
            @ legNote i1
            @ [ i1 + $"{st} __cep_ls = blade_fold::lane_init<{ep.ElemCpp}, {ep.K}>();" ]
            @ legLaneInits i1
            @ [ i1 + "size_t __cep_b = 0;"
                i1 + $"for (; __cep_b + {ep.Block} <= __fp_cells; __cep_b += {ep.Block}) {{" ]
            @ produceLoop i2 "__cep_b" $"__cep_b + {ep.Block}"
            @ [ i2 + $"blade_fold::{feed}<{ep.ElemCpp}, {ep.K}>(__cep_ls, {outPool} + __cep_b, {nb});" ]
            @ legBlock i2 "__cep_b" $"__cep_b + {ep.Block}"
            @ [ i1 + "}" ]
            @ produceLoop i1 "__cep_b" "__fp_cells"
            @ [ i1 + $"{ep.PartName} = blade_fold::{finish}<{ep.ElemCpp}, {ep.K}>(__cep_ls, {outPool} + __cep_b, __fp_cells - __cep_b);" ]
            @ legTail i1
            @ [ ind indent + "}" ])
    | FlatLanesChunks when allParallel && threadsOn && ep.Block % ep.LaneBlock = 0L && ep.Legs.IsEmpty ->
        (foldLanesUsedCell ()).Value <- true
        (ompApiUsedCell ()).Value <- true
        // The OLD fold's team sizing, verbatim (laneLines' threaded arm):
        // max threads, clamped to the sweep, at least one.
        let teamDecls =
            [ ind indent + $"int {ep.TeamName} = blade_omp_get_max_threads();   // cell epilogue: the fold's Path B team runs the producer"
              ind indent + $"if ((size_t){ep.TeamName} > (size_t){cells}UL) {ep.TeamName} = (int){cells}UL;"
              ind indent + $"if ({ep.TeamName} < 1) {ep.TeamName} = 1;"
              ind indent + $"{ep.ElemCpp}* {ep.PartName} = new {ep.ElemCpp}[{ep.TeamName}];"
              ind indent + $"bool* {ep.HadName} = new bool[{ep.TeamName}]();" ]
        recordOmpConstruct outName "omp parallel num_threads(T) + fixed-order combine"
            "cell epilogue: the fold's Path B team produces and folds its chunk_lo chunk of the flat sweep"
        Some (
            teamDecls
            @ head
            @ [ i1 + $"BLADE_OMP_PARALLEL_NUM_THREADS({ep.TeamName})"
                i1 + "{"
                i2 + "const int __rnt = blade_omp_get_num_threads();"
                i2 + "const int __rt = blade_omp_get_thread_num();"
                i2 + "const size_t __rlo = blade_fold::chunk_lo(__fp_cells, (size_t)__rt, (size_t)__rnt);"
                i2 + "const size_t __rhi = blade_fold::chunk_lo(__fp_cells, (size_t)__rt + 1, (size_t)__rnt);"
                i2 + $"{st} __cep_ls = blade_fold::lane_init<{ep.ElemCpp}, {ep.K}>();"
                i2 + "size_t __cep_b = __rlo;"
                i2 + $"for (; __cep_b + {ep.Block} <= __rhi; __cep_b += {ep.Block}) {{" ]
            @ produceLoop i3 "__cep_b" $"__cep_b + {ep.Block}"
            @ [ i3 + $"blade_fold::{feed}<{ep.ElemCpp}, {ep.K}>(__cep_ls, {outPool} + __cep_b, {nb});"
                i2 + "}" ]
            @ produceLoop i2 "__cep_b" "__rhi"
            @ [ i2 + $"if (__rhi > __rlo) {{ {ep.PartName}[__rt] = blade_fold::{finish}<{ep.ElemCpp}, {ep.K}>(__cep_ls, {outPool} + __cep_b, __rhi - __cep_b); {ep.HadName}[__rt] = true; }}"
                i1 + "}"
                ind indent + "}" ])
    | FlatChain when not (allParallel && threadsOn) ->
        let stepText = ep.ChainStep "__c"
        let cellStmt (i: string) =
            [ i + "for (size_t __fk = __cep_b; __fk < __cep_e; __fk++) {"
              i + $"    const {outElem} __c = {cellExpr};"
              i + $"    {outPool}[__fk] = __c;"
              i + $"    {stepText}" ]
            @ (legCellSteps |> List.map (fun s -> i + "    " + s))
            @ [ i + "}" ]
        let loop =
            if ep.Block > 0L then
                [ i1 + $"for (size_t __cep_b = 0; __cep_b < __fp_cells; __cep_b += {ep.Block}) {{"
                  i2 + $"const size_t __cep_e = __cep_b + {ep.Block} < __fp_cells ? __cep_b + {ep.Block} : __fp_cells;" ]
                @ cellStmt i2
                @ [ i1 + "}" ]
            else
                [ i1 + "const size_t __cep_b = 0, __cep_e = __fp_cells;" ]
                @ cellStmt i1
        Some (
            (ep.ChainPrelude |> List.map (fun l -> ind indent + l))
            @ legPreludes
            @ head
            @ pragmaMarker
            @ [ i1 + "// cell epilogue: the fold's ordered chain advances on each cell right behind its store (no simd pragma: an in-order reduction)" ]
            @ legNote i1
            @ loop
            @ [ ind indent + "}" ])
    | _ -> None

/// Flat elementwise-nest detection + emission. Returns the flat loop's lines,
/// or None to fall through to `genLoopNestStreamed` unchanged.
///
/// `operandTypes` is `ApplyInfo.ArrayTypes`, positionally parallel to
/// `codeGen.InputArrayNames` (both are indexed by `ElementBinding.ArrayPosition`).
/// The flat elementwise path's PLAN (its gates, operand pointers, body and
/// pragma), shared by the single-map renderer below and the sibling-map
/// sweep (round 4 wave 2, PM04), which writes several outputs in one loop.
type internal FlatPlan =
    { Depth: int; AllDense: bool; Cells: int64; ShapeNote: string
      OutPool: string; OutElem: string; OutDecl: string
      OperandDecls: string list; OperandPools: string list
      Body: string; AllParallel: bool; ThreadsOn: bool; ProducerWrites: bool
      /// The lanes of the 512-bit form (wideLanesFor); None: the plain pragma.
      Wide: int option
      Pragma: string; PragmaMarker: string list; Head: string list }

let internal flatElementwisePlanOf
        (streamed: Map<string, ProviderReadSpec>)
        (operandTypes: IRArrayType list)
        (codeGen: LoopNestCodeGen)
        (outerNames: Map<int, string>)
        (indent: int) : FlatPlan option =
    let ind n = String.replicate n "    "
    let bindings = codeGen.Bindings
    let depth = List.length bindings
    let nArrays = List.length codeGen.InputArrayNames
    // ---- Gate 1: the nest is a plain materializing single-leaf map ----------
    //
    // FoldWrapper/FoldChunk: a fold writes a scalar accumulator, not one output
    // cell per iteration. MpiSlab: the outer level iterates a rank slab, not
    // [0, extent). HasReynolds: the body reads PERMUTED coordinates of its
    // operands, which is the opposite of index-free. Streamed sources have no
    // materialized pool at all. Multi-leaf fused trees never reach here
    // (genFusedLoopNestStreamed is a different emitter).
    //
    // ompTestModeEnabled: the omp-coverage instrumentation writes a per-thread
    // marker INSIDE the innermost body and reports ground truth about the nest
    // that ran. Rather than grow a second instrumentation site whose numbers
    // would have to be kept in step, the fast path stands down in test mode --
    // `blade test omp-coverage` then measures exactly the nest it always has.
    if codeGen.FoldWrapper.IsSome || codeGen.FoldChunk.IsSome then None
    elif codeGen.MpiSlab || codeGen.HasReynolds || codeGen.IsAntisymmetric then None
    elif not (Map.isEmpty streamed) then None
    elif ompTestModeEnabled () then None
    elif depth = 0 || nArrays = 0 then None
    elif List.length operandTypes <> nArrays then None
    else
    // ---- Gate 2: the output is a plain (non-tabulated) array of nest rank ---
    match codeGen.OutputType with
    | ArrayElem outTy when not (isCompoundArrayType outTy)
                           && not (isSparseArrayType outTy)
                           && arrayRank outTy = depth ->
        // ---- Gate 3+4: one shape signature shared by the output and EVERY
        // operand. Structural equality covers the storage class, the group
        // decomposition AND the literal extents in one comparison.
        match flatShapeSignature outTy with
        | None -> None
        | Some sg when operandTypes |> List.forall (fun t -> flatShapeSignature t = Some sg) ->
            // Storage-class restriction (spec gate 3): all-dense-rectangular,
            // or ONE compact group spanning the whole array. The mixed shape
            // (a dense axis beside an antisym residual, AllocPerGroupStrict) is
            // contiguous too, but is left to a later pass -- its nest is not
            // exercised by the corpus and is out of scope here.
            let allDense = sg |> List.forall (fun g -> g.GSym = SymNone)
            let singleCompact =
                match sg with
                | [ g ] -> g.GSym = SymSymmetric || g.GSym = SymAntisymmetric
                | _ -> false
            if not (allDense || singleCompact) then None
            elif not (flatNestMatchesSignature sg bindings) then None
            else
            // ---- Gate 2 (reads): every operand is a RealArray scalar
            // full-depth peel at exactly the loop indices in order. Level k
            // must carry one element per operand position, all at
            // RankComponent = k over an array of rank = depth. This is what
            // rules out cross-indexing (A[j][i] reorders RankComponents),
            // partial peels and fiber arguments (ArrayRank > depth leaves an
            // Array<T,1> at the last level), index-variable params
            // (VirtualRange/VirtualReverse bind the loop index INTO the body)
            // and outer-product nests (a level owned by one array only).
            let elementsOk =
                bindings |> List.forall (fun b ->
                    let els = b.Elements
                    List.length els = nArrays
                    && (els |> List.map (_.ArrayPosition) |> Set.ofList) = Set.ofList [ 0 .. nArrays - 1 ]
                    && els |> List.forall (fun e ->
                            (e.Virtual.IsRealArray)
                            && e.RankComponent = b.Level
                            && e.ArrayRank = depth
                            && e.ArrayName = (codeGen.InputArrayNames |> List.item e.ArrayPosition)
                            // A `__halowin` slot tag marks a halo window, whose
                            // reads are OFFSET from the loop index; flatShapeSignature
                            // has already refused those on the array types, so this
                            // is a belt-and-braces read of the SAME tag through
                            // the element record -- and it must stay the same
                            // predicate, or the pair disagrees about `__anon`.
                            && (match e.SlotTag with Some t -> not (t.StartsWith "__halowin") | None -> true)))
            let cells = flatCellCount sg
            // OpenMP licensing. The flat loop FUSES every level, so threading
            // it threads every dimension -- which only the full licence grants.
            // A PARTIAL licence (`omp(a: 1)` over a rank-2 nest) is honoured by
            // falling back to the nest, where the pragma lands on exactly the
            // licensed prefix; over-threading here would silently exceed what
            // the user granted. Likewise a requested-but-unlicensed nest falls
            // back so genLoopNestStreamed's `// [omp] requested but emitted
            // serial` marker still appears.
            let allParallel = bindings |> List.forall (_.IsParallel)
            if not elementsOk then None
            elif cells <= 0L then None
            elif codeGen.OmpRequested && not allParallel then None
            else
            let outElem =
                match codeGen.OutputType with
                | ArrayElem at -> elemTypeToCpp at.ElemType
                | t -> irTypeToCpp t
            // Distinct operand NAMES get one pool pointer each: `f(A, A)` puts
            // two ArrayPositions on one array, and two declarations of one
            // pointer name would be a g++ redeclaration error.
            // ... and no pool pointer may be the sweep's cell count `__fp_cells`
            // (a binding spelled `cells`: lane x3, prefixFamilyHole).
            let poolOf (n: string) = $"""__fp_{(prefixFamilyHole ((=) "cells") (sanitizeCppName n))}"""
            // G41 (finding 15): the dependence fact below is about the OUTPUT
            // pool; a kernel that also stores to captured storage has a real
            // loop-carried dependence, so a writer gets no `ivdep` (an
            // omp-licensed kernel cannot write: BL4005).
            let producerWrites = exprMayWrite codeGen.KernelExpr
            // (a writer may store to an operand's pool under the array's own
            // name, so its operand pointers promise no `restrict`: G759)
            let restrict = if producerWrites then "" else "BLADE_RESTRICT "
            let operandDecls =
                codeGen.InputArrayNames
                |> List.mapi (fun i n -> (i, n))
                |> List.distinctBy snd
                |> List.map (fun (i, n) ->
                    let elemCpp =
                        operandTypes |> List.tryItem i
                        |> Option.map (fun (t: IRArrayType) -> elemTypeToCpp t.ElemType)
                        |> Option.defaultValue outElem
                    $"const {elemCpp}* {restrict}{(poolOf n)} = nested_array_utilities::pool_base({n}.data);")
            // Kernel-body name map: each operand's leaf param renders as a pool
            // subscript instead of the per-iteration peel local. Subscript binds
            // tighter than every operator, so no parenthesization is needed.
            // Captures fill in only ids the enclosing scope does not know --
            // the same precedence rule genLoopNestStreamed uses.
            //
            // A PARAMETER IS THE CELL'S VALUE, BOUND BEFORE THE BODY RUNS (G759).
            // The substitution reads the pool where the body names the parameter,
            // which is the same value only while the body writes nothing: in
            // `{ y(0) = 100; e }` over y it read the new cell. A kernel that may
            // write binds one local per operand first, as the nested form's peels
            // do; every other kernel keeps the subscript.
            let cellReads =
                bindings
                |> List.collect (_.Elements)
                |> List.map (fun e -> (e.ArrayName, e.ParamVarId))
                |> List.distinctBy fst
                |> List.map (fun (n, id) -> (n, $"{(poolOf n)}[__fk]", $"__fe{id}"))
            let leafOf (n: string) =
                let (_, read, local) = cellReads |> List.find (fun (m, _, _) -> m = n)
                if producerWrites then local else read
            let paramFinalNames =
                bindings
                |> List.collect (_.Elements)
                |> List.fold (fun acc (e: ElementBinding) -> Map.add e.ParamVarId (leafOf e.ArrayName) acc) Map.empty
            let nameMap = paramFinalNames |> Map.fold (fun acc k v -> Map.add k v acc) outerNames
            let nameMap =
                withCaptureNames EnclosingNamesWin codeGen.Captures nameMap
            let (preReads, nameMap) = scalarPreReads (fun () -> 0) codeGen nameMap
            let operandDecls = operandDecls @ preReads
            let body =
                genKernelExprWithReynolds codeGen.KernelExpr codeGen.KernelParams
                                          false false nameMap paramFinalNames
            let bodyCpp =
                if not producerWrites then body.CppExpr
                else
                    let binds = cellReads |> List.map (fun (_, read, local) -> $"const auto {local} = {read}; ") |> String.concat ""
                    $"([&]() {{ {binds}return {body.CppExpr}; }}())"
            // Pragma. Exactly one of the two, never both, and always the LAST
            // line before the `for` (an OpenMP construct rejects any
            // intervening code between itself and its loop).
            //
            // A restrict qualifier on a BLOCK-SCOPE LOCAL is dropped by GCC (it only
            // feeds restrict into its points-to solver for function
            // PARAMETERS), so the qualifiers above document intent and the
            // PRAGMA carries the dependence assertion. Both forms are
            // discharged by the same fact: exactly one array write per
            // iteration, through the fresh output pool, at the monotone flat
            // index -- no loop-carried dependence of any kind.
            //
            // BUILD KNOB. A serial-emission build drops the THREAD half and
            // keeps the VECTOR half: `#pragma omp simd`. That is not a
            // compromise, it is the decomposition -- `parallel for simd` is two
            // constructs, only the first of which outlines the body and opens a
            // team, and the dependence fact both rest on (one write per
            // iteration, fresh output pool, monotone flat index) is the same
            // fact. Falling back to `BLADE_IVDEP` here would have thrown away
            // vectorization the knob was never about. See
            // `ompThreadEmissionEnabled`.
            let threadsOn = ompThreadEmissionEnabled ()
            // The write veto DOMINATES the omp routes too (Codex finding 18):
            // lowering refuses a parallel kernel whose visible writes reach
            // captured storage (BL4005 through provenance), so this only
            // fires on a conservative "may" (an unresolved call) -- and then
            // the loop stays ordered, with the dropped request on record.
            let ompDroppedForWrites = allParallel && producerWrites
            let allParallel = allParallel && not producerWrites
            let plainPragma =
                if allParallel && threadsOn then "BLADE_OMP_PARALLEL_FOR_SIMD"
                elif allParallel then "BLADE_OMP_SIMD"
                elif producerWrites then ""
                else "BLADE_IVDEP"
            let wide = if producerWrites then None else wideLanesFor codeGen.OutputName outElem (Some cells) None codeGen.KernelExpr
            let pragma = widenPragma wide plainPragma
            // (The OpenMP construct is recorded once the FORM is chosen below:
            // the cell-epilogue forms spend the licence differently.)
            // Census line, so a licensed-but-serialized flat loop is not silent.
            // It sits BEFORE the pragma: nothing may come between an OpenMP
            // construct and the `for` it governs.
            let pragmaMarker =
                if ompDroppedForWrites
                then [ ind (indent + 1) + "// " + ompSuppressedPhrase "the kernel may write storage outside itself (G41: a writing producer keeps an ordered loop)" ]
                elif allParallel && not threadsOn
                then [ ind (indent + 1) + $"// {(ompSuppressedPhrase (ompThreadsSuppressedReason ()))}" ]
                else []
            let shapeNote =
                sg
                |> List.map (fun g ->
                    match g.GSym with
                    | SymNone -> string g.GExtent
                    | SymSymmetric -> $"sym<{g.GRank},{g.GExtent}>"
                    | SymAntisymmetric -> $"antisym<{g.GRank},{g.GExtent}>"
                    | s -> Blade.StableKey.text s)
                |> String.concat " x "
            let outPool = poolOf codeGen.OutputName
            let head =
                [ ind indent + $"// flat elementwise: {cells} cells [{shapeNote}] (pool DFS order == nest order)"
                  ind indent + "{" ]
                @ [ ind (indent + 1) + $"{outElem}* BLADE_RESTRICT {outPool} = nested_array_utilities::pool_base({codeGen.OutputName}.data);" ]
                @ (operandDecls |> List.map (fun d -> ind (indent + 1) + d))
                @ [ ind (indent + 1) + $"const size_t __fp_cells = {cells}UL;" ]
            Some { Depth = depth; AllDense = allDense; Cells = cells; ShapeNote = shapeNote
                   OutPool = outPool; OutElem = outElem
                   OutDecl = $"{outElem}* BLADE_RESTRICT {outPool} = nested_array_utilities::pool_base({codeGen.OutputName}.data);"
                   OperandDecls = operandDecls; OperandPools = codeGen.InputArrayNames |> List.map poolOf
                   Body = bodyCpp; AllParallel = allParallel; ThreadsOn = threadsOn
                   ProducerWrites = producerWrites; Wide = wide; Pragma = pragma; PragmaMarker = pragmaMarker; Head = head }
        | Some _ -> None
    | _ -> None

/// The flat elementwise nest (above's plan, rendered): one loop over the
/// contiguous pool, or the planned rank-1 cell epilogue riding it.
let tryGenFlatElementwiseNest
        (streamed: Map<string, ProviderReadSpec>)
        (operandTypes: IRArrayType list)
        (codeGen: LoopNestCodeGen)
        (outerNames: Map<int, string>)
        (indent: int) : string list option =
    let ind n = String.replicate n "    "
    match flatElementwisePlanOf streamed operandTypes codeGen outerNames indent with
    | None -> None
    | Some fp ->
    let epilogue =
        match codeGen.FlatEpilogue with
        | Some ep when fp.Depth = 1 && fp.AllDense ->
            (match tryGenFlatEpilogueNest ep codeGen.OutputName fp.OutPool fp.OutElem fp.Body fp.Cells fp.AllParallel fp.ThreadsOn fp.ProducerWrites fp.Wide fp.PragmaMarker fp.Head fp.OperandPools indent with
             | Some ls -> ep.OnEmitted (); Some ls
             | None -> None)
        | _ -> None
    match epilogue with
    | Some lines -> Some lines
    | None ->
    if fp.AllParallel then
        recordOmpConstruct codeGen.OutputName fp.Pragma "flat elementwise sweep over the whole pool"
    // BLADE_WORKSPACE_CENSUS (PM06): a threaded flat sweep is a site too
    let wsCensus = workspaceCensusEnabled () && fp.AllParallel && fp.ThreadsOn
    Some (
        fp.Head
        @ (if wsCensus then [ ind (indent + 1) + "blade_rr::ws_site_begin(); /* workspace census (BLADE_WORKSPACE_CENSUS) */" ] else [])
        @ fp.PragmaMarker
        @ (match replayedLoop codeGen.OutputName codeGen.KernelExpr fp.Wide (fp.AllParallel && fp.ThreadsOn) "__fk" "__fp_cells" [ $"{fp.OutPool}[__fk] = {fp.Body};" ] (indent + 1) with
           | Some blocks -> blocks
           | None ->
               (if fp.Pragma = "" then [] else [ ind (indent + 1) + fp.Pragma ])
               @ [ ind (indent + 1) + "for (size_t __fk = 0; __fk < __fp_cells; __fk++)"
                   ind (indent + 2) + $"{fp.OutPool}[__fk] = {fp.Body};" ])
        @ (if wsCensus then [ ind (indent + 1) + $"blade_rr::ws_site_end(\"{codeGen.OutputName}\", blade_omp_get_max_threads()); /* workspace census */" ] else [])
        @ [ ind indent + "}" ])

// --- Sibling maps (round 4 wave 2, PM04; Blade.Optimize.planSiblingMaps) -----
// The C++ realization of a planned group: every member's site emits its own
// prechecks, extents, allocation and registrations as usual; at the LOOP slot
// of genApplyCombinator, a member before the last stashes its final nest
// record and emits no loop, and the LAST member emits ONE sweep writing every
// member's cells. The whole group is PREFLIGHTED at its first member (every
// member's nest record built from its IR with a throwaway builder, every
// gate checked) before any loop is suppressed; a member whose actual record
// still fails at its own site (not expected: the gates are the preflight's)
// flushes the stashed loops individually right there, in member order,
// before its own -- the loops still only move DOWN, which the admission
// licenses -- and the record says so. A stash still open when its last
// member's arm returns is flushed after it the same way.

/// The emission state's `Handoffs.SiblingEmission` (CppEmission, CodeGenState.fs).
let internal siblingEmissionCell () : System.Collections.Generic.Dictionary<int, SibEmission> = (emission ()).Handoffs.SiblingEmission
/// The emission state's `Handoffs.SiblingPending` (CppEmission, CodeGenState.fs).
let internal siblingPendingCell () : System.Collections.Generic.Dictionary<string, int * int> = (emission ()).Handoffs.SiblingPending

let internal siblingSubject (g: Blade.Optimize.SiblingMapGroup) = $"""{g.Region}: {String.concat ", " g.Names}"""

/// The halo member's single level, when its record is exactly the planned
/// walk: one level of the member's extent, one window element starting at
/// the member's first centre, no fold / slab / Reynolds / shared-value mode.
let internal siblingHaloLevel (cg: LoopNestCodeGen) (start: int64) (extent: int64) : (LoopIndexBinding * ElementBinding) option =
    match cg.Bindings with
    | [ b ] when b.FusedRank.IsNone && b.BoundDependencies.IsEmpty && b.StrictOffset = 0
                 && b.Extent = IRLit (IRLitInt extent)
                 && cg.FoldWrapper.IsNone && cg.FoldChunk.IsNone && not cg.MpiSlab && not cg.HasReynolds
                 && cg.ShareDecl.IsNone && cg.RowEpilogue.IsNone && cg.CompactRowEpilogue.IsNone ->
        (match b.Elements with
         | [ e ] ->
             (match e.Virtual with
              | VirtualRange (Some (IRLit (IRLitInt s))) when s = start -> Some (b, e)
              | VirtualRange None when start = 0L -> Some (b, e)
              | _ -> None)
         | _ -> None)
    | _ -> None

/// Does this member's FINAL nest record admit the group's sweep?
let internal siblingMemberGate (g: Blade.Optimize.SiblingMapGroup) (j: int) (operandTypes: IRArrayType list)
                               (cg: LoopNestCodeGen) (names: Map<int, string>) (indent: int) : Result<unit, string> =
    if cg.RowEpilogue.IsSome || cg.CompactRowEpilogue.IsSome then Error "a row epilogue rides this member's nest"
    else
    match g.Kind with
    | Blade.Optimize.SiblingMapKind.SibFlat cells ->
        if cg.FlatEpilogue.IsSome then Error "a cell epilogue rides this member's flat sweep"
        else
        match flatElementwisePlanOf Map.empty operandTypes cg names indent with
        | Some fp when fp.Cells = cells && fp.AllDense && not fp.ProducerWrites -> Ok ()
        | Some _ -> Error "the member's flat sweep differs from the group's (cells, storage or a writing kernel)"
        | None -> Error "the member does not take the flat elementwise path"
    | Blade.Optimize.SiblingMapKind.SibHalo _ ->
        match siblingHaloLevel cg (List.item j g.Starts) (List.item j g.Extents) with
        | Some _ -> Ok ()
        | None -> Error "the member's nest is not the planned single-level halo walk"
    | Blade.Optimize.SiblingMapKind.SibHaloStream _ ->
        // realized at the segment run loop (siblingSegHook), never at the nest slot
        Ok ()

/// One member's own loop, rendered as it would have been without the group
/// (the fallback flush): the flat sweep, else the nest.
let internal siblingSingleLoop (s: SibStash) : string list =
    match tryGenFlatElementwiseNest Map.empty s.SOperandTypes s.SCodeGen s.SNames s.SIndent with
    | Some lines -> lines
    | None -> genLoopNestStreamed Map.empty s.SCodeGen s.SNames s.SIndent

/// THE FOLDS THAT RIDE A SHARED HALO WALK (rule `cell-epilogue`; bench twofir).
/// A halo member whose one-level fold was planned behind its stores
/// (`FlatEpilogue`) has no flat sweep to carry it, so the group's walk does (a
/// flat producer with a planned fold is no member: its own sweep has it): each cell is bound once,
/// stored, and handed to its fold, and the pass over the stored output is gone.
///   licensed, serial    one accumulator per fold under `omp simd reduction`: the
///                       fold's own reorder licence, spent on the walk's vectors
///                       (not the K-lane tree of the two-pass form)
///   licensed, threaded  the same per chunk of one team; the partials are
///                       combined by the consumer in thread order, as Path B's are
///   strict              the fold's ordered chain, one step a cell (serial sweeps)
type internal SiblingFolds =
    { /// By member: the form its fold takes in the sweep.
      Placed: Map<int, FlatEpilogue>
      Names: string list
      Threaded: bool }
    /// The accumulator a member's cells outside a team feed ("" without a fold).
    member f.OuterAcc (j: int) : string =
        match Map.tryFind j f.Placed with
        | Some _ when f.Threaded -> $"__sib_f{j}"
        | Some ep -> ep.PartName
        | None -> ""
    /// The accumulator of one thread's chunk.
    member f.ChunkAcc (j: int) : string = if f.Placed.ContainsKey j then $"__sib_a{j}" else ""

/// Which members' folds the sweep carries. `threaded`: the sweep opens a team.
let internal siblingFolds (members: SibStash list) (threaded: bool) : SiblingFolds =
    let offered = members |> List.indexed |> List.choose (fun (j, s) -> s.SCodeGen.FlatEpilogue |> Option.map (fun ep -> (j, ep)))
    let anyLanes = offered |> List.exists (fun (_, ep) -> ep.Form = FlatLanesSerial)
    let refusal (ep: FlatEpilogue) =
        if not ep.Legs.IsEmpty then Some "the shared sweep of the sibling maps carries no producer-input leg"
        else
            match ep.Form with
            | FlatLanesChunks when not threaded -> Some "the fold is threaded but the shared sweep of the sibling maps is serial"
            | FlatLanesSerial | FlatChain when threaded -> Some "the shared sweep of the sibling maps is threaded but the fold is serial"
            // (an ordered chain would keep the licensed folds beside it out of the vectors)
            | FlatChain when anyLanes -> Some "a licensed fold rides the shared sweep of the sibling maps, and an ordered chain beside it would keep it scalar"
            | _ -> None
    let placed =
        offered |> List.filter (fun (_, ep) ->
            match refusal ep with
            | Some why -> ep.OnDeclined why; false
            | None -> ep.OnCarried threaded; true)
    { Placed = Map.ofList placed; Names = members |> List.map _.SName; Threaded = threaded && not placed.IsEmpty }

/// The declarations ahead of the sweep, in the scope the consumers read.
let internal siblingFoldsOpen (f: SiblingFolds) (indent: int) (sharedCells: string) : string list =
    let pad = String.replicate indent "    "
    f.Placed |> Map.toList |> List.collect (fun (j, ep) ->
        match ep.Form with
        | FlatChain -> ep.ChainPrelude
        | FlatLanesSerial -> [ $"{ep.ElemCpp} {ep.PartName} = 0;   // cell epilogue: the fold's partial, fed by the shared sweep below" ]
        | FlatLanesChunks ->
            (ompApiUsedCell ()).Value <- true
            (foldLanesUsedCell ()).Value <- true
            [ $"int {ep.TeamName} = blade_omp_get_max_threads();   // cell epilogue: the fold's Path B team runs the shared sweep"
              $"if ((size_t){ep.TeamName} > (size_t){sharedCells}) {ep.TeamName} = (int){sharedCells};"
              $"if ({ep.TeamName} < 1) {ep.TeamName} = 1;"
              $"{ep.ElemCpp}* {ep.PartName} = new {ep.ElemCpp}[{ep.TeamName}]();"
              $"bool* {ep.HadName} = new bool[{ep.TeamName}]();"
              $"{ep.ElemCpp} __sib_f{j} = 0;" ])
    |> List.map (fun l -> pad + l)

/// After the sweep: what a member's cells outside the shared segment summed to
/// joins the first chunk's partial (`fringe j`: it has such cells).
let internal siblingFoldsClose (f: SiblingFolds) (indent: int) (fringe: int -> bool) : string list =
    let pad = String.replicate indent "    "
    if not f.Threaded then []
    else
        f.Placed |> Map.toList |> List.collect (fun (j, ep) ->
            if fringe j then [ pad + $"{ep.PartName}[0] = {ep.PartName}[0] + __sib_f{j}; {ep.HadName}[0] = true;" ] else [])

/// One cell: the store, and the fold's step on the stored value.
let internal siblingCellStore (f: SiblingFolds) (j: int) (acc: string) (dest: string) (value: string) : string list =
    match Map.tryFind j f.Placed with
    | None -> [ $"{dest} = {value};" ]
    | Some ep ->
        let v = $"__sib_v{j}"
        let step =
            match ep.Form with
            | FlatChain -> ep.ChainStep v
            | FlatLanesSerial | FlatLanesChunks -> if ep.Square then $"{acc} = {acc} + {v} * {v};" else $"{acc} = {acc} + {v};"
        [ $"const {ep.ElemCpp} {v} = {value};"; $"{dest} = {v};"; step ]

/// The serial walk's pragma: the licensed folds' reduction, else none. (`simd`
/// rests on the group's admission: every member's kernel is total and writes
/// nothing, and each output is its own fresh pool, written once a cell.)
let internal siblingFoldPragma (f: SiblingFolds) : string =
    let lanes = f.Placed |> Map.toList |> List.choose (fun (_, ep) -> if ep.Form = FlatLanesSerial then Some ep.PartName else None)
    if lanes.IsEmpty then ""
    else
        let names = String.concat ", " lanes
        $"BLADE_OMP_SIMD_REDUCTION(+:{names})"

/// The shared segment [lo, hi) run by the folds' team: thread t walks its
/// chunk_lo chunk into accumulators of its own and publishes them. `arrays`: the
/// C++ names of the arrays the cells read and write. A thread takes its own copy
/// of each wrapper, under the same name: read through the region's shared
/// reference, the pool pointers are reloaded every step and g++ keeps the loop
/// scalar (twofir at one thread, 1.3 times the serial build).
let internal siblingFoldTeam (f: SiblingFolds) (arrays: string list) (indent: int) (lo: string) (hi: string) (cells: int -> string list) : string list =
    let ind n = String.replicate n "    "
    let i1 = ind (indent + 1)
    let folds = Map.toList f.Placed
    let (_, first) = List.head folds
    for name in f.Names do
        recordOmpConstruct name "omp parallel num_threads(T) + fixed-order combine"
            "cell epilogue: the fold's Path B team runs the sibling maps' shared sweep, a chunk_lo chunk a thread"
    let accs = folds |> List.map (fun (j, _) -> f.ChunkAcc j) |> String.concat ", "
    [ ind indent + $"BLADE_OMP_PARALLEL_NUM_THREADS({first.TeamName})"
      ind indent + "{"
      i1 + "const int __rnt = blade_omp_get_num_threads();"
      i1 + "const int __rt = blade_omp_get_thread_num();"
      i1 + $"const size_t __rlo = {lo} + blade_fold::chunk_lo({hi} - {lo}, (size_t)__rt, (size_t)__rnt);"
      i1 + $"const size_t __rhi = {lo} + blade_fold::chunk_lo({hi} - {lo}, (size_t)__rt + 1, (size_t)__rnt);" ]
    @ (arrays |> List.mapi (fun k n -> i1 + $"const auto __sib_s{k} = {n};"))
    @ (folds |> List.map (fun (j, ep) -> i1 + $"{ep.ElemCpp} {f.ChunkAcc j} = 0;"))
    @ [ i1 + "{" ]
    @ (arrays |> List.mapi (fun k n -> i1 + $"const auto {n} = __sib_s{k};"))
    @ [ i1 + $"BLADE_OMP_SIMD_REDUCTION(+:{accs})"
        i1 + $"for (size_t __sib_c = __rlo; __sib_c < __rhi; __sib_c++) {{" ]
    @ cells (indent + 2)
    @ [ i1 + "}"; i1 + "}" ]
    @ (folds |> List.map (fun (j, ep) -> i1 + $"{ep.PartName}[__rt] = {f.ChunkAcc j}; {ep.HadName}[__rt] = (__rhi > __rlo);"))
    @ [ ind indent + "}" ]

/// THE FUSED SWEEP over every member (stash, in member order).
let internal siblingFusedLoop (g: Blade.Optimize.SiblingMapGroup) (members: SibStash list) : string list =
    let ind n = String.replicate n "    "
    let indent = (List.last members).SIndent
    let k = members.Length
    match g.Kind with
    | Blade.Optimize.SiblingMapKind.SibFlat cells ->
        let fps = members |> List.map (fun s -> (s, (flatElementwisePlanOf Map.empty s.SOperandTypes s.SCodeGen s.SNames s.SIndent).Value))
        let (_, fp0) = List.head fps
        let distinct (xs: string list) = xs |> List.distinct
        for (s, fp) in fps do
            if fp.AllParallel then
                recordOmpConstruct s.SName fp.Pragma $"flat elementwise sweep shared by {k} sibling outputs (one team)"
        [ ind indent + $"// sibling maps: {k} outputs in one flat sweep of {cells} cells [{fp0.ShapeNote}] (each cell its own kernel)"
          ind indent + "{" ]
        @ (fps |> List.map (fun (_, fp) -> ind (indent + 1) + fp.OutDecl))
        @ (fps |> List.collect (fun (_, fp) -> fp.OperandDecls) |> distinct |> List.map (fun d -> ind (indent + 1) + d))
        @ [ ind (indent + 1) + $"const size_t __fp_cells = {cells}UL;" ]
        @ (fps |> List.collect (fun (_, fp) -> fp.PragmaMarker) |> distinct)
        @ (if fp0.Pragma = "" then [] else [ ind (indent + 1) + fp0.Pragma ])
        @ [ ind (indent + 1) + "for (size_t __fk = 0; __fk < __fp_cells; __fk++) {" ]
        @ (fps |> List.map (fun (_, fp) -> ind (indent + 2) + $"{fp.OutPool}[__fk] = {fp.Body};"))
        @ [ ind (indent + 1) + "}"
            ind indent + "}" ]
    | Blade.Optimize.SiblingMapKind.SibHalo (inner, baseN) ->
        // the pragma rides the segment where EVERY member is active (the
        // intersection); the fringes are a few cells each and stay serial
        let cg0 = (List.head members).SCodeGen
        let pragmaPrefix = genNestPragma cg0.Bindings (ind indent)
        let folds = siblingFolds members (pragmaPrefix <> "")
        let arrays =
            members |> List.collect (fun s ->
                s.SCodeGen.OutputName
                :: (s.SCodeGen.Captures |> List.choose (fun c ->
                        match stripUnits c.Type with
                        | ArrayElem at when at.IndexTypes |> List.forall (fun ix -> ix.IxKind = IxKPlain && ix.Rank = 1) ->
                            Some (Map.tryFind c.Id s.SNames |> Option.defaultValue c.Name)
                        | _ -> None)))
            |> List.distinct |> List.filter (fun n -> System.Text.RegularExpressions.Regex.IsMatch(n, @"^\w+$"))
        // per member: its level, its first centre and extent, its block body
        let blocks =
            members |> List.mapi (fun j s ->
                let start = List.item j g.Starts
                let ext = List.item j g.Extents
                let (b, e) = (siblingHaloLevel s.SCodeGen start ext).Value
                let (code, _) = genElementBindingPeel false b e e.ArrayName
                let paramFinalNames = Map.ofList [ (e.ParamVarId, e.ParamName) ]
                let nameMap = paramFinalNames |> Map.fold (fun acc key v -> Map.add key v acc) s.SNames
                let nameMap = withCaptureNames EnclosingNamesWin s.SCodeGen.Captures nameMap
                let body = genKernelExprWithReynolds s.SCodeGen.KernelExpr s.SCodeGen.KernelParams false false nameMap paramFinalNames
                (start, start + ext, b, fun (d: int) (accOf: int -> string) ->
                    [ ind d + "{"
                      ind (d + 1) + $"const size_t {b.IndexName} = __sib_c - {start}UL;"
                      ind (d + 1) + code ]
                    @ (siblingCellStore folds j (accOf j) $"{s.SCodeGen.OutputName}[{b.IndexName}]" body.CppExpr |> List.map (fun l -> ind (d + 1) + l))
                    @ [ ind d + "}" ]))
        let points = blocks |> List.collect (fun (a, z, _, _) -> [ a; z ]) |> List.distinct |> List.sort
        let segments = List.pairwise points |> List.filter (fun (a, z) -> z > a)
        let (_, _, b0, _) = List.head blocks
        let lo = blocks |> List.map (fun (a, _, _, _) -> a) |> List.max
        let hi = blocks |> List.map (fun (_, z, _, _) -> z) |> List.min
        for s in members do
            if not folds.Threaded then
                recordOmpConstruct s.SName pragmaPrefix $"sibling halo walk shared by {k} outputs, centres [{lo}, {hi}) (one team)"
        let marker =
            let reason = if not (ompThreadEmissionEnabled ()) then ompThreadsSuppressedReason () else "the omp(...) depth licenses no level of this nest"
            ompSuppressedMarker cg0.OmpRequested (pragmaPrefix <> "") reason (ind indent)
        let axis = if inner = "" then "anonymous" else inner
        [ ind indent + $"// sibling maps: {k} halo outputs in one walk over the {axis} axis ({baseN} cells), centres peeled into {segments.Length} segment(s) by member domain (each cell its own kernel)" ]
        @ siblingFoldsOpen folds indent $"{hi - lo}UL"
        @ (segments |> List.collect (fun (a, z) ->
            let active = blocks |> List.filter (fun (s0, z0, _, _) -> s0 <= a && z <= z0)
            if active.IsEmpty then []
            else
                let shared = active.Length = blocks.Length
                let cellsOf (d: int) (accOf: int -> string) = active |> List.collect (fun (_, _, _, render) -> render d accOf)
                if shared && folds.Threaded then
                    siblingFoldTeam folds arrays indent $"{a}UL" $"{z}UL" (fun d -> cellsOf d folds.ChunkAcc)
                else
                    let pragma =
                        if not shared then ""
                        elif pragmaPrefix <> "" then pragmaPrefix
                        else
                            match siblingFoldPragma folds with
                            | "" -> ""
                            | p -> $"{p}\n{ind indent}"
                    (if shared then marker else [])
                    @ [ ind indent + pragma + $"for (size_t __sib_c = {a}UL; __sib_c < {z}UL; __sib_c++) {{" ]
                    @ cellsOf (indent + 1) folds.OuterAcc
                    @ [ ind indent + "}" ]))
        @ siblingFoldsClose folds indent (fun j ->
            // (a member with centres outside the shared segment folded them serially)
            let (z0, z1, _, _) = List.item j blocks
            z0 < lo || z1 > hi)
        |> fun ls -> ignore b0; ls
    | Blade.Optimize.SiblingMapKind.SibHaloStream _ ->
        Blade.Failure.internalError "C++ generator (sibling maps)" "a streamed halo group is realized at the segment run loop, not the nest slot"

// --- Blocked sweeps (Blade.OptimizeBlockedSweep) ----------------------------
// A planned map's statement emits its extents, allocation and registrations as
// usual and stashes its loop; the reduction join at the end of the group opens
// its one loop over blocks and computes every map's block ahead of its own
// (genFusedLoopNestStreamedJoinedCore). A map whose route is not the planned one,
// or a join whose nest cannot carry the maps, runs the stashed loops first.

let internal blockedCell () = (emission ()).Handoffs.Blocked

/// Entering a statement: a planned map is known to the loop slot by its C++ name.
let internal blockedMapBegin (id: IRId) (name: string) : unit =
    match Blade.OptimizeBlockedSweep.BlockedSweepTable.tryProducer id with
    | Some join -> (emission ()).Handoffs.BlockedPending[name] <- join
    | None -> ()

/// The nest record a block loop can run: one level of the plan's cells, no fold,
/// slab, epilogue or shared-value mode.
let private blockedMapGate (cells: int64) (cg: LoopNestCodeGen) : Result<unit, string> =
    match cg.Bindings with
    | [ b ] when b.Extent = IRLit (IRLitInt cells) && b.FusedRank.IsNone && b.BoundDependencies.IsEmpty && b.StrictOffset = 0
                 && (domainPlanOfLevel b).IsNone
                 && cg.FoldWrapper.IsNone && cg.FoldChunk.IsNone && not cg.MpiSlab && not cg.HasReynolds && cg.ShareDecl.IsNone
                 && cg.RowEpilogue.IsNone && cg.FlatEpilogue.IsNone && cg.CompactRowEpilogue.IsNone
                 && (b.Elements |> List.forall (fun e -> e.Virtual.IsVirtualRange || (e.Virtual.IsRealArray && e.ArrayRank = 1))) -> Ok ()
    | _ -> Error "a map's nest is not the planned single loop"

/// The stashed loops, each on its own (the fallback).
let private blockedFlush (st: BlockedEmission) (why: string) : string list =
    st.Done <- true
    if st.Maps.IsEmpty then []
    else
        Blade.OptimizeBlockedSweep.recordBlockedSweep st.Plan.Subject (Blade.Effects.Declined $"C++ lane: {why}; the maps' loops run on their own") []
        st.Maps |> List.collect siblingSingleLoop

/// The loop slot of a map: None = its ordinary loop; Some (lines, stays) = these
/// lines, and then its own loop after all when `stays`.
let internal blockedLoopHook (name: string) (routeFree: bool) (streamed: Map<string, ProviderReadSpec>) (operandTypes: IRArrayType list)
                             (cg: LoopNestCodeGen) (names: Map<int, string>) (indent: int) : (string list * bool) option =
    match (emission ()).Handoffs.BlockedPending.TryGetValue name with
    | false, _ -> None
    | true, join ->
        (emission ()).Handoffs.BlockedPending.Remove name |> ignore
        match Blade.OptimizeBlockedSweep.BlockedSweepTable.tryConsumer join with
        | None -> None
        | Some plan ->
            let st =
                match (blockedCell ()).TryGetValue join with
                | true, st -> st
                | _ ->
                    let st = { Plan = plan; Maps = []; Wide = System.Collections.Generic.Dictionary<string, int option>(); Active = false; Rides = None; Done = false }
                    (blockedCell ())[join] <- st
                    st
            if st.Done then None
            else
                let gate =
                    if not routeFree then Error "a map took a dispatched, sliced, tiled or segmented route"
                    elif not (Map.isEmpty streamed) then Error "a streamed provider operand"
                    elif ompTestModeEnabled () || workspaceCensusEnabled () then Error "a test mode instruments the single nests"
                    else blockedMapGate plan.Cells cg
                match gate with
                | Error why -> Some (blockedFlush st why, true)
                | Ok () ->
                    st.Maps <- st.Maps @ [ { SName = name; SCodeGen = cg; SNames = names; SOperandTypes = operandTypes; SIndent = indent } ]
                    Some ([ String.replicate indent "    " + $"// blocked sweep: {name}'s cells are computed in the loop of the reduction below, a block at a time" ], false)

/// Around the join's statement: `emit` renders it; the maps' own loops go ahead
/// of it when its nest did not take them.
let internal blockedJoin (id: IRId) (emit: unit -> string list * 'Ctx) : string list * 'Ctx =
    match (blockedCell ()).TryGetValue id with
    | true, st when not st.Done && not st.Active ->
        st.Active <- true
        let (lines, ctx) = try emit () finally st.Active <- false
        (match st.Rides with
         | Some (Ok form) ->
            st.Done <- true
            Blade.OptimizeBlockedSweep.recordBlockedSweep st.Plan.Subject Blade.Effects.Applied
                (st.Plan.Evidence @ [ $"who owns the loop: the blocks are this rule's, the folds in them keep the join's own form ({form})" ])
            (lines, ctx)
         | Some (Error why) -> (blockedFlush st why @ lines, ctx)
         | None -> (blockedFlush st "the join owns its loop: it took a form that offers no block loop" @ lines, ctx))
    | _ -> emit ()

/// The join's nest decides, once for all its arms, whether it carries the maps:
/// one level of the plan's cells in every leaf, and one team or none for all.
/// `form`: what the join's loop is, for `blade plan`.
let internal blockedRides (leafCgs: LoopNestCodeGen list) (joinThreaded: bool) (plainRoute: bool) (form: string) : unit =
    for st in (blockedCell ()).Values do
        if st.Active then
            let threaded (s: SibStash) = (pragmaLevelOf s.SCodeGen.Bindings).IsSome && ompThreadEmissionEnabled ()
            let oneLevel (cg: LoopNestCodeGen) =
                match cg.Bindings with
                | [ b ] -> b.Extent = IRLit (IRLitInt st.Plan.Cells) && b.BoundDependencies.IsEmpty && b.StrictOffset = 0 && (domainPlanOfLevel b).IsNone && b.FusedRank.IsNone
                | _ -> false
            st.Rides <-
                Some (
                    if not plainRoute then Error $"the join owns its loop ({form}): a streamed, distributed or shared parallel nest, or a test mode"
                    elif st.Maps.Length <> st.Plan.Producers.Length then Error "a map of the group kept a loop of its own"
                    elif not (leafCgs |> List.forall oneLevel) then Error $"the join owns its loop ({form}): it is not one level over the maps' cells"
                    elif st.Maps |> List.exists (fun s -> threaded s <> joinThreaded) then
                        (if joinThreaded then Error $"the join owns its loop ({form}): it does not have the maps' threading, it opens a team and a map asks for none"
                         else Error $"the join owns its loop ({form}): it does not have the maps' threading, it is serial and a map asks for a team")
                    else Ok form)

/// The maps that ride the nest being emitted.
let internal blockedRiders () : BlockedEmission option =
    (blockedCell ()).Values |> Seq.tryFind (fun st -> st.Active && (match st.Rides with Some (Ok _) -> true | _ -> false))

/// One map's cells [__bk, __be), stored.
let private blockedMapLoop (st: BlockedEmission) (indent: int) (s: SibStash) : string list =
    let ind n = String.replicate n "    "
    let cg = s.SCodeGen
    let b = List.head cg.Bindings
    let elem = match cg.OutputType with ArrayElem at -> elemTypeToCpp at.ElemType | t -> irTypeToCpp t
    let out = $"__orow_{sanitizeCppName cg.OutputName}"
    let sources =
        b.Elements |> List.filter _.Virtual.IsRealArray |> List.map (fun e -> (e.ArrayName, elemTypeToCpp e.ArrayElemType))
        |> List.distinctBy fst |> List.mapi (fun k (n, ty) -> (n, ty, $"__bsrc{k}"))
    let peels =
        b.Elements |> List.map (fun e ->
            let cur = sources |> List.tryPick (fun (n, _, p) -> if e.Virtual.IsRealArray && n = e.ArrayName then Some p else None) |> Option.defaultValue e.ArrayName
            let (code, name) = genElementBindingPeel false b e cur
            (code, e.ParamVarId, name))
    let finals = peels |> List.map (fun (_, v, n) -> (v, n)) |> Map.ofList
    let nameMap = withCaptureNames EnclosingNamesWin cg.Captures (finals |> Map.fold (fun acc k v -> Map.add k v acc) s.SNames)
    let body = genKernelExprWithReynolds cg.KernelExpr cg.KernelParams false false nameMap finals
    let fillsASlot = (memoHotBody body.CppExpr).IsSome
    let plain = fillsASlot || kernelBodyContainsInnerLoop cg.KernelExpr
    let wide =
        match st.Wide.TryGetValue s.SName with
        | true, w -> w
        | _ ->
            let w = if plain then None else wideLanesFor cg.OutputName elem (Some st.Plan.Cells) (Some b) cg.KernelExpr
            st.Wide[s.SName] <- w
            w
    [ ind indent + "{" ]
    @ [ ind (indent + 1) + (if fillsASlot then $"{elem}* {out} = {cg.OutputName}.data;" else $"{elem}* BLADE_RESTRICT {out} = {cg.OutputName}.data;") ]
    @ (sources |> List.map (fun (n, ty, p) -> ind (indent + 1) + $"const {ty}* {p} = {n}.data;"))
    @ (if plain then [] else [ ind (indent + 1) + widenPragma wide "BLADE_IVDEP" ])
    @ [ ind (indent + 1) + $"for (size_t {b.IndexName} = __bk; {b.IndexName} < __be; {b.IndexName}++) {{" ]
    @ (peels |> List.map (fun (code, _, _) -> code) |> List.distinct |> List.map (fun c -> ind (indent + 2) + c))
    @ [ ind (indent + 2) + $"{out}[{b.IndexName}] = {body.CppExpr};"
        ind (indent + 1) + "}"
        ind indent + "}" ]

/// The block loop over [lo, hi) and, inside it, the maps' loops. The join's own
/// loop follows, over [__bk, __be), and one more closing brace after it.
let internal blockedOpen (st: BlockedEmission) (indent: int) (lo: string) (hi: string) : string list =
    let ind n = String.replicate n "    "
    let step = Blade.OptimizeBlockedSweep.blockCells
    for s in st.Maps do
        if ompThreadEmissionEnabled () && (pragmaLevelOf s.SCodeGen.Bindings).IsSome then
            recordOmpConstruct s.SName "omp parallel num_threads(T) + fixed-order combine" "blocked sweep: computed in the reduction's team, each chunk by the thread that folds it"
    [ ind indent + $"// blocked sweep: {st.Maps.Length} stored map(s) and the folds over them, {step} cells at a time"
      ind indent + $"for (size_t __bk = {lo}; __bk < {hi}; __bk += {step}) {{"
      ind (indent + 1) + $"const size_t __be = {hi} - __bk > {step} ? __bk + {step} : {hi};" ]
    @ (st.Maps |> List.collect (blockedMapLoop st (indent + 1)))

/// The hook at genApplyCombinator's loop slot.
type internal SiblingLoopDecision =
    | SibNormal
    | SibReplace of string list
    | SibPrefix of string list

let internal siblingLoopHook (name: string) (routeFree: bool) (streamed: Map<string, ProviderReadSpec>)
                             (operandTypes: IRArrayType list) (cg: LoopNestCodeGen) (names: Map<int, string>) (indent: int) : SiblingLoopDecision =
    match (siblingPendingCell ()).TryGetValue name with
    | false, _ -> SibNormal
    | true, (gid, j) ->
    match (siblingEmissionCell ()).TryGetValue gid with
    | true, st when (match st.Group.Kind with Blade.Optimize.SiblingMapKind.SibHaloStream _ -> true | _ -> false) ->
        // a streamed halo group is realized at the SEGMENT run loop
        // (siblingSegHook): the nest slot is the member's ordinary per-run loop
        SibNormal
    | true, st when st.Committed && not st.Completed ->
        let g = st.Group
        let subject = siblingSubject g
        let gate =
            if not routeFree then Error "the member's apply took a dispatched, sliced, tiled or segmented route"
            elif not (Map.isEmpty streamed) then Error "a streamed provider operand"
            elif ompTestModeEnabled () then Error "omp test mode instruments the single nests"
            else siblingMemberGate g j operandTypes cg names indent
        let me = { SName = name; SCodeGen = cg; SNames = names; SOperandTypes = operandTypes; SIndent = indent }
        match gate with
        | Error why ->
            st.Completed <- true
            Blade.Optimize.recordSiblingMaps subject
                (Blade.Effects.Declined $"C++ lane: {why} at member {j + 1} ({name}); the earlier members' loops run here, individually, before its own (they only move down)") []
            SibPrefix (st.Stash |> List.collect siblingSingleLoop)
        | Ok () when j < g.Members.Length - 1 ->
            st.Stash <- st.Stash @ [ me ]
            SibReplace [ String.replicate indent "    " + $"// sibling maps: {name}'s cells are written by the shared sweep at {List.last g.Names}" ]
        | Ok () ->
            st.Completed <- true
            let lines = siblingFusedLoop g (st.Stash @ [ me ])
            Blade.Optimize.recordSiblingMaps subject Blade.Effects.Applied
                [ (match g.Kind with
                   | Blade.Optimize.SiblingMapKind.SibFlat _ -> $"C++ lane: one flat sweep writes {g.Members.Length} outputs"
                   | Blade.Optimize.SiblingMapKind.SibHalo _ -> $"C++ lane: one halo walk writes {g.Members.Length} outputs, peeled by member domain"
                   | Blade.Optimize.SiblingMapKind.SibHaloStream _ -> "C++ lane: (unreachable: a streamed group is realized at the segment run loop)")
                  "each member's prechecks, allocation and registrations stayed at its own site" ]
            SibReplace lines
    | _ -> SibNormal

/// The arms' entry (CodeGen's function-body arm, genComputeBinding's top-level
/// arm): at the group's FIRST member, preflight the whole group and commit or
/// decline it for this emission; mark the member pending for the apply hook.
let internal siblingArmBegin (id: IRId) (name: string) (preflight: Blade.Optimize.SiblingMapGroup -> Result<unit, string>) : unit =
    match Blade.Optimize.SiblingMapTable.tryMember id with
    | None -> ()
    | Some (g, j) ->
        let cell = siblingEmissionCell ()
        if j = 0 then
            let ok =
                match preflight g with
                | Ok () -> true
                | Error why ->
                    Blade.Optimize.recordSiblingMaps (siblingSubject g)
                        (Blade.Effects.Declined $"C++ lane: preflight -- {why}; every member keeps its own loop") []
                    false
            cell[g.GroupId] <- { Group = g; Committed = ok; Stash = []; SegStash = []; Completed = false }
        match cell.TryGetValue g.GroupId with
        | true, st when st.Committed && not st.Completed -> (siblingPendingCell ())[name] <- (g.GroupId, j)
        | _ -> ()

/// The arms' exit: clears the pending mark; after the LAST member, a group
/// whose sweep was never emitted (its apply took another path) flushes the
/// stashed loops right after it.
let internal siblingArmEnd (id: IRId) (name: string) : string list =
    (siblingPendingCell ()).Remove name |> ignore
    match Blade.Optimize.SiblingMapTable.tryMember id with
    | Some (g, j) when j = g.Members.Length - 1 ->
        match (siblingEmissionCell ()).TryGetValue g.GroupId with
        | true, st when st.Committed && not st.Completed ->
            st.Completed <- true
            Blade.Optimize.recordSiblingMaps (siblingSubject g)
                (Blade.Effects.Declined $"C++ lane: the last member ({name}) never reached the shared sweep; the earlier members' loops run right after it, individually") []
            (st.Stash |> List.collect siblingSingleLoop) @ (st.SegStash |> List.collect (fun s -> s.GNormal ()))
        | _ -> []
    | _ -> []

/// E1 (G106): the hook at the SEGMENT run loop of a streamed halo member.
type internal SegSiblingDecision =
    | SegNormal
    /// an earlier member: its run loop is stashed; these lines stand in its place
    | SegStashed of string list
    /// the last member: ONE run loop, the stashed members' bodies per run ahead of its own
    | SegFuse of SegStash list
    /// a decline at this member: the stashed loops run here, individually, before its own
    | SegFlush of string list

/// `certified`: Ok geometry key when the member's run loop is the certified
/// uniform rank-1 Zarr single-source halo route, else Error why.
let internal siblingSegHook (name: string) (certified: Result<string, string>) (body: string list) (win: string)
                            (normal: unit -> string list) (indent: string) : SegSiblingDecision =
    match (siblingPendingCell ()).TryGetValue name with
    | false, _ -> SegNormal
    | true, (gid, j) ->
    match (siblingEmissionCell ()).TryGetValue gid with
    | true, st when st.Committed && not st.Completed && (match st.Group.Kind with Blade.Optimize.SiblingMapKind.SibHaloStream _ -> true | _ -> false) ->
        let g = st.Group
        let subject = siblingSubject g
        let flush why =
            st.Completed <- true
            Blade.Optimize.recordSiblingMaps subject
                (Blade.Effects.Declined $"C++ lane: {why} at member {j + 1} ({name}); the earlier members' run loops run here, individually, before its own (they only move down)") []
            SegFlush (st.SegStash |> List.collect (fun s -> s.GNormal ()))
        match certified with
        | Error why -> flush why
        | Ok key when st.SegStash |> List.exists (fun s -> s.GKey <> key) ->
            flush "the member's run geometry (runs, centres, reach, window capacity, source) differs from the stashed members'"
        | Ok key when j < g.Members.Length - 1 ->
            st.SegStash <- st.SegStash @ [ { GName = name; GKey = key; GBody = body; GWin = win; GNormal = normal } ]
            SegStashed [ indent + $"// sibling maps: {name}'s run loop is the shared streamed run loop at {List.last g.Names} (one window, one chunk cache, one read per run)" ]
        | Ok _ ->
            st.Completed <- true
            let site = String.concat "+" g.Names
            Blade.Optimize.recordSiblingMaps subject Blade.Effects.Applied
                [ $"C++ lane: ONE segment run loop writes {g.Members.Length} outputs: one window ({win}), one chunk cache and one read + BL8015 scan per run serve every member; per run each member's kernel in member order (its own scoped block)"
                  "each member's extents, allocation and registrations stayed at its own site; the stream prologue is the source's own"
                  $"run record: one provider_io site `{site}`" ]
            SegFuse st.SegStash
    | _ -> SegNormal

/// THE PREFLIGHT at the group's first member: every member's nest record
/// rebuilt from its planned apply (a throwaway builder, placeholder operand
/// names) and checked against the member gate, the flat members' pragmas
/// equal -- before any loop is suppressed.
let internal siblingPreflight (g: Blade.Optimize.SiblingMapGroup) : Result<unit, string> =
    if ompTestModeEnabled () then Error "omp test mode instruments the single nests"
    else
    match g.Kind with
    | Blade.Optimize.SiblingMapKind.SibHaloStream _ -> Ok () // certified per member at the segment run loop
    | _ ->
    let built =
        g.Applies |> List.mapi (fun j info ->
            let names = info.Arrays |> List.mapi (fun i _ -> $"__sibpf{j}_{i}")
            let cg = routeKernelBodyThroughCall info (buildLoopNestCodeGen info names $"__sibpf{j}" (IRBuilder()))
            (j, info, cg))
    match built |> List.tryPick (fun (j, info, cg) ->
            match siblingMemberGate g j info.ArrayTypes cg Map.empty 0 with
            | Error why -> Some $"member {j + 1}: {why}"
            | Ok () -> None) with
    | Some why -> Error why
    | None ->
    match g.Kind with
    | Blade.Optimize.SiblingMapKind.SibFlat _ ->
        let pragmas =
            built |> List.map (fun (_, info, cg) ->
                (flatElementwisePlanOf Map.empty info.ArrayTypes cg Map.empty 0) |> Option.map _.Pragma)
        if (pragmas |> List.distinct |> List.length) > 1 then Error "the members' flat sweeps take different pragmas"
        else Ok ()
    | Blade.Optimize.SiblingMapKind.SibHalo _ ->
        // one team for the shared segment: every member's own nest must take
        // the SAME pragma (a member whose depth licenses no level stays serial)
        let pragmas = built |> List.map (fun (_, _, cg) -> genNestPragma cg.Bindings "")
        if (pragmas |> List.distinct |> List.length) > 1 then Error "the members' halo walks take different pragmas"
        else Ok ()
    | Blade.Optimize.SiblingMapKind.SibHaloStream _ -> Ok ()

/// G265 (b): THE CO-ITERATION EXTENT GUARD of the per-row prodsum
/// (BL8011): every other operand's fold-axis extent against the head's
/// (`__jn`), raised where the first row's prodsum IIFE would raise it
/// -- at the first row, so no rows, no check (the interpreter's per-row
/// guard). Emitted only when an extent is genuinely run-time.
let private rowFoldExtentGuard (operandOf: IRExpr -> Choice<ElementBinding * IRArrayType, string * IRArrayType> option) (kernelExpr: IRExpr) : string list =
    match kernelExpr with
    | IRProdSum args when args.Length >= 2 ->
        // RUN-TIME extents on both sides; an operand spelled like the
        // head (the self-dot `prodsum(row, row)`) is the head, and a
        // STATIC pair (both the same literal -- a shape-specialized
        // instance bakes its extents, the call site checked them) is
        // resolved at compile time: no code (the pre-wave emission)
        let extentOf (a: IRExpr) =
            match operandOf a with
            | Some (Choice1Of2 (e, at)) -> Some ($"{e.ArrayName}.extents[1]", literalExtentOfArray at 1)
            | Some (Choice2Of2 (n, at)) -> Some ($"{n}.extents[0]", literalExtentOfArray at 0)
            | None -> None
        match extentOf (List.head args) with
        | None -> []
        | Some (headText, headLit) ->
        args |> List.tail |> List.choose (fun a ->
            match extentOf a with
            | Some (_, lit) when lit.IsSome && lit = headLit -> None
            | Some (t, _) when t <> headText ->
                Some $$"""if (__jm > 0 && (int64_t)({{t}}) != (int64_t)({{headText}})) { blade_rt::panic("BL8011", "co-iteration extent mismatch", {{declPanicArgs ()}}); }"""
            | _ -> None)
    | _ -> []

/// --- Row-fold jam (unroll-and-jam over the row axis) ------------------------
/// The partial fold `reduce(A, op[, init])` (TypeCheck's partialFold desugars it
/// to `method_for(A) <@> lambda(row) -> reduce(row, op[, init])`) and the row-map
/// contraction `method_for(A) <@> lambda(row) -> prodsum(row, x)` both reach the
/// nest emitter as ONE row level whose kernel is a fold IIFE -- one dependent
/// accumulator chain per row, while the row axis outside it is independent and
/// contributes nothing to instruction-level parallelism.
///
/// This emits R rows per tile with one NAMED accumulator each (never an array;
/// see the dense gram arm's measurement), all walking the fold axis together.
/// BITWISE by construction: every row keeps its own accumulator, its own seed
/// and its own ascending fold order -- the tile reinterleaves INDEPENDENT rows
/// and reassociates nothing, which is why it needs no licence (the dense gram
/// arm's argument, CodeGenExpr.fs `materializeGramForm`). Measured against the
/// emitted IIFE text at full mantissa, byte-identical output throughout:
///   row fold  1003x517 4.7x, 4001x2003 3.3x, 20011x61 1.5x
///   matvec    1003x517 4.2x, 4001x2003 3.2x, 20011x61 2.3x
///
/// Gate (None = the ordinary nest, which is always correct): a single serial,
/// unlicensed, non-streamed, non-Reynolds row level over rank-2 plain dense
/// real-scalar operands, a rank-1 dense output, and a kernel that is EXACTLY
/// `reduce(row, <builtin op>[, init])` or `prodsum(...)` over row params and
/// invariant NAMED rank-1 arrays. A recognised builtin op keeps the jam from
/// interleaving any user code (whose panics' order would become observable);
/// an omp request leaves the nest to the path that places (or marks) its pragma.
///
/// IN EVERY BUILD, including the 2026-10-17 fast default. This gate used to
/// decline under BLADE_FP_REASSOC (leaving each row to its per-row lane/simd
/// fold). When that knob's forms became the default the choice was MEASURED
/// again (12 row folds per program, OMP_NUM_THREADS=1, medians of 9-15
/// interleaved runs): at 2003 x 1009 (bandwidth-bound) the jam beat the
/// per-row forms 1.10x (`reduce`) / 1.30x (`prodsum`); at 403 x 251
/// (cache-resident) the per-row forms won 1.31x / 1.09x. No winner, so the
/// jam -- the shape's old default, and BITWISE, so legal in the repro build
/// too -- stays the default (plan-fp-default-fastest.md section 6.2).
let tryGenRowFoldJamNest
        (streamed: Map<string, ProviderReadSpec>)
        (operandTypes: IRArrayType list)
        (codeGen: LoopNestCodeGen)
        (outerNames: Map<int, string>)
        (indent: int) : string list option =
    let ind n = String.replicate n "    "
    let isRealScalar (t: IRType) =
        match stripUnits t with
        | IRTScalar (ETFloat64 | ETFloat32 | ETInt64 | ETInt32 | ETNat32 | ETNat64) -> true
        | _ -> false
    let isPlainDense (ix: IRIndexType) =
        ix.IxKind = IxKPlain && ix.Symmetry = SymNone && ix.Rank = 1 && ix.Dependencies.IsEmpty
    if codeGen.FoldWrapper.IsSome || codeGen.FoldChunk.IsSome || codeGen.ShareDecl.IsSome then None
    elif codeGen.MpiSlab || codeGen.HasReynolds || codeGen.IsAntisymmetric then None
    elif not (Map.isEmpty streamed) || ompTestModeEnabled () then None
    elif codeGen.OmpRequested then None
    elif List.length operandTypes <> List.length codeGen.InputArrayNames then None
    else
    match codeGen.Bindings, codeGen.OutputType with
    | [ lvl ], ArrayElem outTy
        when not lvl.IsParallel && lvl.FusedRank.IsNone && lvl.BoundDependencies.IsEmpty
             && lvl.StrictOffset = 0
             && (match lvl.Extent with IRCompoundMask _ | IRSparseKeys _ -> false | _ -> true)
             && arrayRank outTy = 1 && outTy.IndexTypes.Length = 1
             && isPlainDense outTy.IndexTypes.Head
             && not (isCompoundArrayType outTy) && not (isSparseArrayType outTy)
             && isRealScalar outTy.ElemType ->
        // Every element is a whole-row peel of a rank-2 plain dense operand.
        let rowOperand (e: ElementBinding) : (ElementBinding * IRArrayType) option =
            match List.tryItem e.ArrayPosition operandTypes with
            | Some at when e.Virtual.IsRealArray && e.RankComponent = 0 && e.ArrayRank = 2
                           && (match e.SlotTag with Some t -> not (t.StartsWith "__halowin") | None -> true)
                           && at.IndexTypes.Length = 2
                           && at.IndexTypes |> List.forall isPlainDense
                           && isRealScalar at.ElemType
                           && e.ArrayName = (codeGen.InputArrayNames |> List.item e.ArrayPosition) ->
                Some (e, at)
            | _ -> None
        let rows = lvl.Elements |> List.map rowOperand
        if rows.IsEmpty || rows |> List.exists Option.isNone then None
        else
        let rows = rows |> List.map Option.get
        let rowOf (id: IRId) = rows |> List.tryFind (fun (e, _) -> e.ParamVarId = id)
        let rec mentionsRow (e: IRExpr) =
            (match e with IRVar (id, _) -> (rowOf id).IsSome | _ -> false)
            || (childrenOf e |> List.exists mentionsRow)
        // Kernel-scope names for the INVARIANT pieces (init, prodsum operands),
        // with the precedence rule every nest emitter uses: the enclosing
        // scope's emitted names first, captures only fill gaps.
        let nameMap =
            withCaptureNames EnclosingNamesWin codeGen.Captures outerNames
        // A fold operand is either a row param or an invariant NAMED rank-1
        // plain dense array (hoisted once to a restrict pointer; a computed
        // operand could be a temporary, which a hoisted `&x[0]` would outlive).
        let operandOf (a: IRExpr) : Choice<ElementBinding * IRArrayType, string * IRArrayType> option =
            match a with
            | IRVar (id, _) when (rowOf id).IsSome -> Some (Choice1Of2 (rowOf id).Value)
            | (IRVar _ | IRParam _) when not (mentionsRow a) ->
                (match inferExprType a with
                 | ArrayElem at when at.IndexTypes.Length = 1 && isPlainDense at.IndexTypes.Head
                                     && not (isRaggedRowType at) && isRealScalar at.ElemType ->
                    Some (Choice2Of2 (exprToCppCore emptySubst nameMap a, at))
                 | _ -> None)
            | _ -> None
        // (elem type, seed per row, first fold index, per-row fold statement,
        //  prelude, needs the empty-row panic, head operand)
        let fold : (IRType * (int -> string) * string * (int -> string -> string) * string list * bool * Choice<ElementBinding * IRArrayType, string * IRArrayType>) option =
            match codeGen.KernelExpr with
            | ReduceOfNamed (rid, _, kernelExpr, initOpt) when (rowOf rid).IsSome ->
                let (re, rat) = (rowOf rid).Value
                (match resolveCallable kernelExpr with
                 | Some callable when callable.Params.Length = 2 && (foldKernelBuiltinOp callable).IsSome ->
                    if (match initOpt with Some ie -> mentionsRow ie | None -> false) then None
                    else
                    let (wrapperCode, wname) = genCallableWrapper nameMap "" callable
                    let seed, start =
                        match initOpt with
                        | Some ie -> (fun (_: int) -> exprToCppCore emptySubst nameMap ie), "0"
                        | None -> (fun k -> $"__jr{re.ArrayPosition}_{k}[0]"), "1"
                    let step k (acc: string) = $"{acc} = {wname}({acc}, __jr{re.ArrayPosition}_{k}[__jk]);"
                    Some (rat.ElemType, seed, start, step, [ String.concat " " wrapperCode ],
                          initOpt.IsNone, Choice1Of2 (re, rat))
                 | _ -> None)
            | IRProdSum args when not args.IsEmpty ->
                let ops = args |> List.map operandOf
                if ops |> List.exists Option.isNone then None
                elif not (ops |> List.exists (function Some (Choice1Of2 _) -> true | _ -> false)) then None
                else
                let ops = ops |> List.map Option.get
                let head = List.head ops
                let elemTy = match head with Choice1Of2 (_, at) -> at.ElemType | Choice2Of2 (_, at) -> at.ElemType
                let invIdx = ops |> List.choose (function Choice2Of2 (n, _) -> Some n | _ -> None) |> List.distinct
                let spell k (o: Choice<ElementBinding * IRArrayType, string * IRArrayType>) =
                    match o with
                    | Choice1Of2 (e, _) -> $"__jr{e.ArrayPosition}_{k}[__jk]"
                    | Choice2Of2 (n, _) -> $"__jx{(List.findIndex ((=) n) invIdx)}[__jk]"
                // Same operand order as the IIFE's product (left-associated
                // `a * b * c` rounds in that order), same `+=` into a zero seed.
                let step k (acc: string) = $"""{acc} += {(ops |> List.map (spell k) |> String.concat " * ")};"""
                let prelude =
                    invIdx |> List.mapi (fun i n ->
                        let at = ops |> List.pick (function Choice2Of2 (m, at) when m = n -> Some at | _ -> None)
                        $"const {(elemTypeToCpp at.ElemType)}* BLADE_RESTRICT __jx{i} = &{n}[0];")
                Some (elemTy, (fun _ -> "0"), "0", step, prelude, false, head)
            | _ -> None
        match fold with
        | None -> None
        | Some (elemTy, seed, start, step, prelude, needsEmptyGuard, head) ->
        let elemStr = elemTypeToCpp elemTy
        // The fold length: the head operand's extent, the rule the IIFE uses
        // (a row's extent is its operand's trailing axis, literal when known).
        let foldLen =
            match head with
            | Choice1Of2 (e, at) -> literalOrRuntimeExtentOfArray at e.ArrayName 1
            | Choice2Of2 (n, at) -> literalOrRuntimeExtentOfArray at n 0
        let rowBound = genLoopBoundExpr (compoundArrayNamesOf codeGen.Bindings) lvl
        let usedPositions =
            let rec collect (e: IRExpr) =
                (match e with
                 | IRVar (id, _) -> (match rowOf id with Some (r, _) -> [ r.ArrayPosition ] | None -> [])
                 | _ -> [])
                @ (childrenOf e |> List.collect collect)
            collect codeGen.KernelExpr |> List.distinct |> List.sort
        let rowArrayName pos = rows |> List.pick (fun (e, _) -> if e.ArrayPosition = pos then Some e.ArrayName else None)
        // A LICENSED ROW FOLD (blade_fold::rows): eight rows at once, a vector of chains each. The bitwise jam below is
        // the strict build's, and that of a kernel without a licence.
        let licensedRows =
            let op =
                match codeGen.KernelExpr with
                | ReduceOfNamed (_, _, kernelExpr, _) ->
                    resolveCallable kernelExpr |> Option.bind (fun cl ->
                        if foldReorderLicensed cl then fpReassocSimdOp cl elemStr else None)
                | IRProdSum _ when not (Blade.LinAlgPatterns.reproScopeActive ()) && simdReducibleElem elemStr -> Some "+"
                | _ -> None
            let long = match System.Int64.TryParse foldLen with | true, n -> n >= 16L | _ -> true
            if fpReassocEnabled () && long && Blade.OptimizeGates.foldTermsEnabled () && foldLanesMode () <> FoldLanesOff then op else None
        match licensedRows with
        | Some op ->
            let iv = lvl.IndexName
            let out = codeGen.OutputName
            let bases =
                usedPositions |> List.collect (fun p ->
                    let at = rows |> List.pick (fun (e, at) -> if e.ArrayPosition = p then Some at else None)
                    [ $"const {(elemTypeToCpp at.ElemType)}* BLADE_RESTRICT __jb{p} = &{(rowArrayName p)}[{iv}][0];" ])
            let strides =
                usedPositions |> List.map (fun p ->
                    let at = rows |> List.pick (fun (e, at) -> if e.ArrayPosition = p then Some at else None)
                    $"const size_t __js{p} = {(literalOrRuntimeExtentOfArray at (rowArrayName p) 1)};")
            let cellOf (e: ElementBinding) = $"__jb{e.ArrayPosition}[(size_t)__jq * __js{e.ArrayPosition} + __jk]"
            let (term, seedText) =
                match codeGen.KernelExpr with
                | ReduceOfNamed (rid, _, _, initOpt) ->
                    (cellOf (fst (rowOf rid).Value), initOpt |> Option.map (exprToCppCore emptySubst nameMap))
                | IRProdSum args ->
                    let invIdx = args |> List.choose (fun a -> match operandOf a with Some (Choice2Of2 (n, _)) -> Some n | _ -> None) |> List.distinct
                    (args |> List.map (fun a ->
                        match operandOf a with
                        | Some (Choice1Of2 (e, _)) -> cellOf e
                        | Some (Choice2Of2 (n, _)) -> $"__jx{(List.findIndex ((=) n) invIdx)}[__jk]"
                        | None -> "")
                     |> String.concat " * ", None)
                | _ -> ("", None)
            let guard =
                match needsEmptyGuard, head with
                | false, _ -> []
                | _, Choice1Of2 (_, at) when (match at.IndexTypes[1].Extent with IRLit (IRLitInt n) -> n > 0L | _ -> false) -> []
                | _ -> [ $$"""if (__jm > 0 && __jn == 0) { blade_rt::panic("BL8003", "reduce: empty array, no reduction possible", {{declPanicArgs ()}}); }""" ]
            let coGuard = rowFoldExtentGuard operandOf codeGen.KernelExpr
            // the wrapper of a named kernel is not needed: the operator is the kernel
            let prelude = match codeGen.KernelExpr with IRProdSum _ -> prelude | _ -> []
            let stored = match seedText with Some s -> $"{s} {op} __ja[__jq]" | None -> "__ja[__jq]"
            let block (n: string) =
                [ $"    {elemStr} __ja[{n}];"
                  $"    __jrows::fold<{n}>(__ja, __jn, [&](int __jq, size_t __jk) -> {elemStr} {{ return {term}; }});"
                  $"    for (int __jq = 0; __jq < {n}; __jq++) {out}[{iv} + (size_t)__jq] = {stored};" ]
            let kind = match codeGen.KernelExpr with IRReduce _ -> "reduce" | _ -> "prodsum"
            (foldLanesUsedCell ()).Value <- true
            recordCodegenDecision "microkernel" codeGen.OutputName Blade.Effects.Applied
                [ (if kind = "reduce" then "row-fold tile (partial reduce over rows)" else "matvec tile (row-map prodsum)")
                  "8 rows at once (4 without AVX-512), a vector of chains per row (licensed reorder)" ]
            recordFoldForm codeGen.OutputName "row-fold tile(8 rows, a vector of chains each)" $"{kind} over the rows of a row map"
            Some (
                [ ind indent + $"// row-fold tile: {kind} over rows, eight at once, a vector of chains per row (licensed reorder)"
                  ind indent + "{" ]
                @ ([ $"using __jrows = blade_fold::rows<'{op}', {elemStr}>;"; $"const size_t __jm = {rowBound};"; $"const size_t __jn = {foldLen};" ]
                   @ guard @ coGuard @ prelude @ strides @ [ $"size_t {iv} = 0;" ]
                   @ [ $"for (; {iv} + __jrows::R <= __jm; {iv} += __jrows::R) {{" ] @ (bases |> List.map (fun b -> "    " + b)) @ block "__jrows::R" @ [ "}" ]
                   @ [ $"for (; {iv} < __jm; {iv}++) {{" ] @ (bases |> List.map (fun b -> "    " + b)) @ block "1" @ [ "}" ]
                   |> List.map (fun s -> ind (indent + 1) + s))
                @ [ ind indent + "}" ])
        | None ->
        // Tile width. Registers hold R accumulators plus R row pointers per
        // row stream, so a second row stream (`zip(A, B)` rows) halves the
        // ceiling. A static row count takes the gram jam's divisor rule so no
        // remainder runs at base speed: R = rows when it fits, else the
        // largest divisor in [4..maxR]; otherwise a fixed width.
        let maxR = if List.length usedPositions <= 1 then 8 else 4
        let fixedR = if List.length usedPositions <= 1 then 6 else 4
        let jamR =
            match lvl.Extent with
            | IRLit (IRLitInt m) when m < 2L -> 1
            | IRLit (IRLitInt m) when m <= int64 maxR -> int m
            | IRLit (IRLitInt m) ->
                (match [ maxR .. -1 .. 4 ] |> List.tryFind (fun d -> m % int64 d = 0L) with
                 | Some d -> d
                 | None -> fixedR)
            | _ -> fixedR
        if jamR < 2 then None
        else
        let iv = lvl.IndexName
        let out = codeGen.OutputName
        let rowDecls (k: int) (rowExpr: string) =
            usedPositions |> List.map (fun p ->
                let at = rows |> List.pick (fun (e, at) -> if e.ArrayPosition = p then Some at else None)
                $"const {(elemTypeToCpp at.ElemType)}* BLADE_RESTRICT __jr{p}_{k} = &{(rowArrayName p)}[{rowExpr}][0];")
        let guard =
            match needsEmptyGuard, head with
            | false, _ -> []
            | _, Choice1Of2 (_, at) when (match at.IndexTypes[1].Extent with IRLit (IRLitInt n) -> n > 0L | _ -> false) -> []
            | _ ->
                // The IIFE's empty-row panic, raised where it would have been:
                // at the first row, before any row is folded.
                [ $$"""if (__jm > 0 && __jn == 0) { blade_rt::panic("BL8003", "reduce: empty array, no reduction possible", {{declPanicArgs ()}}); }""" ]
        let coGuard = rowFoldExtentGuard operandOf codeGen.KernelExpr
        let tile =
            [ $$"""for (; {{iv}} + {{jamR}} <= __jm; {{iv}} += {{jamR}}) {""" ]
            @ ([ 0 .. jamR - 1 ] |> List.collect (fun k -> rowDecls k $"{iv} + {k}") |> List.map (fun s -> "    " + s))
            @ ([ 0 .. jamR - 1 ] |> List.map (fun k -> $"    {elemStr} __ja{k} = {seed k};"))
            @ [ $$"""    for (size_t __jk = {{start}}; __jk < __jn; __jk++) {""" ]
            @ ([ 0 .. jamR - 1 ] |> List.map (fun k -> "        " + step k $"__ja{k}"))
            @ [ "    }" ]
            @ ([ 0 .. jamR - 1 ] |> List.map (fun k -> $"    {out}[{iv} + {k}] = __ja{k};"))
            @ [ "}" ]
        let remainder =
            [ $$"""for (; {{iv}} < __jm; {{iv}}++) {""" ]
            @ (rowDecls 0 iv |> List.map (fun s -> "    " + s))
            @ [ $"    {elemStr} __ja0 = {seed 0};"
                $$"""    for (size_t __jk = {{start}}; __jk < __jn; __jk++) {"""
                "        " + step 0 "__ja0"
                "    }"
                $"    {out}[{iv}] = __ja0;"
                "}" ]
        let kind = match codeGen.KernelExpr with IRReduce _ -> "reduce" | _ -> "prodsum"
        recordCodegenDecision "microkernel" codeGen.OutputName Blade.Effects.Applied
            [ (if kind = "reduce" then "row-fold jam (partial reduce over rows)" else "matvec jam (row-map prodsum)")
              $"{jamR} rows per tile, one accumulator per row (bitwise)" ]
        recordFoldForm codeGen.OutputName $"row-fold jam({jamR} rows, bitwise)" $"{kind} over the rows of a row map"
        Some (
            [ ind indent + $"// row-fold jam: {kind} over rows, {jamR} rows per tile, one accumulator per row (bitwise: each row keeps its own ascending fold)"
              ind indent + "{" ]
            @ ([ $"const size_t __jm = {rowBound};"; $"const size_t __jn = {foldLen};" ]
               @ guard @ coGuard @ prelude @ [ $"size_t {iv} = 0;" ] @ tile @ remainder
               |> List.map (fun s -> ind (indent + 1) + s))
            @ [ ind indent + "}" ])
    | _ -> None


/// THE FOLD OF EVERY COLUMN, ROW BY ROW (`blade plan` rule `column-fold`):
///
///     method_for(range<C>) <@> lambda(j) -> reduce(method_for(range<R>) <@> lambda(i) -> A(i, j) .., op)
///
/// strides through A once a column. The outputs are independent and each is one chain in ascending i, so the two loops
/// change places: every output starts at the fold's seed, and each row of A takes all of them one step. Four rows a
/// pass keep the outputs' loads and stores under the reads. Each chain keeps its cells, its order and its operator, so
/// the bits are the serial fold's in every build; no licence is asked.
///
/// Taken when the inner kernel is arithmetic on stored cells, literals and names (it cannot fail, write or call), the
/// fold's kernel is a builtin operator or picks one argument, both ranges are literal, and some read has the fold's
/// index before the column's and none has it after (then a column is contiguous and the written order is right).
let tryGenColumnFoldNest
        (streamed: Map<string, ProviderReadSpec>) (info: ApplyInfo) (codeGen: LoopNestCodeGen)
        (outerNames: Map<int, string>) (indent: int) : string list option =
    let ind n = String.replicate n "    "
    let plainRange (e: IRExpr) =
        match e with
        | IRRange ([ ix ], (None | Some (IRLit (IRLitInt 0L)))) when ix.IxKind = IxKPlain && ix.Symmetry = SymNone && ix.Rank = 1 ->
            (match ix.Extent with IRLit (IRLitInt n) when n > 0L -> Some n | _ -> None)
        | _ -> None
    // WALKER: whitelist -- arithmetic on literals, names and stored cells named by names; default false = "may call, write, fail or read a waiting map", so the nest stays as written
    let rec total (stored: IRExpr -> bool) (e: IRExpr) : bool =
        match e with
        | IRLit _ -> true
        | IRVar (_, t) -> (stripUnits t).IsIRTScalar || (match stripUnits t with IRTIdxTagged _ -> true | _ -> false)
        | IRIndex (arr, idx, _) -> stored arr && idx |> List.forall (function IRVar _ -> true | _ -> false)
        | IRBinOp (_, (IRAdd | IRSub | IRMul), l, r, _) -> total stored l && total stored r
        | NanTested _ -> false   // it may stop
        | IRUnaryOp (_, x) -> total stored x
        | _ -> false
    if codeGen.FoldWrapper.IsSome || codeGen.FoldChunk.IsSome || codeGen.ShareDecl.IsSome || codeGen.MpiSlab || codeGen.HasReynolds
       || codeGen.OmpRequested || not (Map.isEmpty streamed) || ompTestModeEnabled () || not (Blade.OptimizeGates.columnFoldsEnabled ()) then None
    else
    match info.Arrays |> List.map plainRange, resolveCallable info.Kernel, codeGen.OutputType with
    | [ Some cols ], Some outer, ArrayElem outTy when outer.Params.Length = 1 && arrayRank outTy = 1 && codeGen.Bindings.Length = 1 ->
        (match outer.Body with
         | IRReduceCompute (IRApplyCombinator inner, foldKernel, seed) when inner.Arrays.Length = 1 && not inner.HasReynolds ->
             (match plainRange inner.Arrays.Head, resolveCallable inner.Kernel, resolveCallable foldKernel with
              | Some rows, Some cell, Some fold
                  when cell.Params.Length = 1 && not cell.IsOmpParallel && not fold.IsOmpParallel && fold.Params.Length = 2
                       && ((foldKernelBuiltinOp fold).IsSome || (foldKernelPick fold).IsSome) ->
                  let j, i = outer.Params.Head, cell.Params.Head
                  let names = withCaptureNames EnclosingNamesWin codeGen.Captures outerNames
                  let nameOf (id: IRId) = Map.tryFind id names
                  let storedArr (e: IRExpr) =
                      match e with
                      | IRVar (id, t) ->
                          (nameOf id).IsSome
                          && (match stripUnits t with
                              | ArrayElem at -> not at.IsVirtual && at.IndexTypes |> List.forall (fun ix -> ix.IxKind = IxKPlain && ix.Symmetry = SymNone && ix.Rank = 1)
                              | _ -> false)
                      | _ -> false
                  let isVar (id: IRId) (e: IRExpr) = match e with IRVar (v, _) -> v = id | _ -> false
                  let mutable strided = false
                  let mutable alongColumn = false
                  cell.Body |> iterIRExpr (fun e ->
                      match e with
                      | IRIndex (_, idx, _) when idx.Length >= 2 ->
                          let at id = idx |> List.tryFindIndexBack (isVar id)
                          (match at i.VarId, at j.VarId with
                           | Some a, Some b when a < b && b = idx.Length - 1 -> strided <- true
                           | Some a, _ when a = idx.Length - 1 -> alongColumn <- true
                           | _ -> ())
                      | _ -> ())
                  let seedOk = match seed with IRLit _ | IRUnaryOp (_, IRLit _) -> true | _ -> false
                  let scalarOut = (stripUnits outTy.ElemType).IsIRTScalar && stripUnits outTy.ElemType = stripUnits fold.RetType
                  if not (strided && not alongColumn && seedOk && scalarOut && rows >= 4L && cols >= 4L && total storedArr cell.Body) then None
                  else
                  let elemStr = elemTypeToCpp outTy.ElemType
                  let (wrapper, wname) = genCallableWrapper names "" fold
                  let cellAt (k: int) =
                      let map = names |> Map.add j.VarId "__cj" |> Map.add i.VarId $"__ci{k}"
                      let text = (genKernelExprWithReynolds cell.Body [] false false map map).CppExpr
                      hoistRowReads $"c{k}_" [ "__cj" ] (vectorsRead names cell.Body) [] text
                  let pass (n: int) =
                      let cells = [ 0 .. n - 1 ] |> List.map cellAt
                      [ for k in 0 .. n - 1 -> $"const int64_t __ci{k} = __ci + {k};" ]
                      @ (cells |> List.collect fst)
                      @ [ $"BLADE_FOLD_JOIN_SIMD({elemStr})"
                          "for (int64_t __cj = __cl; __cj < __ch; __cj++) {"
                          $"    {elemStr} __ca = __co[__cj];" ]
                      @ (cells |> List.map (fun (_, text) -> $"    __ca = {wname}(__ca, {text});"))
                      @ [ "    __co[__cj] = __ca;"
                          "}" ]
                  let pad k = List.map (fun l -> String.replicate k "    " + l)
                  (foldLanesUsedCell ()).Value <- true
                  recordCodegenDecision "column-fold" codeGen.OutputName Blade.Effects.Applied
                      [ $"{cols} columns of {rows} rows folded together, four rows a pass: each column's chain is the written one, bit for bit" ]
                  recordFoldForm codeGen.OutputName "column fold(4 rows a pass, bitwise)" "reduce over the columns of a map"
                  Some (
                      ([ "// column fold: the outputs take one step per row (each keeps its own ascending chain)"
                         "{" ]
                       @ pad 1 (
                           wrapper
                           @ [ $"{elemStr}* BLADE_RESTRICT __co = {codeGen.OutputName}.data;"
                               $"for (int64_t __cj = 0; __cj < {cols}; __cj++) __co[__cj] = {(exprToCppCore emptySubst names seed)};"
                               $"for (int64_t __cl = 0; __cl < {cols}; __cl += 2048) {{" ]
                           @ pad 1 (
                               [ $"const int64_t __ch = __cl + 2048 < {cols} ? __cl + 2048 : {cols};"
                                 "int64_t __ci = 0;"
                                 $"for (; __ci + 4 <= {rows}; __ci += 4) {{" ]
                               @ pad 1 (pass 4)
                               @ [ "}"
                                   $"for (; __ci < {rows}; __ci++) {{" ]
                               @ pad 1 (pass 1)
                               @ [ "}" ])
                           @ [ "}" ])
                       @ [ "}" ])
                      |> List.map (fun l -> ind indent + l))
              | _ -> None)
         | _ -> None)
    | _ -> None

/// L2 dispatch at the apply-combinator site. On a `LinAlgPatterns.(|BlasL2|_|)`
/// match AND the BLAS gate on (`shimEntryPoint`), emits ONE `blade_linalg::`
/// call in place of the whole per-row nest; a decline returns None and the
/// chain in `tryGenLinAlgNest` carries on.
///
/// CodeGen decides NOTHING about the shape: the pattern owns which nests are
/// gemv, this only turns the descriptor into text (resolving the vector
/// operand's name through the kernel body's map, computing extents the same
/// way the nest's own bounds are computed).
let internal tryGenGemvDispatch
        (streamed: Map<string, ProviderReadSpec>)
        (operandTypes: IRArrayType list)
        (codeGen: LoopNestCodeGen)
        (outerNames: Map<int, string>)
        (indent: int) : string list option =
    match (Map.count streamed, codeGen.OmpRequested, operandTypes, codeGen) with
    | Blade.LinAlgPatterns.BlasL2 call ->
        let entryOpt = Blade.LinAlgPatterns.shimEntryPoint Blade.LinAlgPatterns.HostBlas call
        Blade.LinAlgPatterns.recordRoute (decisionSpan ()) codeGen.OutputName call
            (entryOpt |> Option.map (fun e -> (Blade.LinAlgPatterns.HostBlas, e)))
        match entryOpt with
        | None -> None
        | Some entry ->
            // Name map: enclosing scope first, captures filling only ids it does
            // not know -- the same precedence rule genLoopNestStreamed and the
            // flat path use, so the vector resolves to the identifier the
            // kernel body would have rendered.
            let nameMap =
                withCaptureNames EnclosingNamesWin codeGen.Captures outerNames
            let resolve src =
                match src with
                | Blade.LinAlgPatterns.FromNestArray n
                | Blade.LinAlgPatterns.FromNestOutput n -> Some n
                | Blade.LinAlgPatterns.FromKernelRef (IRVar (id, _)) -> Map.tryFind id nameMap
                | Blade.LinAlgPatterns.FromKernelRef _ -> None
            let named =
                call.NestOperands |> List.map (fun (role, src) -> (role, resolve src))
            let pick role =
                named |> List.tryPick (fun (r, n) -> if r = role then n else None)
            match pick Blade.LinAlgPatterns.RoleA,
                  pick Blade.LinAlgPatterns.RoleB,
                  pick Blade.LinAlgPatterns.RoleC with
            | Some aName, Some xName, Some yName ->
                // m = the row loop's own bound (literal after shape
                // monomorphization, else the runtime extent read) -- byte-for-
                // byte what the nest would have emitted.
                let mExtent =
                    genLoopBoundExpr (compoundArrayNamesOf codeGen.Bindings)
                                     (List.head codeGen.Bindings)
                // n = A's TRAILING extent: the peel gives the row
                // `A.extents + 1`, and prodsum bounds itself by that row's
                // extents[0]. Rendered from the operand TYPE when literal,
                // matching how the nest renders its own bounds -- through the
                // shared rule, which is where this site's own copy of it went.
                let nExtent =
                    match operandTypes with
                    | [ aTy ] -> literalOrRuntimeExtentOfArray aTy aName 1
                    | _ -> $"{aName}.extents[1]"
                // Pool capacity for the shim's contiguity probe.
                // `blade_gemv` stages A through an `in_view`, exactly as the L3
                // adapters do, so it needs the same bound -- the pattern above
                // already proved A dense rank-2, and this states the cell count
                // through the one shared derivation rather than restating it.
                let aCells =
                    match operandTypes with
                    | [ aTy ] -> denseCellCountOfArray aTy aName
                    | _ -> "0"
                (linalgUsedCell ()).Value <- true
                // G265 (b): THE CO-ITERATION EXTENT GUARD of the per-row
                // prodsum (BL8011): the vector's extent against A's trailing
                // one, raised where the first row's prodsum would raise it (no
                // rows, no check). A STATIC pair (both the same literal) is
                // resolved at compile time: no code.
                let staticPair =
                    match operandTypes, call.NestOperands |> List.tryPick (fun (r, src) -> if r = Blade.LinAlgPatterns.RoleB then Some src else None) with
                    | [ aTy ], Some (Blade.LinAlgPatterns.FromKernelRef (IRVar (_, ArrayElem xAt))) ->
                        (match literalExtentOfArray aTy 1, literalExtentOfArray xAt 0 with
                         | Some n, Some m -> n = m
                         | _ -> false)
                    | _ -> false
                let xGuard =
                    if staticPair then ""
                    else $$"""if ((int64_t)({{mExtent}}) > 0 && (int64_t)({{xName}}.extents[0]) != (int64_t)({{aName}}.extents[1])) { blade_rt::panic("BL8011", "co-iteration extent mismatch", {{declPanicArgs ()}}); } """
                // BLOCK comment, not `//`: an inline-form materialization
                // space-joins its lines into a single-line IIFE, where a line
                // comment would swallow the rest of the statement.
                Some [ String.replicate indent "    "
                       + $"/* linalg dispatch: gemv y = {aName} * {xName} (per-row prodsum fiber) */ {xGuard}{entry}({mExtent}, {nExtent}, {tableOf aName}, {aCells}, {xName}.data, {yName}.data);" ]
            | _ -> None
    | _ -> None


/// L3 dispatch at the apply-combinator site: the comm-licensed
/// packed-covariance nest becomes ONE `blade_pgemm::?syrk_tri` call (the
/// packed-triangle register tile, per cell bitwise the serial prodsum
/// under -ffp-contract=off) when the literal extents clear `packedTriWorth`
/// and BLADE_SYRK_TILE is not off -- with the BLAS gate on or off
/// (`syrkTileEligibleShape`) -- else, with the gate on, ONE
/// `blade_gram_same_*` (`?syrk`) call; otherwise None and the ordinary nest.
///
/// The twin of `tryGenGemvDispatch` one level up, and it turns the SAME
/// descriptor kind into text -- `LinAlgPatterns.(|BlasL3|_|)` owns which nests
/// are syrk, this owns nothing but the spelling.
///
/// C NEEDS NO STAGING AND NO CAPACITY ARGUMENT. `blade_gram_same_*` writes
/// `Crows[i][jr]` with `jr < m - i`, which is Blade's packed upper-triangular
/// row footprint exactly, so the freshly-allocated output pool is handed over
/// as it stands (`blade_linalg.hpp` records the layout proof). Only A, which
/// the shim stages through an `in_view`, carries the pool capacity the
/// contiguity probe cannot derive from a row skeleton.
///
/// THE KERNEL'S SCALAR (`prodsum(x, y) / N`) is applied AFTER the call, over
/// the same `[i][jr]` footprint the shim just wrote -- not folded into syrk's
/// `alpha`. `alpha = 1/N` would round a reciprocal and then multiply; the nest
/// this replaces divides the finished sum, and dividing the finished triangle
/// reproduces that operation for operation.
let internal tryGenSyrkDispatch
        (streamed: Map<string, ProviderReadSpec>)
        (operandTypes: IRArrayType list)
        (codeGen: LoopNestCodeGen)
        (outerNames: Map<int, string>)
        (indent: int) : string list option =
    match (Map.count streamed, codeGen.OmpRequested, operandTypes, codeGen) with
    | Blade.LinAlgPatterns.BlasL3 call ->
        let libraryEntry = Blade.LinAlgPatterns.shimEntryPoint Blade.LinAlgPatterns.HostBlas call
        // BLAS-ON PRECEDENCE (bench gap G28; BLADE_BLAS_PREFER): at a shape
        // the packed tile takes anyway, `LinAlgPatterns.blasPreference` picks
        // the side -- the tile under `native` (the default), the library under
        // `library`. The literal extents are read the same way the arms below
        // read them (the outer level's bound; A's trailing extent from its
        // TYPE -- a literal needs no operand name). BlasL3 admits real
        // elements only, and the tile has both widths.
        let elemStr =
            match operandTypes with
            | aTy :: _ -> irTypeToCpp aTy.ElemType
            | [] -> "double"
        let rival = commNestRival elemStr
        let (eligibleShape, shapeTxt) =
            match libraryEntry, codeGen.Bindings, operandTypes with
            | Some _, b0 :: _, aTy :: _ ->
                let p = genLoopBoundExpr (compoundArrayNamesOf codeGen.Bindings) b0
                let k = literalOrRuntimeExtentOfArray aTy "" 1
                (syrkTileEligibleShape elemStr rival p k, $"P={p} K={k}")
            | _ -> (false, "")
        let pref = Blade.LinAlgPatterns.blasPreference ()
        let tilePreempts = eligibleShape && pref.Prefer = Blade.LinAlgPatterns.PreferNative
        let entryOpt = if tilePreempts then None else libraryEntry
        if tilePreempts then
            Blade.LinAlgPatterns.recordTilePreferred (decisionSpan ()) codeGen.OutputName call libraryEntry.Value shapeTxt pref
        elif eligibleShape then
            Blade.LinAlgPatterns.recordLibraryPreferred (decisionSpan ()) codeGen.OutputName call libraryEntry.Value shapeTxt pref
        else
            Blade.LinAlgPatterns.recordRoute (decisionSpan ()) codeGen.OutputName call
                (entryOpt |> Option.map (fun e -> (Blade.LinAlgPatterns.HostBlas, e)))
        // Gate on or off, the operands, extents and scale tail are derived the
        // same way; only the final call differs (the BLAS shim, or the
        // packed-triangle tile below).
        match () with
        | () ->
            let aName =
                call.NestOperands
                |> List.tryPick (fun (r, src) ->
                    match r, src with
                    | Blade.LinAlgPatterns.RoleA, Blade.LinAlgPatterns.FromNestArray n -> Some n
                    | _ -> None)
            let cName =
                call.NestOperands
                |> List.tryPick (fun (r, src) ->
                    match r, src with
                    | Blade.LinAlgPatterns.RoleC, Blade.LinAlgPatterns.FromNestOutput n -> Some n
                    | _ -> None)
            match aName, cName with
            | Some aName, Some cName ->
                // m = the outer level's own bound (literal after shape
                // monomorphization, else the runtime extent read) -- byte-for-
                // byte what the nest would have emitted. The inner level is the
                // triangle over the SAME m, which the pattern proved.
                let mExtent =
                    genLoopBoundExpr (compoundArrayNamesOf codeGen.Bindings)
                                     (List.head codeGen.Bindings)
                // n = A's TRAILING extent -- the contracted axis. Same rule as
                // gemv: rendered from the operand TYPE when literal.
                let nExtent =
                    match operandTypes with
                    | aTy :: _ -> literalOrRuntimeExtentOfArray aTy aName 1
                    | _ -> $"{aName}.extents[1]"
                let aCells =
                    match operandTypes with
                    | aTy :: _ -> denseCellCountOfArray aTy aName
                    | _ -> "0"
                // The scale, re-derived from the kernel body through the
                // pattern module's OWN peel so the two cannot disagree about
                // what a scaled contraction is.
                let nameMap =
                    withCaptureNames EnclosingNamesWin codeGen.Captures outerNames
                let renderScalar (e: IRExpr) : string option =
                    match e with
                    | IRVar (id, _) when not (Map.containsKey id nameMap) -> None
                    | _ ->
                        let r = genKernelExprWithReynolds e codeGen.KernelParams
                                                          false false nameMap Map.empty
                        Some r.CppExpr
                // Three answers, hence the nested option: `None` = DECLINE the
                // whole dispatch (a scale this site cannot spell), `Some None`
                // = no scale to apply, `Some (Some (kind, text))` = the scale:
                // kind 1 = divide, 2 = multiply (blade_tiles.h's
                // BLADE_TILE_SCALE_* codes), text = the scalar's C++.
                let scaleArgs : (int * string) option option =
                    match codeGen.KernelExpr with
                    | Blade.LinAlgPatterns.ProdSumScaled (_, None) -> Some None
                    | Blade.LinAlgPatterns.ProdSumScaled (_, Some sc) ->
                        let (kind, sExpr) =
                            match sc with
                            | Blade.LinAlgPatterns.ScaleDiv d -> (1, d)
                            | Blade.LinAlgPatterns.ScaleMul s -> (2, s)
                        match renderScalar sExpr with
                        | None -> None                       // unresolvable -> decline
                        | Some sTxt -> Some (Some (kind, sTxt))
                    | _ -> None
                match scaleArgs with
                | None -> None
                | Some scale ->
                // The BLAS route's scaling pass (the shim has no tail): the
                // kernel's own scalar over the same packed triangle, after.
                let tail =
                    scale |> Option.map (fun (kind, sTxt) ->
                        let opStr = if kind = 1 then "/=" else "*="
                        String.replicate indent "    "
                        + $"/* ... then the kernel's own scalar, over the same packed triangle */ for (size_t __sy_i = 0; __sy_i < {mExtent}; __sy_i++) for (size_t __sy_j = 0; __sy_j < {mExtent} - __sy_i; __sy_j++) {cName}[__sy_i][__sy_j] {opStr} ({sTxt});")
                match entryOpt with
                | Some entry ->
                    (linalgUsedCell ()).Value <- true
                    // The shim's REPACK (dense staging -> packed triangle,
                    // blade_linalg.hpp blade_repack_upper) runs inside an
                    // OpenMP team exactly when the source licensed the nest
                    // (`omp` on the kernel) AND this build emits thread-level
                    // OpenMP -- the same rule the packed tile driver follows.
                    // The syrk itself is the library's (its own threads); the
                    // census line names the repack as this site's construct.
                    // Bench gap G28: the serial staging + repack was the whole
                    // 18-21% loss under 8 library threads.
                    let threadedArg =
                        if codeGen.OmpRequested && ompThreadEmissionEnabled () then "true" else "false"
                    let ompCensus =
                        if not codeGen.OmpRequested then ""
                        elif ompThreadEmissionEnabled () then
                            recordOmpConstruct cName "omp parallel for inside the BLAS shim's repack"
                                "blade_repack_upper: the dense staging's upper triangle copied into the packed rows, rows split across the team (the syrk itself runs on the library's threads)"
                            ""
                        else $"/* {(ompSuppressedPhrase (ompThreadsSuppressedReason ()))} */ "
                    // BLOCK comment, not `//`: an inline-form materialization
                    // space-joins its lines into a single-line IIFE, where a
                    // line comment would swallow the rest of the statement.
                    Some ([ String.replicate indent "    "
                            + ompCensus
                            + $"/* linalg dispatch: syrk C = A * A^T (packed upper, from comm nest) */ {entry}({mExtent}, {nExtent}, {tableOf aName}, {aCells}, {cName}.data, {threadedArg});" ]
                          @ Option.toList tail)
                | None ->
                // BLAS GATE OFF, OR ON WITH THE TILE PREFERRED (`tilePreempts`
                // above): the packed-triangle SYRK tile
                // (blade_packed_gemm.hpp ?syrk_tri over blade_tiles.h's
                // core), or -- below the crossover, on non-literal extents, or
                // under BLADE_SYRK_TILE=0 -- the ordinary nest (None).
                //
                // NO LICENCE NEEDED, so this arm is the same in the default and
                // the BLADE_FP_REPRO=1 build: every cell is still ONE chain,
                // +0.0 then `acc += X[i][s] * X[j][s]` for s ascending, the
                // serial prodsum's operation sequence. K blocks store and
                // reload the exact partial; the tile is vector extensions, so
                // contraction follows -ffp-contract as the scalar loop's does.
                // Bitwise the serial prodsum under =off (the differential
                // gates' mode), the one-fma-per-step chain under =fast --
                // cpp/syrk_tile_tests.cpp (`blade test syrk-tile`). The
                // default build's per-cell dot was a REASSOCIATED simd
                // reduction, so the tile changes the default's bits by ulps
                // (toward the serial chain) and the repro build's not at all
                // under =off.
                //
                // The kernel's scalar tail, if any, is the SAME operation the
                // BLAS route's post-pass applies (divide the finished sum) --
                // applied by the LAST K block's tile as it stores, so the
                // triangle is written once and never re-read for it.
                let lit (s: string) = match System.Int64.TryParse s with | true, v -> Some v | _ -> None
                let declineTile (why: string) (shape: string) =
                    recordCodegenDecision "microkernel" cName
                        (Blade.Effects.Declined why) [ "packed syrk tile"; shape ]
                    None
                if not (syrkTileEnabled ()) then
                    declineTile "BLADE_SYRK_TILE=0/off: the plain per-cell nest (A/B knob)" ""
                elif tileMustRound () then declineTile tileMustRoundText ""
                else
                match lit mExtent, lit nExtent with
                | Some p, Some k when packedTriWorth elemStr (rival k) p k ->
                    (packedGemmUsedCell ()).Value <- true
                    let kc = syrkTileKc k
                    let g = syrkRowGroup ()
                    let edge = triTileEdge ()
                    let entry = $"{(packedTileLetter elemStr)}syrk_tri"
                    // Threads only where the source licenses them (`omp` on
                    // the kernel) AND the build emits thread-level OpenMP;
                    // cells are split across the team, sums never are. The
                    // omp census: the team is the DRIVER's (row groups under
                    // schedule(dynamic)), recorded as applied; a licence the
                    // build knob suppresses gets the one census phrase.
                    let threadedArg =
                        if codeGen.OmpRequested && ompThreadEmissionEnabled () then "true" else "false"
                    let census =
                        if not codeGen.OmpRequested then ""
                        elif ompThreadEmissionEnabled () then
                            recordOmpConstruct cName "omp parallel num_threads(T) inside the tile driver"
                                (entry + " row groups: work units under schedule(dynamic), cells split across the team, sums never")
                            ""
                        else $"/* {(ompSuppressedPhrase (ompThreadsSuppressedReason ()))} */ "
                    let (sk, scTxt, scaleNote) =
                        match scale with
                        | None -> (0, "0.0", "")
                        | Some (1, t) -> (1, t, ", then / d per cell (fused into the last block's store)")
                        | Some (_, t) -> (2, t, ", then * s per cell (fused into the last block's store)")
                    recordCodegenDecision "microkernel" cName Blade.Effects.Applied
                        [ $"packed syrk tile (blade_pgemm::{entry}, {(registerTileText elemStr)}, over the packed triangle)"
                          $"P={p} K={k} KC={kc} G={g}" ]
                    recordFoldForm cName $"syrk tile, KC={kc}, row groups of {g}{triEdgeNote edge}{scaleNote}"
                        "same-array comm row contraction (one ascending chain per cell; no reorder licence used)"
                    Some [ String.replicate indent "    "
                           + census
                           + $"/* comm nest: packed-triangle syrk tile (blade_packed_gemm.hpp {entry}, KC={kc}), row groups of {g}, per cell the serial prodsum */ blade_pgemm::{entry}((size_t)({mExtent}), (size_t)({nExtent}), {tableOf aName}, {cName}.data, 0, {threadedArg}, (size_t){syrkTileKcMax}, {sk}, ({elemStr})({scTxt}), (size_t){g}, {edge});" ]
                | Some p, Some k ->
                    declineTile "below the syrk-tile crossover (packedTriWorth): the per-cell nest wins" $"P={p} K={k}"
                | _ ->
                    declineTile "non-literal extents: the per-cell nest" "non-literal extents"
            | _ -> None
    | _ -> None


/// The antisym pair and the rank-3 simplex (`LinAlgPatterns.(|RowContraction|_|)`):
/// the comm / anticomm nest becomes ONE call of Blade's own packed tile
/// (`blade_pgemm::dantisym_tri` -- review item M7 -- or `blade_pgemm::dsym3_tri`
/// -- M8; cores in blade_tiles.h) when the literal extents clear
/// `packedAntiWorth` / `packedSym3Worth` and the knob (BLADE_ANTISYM_TILE /
/// BLADE_SIMPLEX_TILE) is not off; otherwise None and the ordinary nest.
///
/// NO LICENCE NEEDED, so this arm is the same in the default and the
/// BLADE_FP_REPRO=1 build, and the BLAS gate does not enter: every cell keeps
/// its operation sequence (antisym: two ascending chains -- P in factor order
/// X(i) * Y(j), Q in X(j) * Y(i) -- then ONE subtraction; simplex: one
/// ascending chain of `(a*b)*c` terms with the first product formed once per
/// (i, j) prefix, the W panel), then the kernel's own scalar ONCE on the
/// finished value. Bitwise the serial per-cell form under -ffp-contract=off
/// (the differential gates' mode), the one-fma-per-step chain under =fast --
/// cpp/row_contraction_tile_tests.cpp (`blade test row-tile`). The default
/// build's per-cell dots were REASSOCIATED simd reductions, so the tiles move
/// the default's bits by ulps (toward the serial chain) and the repro build's
/// not at all under =off.
let internal tryGenRowContractionTile
        (streamed: Map<string, ProviderReadSpec>)
        (operandTypes: IRArrayType list)
        (codeGen: LoopNestCodeGen)
        (outerNames: Map<int, string>)
        (indent: int) : string list option =
    match (Map.count streamed, operandTypes, codeGen) with
    | Blade.LinAlgPatterns.RowContraction rc ->
        let aName = rc.ArrayName
        let cName = rc.OutputName
        let aTy = List.head operandTypes
        let mExtent =
            genLoopBoundExpr (compoundArrayNamesOf codeGen.Bindings) (List.head codeGen.Bindings)
        let (tileName, sampleDim) =
            match rc.Shape with
            | Blade.LinAlgPatterns.AntiPair _ -> ("antisym tile", 2)
            | Blade.LinAlgPatterns.Sym3 -> ("simplex tile", 1)
        let nExtent = literalOrRuntimeExtentOfArray aTy aName sampleDim
        let declineTile (why: string) (shape: string) =
            recordCodegenDecision "microkernel" cName (Blade.Effects.Declined why) [ tileName; shape ]
            None
        let nameMap = withCaptureNames EnclosingNamesWin codeGen.Captures outerNames
        let renderScalar (e: IRExpr) : string option =
            match e with
            | IRVar (id, _) | IRUnaryOp (_, IRVar (id, _)) when not (Map.containsKey id nameMap) -> None
            | _ ->
                let r = genKernelExprWithReynolds e codeGen.KernelParams false false nameMap Map.empty
                Some r.CppExpr
        // (kind, scalar text): 0 none, 1 divide, 2 multiply -- the header's
        // BLADE_TILE_SCALE_* codes. None = a scale this site cannot spell.
        let scaleArgs : (int * string) option =
            match rc.Scale with
            | None -> Some (0, "0.0")
            | Some (Blade.LinAlgPatterns.ScaleDiv d) -> renderScalar d |> Option.map (fun t -> (1, t))
            | Some (Blade.LinAlgPatterns.ScaleMul s) -> renderScalar s |> Option.map (fun t -> (2, t))
        let lit (s: string) = match System.Int64.TryParse s with | true, v -> Some v | _ -> None
        let threaded = codeGen.OmpRequested && ompThreadEmissionEnabled ()
        let threadedArg = if threaded then "true" else "false"
        // The omp census: a licensed kernel's team is the DRIVER's (row panels
        // / i sub-simplices under schedule(dynamic); cells split across the
        // team, sums never), recorded as applied; a licence the build knob
        // suppresses gets the one census phrase, as a block comment (the
        // call may be space-joined into an inline IIFE).
        let ompCensus (driver: string) : string =
            if not codeGen.OmpRequested then ""
            elif ompThreadEmissionEnabled () then
                recordOmpConstruct cName "omp parallel num_threads(T) inside the tile driver"
                    $"{driver}: work units under schedule(dynamic), cells split across the team, sums never"
                ""
            else $"/* {(ompSuppressedPhrase (ompThreadsSuppressedReason ()))} */ "
        let scaleNote (sk: int) =
            match sk with
            | 1 -> ", then / d per cell (fused into the last block's store)"
            | 2 -> ", then * s per cell (fused into the last block's store)"
            | _ -> ""
        match scaleArgs with
        | None -> declineTile "the kernel's scale is not renderable at this site" ""
        | Some (sk, scTxt) ->
        match rc.Shape with
        | Blade.LinAlgPatterns.AntiPair (cx, cy) ->
            match antisymTileSchedule () with
            | AntiOff ->
                declineTile "BLADE_ANTISYM_TILE=0/off: the plain per-cell nest (A/B knob)" ""
            | _ when tileMustRound () -> declineTile tileMustRoundText ""
            | sched ->
            // The component subscripts must be PROVEN in range on the literal
            // component extent: the driver reads Z[i][cx] / Z[i][cy] with no
            // check, where the nest would have kept its BL8006 guard.
            let compsOk =
                match lit (literalOrRuntimeExtentOfArray aTy aName 1) with
                | Some c -> cx < c && cy < c
                | None -> false
            if not compsOk then
                declineTile "component subscripts not proven inside the literal component extent" $"components=({cx},{cy})"
            else
            match lit mExtent, lit nExtent with
            | Some p, Some n when packedAntiWorth p n ->
                (packedGemmUsedCell ()).Value <- true
                // The BLOCKED schedule is the C++ lane's default. The two whole-chain
                // visits stay for A/B: the paired one under BLADE_ANTISYM_TILE=4x4,
                // the sequential one when BLADE_TILE_TUNE sets anti_g or anti_kc.
                let kcMax = antisymKcMax ()
                let blocked = sched <> AntiPaired4x4 && kcMax = 0L && tileTune "anti_g" -1L < 0L
                let (variant, form) =
                    if blocked then (2, "blocked")
                    elif sched = AntiPaired4x4 then (1, "paired 4x4 (P and Q in one pass)")
                    else (0, "sequential (P pass, spill, Q pass)")
                let chainNote =
                    if blocked then "96 rows x 240 columns x 256 samples at a time: the P chains, then the Q chains, their exact partials in a local buffer"
                    elif kcMax = 0L || kcMax >= n then "whole chain per tile"
                    else $"whole chain per tile in sample blocks of <= {kcMax}"
                // Row-panel groups of the whole-chain visits (`antisymRowGroup`): the
                // visiting order only, never a bit.
                let (g, groupNote) = if blocked then (1L, "") else antisymRowGroup p n (variant = 1) threaded
                let groups = if blocked then "" else $", row groups of {g}"
                recordCodegenDecision "microkernel" cName Blade.Effects.Applied
                    [ $"antisym tile (blade_pgemm::dantisym_tri, {form}, strict packed triangle)"
                      $"P={p} N={n} components=({cx},{cy})" + (if blocked then "" else $" KC={kcMax} G={g}") ]
                recordFoldForm cName ($"antisym tile {form}, {chainNote}" + (if blocked then "" else ", " + groupNote) + scaleNote sk)
                    "same-array anticomm row-contraction pair (two ascending chains per cell, one subtraction; no reorder licence used)"
                Some [ String.replicate indent "    "
                       + ompCensus (if blocked then "dantisym_tri row blocks" else "dantisym_tri row groups")
                       + $"/* anticomm nest: antisym pair tile (blade_packed_gemm.hpp dantisym_tri, {form}){groups}, per cell the serial prodsum - prodsum */ blade_pgemm::dantisym_tri((size_t)({mExtent}), (size_t)({nExtent}), {tableOf aName}, (size_t){cx}, (size_t){cy}, nested_array_utilities::pool_base({cName}.data), {sk}, (double)({scTxt}), {threadedArg}, {variant}, 0, (size_t){kcMax}, (size_t){g});" ]
            | Some p, Some n ->
                declineTile "below the antisym-tile crossover (p >= 24, n >= 8): the per-cell nest wins" $"P={p} N={n}"
            | _ -> declineTile "non-literal extents: the per-cell nest" "non-literal extents"
        | Blade.LinAlgPatterns.Sym3 ->
            if not (simplexTileEnabled ()) then
                declineTile "BLADE_SIMPLEX_TILE=0/off: the plain per-cell nest (A/B knob)" ""
            elif tileMustRound () then declineTile tileMustRoundText ""
            else
            match lit mExtent, lit nExtent with
            | Some p, Some n when packedSym3Worth p n ->
                (packedGemmUsedCell ()).Value <- true
                let kc = syrkTileKc n
                let edge = triTileEdge ()
                recordCodegenDecision "microkernel" cName Blade.Effects.Applied
                    [ "simplex tile (blade_pgemm::dsym3_tri, W = X(i) * X(j) panel x 6x8 register tile (8x24 with AVX-512) over k, packed SymIdx<3> pool)"
                      $"P={p} N={n} KC={kc}" ]
                recordFoldForm cName $"simplex tile with W panel, KC={kc}{triEdgeNote edge}{scaleNote sk}"
                    "same-array 3-way comm row contraction (one ascending (a*b)*c chain per cell; no reorder licence used)"
                Some [ String.replicate indent "    "
                       + ompCensus "dsym3_tri i sub-simplices"
                       + $"/* comm nest: rank-3 simplex tile (blade_packed_gemm.hpp dsym3_tri, W panel, KC={kc}), per cell the serial prodsum */ blade_pgemm::dsym3_tri((size_t)({mExtent}), (size_t)({nExtent}), {tableOf aName}, nested_array_utilities::pool_base({cName}.data), {sk}, (double)({scTxt}), {threadedArg}, (size_t){syrkTileKcMax}, {edge});" ]
            | Some p, Some n ->
                declineTile "below the simplex-tile crossover (p >= 24, n >= 4): the per-cell nest wins" $"P={p} N={n}"
            | _ -> declineTile "non-literal extents: the per-cell nest" "non-literal extents"
    | _ -> None


/// A two-operand contraction over literal extents (`LinAlgPatterns.classifyContraction`):
/// ONE call of `blade_pgemm::contract`, the register tile of `matmul`, in place of
/// the nest. This is what a matrix product, a batched one or a mode product is when
/// it is written as a map.
///
/// The roles come from the subscripts. The operand that has the innermost output
/// axis is vectorized over it (and over the axes before it that lie next to each
/// other in that operand and in the output: `col`); the other operand is broadcast,
/// and the output axes that only it has are the tile's rows; what is left, axes both
/// have or axes `col` could not take, is a batch of products.
///
/// NO LICENCE NEEDED: a cell is one ascending chain from its seed, the written
/// order. The default build's per-cell folds were reassociated ones, so its last
/// bits move toward the repro build's.
let internal tryGenContraction
        (streamed: Map<string, ProviderReadSpec>)
        (operandTypes: IRArrayType list)
        (codeGen: LoopNestCodeGen)
        (kernelBody: IRExpr)
        (outerNames: Map<int, string>)
        (indent: int) : string list option =
    let decline (why: string) (evidence: string list) =
        recordCodegenDecision "contraction" codeGen.OutputName (Blade.Effects.Declined why) evidence
        None
    match Blade.LinAlgPatterns.classifyContraction (Map.count streamed) operandTypes codeGen kernelBody with
    | Error None -> None
    | Error (Some why) -> decline (why + ": the loop nest") []
    | Ok c ->
    let nameMap = withCaptureNames EnclosingNamesWin codeGen.Captures outerNames
    let resolve (o: Blade.LinAlgPatterns.ContractionOperand) =
        match o.Source with
        | Blade.LinAlgPatterns.FromNestArray n -> Some n
        | Blade.LinAlgPatterns.FromKernelRef (IRVar (id, _)) when not (isDeferredCaptureMarker id) -> Map.tryFind id nameMap
        | _ -> None
    let scaleArgs =
        let render (e: IRExpr) =
            match e with
            | IRVar (id, _) | IRUnaryOp (_, IRVar (id, _)) when not (Map.containsKey id nameMap) -> None
            | _ -> Some (genKernelExprWithReynolds e codeGen.KernelParams false false nameMap Map.empty).CppExpr
        match c.Scale with
        | None -> Some (0, "0.0")
        | Some (Blade.LinAlgPatterns.ScaleDiv d) -> render d |> Option.map (fun t -> (1, t))
        | Some (Blade.LinAlgPatterns.ScaleMul s) -> render s |> Option.map (fun t -> (2, t))
    if c.PackedMatvec then
        let n = c.Terms
        let elem = if c.Precision = Blade.LinAlgPatterns.PrecS then "float" else "double"
        let shape = $"N={n}"
        if not (gemmTileEnabled ()) then decline "BLADE_GEMM_TILE=0/off: the loop nest (A/B knob)" [ shape ]
        elif Blade.LinAlgPatterns.reproScopeActive () then decline "inside a `where repro` body every row is the written chain with separate rounding: the loop nest" [ shape ]
        elif n < 8L then decline "a packed matrix of fewer than 8 rows: the loop nest" [ shape ]
        elif codeGen.OmpRequested && ompThreadEmissionEnabled () then decline "the packed matrix-vector product is serial and this map asks for threads: the loop nest" [ shape ]
        else
        match resolve c.Left, resolve c.Right, scaleArgs with
        | Some sName, Some vName, Some (sk, scTxt) ->
            (orbitScatterUsedCell ()).Value <- true
            // Under the default licence each row's own part is a lane sum; without it
            // every row is the written chain.
            let lanes = fpReassocEnabled ()
            let laneArg = if lanes then "true" else "false"
            let pool m = $"nested_array_utilities::pool_base({m}.data)"
            recordCodegenDecision "contraction" c.OutputName Blade.Effects.Applied
                [ $"packed symmetric matrix `{sName}` times the vector `{vName}`: one pass over the stored triangle, each cell read once and used for its row and its column"
                  shape ]
            recordFoldForm c.OutputName (if lanes then "packed matvec, column terms in row order, then the row's own terms in lanes" else "packed matvec, one ascending chain per row")
                (if lanes then "a licensed sum" else "no reorder licence used")
            let seed = if c.SeedZero then "0.0" else "-0.0"
            Some [ String.replicate indent "    "
                   + (if codeGen.OmpRequested then $"/* {(ompSuppressedPhrase (ompThreadsSuppressedReason ()))} */ " else "")
                   + $"/* contraction: packed symmetric matrix times vector */ blade_scatter::spmv<{laneArg}>({(pool sName)}, (size_t){n}, {(pool vName)}, {(pool c.OutputName)}, ({elem})({seed}), {sk}, ({elem})({scTxt}));" ]
        | _ -> decline "an operand or the factor behind the sum has no name at this site: the loop nest" [ shape ]
    else
    let last = c.Levels.Length - 1
    let has (o: Blade.LinAlgPatterns.ContractionOperand) k = List.contains (Blade.LinAlgPatterns.OutLevel k) o.Subs
    match has c.Left last, has c.Right last with
    | true, true -> decline "both operands have the innermost output axis: the loop nest runs along it" []
    | inLeft, _ ->
    let (v, u) = if inLeft then (c.Left, c.Right) else (c.Right, c.Left)
    /// The stride, in cells, of the axis at position q.
    let strideAt (exts: int64 list) q = exts |> List.skip (q + 1) |> List.fold (*) 1L
    let strideOf (o: Blade.LinAlgPatterns.ContractionOperand) (s: Blade.LinAlgPatterns.ContractionSub) =
        o.Subs |> List.tryFindIndex ((=) s) |> Option.map (strideAt o.Extents) |> Option.defaultValue 0L
    let transV = List.last v.Subs = Blade.LinAlgPatterns.Summed
    if not transV && List.last v.Subs <> Blade.LinAlgPatterns.OutLevel last then
        decline "neither the innermost output axis nor the summed one is the last axis of the operand that has them: the loop nest" []
    else
    let rec firstCol k =
        if transV || k = 0 || has u (k - 1) then k
        else
            match v.Subs |> List.tryFindIndex ((=) (Blade.LinAlgPatterns.OutLevel k)) with
            | Some q when q > 0 && v.Subs[q - 1] = Blade.LinAlgPatterns.OutLevel (k - 1) -> firstCol (k - 1)
            | _ -> k
    let col = firstCol last
    let (rows, batch) = [ 0 .. col - 1 ] |> List.partition (fun k -> has u k && not (has v k))
    let product ks = ks |> List.fold (fun acc k -> acc * c.Levels[k]) 1L
    let (m, n, batches) = (product rows, product [ col .. last ], product batch)
    let elem = if c.Precision = Blade.LinAlgPatterns.PrecS then "float" else "double"
    let shape = $"M={m} K={c.Terms} N={n}" + (if batches = 1L then "" else $" batches={batches}")
    if rows.IsEmpty then decline "one operand is a vector: a matrix-vector product, the loop nest" [ shape ]
    elif not (gemmTileEnabled ()) then decline "BLADE_GEMM_TILE=0/off: the loop nest (A/B knob)" [ shape ]
    elif not (contractionWorth elem transV m c.Terms n) then decline "below the crossover (contractionWorth): the loop nest" [ shape ]
    else
    match resolve u, resolve v, scaleArgs with
    | Some uName, Some vName, Some (sk, scTxt) ->
        (packedGemmUsedCell ()).Value <- true
        let axes ks =
            match ks with
            | [] -> "{{1, 0, 0, 0}}"
            | _ ->
                ks |> List.map (fun k ->
                    let s = Blade.LinAlgPatterns.OutLevel k
                    $"{{{c.Levels[k]}, {strideOf u s}, {strideOf v s}, {strideAt c.Levels k}}}")
                |> String.concat ", " |> fun t -> "{" + t + "}"
        let kv = if transV then strideOf v (Blade.LinAlgPatterns.OutLevel last) else strideOf v Blade.LinAlgPatterns.Summed
        let threaded = codeGen.OmpRequested && ompThreadEmissionEnabled ()
        let census =
            if not codeGen.OmpRequested then ""
            elif threaded then
                recordOmpConstruct c.OutputName "omp parallel num_threads(T) inside the tile driver"
                    "contraction: batches, or row panels of one product, split across the team; sums never"
                ""
            else $"/* {(ompSuppressedPhrase (ompThreadsSuppressedReason ()))} */ "
        recordCodegenDecision "contraction" c.OutputName Blade.Effects.Applied
            [ $"sum of products of two dense operands on the register tile ({(registerTileText elem)}): `{uName}` broadcast, `{vName}` along the innermost axis"
              shape ]
        let b (x: bool) = if x then "true" else "false"
        let pool n = $"nested_array_utilities::pool_base({n}.data)"
        recordFoldForm c.OutputName "contraction tile" "one ascending chain per cell; no reorder licence used"
        Some [ String.replicate indent "    " + census
               + $"/* contraction ({shape}): per cell the ascending sum */ blade_pgemm::contract<{m}, {c.Terms}, {n}, {b transV}, {b (not c.SeedZero)}, {b (tileMustRound ())}, {elem}>("
               + $"{(pool uName)}, {(pool vName)}, {(pool c.OutputName)}, {strideOf u Blade.LinAlgPatterns.Summed}, {kv}, {axes rows}, {axes batch}, {sk}, ({elem})({scTxt}), {b threaded});" ]
    | _ -> decline "an operand or the factor behind the sum has no name at this site: the loop nest" [ shape ]


/// The linear-algebra dispatch chain at the apply-combinator site: each
/// recognised NEST shape in turn, falling through to the flat elementwise path
/// (`tryGenFlatElementwiseNest`) and then `genLoopNestStreamed`, unchanged --
/// the ordinary emitted nest the interpreter differential already covers.
///
/// Order is not load-bearing: the shapes are disjoint by depth (gemv is a
/// depth-1 nest over a rank-2 operand, syrk a depth-2 triangular nest over
/// two slots naming one array), so at most one can match.
///
/// Stands down in test mode for the same reason the flat path does: omp-
/// coverage instrumentation needs an innermost body to mark, which a
/// dispatched call has none of.
let tryGenLinAlgNest
        (streamed: Map<string, ProviderReadSpec>)
        (operandTypes: IRArrayType list)
        (codeGen: LoopNestCodeGen)
        (kernelBody: IRExpr)
        (outerNames: Map<int, string>)
        (indent: int) : string list option =
    if ompTestModeEnabled () then None
    else
    match tryGenGemvDispatch streamed operandTypes codeGen outerNames indent with
    | Some lines -> Some lines
    | None ->
    match tryGenSyrkDispatch streamed operandTypes codeGen outerNames indent with
    | Some lines -> Some lines
    | None ->
    match tryGenRowContractionTile streamed operandTypes codeGen outerNames indent with
    | Some lines -> Some lines
    | None -> tryGenContraction streamed operandTypes codeGen kernelBody outerNames indent


// Symmetry Vector Generation


// Array Allocation Generation


// C++ runtime headers
//
// The Blade C++ runtime lives in cpp/*.hpp at the source root and is read
// from disk at codegen time, not embedded in the F# binary as string
// literals. Blade.fsproj copies the cpp/ directory into the build output
// via <CopyToOutputDirectory>, so AppContext.BaseDirectory + "cpp" resolves
// to the correct location regardless of where dotnet run is invoked from.
//
// The generated C++ test output picks up the headers when Main.fs writes
// them into each test's output directory alongside the .cpp file (the
// existing pattern; see Main.fs's writes of headerFile / arrayTypesHeaderFile).
// g++ then resolves `#include "nested_array_utilities.hpp"` relative to
// the .cpp file's directory -- no -I flag needed, no build-output paths
// leaked into the C++ compile line.

/// Resolve the path of a runtime header file shipped in the cpp/ directory
/// next to the compiler binary. Used by readCppRuntimeHeader (and through it
/// deployRuntimeHeaders); centralized here so the AppContext.BaseDirectory
/// and "cpp" subpath assumptions live in one place.
let internal cppRuntimeHeaderPath (filename: string) : string =
    System.IO.Path.Combine(System.AppContext.BaseDirectory, "cpp", filename)

/// Memo for `readCppRuntimeHeader`. The cpp/ headers are static files shipped
/// beside the binary: within one process their contents cannot change, so each
/// is read from disk at most once however many programs get compiled (the test
/// harness compiles ~1500 of them, each deploying the same 13 headers,
/// ~264 KB in total). Concurrent because the harness generates in parallel.
let internal cppRuntimeHeaderCache =
    System.Collections.Concurrent.ConcurrentDictionary<string, string>()

/// Read a Blade C++ runtime header from disk (memoized). Fails loudly if the
/// build hasn't copied cpp/ into the output directory -- this is a
/// configuration error rather than a compiler bug, so the message points at
/// .fsproj. Deliberately a FUNCTION over a lazily-populated table rather than
/// an eagerly-built map, so the not-found diagnostic still fires at the first
/// *use* of a missing header and never for headers nobody asked for.
let internal readCppRuntimeHeader (filename: string) : string =
    match cppRuntimeHeaderCache.TryGetValue filename with
    | true, cached -> cached
    | _ ->
        let path = cppRuntimeHeaderPath filename
        if not (System.IO.File.Exists path) then
            raise (Blade.Diagnostics.BladeDiagnosticException (Blade.Diagnostics.Codes.backendLimit Blade.Ast.noSpan (sprintf
                "C++ runtime header not found at: %s\n\
                 The build should copy cpp/%s into the output directory.\n\
                 Check that Blade.fsproj contains a <None Include=\"cpp/%s\">\n\
                 item with <CopyToOutputDirectory>PreserveNewest</CopyToOutputDirectory>."
                path filename filename)))
        let text = System.IO.File.ReadAllText path
        cppRuntimeHeaderCache[filename] <- text
        text

/// The C++ runtime header set. SINGLE SOURCE OF TRUTH: a header newly
/// depended on by the runtime is added here once (and to Blade.fsproj's copy
/// set), after which it reaches every emit site via deployRuntimeHeaders.
/// Exposed as names so callers that clean up after a compile (Cli.fs) know
/// exactly which files were deployed.
let runtimeHeaderNames : string list =
    [ // BLADE_RESTRICT / BLADE_IVDEP: the portable spellings of the annotations
      // codegen emits. Bare `__restrict__` / `#pragma GCC ivdep` are rejected by
      // cl.exe, which the Windows CUDA path drives through nvcc for the HOST
      // half. Pulled in by nested_array_utilities.hpp and blade_linalg_views.hpp
      // rather than by a generated `#include`, but it must still be DEPLOYED
      // beside them.
      "blade_portability.hpp"
      "nested_array_utilities.hpp"
      "nested_array_types.hpp"
      "index_types.h"
      // Host combinadic linearize/unlinearize -- included only by MPI-mode
      // programs (genMpiNestSimplicial), but deployed unconditionally so the
      // deploy/cleanup bookkeeping stays uniform.
      "linearized_storage.hpp"
      // OrbIdx (iterated-wreath) storage: orb_cell_count / the segment-peeled
      // orb_visit nest / orb_canon / orb_rank / orb_unrank. Included only by
      // programs that deduce a wreath class (genWreathApply), but deployed
      // unconditionally so the deploy/cleanup bookkeeping stays uniform.
      "orbit_wreath_utilities.hpp"
      // `rand` module runtime (blade_rand::uniform/normal). Deployed
      // unconditionally (header-only, cheap); referenced by every program's
      // include list.
      "rand_runtime.hpp"
      // Runtime error support: blade_rt shadow call stack + panic() and the
      // BLADE_FRAME macro. Header-only, host-only (device passes see
      // no-op stubs); deployed unconditionally and included by every program.
      "blade_runtime.hpp"
      // The display print form's float spelling (P3-26): included by
      // blade_runtime.hpp, and by the LLVM shim (EmitLlvm.shimIncludedHeaders).
      "blade_shortest.h"
      // The first-occurrence key index (blade_rt::first_index): unique,
      // intersect, union, group_keys, SparseIdx key sets. Included by
      // blade_runtime.hpp and index_types.h.
      "blade_first_index.hpp"
      // Explicit private-spool artifacts include this protocol header. Keep
      // deployment/cache/cleanup on the shared registry like other runtimes;
      // deploying its bytes alone grants no disk or compiler admission.
      "blade_private_spool.hpp"
      // The external stable sort (ST14): included only by a grant-bound sort site.
      "blade_external_sort.hpp"
      // The run record (BLADE_RUN_RECORD): the baked input manifest paired
      // at exit with what the run observed and how it ended. Header-only,
      // host-only; deployed unconditionally and included by every program.
      "blade_run_record.hpp"
      // Revision reuse (docs/plans/structural/04): the local tile store's
      // probe/load/store. INCLUDED only by a program with a tiled binding
      // (tilesUsedCell); deployed unconditionally like the rest.
      "blade_tilecache.hpp"
      // The native (BLAS-off) matmul kernel, packed: blade_pgemm::dgemm_nn.
      // INCLUDED only by a program whose matmul arm called it
      // (packedGemmUsedCell); deployed unconditionally like the rest.
      "blade_packed_gemm.hpp"
      // The pure C99/C++ arithmetic core of the packed-triangle tiles
      // (blade_tri_tile_*), included by blade_packed_gemm.hpp -- so deployed
      // beside it, and hashed into the exe cache key with every other name in
      // this list.
      "blade_tiles.h"
      "blade_tile_core.h"
      // Licensed front-ring pipeline, C++ only; included only for a band plan.
      "blade_band_pipeline.hpp"
      // A library build (`blade build-lib`): the failure channel and allocation
      // ledger, included first, and the entry-point helpers, included last.
      // INCLUDED only by a library; deployed unconditionally like the rest.
      "blade_library.hpp"
      "blade_library_entry.hpp"
      // The explicit K-lane vector fold forms (blade_fold::dot / sq / dot3 /
      // sum, review items M9 / M14) and the Path B chunk partition
      // (blade_fold::chunk_lo). INCLUDED only by a program with a licensed
      // dot-class fold (foldLanesUsedCell); deployed unconditionally like the
      // rest.
      "blade_fold_lanes.hpp"
      // The maximum and minimum folds and the search for their place, which
      // blade_fold_lanes.hpp includes and the LLVM lane's tile object compiles.
      "blade_select_fold.h"
      // The dense solvers' native bodies (blade_dense::lu, solve, inverse, det,
      // cholesky, qr). INCLUDED only by a program that emitted one
      // (denseUsedCell); it includes blade_tiles.h.
      "blade_dense.hpp"
      // The transforms' native bodies (blade_fft::real_plan, plane_plan); included
      // the same way (fftUsedCell).
      "blade_fft.hpp"
      // The ordered orbit scatter (blade_scatter::scatter2 / scatter3,
      // OrbitFold.planStrict). INCLUDED only by a program whose fold took it
      // (orbitScatterUsedCell); deployed unconditionally like the rest.
      "blade_orbit_scatter.hpp"
      // Membership hoisting's C core (blade_member_build_i64 / _test_i64,
      // Optimize.planMembershipHoist). INCLUDED only by a program with a
      // planned hoist (memberUsedCell); deployed unconditionally like the
      // rest. The LLVM shim includes the same file.
      "blade_member.h"
      // Vector bodies of eleven math functions with the scalar libm's bits (the
      // second file holds them, included by the first once per width).
      // INCLUDED only by a program that calls one of them
      // (CodeGen.vectorMathIncludes); deployed unconditionally like the rest.
      "blade_vecmath.h"
      "blade_vecmath_body.h"
      // Blade's own math functions, scalar and vector, likewise.
      "blade_math.h"
      "blade_math_body.h"
      "blade_math_constants.h"
      // Dense linear-algebra dispatch: blade_gemm / blade_syrk plus the
      // gram/matmul adapters, resolving to cblas under -DBLADE_HAS_BLAS and to
      // native fallbacks otherwise. INCLUDED only by programs that actually
      // emit a `blade_linalg::` call (the linalgUsedCell collector), so a
      // program using neither gram nor matmul carries no dependency surface at
      // all -- but DEPLOYED unconditionally, like linearized_storage.hpp and
      // orbit_wreath_utilities.hpp, so the deploy/cleanup bookkeeping stays
      // uniform.
      "blade_linalg.hpp"
      // The BLAS-free half of the same layer: the contiguity probe
      // and the two staging views. `blade_linalg.hpp` includes it, so it must
      // be deployed beside it -- and it is separately includable, which is what
      // lets cpp/linalg_probe_tests.cpp run without BLAS.
      "blade_linalg_views.hpp"
      // DEVICE (cuBLAS) dispatch. Two halves in one file, selected by
      // `__CUDACC__`: `extern "C"` prototypes for the host `.cpp` (g++ cannot
      // include the CUDA headers), definitions for the companion `.cu` that
      // Build.fs writes and nvcc compiles. Included only by programs that emit
      // a `blade_cuda_*` call, so a host program carries no CUDA toolchain
      // dependency -- deployed unconditionally like every other runtime header,
      // and it must be, since the `.cu` lands in the same directory and
      // includes it by relative path (as does `blade_linalg_views.hpp`, which
      // the device arm reuses for the shared contiguity probe).
      "blade_linalg_cuda.hpp"
      // DLL-side failure exit: a Blade-built DLL (the cuBLAS shim above, the
      // mpi+cuda hybrid's kernels) fails through the panic its host binds in,
      // never through a second copy of blade_runtime.hpp. Included by the
      // DLL's own translation unit by relative path, so deployed beside it.
      "blade_dll_panic.hpp"
      // Eigensolver dispatch: the `?spev`/`?hpev`/`?syev`/
      // `?heev` adapters. LAPACK-ONLY (its own `#ifndef BLADE_HAS_LAPACK
      // #error`) and included only by programs that emit a `blade_lapack::`
      // call, so a BLAS program carries no LAPACK dependency -- deployed
      // unconditionally like every other runtime header.
      "blade_lapack.hpp"
      // ASan allocator-stats export bracketing main() (one BLADE-MEMCHECK
      // line on stderr at exit). Included only by programs generated under
      // BLADE_MEMCHECK=1 -- Build.fs pairs the include with a Debug+ASan
      // compile -- but deployed unconditionally so the deploy/cleanup
      // bookkeeping stays uniform.
      "blade_memcheck.hpp" ]

/// The shipped text of one runtime header, through the same per-process memo
/// `deployRuntimeHeaders` uses -- so a consumer that only wants to *read* the
/// header set (Build.fs's executable cache hashes the ones a program includes
/// into its key) pays no
/// extra disk I/O beyond the one read the deploy already did. Same
/// fail-loudly-on-missing contract as the deploy path.
let runtimeHeaderText (filename: string) : string = readCppRuntimeHeader filename

/// Deploy every C++ runtime header next to a generated .cpp so its `#include`s
/// resolve at g++ time with no -I flag. These are pre-existing static files in
/// cpp/, copied verbatim -- nothing is generated or transformed.
///
/// ALL headers are deployed uniformly, unconditionally (see runtimeHeaderNames:
/// the deploy/cleanup bookkeeping is deliberately not per-program) -- but a
/// deployment whose destination already holds byte-identical content is not
/// rewritten. Only the physically redundant write is skipped: rewriting ~264 KB
/// beside every generated .cpp on every compile re-triggers an antivirus scan
/// of each file (measured multi-second variance on a one-line `blade compile`)
/// for no change in what g++ sees.
///
/// This preserves the hand-edit workflow: a deployed header edited in place
/// DIFFERS from the shipped one, so the next `blade run` overwrites it exactly
/// as before -- "if changed" is a content test, not a timestamp test.
///
/// CONCURRENT WRITERS: two compiles sharing an output directory (parallel
/// sweeps, two agents in one scratch dir) can collide on the same destination,
/// and on Windows the loser gets a sharing violation. That is NOT a failure
/// here: both processes deploy the SAME shipped bytes, so the only question is
/// whether the file on disk ends up correct. Re-check the content after a
/// failed write, retry briefly (the other writer's handle lives for
/// microseconds), and surface the IO error only if the destination genuinely
/// does not hold the header -- in which case the compile must not proceed to a
/// g++ that would read a truncated include.
let deployRuntimeHeaders (outputDir: string) : unit =
    runtimeHeaderNames
    |> List.iter (fun name ->
        let dest = System.IO.Path.Combine(outputDir, name)
        let text = readCppRuntimeHeader name
        let alreadyDeployed () =
            try System.IO.File.Exists dest && System.IO.File.ReadAllText dest = text
            with _ -> false
        if not (alreadyDeployed ()) then
            let rec attempt (retriesLeft: int) =
                try
                    System.IO.File.WriteAllText(dest, text)
                with
                // A concurrent writer got there first with identical bytes.
                | _ when alreadyDeployed () -> ()
                | _ when retriesLeft > 0 ->
                    System.Threading.Thread.Sleep 10
                    attempt (retriesLeft - 1)
                // No rule matches when the retries are spent and the file is
                // still wrong: F# re-raises, and the driver reports it.
            attempt 5)

/// Generate includes that reference external header
let genIncludesExternal () : string list =
    // BLADE_POOL_RETAIN (round-3 A4, gap G52): a NON-default pool-retention
    // policy is written into the program ahead of every include, so
    // nested_array_utilities.hpp's blade_pool (and the run record, which
    // reports it) compile with it and the exe cache keys on it through this
    // text. The default writes nothing: its emission is unchanged.
    let retention = Blade.Toolchain.poolRetention ()
    Blade.Toolchain.warnPoolRetention retention
    let smallNote = if retention.Small then ", small blocks kept" else ""
    // BLADE_WORKSPACE_CENSUS (PM06): blade_pool's per-worker census counters
    (if workspaceCensusEnabled () then
         [ "// BLADE_WORKSPACE_CENSUS=1: the per-worker workspace census (nested_array_utilities.hpp blade_ws; run record `workspace`)"
           "#define BLADE_WS_CENSUS 1" ]
     else [])
    @
    (match Blade.Toolchain.poolRetentionDefines retention with
     | [] -> []
     | defines ->
         [ $"// BLADE_POOL_RETAIN={retention.Setting}: the opt-in pool-retention arm ({retention.MaxBlockMB} MB blocks / {retention.BudgetMB} MB per thread{smallNote}; nested_array_utilities.hpp blade_pool)" ]
         @ (defines |> List.map (fun (name, bytes) -> $"#define {name} {bytes}")))
    @
    // BLADE_POOL_HUGE / BLADE_POOL_ALIGN: the same way, and nothing by default
    (Blade.Toolchain.poolPlacementDefines (Blade.Toolchain.poolPlacement ())
     |> List.map (fun (name, bytes) -> $"#define {name} {bytes}"))
    @
    ["#include <cstdint>"
     "#include <cstdlib>"
     "#include <cmath>"
     "#include <complex>"
     "#include <functional>"
     "#include <tuple>"
     "#include <variant>"
     "#include <string>"
     "#include <iostream>"
     "#include <iomanip>"
     "#include <chrono>"
     "#include <algorithm>"  // std::stable_sort (used by sort())
     "#include <numeric>"    // std::iota (used by sort())
     "#include <vector>"     // solve()'s LU working copy (materializeSolveForm)
     "#include <unordered_map>"  // group_keys Case 3 (dynamic ngroups via hash discovery)
     "#include <unordered_set>"  // unique() dedup, contains() hoist (future)
     "#include <omp.h>"
     "#include \"nested_array_utilities.hpp\""
     "#include \"nested_array_types.hpp\""
     // OrbIdx (iterated-wreath) storage. Header-only and dependency-free
     // (<cstdint>/<cstddef>/<cassert>), so it is included unconditionally
     // alongside the other runtime headers rather than gated on whether this
     // particular program deduced a wreath class.
     "#include \"orbit_wreath_utilities.hpp\""
     "#include \"rand_runtime.hpp\""
     "#include <exception>"                 // std::exception for main()'s BL8005 catch
     "#include \"blade_runtime.hpp\""        // blade_rt::panic + BLADE_FRAME shadow stack
     "#include \"blade_run_record.hpp\""     // BLADE_RUN_RECORD: manifest + observed inputs + status at exit
     ]
    // Memcheck instrumentation -- see the sibling include block above.
    @ (if memcheckEnabled () then ["#include \"blade_memcheck.hpp\""] else [])
    @
    ["using std::cout;"
     "using std::endl;"
     ""]
    // Display-frame emitter -- see the sibling include block above.
    @ Blade.Display.Frame.cppRuntime ()
    @
    [""
     "#define TIME std::chrono::steady_clock::now()"
     "#define TIME_DIFF std::chrono::duration_cast<std::chrono::nanoseconds>(__blade_t1 - __blade_t0).count()"
     ""]


// Array Literal Generation

/// One scalar leaf of an array literal, KEPT IN ITS OWN DOMAIN. An integer
/// leaf must never detour through `float`: a double has 53 significand bits,
/// so `[9007199254740993, 3]` used to print `9007199254740992`, and
/// `[9223372036854775807, 1]` stored INT64_MIN (2^63 as a double converts
/// back out of range). docs/formalism.md section 2.4, "Arithmetic semantics".
type LiteralLeaf =
    | LeafFloat of float
    | LeafInt of int64

/// Extract the scalar leaves of an array literal, in row-major order.
// WALKER: whitelist -- the scalar literal leaves of an array literal, row-major; default [] = "not a literal leaf", safe because every caller compares the count with the expected cell count and takes the per-element exprToCpp path or refuses (ragged, DepIdx)
let rec extractLiteralValues (expr: IRExpr) : LiteralLeaf list =
    match expr with
    | IRLit (IRLitFloat f) -> [LeafFloat f]
    | IRLit (IRLitFloat32 f) -> [LeafFloat (float f)]
    | IRLit (IRLitInt n) -> [LeafInt n]
    | IRLit (IRLitBool b) -> [LeafInt (if b then 1L else 0L)]
    | IRUnaryOp (IRNeg, IRLit (IRLitFloat f)) -> [LeafFloat -f]
    | IRUnaryOp (IRNeg, IRLit (IRLitFloat32 f)) -> [LeafFloat (float -f)]
    // Two's-complement negation: wraps at INT64_MIN like every integer op.
    | NegIntLit n -> [LeafInt (0L - n)]
    | IRArrayLit (elements, _) -> elements |> List.collect extractLiteralValues
    | _ -> []

/// Render one literal leaf for a store into an element of C++ type
/// `elemType`. Floating elements take the round-trip double spelling
/// (floatToCppLiteral); integral elements take the EXACT integer spelling --
/// verbatim decimal, with INT64_MIN written as an expression because the
/// token 9223372036854775808 does not fit a signed 64-bit literal. (The old
/// `%g` spelling here printed 1234567 as `1.23457e+06`, a narrowing error in
/// a braced initializer.)
let renderLiteralLeaf (elemType: string) (leaf: LiteralLeaf) : string =
    let isFloating = elemType.Contains "double" || elemType.Contains "float"
    match leaf with
    | LeafFloat v -> floatToCppLiteral v
    // A float element takes the decimal with an `f` suffix: ONE rounding,
    // straight to float, as C++ converts int64 -> float (via double would
    // round twice above 2^53).
    | LeafInt n when isFloating && not (elemType.Contains "double") -> $"{n}.0f"
    | LeafInt n when isFloating -> floatToCppLiteral (float n)
    | LeafInt n when n = System.Int64.MinValue -> "(-9223372036854775807LL - 1)"
    | LeafInt n -> string n

/// Compute dimensions of an array literal
// WALKER: spine -- follows the first element of each bracket level; default [] = "no further bracket level", safe because the rectangular literal path fills the missing inner extents from the type or refuses loudly
let rec computeArrayDims (expr: IRExpr) : int list =
    match expr with
    | IRArrayLit (elements, _) ->
        let thisLen = elements.Length
        match elements with
        | first :: _ -> thisLen :: computeArrayDims first
        | [] -> [0]
    | _ -> []

/// Compute per-row lengths for a ragged literal. Returns the inner sub-array
/// length for each outer entry. For [[1,2,3], [4,5], [6,7,8,9]] returns [3; 2; 4].
/// For non-ragged or non-nested input, returns the empty list.
let computeRaggedRowLengths (elements: IRExpr list) : int list =
    elements |> List.choose (fun e ->
        match e with
        | IRArrayLit (inner, _) -> Some inner.Length
        | _ -> None)

// Deterministic deallocation: fresh-return facts, scope escapes, alloc registry.
//
// Module-level heap allocations are left to leak (compute-print-exit, OS
// reclaims) -- harmless for a module-level binding, but not for a FUNCTION BODY
// or `for`-range LOOP BODY array (re-allocated per call/iteration, unbounded
// growth). This block lets exactly those two scopes emit a matching
// `deallocate<>`/`deallocate_strict<>` at scope exit.
//
// Three rules make it sound:
//  1. ONLY the two scope drivers push a frame; an EMPTY stack (main()'s top
//     level) makes registerAlloc a no-op, so module bindings survive to be
//     auto-printed/EXPECT-pinned -- structural, not a per-site guard.
//  2. A registration always lands on the TOP frame, so a loop-body free can
//     only name storage allocated in THAT iteration (stack discipline, not
//     id-based reasoning).
//  3. Anything unproven stays leaked: a leak is a bug we already have, but a
//     double free or a free of a pool something still reads is a crash or
//     silently wrong numbers. Escape seeds are deliberately WIDE, propagation
//     barriers deliberately NARROW, and template arguments are recorded
//     verbatim at the allocation site instead of re-derived at exit.
//
// Deliberate exclusions (each a distinct code path, none an oversight):
// ragged/compound/dep-idx outputs; provider reads/writes; RandomInits;
// CompoundInits; CUDA/MPI *device* allocations (already own themselves); and
// streamed `_fb_p` fiber buffers registered outside a live frame.
//
// The statement-level `materializeInlineForm` consumers (site 7) each pick
// their (AllocSpec, SYMM, STRICT) triple from form-specific masks the consumer
// never sees, so each builder returns `string list * MaterializedAlloc list`
// instead of the consumer re-deriving the triple (which risks `deallocate`
// walking a different skeleton than `allocate` built). Statement-position
// consumers call `registerMaterializedAllocs`; IIFE consumers drop the list
// and leak (no scope exit to hang a free on).

/// Every sub-expression of `e`, `e` itself included. Recursion is the canonical
/// ExprShape fold, so no new IRExpr variant can hide a nested IRAssign or
/// callable reference from the seed rules below the way a hand-maintained walker
/// with a `| _ ->` arm would.
let rec allSubExprs (e: IRExpr) : IRExpr list =
    match e with
    | ExprShape (children, _) -> e :: (children |> List.collect allSubExprs)

/// `allSubExprs` plus every expression a TYPE carries inside `e` (an index
/// record's extent, a range bound: `method_for(0..{ t = a; 3 })`), which the
/// ExprShape fold never enters (round 4 wave 7, gap G220). The ownership
/// scans -- the scope-exit escape seeds, the fresh-return facts, copy in
/// place, the owned move -- read through it: an assignment or an alias hidden
/// in a range bound is still an assignment or an alias (the C++ lane evaluates
/// that bound), and a scan that missed it freed the CALLER's array.
let allSubExprsWithExtents (e: IRExpr) : IRExpr list =
    (e :: Blade.Optimize.embeddedExtentExprs e) |> List.collect allSubExprs

/// A return that hands the caller an INTERIOR VIEW of storage this scope owns.
///
/// `traj((9999 : T))` at the tail of a function-local `let rec` renders as
/// `Array<T,1>{ traj.data[9999], traj.extents + 1 }` -- a wrapper POINTING INTO
/// the trajectory's pool. Nobody can free that pool: not the scope (the
/// returned view still reads it) and not the caller (it never sees the base
/// wrapper, only one row of it), so the whole array leaks on every call. The
/// escape analysis makes that explicit -- seeding the base pins it -- but
/// pinning is not a fix, it is the leak spelled out.
///
/// Returns the base binding's id when the return takes that shape AND the
/// slice can be copied out, which is the actual repair: materialize the slice
/// into its own pool before the frees, and the base becomes an ordinary scope
/// temporary. Three consumers share this ONE predicate so they cannot drift --
/// computeScopeEscapes (drop the return seed), genFuncBodyScoped's return arm
/// (emit the copy), and computeFreshReturnFacts (tell callers they now own a
/// fresh pool). A disagreement between the first two would be a use-after-free,
/// so a single decision point is not a stylistic preference here.
///
/// Guards, each load-bearing for the flat `std::copy_n` the materialization
/// emits:
///   * the base is one of THIS scope's lets. A parameter, capture, or module
///     binding is someone else's storage, correctly returned as a view (and
///     copying it would hand the caller a pool it has no reason to free);
///   * base and slice are both plain dense -- no symmetry, compact, ragged,
///     sparse, dep-idx, or virtual storage -- so the sub-block a leading index
///     selects is CONTIGUOUS in the pool and `pool_base` on the sub-skeleton
///     lands on its first cell rather than the whole pool's;
///   * every subscript is scalar and they form a strict LEADING prefix
///     (`idxs` exactly consumes the rank the slice drops), which is what makes
///     the selection a sub-block rather than a strided gather.
let isCopiedSlice (slice: IRExpr) : bool =
    match slice with
    | IRIndex (baseExpr, idxs, _) ->
        let baseTy = inferExprType baseExpr
        let sliceTy = inferExprType slice
        match baseTy, sliceTy with
        | ArrayElem bat, ArrayElem sat ->
            isPlainDensePool baseTy && isPlainDensePool sliceTy
            && not (List.isEmpty idxs)
            && arrayRank sat > 0
            && List.length idxs = arrayRank bat - arrayRank sat
            && idxs |> List.forall (fun i -> (inferExprType i).IsIRTScalar)
        | _ -> false
    | _ -> false

let returnedInteriorView (scopeLets: (IRId * IRExpr) list) (retExpr: IRExpr) : IRId option =
    match retExpr with
    | IRIndex (IRVar (srcId, _), _, _)
            when scopeLets |> List.exists (fun (id, _) -> id = srcId) && isCopiedSlice retExpr -> Some srcId
    | _ -> None

/// A returned row of an array a call makes (gap G716): its call is bound to a let of
/// the body before the return is emitted, and the row is then the interior view
/// above, copied out before that let is freed.
let private returnedRowOfCall (fresh: IRCallable -> bool) (retExpr: IRExpr) : bool =
    (rowOfFreshCall fresh retExpr).IsSome && isCopiedSlice retExpr

/// The members of a returned tuple or struct literal that are a CHOICE the body
/// copies (`(if first then a else b, 1)`, gaps G640, G715; copiedChoice). The
/// whole literal is then evaluated, copies first, before the body's frees
/// (genFuncBodyScoped), so nothing in it may write: the copy moves ahead of the
/// members written before it. Every other array member is a name, handed on as it
/// is. A named `|> compute` in it is declined: that return is bound to a let first.
let copiedChoiceMembersWith (fresh: IRCallable -> bool) (scopeLets: (IRId * IRExpr) list) (retExpr: IRExpr) : FreshReturnMember list =
    let members = returnedMembers retExpr
    let choices = members |> List.filter (fun (_, e) -> copiedChoiceWith fresh scopeLets e && not (namesLentChoice fresh scopeLets e)) |> List.map fst
    if choices.IsEmpty
       || exprMayWrite retExpr
       || existsIRExpr _.IsIRCompute retExpr
       || members |> List.exists (fun (path, e) ->
            not (List.contains path choices) && not e.IsIRVar && not (Blade.Optimize.holdsNoStorage (inferExprType e))) then []
    else choices

let copiedChoiceMembers (scopeLets: (IRId * IRExpr) list) (retExpr: IRExpr) : FreshReturnMember list =
    copiedChoiceMembersWith returnsFreshPool scopeLets retExpr

/// A returned tuple or struct literal: evaluated into a local before the frees, so
/// only the storage its array members hand on leaves the body (genFuncBodyScoped's
/// return and computeScopeEscapes both ask).
let isReturnedLiteral (retExpr: IRExpr) : bool = retExpr.IsIRTuple || retExpr.IsIRStructLit

/// The members beside the copied ones that leave with the value as they are.
let handedOnMembers (copied: FreshReturnMember list) (retExpr: IRExpr) : IRExpr list =
    returnedMembers retExpr
    |> List.filter (fun (path, e) -> not (List.contains path copied) && not (Blade.Optimize.holdsNoStorage (inferExprType e)))
    |> List.map snd

/// The returned literal with one member replaced.
let rec replaceReturnedMember (retExpr: IRExpr) (path: FreshReturnMember) (replacement: IRExpr) : IRExpr =
    match path, retExpr with
    | [], _ -> replacement
    | TupleReturnMember i :: inner, IRTuple es ->
        IRTuple (es |> List.mapi (fun k e -> if k = i then replaceReturnedMember e inner replacement else e))
    | StructReturnMember f :: inner, IRStructLit (n, fs) ->
        IRStructLit (n, fs |> List.map (fun (g, e) -> (g, if g = f then replaceReturnedMember e inner replacement else e)))
    | _ -> retExpr

/// The eager array operations: each reads its operands and builds one result in a
/// pool of its own (isFreshPoolFormWith says so of all of them).
let private isEagerArrayForm (v: IRExpr) : bool =
    match v with
    | IRMask _ | IRFiltered _ | IRSort _ | IRUnique _ | IRIntersect _ | IRUnion _
    | IRTranspose _ | IRDecompact _ | IRStack _ | IRJoin _ | IRSubset _ | IRGram _ | IRGramApply _ | IRMatmul _ | IRSolve _ | IRLuSolve _
    | IRArrayNegate _ | IRArrayConjugate _ -> true
    | _ -> false

/// The values a returned choice may be: the arms of its nested `if`s and matches.
// WALKER: spine -- the arms of a returned select; default = the value itself, one arm
let rec returnedArms (e: IRExpr) : IRExpr list =
    StackGuard.check "returned choice" Blade.Ast.noSpan
    match e with
    | IRIf (_, a, b) -> returnedArms a @ returnedArms b
    | IRMatch (_, cases) -> cases |> List.collect (fun k -> returnedArms k.Body)
    | e -> [ e ]

/// Is this array member of a returned literal written in place, by a form a let of
/// the body can name (`(f(x), [1.0, 2.0])`, gap G715)?
let private isLiftedMember (value: IRExpr) : bool =
    match value with
    | IRApp _ | IRArrayLit _ | IRCompute (IRApplyCombinator _) -> true
    | IRCompute _ -> forcedChoiceOwnsItsPool value
    // (a choice between calls: one of them makes it)
    | IRIf _ | IRMatch _ -> returnedArms value |> List.forall _.IsIRAppAt
    | v -> isEagerArrayForm v

/// The return of a function whose array members the caller owns (FreshMembers), as
/// the body emits it: each member written in place has a let of its own, whose
/// storage leaves under that name as every other member's does. Nothing in the
/// literal writes (computeFreshReturnFacts), so moving a member ahead of the ones
/// before it reads the same values.
let liftReturnedMembers (freshId: unit -> IRId) (retExpr: IRExpr) : (IRId * IRExpr) list * IRExpr =
    let holdsArray (e: IRExpr) = not (Blade.Optimize.holdsNoStorage (inferExprType e))
    let lifted =
        returnedMembers retExpr |> List.choose (fun (path, e) ->
            if holdsArray e && isLiftedMember e then Some (path, freshId (), e) else None)
    (lifted |> List.map (fun (_, id, e) -> (id, e)),
     lifted |> List.fold (fun lit (path, id, e) -> replaceReturnedMember lit path (IRVar (id, inferExprType e))) retExpr)

/// Does a returned literal hold an array operation only a statement can build (`(gram(m,
/// m), k)`)? Its members get lets whoever owns them, unless one of them writes.
let returnsStatementMember (retExpr: IRExpr) : bool =
    isReturnedLiteral retExpr
    && returnedMembers retExpr |> List.exists (snd >> isEagerArrayForm)
    && not (exprMayWrite retExpr)

/// Is this computed `<&!>` / `<&>` tree one flat tuple of plain dense arrays, each
/// leaf a map with a pool of its own (gap G963)? A leaf may be the name of a map
/// left waiting in `lets`. An `lu` or an `eigh` makes its two arrays as such a join does.
let private joinMakesItsArrays (lets: (IRId * IRExpr) list) (e: IRExpr) : bool =
    let plainArrays (ts: IRType list) =
        ts |> List.forall (fun t ->
            isPlainDensePool t
            && (match stripUnits t with ArrayElem at -> namesNoStorage false at.ElemType | _ -> false))
    // WALKER: spine -- the leaves of a join; default = one leaf, judged by `makes`
    let rec leaves (e: IRExpr) =
        match e with
        | IRFusion (l, r) | IRParallel (l, r, _) -> leaves l @ leaves r
        | _ -> [ e ]
    // WALKER: whitelist -- the maps a join runs; default false = "storage of another origin", safe because no caller then frees it
    let rec makes (named: bool) (e: IRExpr) =
        match e with
        | IRApplyCombinator _ | IRComposeApply _ -> isFreshPoolFormWith (fun _ -> false) e
        | IRVar (id, _) when named ->
            lets |> List.exists (fun (l, v) -> l = id && makes false v)
        | _ -> false
    match e with
    | IRCompute ((IRFusion _ | IRParallel _) as join) ->
        let parts = leaves join
        parts |> List.forall (makes true)
        && (match stripUnits (inferExprType e) with
            | IRTTuple ts -> ts.Length = parts.Length && plainArrays ts
            | _ -> false)
    // the two arrays of a factorization (gap G710)
    | IRLu _ | IREigh _ | IRCompute (IRLu _ | IREigh _) ->
        (match stripUnits (inferExprType e) with IRTTuple ts -> plainArrays ts | _ -> false)
    | _ -> false

/// The member of a tuple or struct bound to a let that `e` selects, directly or
/// through a name for it (`let (a, b) = kept(x)` then `a`): the let and the member.
let memberOrigin (lets: (IRId * IRExpr) list) (e: IRExpr) : (IRId * FreshReturnMember) option =
    let isSelection (e: IRExpr) = e.IsIRTupleProj || e.IsIRFieldAccess
    // The steps of a selection, through the names of tuples inside it; None: no member of
    // a let, and the member is then not proved.
    let rec selects (seen: Set<IRId>) (e: IRExpr) : (IRId * FreshReturnMember) option =
        let step (b: IRExpr) (s: FreshReturnMember) =
            match b with
            | IRVar (id, _) ->
                (match lets |> List.tryPick (fun (l, v) -> if l = id && isSelection v && not (seen.Contains id) then selects (seen.Add id) v else None) with
                 | Some (origin, path) -> Some (origin, path @ s)
                 | None -> Some (id, s))
            | _ -> selects seen b |> Option.map (fun (origin, path) -> (origin, path @ s))
        match e with
        | IRTupleProj (b, i, isFlat) -> step b (tupleSteps b i isFlat)
        | IRFieldAccess (b, f) -> step b [ StructReturnMember f ]
        | _ -> None
    match e with
    | IRVar (id, _) -> lets |> List.tryPick (fun (l, v) -> if l = id then selects (Set.singleton id) v else None)
    | _ -> selects Set.empty e

/// The path `e` selects, given the names that stand for a carrier or a part of it.
let private memberPathOf (names: Map<IRId, FreshReturnMember>) (e: IRExpr) : FreshReturnMember option =
    // WALKER: spine -- projections and fields down to a name; default None = "no part of the carrier", which the caller judges as an ordinary expression
    let rec go (e: IRExpr) =
        match e with
        | IRVar (id, _) -> Map.tryFind id names
        | IRTupleProj (b, i, isFlat) -> go b |> Option.map (fun p -> p @ tupleSteps b i isFlat)
        | IRFieldAccess (b, f) -> go b |> Option.map (fun p -> p @ [ StructReturnMember f ])
        | _ -> None
    go e

/// The name a member selection starts from, and the member (`h.a`, `t[0].b`).
let private memberSelected (e: IRExpr) : (IRId * FreshReturnMember) option =
    // WALKER: spine -- projections and fields down to a name; default None = "no member of a name", which its readers judge as storage of another origin
    let rec root (e: IRExpr) =
        match e with
        | IRVar (id, _) -> Some id
        | IRTupleProj (b, _, _) | IRFieldAccess (b, _) -> root b
        | _ -> None
    match e with
    | IRFieldAccess _ | IRTupleProj _ -> root e |> Option.bind (fun id -> returnedMemberPath ((=) id) e |> Option.map (fun path -> (id, path)))
    | _ -> None

/// Does the body, or a closure it names, give the tuple or struct let `id` other arrays than
/// its value brought: a store to a member (`h.a = w`), or a whole assignment?
let isStoredTo (lets: (IRId * IRExpr) list) (id: IRId) : bool =
    let seen = System.Collections.Generic.HashSet<IRId>()
    let rec storesIn (e: IRExpr) =
        StackGuard.check "stores to a returned carrier" Blade.Ast.noSpan
        allSubExprsWithExtents e |> List.exists (fun n ->
            match n with
            | IRAssign (LVVar t, _) -> t = id
            | IRAssign ((IRFieldAccess _ | IRTupleProj _) as target, _) -> memberSelected target |> Option.exists (fst >> (=) id)
            | _ ->
                match resolveCallable n with
                | Some c when c.Captures |> List.exists (fun cap -> cap.Id = id) && seen.Add c.Id -> storesIn c.Body
                | _ -> false)
    lets |> List.exists (snd >> storesIn)

/// The literal over the members of a named tuple or struct, those of a tuple or a
/// struct inside it among them where it holds an array.
let rec literalOfMembers (carrier: IRExpr) : IRExpr =
    StackGuard.check "returned members" Blade.Ast.noSpan
    let ty = inferExprType carrier
    if Blade.Optimize.holdsNoStorage ty then carrier
    else
        match stripUnits ty with
        | IRTTuple ts -> IRTuple (ts |> List.mapi (fun i _ -> literalOfMembers (IRTupleProj (carrier, i, false))))
        | IRTNamed name ->
            (match IR.tryLookupStructFields ty with
             | Some fields when not (namesNoStorage false ty) -> IRStructLit (name, fields |> List.map (fun (f, _) -> (f, literalOfMembers (IRFieldAccess (carrier, f)))))
             | _ -> carrier)
        | _ -> carrier

/// Every `let` value reachable from an expression, at any nesting depth.
let rec internal letValuesIn (e: IRExpr) : (IRId * IRExpr) list =
    let here = match e with IRLet (id, v, _) -> [(id, v)] | _ -> []
    match e with
    | ExprShape (children, _) -> here @ (children |> List.collect letValuesIn)

/// A RETURNED TUPLE OR STRUCT UNDER A NAME, OR MADE BY A JOIN (gap G963). `{ let t =
/// (x * 2.0, x + 1.0); let s = t[0](1); t }` and `(m1 <&!> m2) |> compute` return what
/// `(a, b)` returns, but only the literal in the return says which array is which
/// member. So the return is given that literal, for every place that reads it (the
/// facts below, the escape rules, the emitter):
///   * a named literal is taken apart: each member that is no name gets a let where
///     the literal stood, the reads `t[0]` read the member, and the return is the
///     literal over those names;
///   * a member that is still waiting -- a map of the module, a member of a tuple of
///     maps the body holds -- is computed by a let of its own (formalism 10.2, gap G961),
///     so that its array is one this body makes for the caller;
///   * a join is bound to a let, and the return is the literal of its members; a join
///     of arrays that have names already is the literal of the names.
/// Values and their order are the same. A name is left alone when it is used whole
/// before the return, when a member of it is stored to, or when a member is a name
/// some assignment re-points: the literal holds the array it named first. Where the
/// body writes nothing but whole names, that member is copied where the literal stood
/// (`copies` collects the lets that copy), and the name is free to move on.
let placeReturnedCarriers (freshId: unit -> IRId) (copies: System.Collections.Generic.HashSet<IRId>) (modul: IRModule) : IRModule * Set<IRId> =
    let computedMaps = System.Collections.Generic.HashSet<IRId>()
    let rebound = lazy (computeReboundVarIds modul)
    let rec holdsArray (t: IRType) =
        match stripUnits t with
        | IRTTuple ts -> ts |> List.exists (fun t -> (stripUnits t).IsIRTArrow || holdsArray t)
        | IRTNamed _ as t -> not (namesNoStorage false t)
        | _ -> false
    let waitingOfModule =
        lazy (let ids = Blade.IRLift.computeDeferredIds modul.Bindings
              modul.Bindings |> List.filter (fun b -> ids.Contains b.Id) |> List.map (fun b -> (b.Id, b.Value)) |> Map.ofList)
    // The return with its waiting members computed; None when it has none, or one this
    // does not follow (the emitter then computes them all, computeReturnedWaiting).
    let computeWaiting (lets: (IRId * IRExpr) list) (retExpr: IRExpr) : ((IRId * IRExpr) list * IRExpr) option =
        // What a name or a member stands for while it waits: a map, or a tuple of
        // nothing but waiting values. None: a value, or a computation of another form.
        // WALKER: whitelist -- names, projections, tuples and maps; default None = "not followed", safe because the return is then left to the emitter
        let rec waiting (seen: Set<IRId>) (e: IRExpr) : IRExpr option =
            StackGuard.check "returned waiting members" Blade.Ast.noSpan
            match e with
            | IRApplyCombinator _ | IRComposeApply _ when isFreshPoolFormWith (fun _ -> false) e && isPlainDensePool (inferExprType e) -> Some e
            // (a guard, a choice or a sequence is computed into a pool of its own too)
            | IRGuard _ | IRChoice _ | IRFallback _ | IRSequence _ when forcedChoiceOwnsItsPool (IRCompute e) -> Some e
            | IRTuple es when not es.IsEmpty && es |> List.forall (waiting seen >> Option.isSome) -> Some e
            | IRTupleProj (b, i, _) ->
                (match waiting seen b with
                 | Some (IRTuple es) when i < es.Length && es |> List.forall (inferExprType >> _.IsIRTTuple >> not) -> waiting seen es[i]
                 | _ -> None)
            | IRVar (id, _) when not (seen.Contains id) ->
                (match lets |> List.filter (fun (l, _) -> l = id) with
                 | [ (_, (IRTuple _ | IRTupleProj _ | IRVar _ as v)) ] -> waiting (seen.Add id) v
                 // (a guard or a choice of the body is computed at its let, below)
                 // (any other let of the body is stored where it stands)
                 | _ :: _ -> None
                 // (a map of the module keeps its name: its memo slot is found by it)
                 | [] ->
                     (match Map.tryFind id (waitingOfModule.Force ()) with
                      | Some (IRApplyCombinator _ | IRComposeApply _ | IRGuard _ | IRChoice _ | IRFallback _ | IRSequence _ as map) -> waiting seen map |> Option.map (fun _ -> e)
                      | value -> value |> Option.bind (waiting (seen.Add id))))
            | _ -> None
        let compute (map: IRExpr) =
            (match map with IRVar (id, _) -> computedMaps.Add id |> ignore | _ -> ())
            IRCompute map
        let added = ResizeArray<IRId * IRExpr>()
        // the members of a returned tuple; one that is a value stays as it is
        let rec computed (e: IRExpr) : IRExpr =
            match waiting Set.empty (Blade.IRLift.stripComputes e), e with
            | Some (IRTuple es), _ | None, IRTuple es -> IRTuple (es |> List.map computed)
            | Some map, _ ->
                let id = freshId ()
                added.Add ((id, compute map))
                IRVar (id, inferExprType map)
            | None, _ -> e
        let ret = computed retExpr
        // `let s = t[1] |> compute`, returned by name: the map, where s stands
        let returned = collectVarRefsIR ret
        let mutable named = false
        let lets =
            lets |> List.map (fun (id, v) ->
                match v, Blade.IRLift.stripComputes v with
                | IRCompute _, (IRTupleProj _ | IRVar _ as member') when returned.Contains id ->
                    (match waiting (Set.singleton id) member' with
                     | Some map when not map.IsIRTuple -> named <- true; (id, compute map)
                     | _ -> (id, v))
                | _ -> (id, v))
        if added.Count = 0 && not named then None
        else
            // a tuple of waiting maps nothing reads any more builds nothing: with it go
            // the second references to its kernels, whose captures the frees count
            let rec used (lets: (IRId * IRExpr) list) =
                let roots = ret :: (List.ofSeq added @ lets |> List.map snd) |> List.collect allSubExprsWithExtents
                let names =
                    roots |> List.collect (fun e ->
                        match e with
                        | IRVar (id, _) -> id :: (resolveCallable e |> Option.map (fun c -> c.Captures |> List.map _.Id) |> Option.defaultValue [])
                        | _ -> [])
                    |> Set.ofList
                let kept =
                    lets |> List.filter (fun (id, v) ->
                        names.Contains id || not (v.IsIRTuple || v.IsIRTupleProj || v.IsIRVar) || (waiting (Set.singleton id) v).IsNone)
                if kept.Length = lets.Length then lets else used kept
            Some (used lets @ List.ofSeq added, ret)
    let place (f: IRCallable) : IRExpr option =
        let (lets, retExpr) = deepUnrollBody f.Body
        let resolved = computeWaiting lets retExpr
        let (lets, retExpr) = resolved |> Option.defaultValue (lets, retExpr)
        let bound (id: IRId) = lets |> List.tryPick (fun (l, v) -> if l = id then Some v else None)
        let single (id: IRId) = (lets |> List.filter (fun (l, _) -> l = id)).Length = 1
        // the let a returned name stands for, through second names
        // WALKER: spine -- a let that names another let; default id = "the let with the value", safe because the return is rewritten only when that value is a literal or a join
        let rec root (seen: Set<IRId>) (id: IRId) =
            match bound id with
            | Some (IRVar (src, _)) when not (seen.Contains src) && (bound src).IsSome -> root (seen.Add src) src
            | _ -> id
        let rewrap (lets: (IRId * IRExpr) list) (ret: IRExpr) =
            Blade.IRLift.wrapLets (lets |> List.map (fun (id, v) -> (id, inferExprType v, v))) ret
        // `(m1 <&!> m2) |> compute` over arrays the body stored: it names them
        let joinOfNames (join: IRExpr) : IRExpr option =
            // WALKER: spine -- the leaves of a join; default = one leaf
            let rec leaves (e: IRExpr) =
                match e with
                | IRFusion (l, r) | IRParallel (l, r, _) -> leaves l @ leaves r
                | _ -> [ e ]
            let stored (e: IRExpr) =
                match e with
                | IRVar (id, _) ->
                    not (rebound.Force().Contains id)
                    && (match bound id with
                        | Some (IRCompute _ as v) -> isFreshPoolFormWith (fun _ -> false) v && not (Blade.IRLift.isArrayStage v)
                        | _ -> false)
                | _ -> false
            match join with
            | IRCompute ((IRFusion _ | IRParallel _) as tree) ->
                (match leaves tree, stripUnits (inferExprType join) with
                 | parts, IRTTuple ts when parts.Length = ts.Length && parts |> List.forall stored -> Some (IRTuple parts)
                 | _ -> None)
            | _ -> None
        let takeApart (t: IRId) (literal: IRExpr) : IRExpr option =
            let members = returnedMembers literal
            let others = lets |> List.filter (fun (l, _) -> l <> t)
            // the names that go with t: second ones (`let u = t`) and those of its
            // members, at any depth (`let (p, c) = t`, then `let (a, b) = p`)
            let paths : Map<IRId, FreshReturnMember> =
                let rec grow (known: Map<IRId, FreshReturnMember>) =
                    let more =
                        others |> List.fold (fun (m: Map<IRId, FreshReturnMember>) (l, v) ->
                            if m.ContainsKey l then m else match memberPathOf m v with Some path -> Map.add l path m | None -> m) known
                    if more.Count = known.Count then known else grow more
                grow (Map.ofList [ (t, []) ])
            let pathOf = memberPathOf paths
            let gone = paths |> Map.toList |> List.map fst
            let kept = others |> List.filter (fun (l, _) -> not (paths.ContainsKey l))
            let roots = retExpr :: List.map snd kept
            // every use of t reads a member, or is the return, or a member of it
            let captures (e: IRExpr) = resolveCallable e |> Option.exists (fun c -> c.Captures |> List.exists (fun cap -> List.contains cap.Id gone))
            let rec membersOnly (e: IRExpr) =
                StackGuard.check "returned carrier" Blade.Ast.noSpan
                match pathOf e, e with
                | Some path, _ -> not path.IsEmpty
                | None, IRAssign (target, value) -> (pathOf target).IsNone && membersOnly target && membersOnly value
                | None, IRVar _ -> not (captures e)
                | None, ExprShape (kids, _) -> kids |> List.forall membersOnly
            // WALKER: spine -- the literals of the return; default = membersOnly, the rule of every other expression
            let rec returnOk (e: IRExpr) =
                match e with
                | _ when (pathOf e).IsSome -> true
                | IRTuple es -> es |> List.forall returnOk
                | IRStructLit (_, fs) -> fs |> List.forall (snd >> returnOk)
                | _ -> membersOnly e
            let inExtents (e: IRExpr) = Blade.Optimize.embeddedExtentExprs e |> List.exists (fun x -> collectVarRefsIR x |> Set.exists (fun v -> List.contains v gone))
            let nameStays (id: IRId) = not (rebound.Force().Contains id)
            // `let mut a = ..; let t = (a, b); a = f(x); t`: a's array as the literal took it
            let writesNamesOnly =
                lazy (kept |> List.forall (fun (_, v) ->
                        match v with
                        | IRAssign (LVVar _, value) -> not (exprMayWrite value)
                        | _ -> not (exprMayWrite v)))
            let takenEarly (m: IRExpr) =
                match m with
                | IRVar (id, (ArrayElem at as ty)) ->
                    not (nameStays id) && isPlainDensePool ty && namesNoStorage false at.ElemType
                    && (bound id |> Option.exists (isFreshPoolFormWith (fun _ -> true))) && writesNamesOnly.Force ()
                | _ -> false
            let waits (e: IRExpr) = Blade.IRLift.isDeferredValueForm e || Blade.IRLift.isArrayStage e
            let memberOk (_, m: IRExpr) =
                let ty = inferExprType m
                match m with
                | _ when takenEarly m -> true
                | IRVar (id, _) ->
                    nameStays id
                    && (f.Params |> List.exists (fun p -> p.VarId = id)
                        || (match bound id with Some v -> not (waits v) && returnedMembers v |> List.forall (snd >> waits >> not) | None -> false))
                | IRApp (IRVar _, _, _) -> true
                | _ when ty.IsIRTTuple -> false
                | IRArrayLit _ | IRCompute _ -> true
                | _ -> isEagerArrayForm m || (Blade.Optimize.holdsNoStorage ty && not (waits m))
            if not (List.forall single gone) || not (List.forall nameStays gone)
               || not (members |> List.forall memberOk)
               || not (List.forall (snd >> membersOnly) kept)
               || not (returnOk retExpr)
               || List.exists inExtents roots then None
            else
                let named = members |> List.map (fun (path, m) ->
                    match m with
                    | IRVar _ when takenEarly m ->
                        let id = freshId ()
                        copies.Add id |> ignore
                        (path, IRVar (id, inferExprType m), Some (id, m))
                    | IRVar _ -> (path, m, None)
                    | _ -> let id = freshId () in (path, IRVar (id, inferExprType m), Some (id, m)))
                let whole = named |> List.fold (fun lit (path, m, _) -> replaceReturnedMember lit path m) literal
                // a member, or a tuple of members, or one inside a member under a name
                let rec at (e: IRExpr) (path: FreshReturnMember) =
                    match path, e with
                    | [], _ -> e
                    | TupleReturnMember i :: rest, IRTuple es -> at es[i] rest
                    | StructReturnMember f :: rest, IRStructLit (_, fs) -> at (fs |> List.find (fun (g, _) -> g = f) |> snd) rest
                    | _ -> selectReturnedMember e path
                let read (e: IRExpr) =
                    e |> rewriteTopDown (fun n -> match pathOf n with Some path -> ValueSome (at whole path) | None -> ValueNone)
                let lets' =
                    lets |> List.collect (fun (l, v) ->
                        if l = t then named |> List.choose (fun (_, _, let') -> let')
                        elif List.contains l gone then []
                        else [ (l, read v) ])
                Some (rewrap lets' (read retExpr))
        // WALKER: spine -- the literals of the return; default = a member as it is
        let rec storedByMembers (e: IRExpr) =
            match e with
            | IRTuple es -> IRTuple (es |> List.map storedByMembers)
            | IRStructLit (n, fs) -> IRStructLit (n, fs |> List.map (fun (f, e) -> (f, storedByMembers e)))
            | IRVar (id, ty) when holdsArray ty && isStoredTo lets id -> literalOfMembers e
            | _ -> e
        match retExpr with
        | IRCompute _ when (joinOfNames retExpr).IsSome -> Some (rewrap lets (joinOfNames retExpr).Value)
        | IRCompute _ | IRLu _ | IREigh _ when joinMakesItsArrays lets retExpr ->
            let j = freshId ()
            Some (rewrap (lets @ [ (j, retExpr) ]) (literalOfMembers (IRVar (j, inferExprType retExpr))))
        | IRVar (id, ty) ->
            let r = root (Set.singleton id) id
            (match bound r with
             // (a carrier with a member the body stores to is returned by its members, gap G981)
             | Some _ when isStoredTo lets id && holdsArray ty -> Some (rewrap lets (literalOfMembers retExpr))
             | Some ((IRTuple _ | IRStructLit _) as literal) -> takeApart r literal
             | Some join when (joinOfNames join).IsSome -> takeApart r (joinOfNames join).Value
             | Some join when not (rebound.Force().Contains id || rebound.Force().Contains r) && (joinMakesItsArrays lets join || (carrierCallees join).IsSome) -> Some (rewrap lets (literalOfMembers (IRVar (r, ty))))
             | _ -> None)
        // ... or as a member of what is returned (`(h, 1.0)`)
        | IRTuple _ | IRStructLit _ when (match storedByMembers retExpr with e -> e <> retExpr) -> Some (rewrap lets (storedByMembers retExpr))
        // a literal over the members of a named one (`(t[1], s)`)
        | IRTuple _ | IRStructLit _ ->
            (returnedMembers retExpr |> List.tryPick (fun (_, m) ->
                let origin =
                    match m with
                    | IRVar (id, ty) when holdsArray ty -> Some (root (Set.singleton id) id)
                    | _ -> memberOrigin lets m |> Option.map fst
                match origin |> Option.map (fun t -> (t, bound t)) with
                | Some (t, Some ((IRTuple _ | IRStructLit _) as literal)) -> takeApart t literal
                | _ -> None))
        | _ -> None
        |> Option.orElse (resolved |> Option.map (fun _ -> rewrap lets retExpr))
    // a single member of the body's own tuple of maps (`t[0]`) is computed too
    let returnsMember (f: IRCallable) =
        match f.RetType, snd (deepUnrollBody f.Body) with
        | ArrayElem _, (IRTupleProj (IRVar _, _, _) | IRCompute (IRTupleProj (IRVar _, _, _))) -> true
        | _ -> false
    // A TUPLE OR A STRUCT NOBODY TAKES WHOLE (gap G245): `let t = (fresh(u), s); t[0](1)`,
    // anywhere in a body. A member made by a call is an array no let names, and nothing
    // freed it. The literal is its members: each has a let where the literal stood, and a
    // read of t's member reads that. Left alone when t itself is used, captured or assigned,
    // or when a member is a name some assignment re-points.
    let namedMembers (f: IRCallable) : IRExpr option =
        let makesArray (e: IRExpr) =
            match e with
            | IRApp (IRVar _, _, _) -> (match inferExprType e with ArrayElem _ -> true | _ -> false)
            | _ -> false
        let isLiteral (e: IRExpr) = (e.IsIRTuple || e.IsIRStructLit) && returnedMembers e |> List.exists (snd >> makesArray)
        let boundIn = lazy (letValuesIn f.Body)
        let waits (id: IRId) =
            (waitingOfModule.Force ()).ContainsKey id
            || boundIn.Force () |> List.exists (fun (l, v) -> l = id && (Blade.IRLift.isDeferredValueForm v || Blade.IRLift.isArrayStage v))
        let nameStays (id: IRId) = not (rebound.Force().Contains id)
        let memberOk (_, m: IRExpr) =
            let ty = inferExprType m
            if ty.IsIRTTuple then false
            else
                match m with
                | IRVar (id, _) -> nameStays id && not (waits id)
                | IRLit _ -> true
                | _ -> makesArray m || (Blade.Optimize.holdsNoStorage ty && not (Blade.IRLift.isDeferredValueForm m) && not (Blade.IRLift.isArrayStage m))
        // the body with t's members under names of their own
        let takeApart (t: IRId) (literal: IRExpr) (body: IRExpr) : IRExpr option =
            let members = returnedMembers literal
            let paths = members |> List.map fst
            // (part of a nested tuple is no member: such a use leaves t alone)
            let select (e: IRExpr) = memberPathOf (Map.ofList [ (t, []) ]) e |> Option.filter (fun path -> List.contains path paths)
            let captured (id: IRId) =
                body |> existsIRExpr (fun e -> resolveCallable e |> Option.exists (fun c -> c.Captures |> List.exists (fun cap -> cap.Id = id)))
            let inExtents (id: IRId) = Blade.Optimize.embeddedExtentExprs body |> List.exists (fun x -> (collectVarRefsIR x).Contains id)
            let rec membersOnly (e: IRExpr) =
                StackGuard.check "members of a local tuple" Blade.Ast.noSpan
                match e with
                | _ when (select e).IsSome -> true
                | IRAssign (target, value) -> (select target).IsNone && membersOnly target && membersOnly value
                | IRVar (id, _) -> id <> t
                | ExprShape (kids, _) -> kids |> List.forall membersOnly
            if not (nameStays t) || captured t || inExtents t || not (members |> List.forall memberOk) || not (membersOnly body) then None
            else
                // `let (a, b) = (f(x), g(x))`: a is the member, and gives its let the name,
                // unless a is written or captured
                let stands (id: IRId) = nameStays id && not (modul.MutableArrayLets.Contains id) && not (captured id) && not (inExtents id)
                let seconds = letValuesIn body |> List.choose (fun (id, v) -> select v |> Option.filter (fun _ -> stands id) |> Option.map (fun path -> (path, id)))
                let named =
                    members |> List.map (fun (path, m) ->
                        match m with
                        | IRVar _ | IRLit _ -> (path, m, None)
                        | _ ->
                            let id = match seconds |> List.tryFind (fun (p, _) -> p = path) with Some (_, a) -> a | None -> freshId ()
                            (path, IRVar (id, inferExprType m), Some (id, m)))
                let memberOf (path: FreshReturnMember) = named |> List.pick (fun (p, m, _) -> if p = path then Some m else None)
                let second (id: IRId) (v: IRExpr) = select v |> Option.filter (fun _ -> stands id) |> Option.map memberOf
                let rec read (same: Map<IRId, IRExpr>) (e: IRExpr) : IRExpr =
                    e |> rewriteTopDown (fun n ->
                        match select n, n with
                        | Some path, _ -> ValueSome (memberOf path)
                        | None, IRVar (id, _) -> (match Map.tryFind id same with Some m -> ValueSome m | None -> ValueNone)
                        | None, IRLet (id, v, rest) ->
                            (match second id v with
                             | Some m -> ValueSome (read (Map.add id m same) rest)
                             | None -> ValueNone)
                        | _ -> ValueNone)
                Some (Blade.IRLift.wrapLets (named |> List.choose (fun (_, m, l) -> l |> Option.map (fun (id, v) -> (id, inferExprType m, v)))) (read Map.empty body))
        let changed = ref false
        let rec go (e: IRExpr) : IRExpr =
            e |> rewriteTopDown (fun n ->
                match n with
                | IRLet (t, literal, body) when isLiteral literal ->
                    (match takeApart t literal body with
                     | Some apart -> changed.Value <- true; ValueSome (go apart)
                     | None -> ValueNone)
                // a member read off the literal itself (`Box { v = f(x), s = 1.0 }.v(1)`)
                | IRTupleProj (literal, _, _) | IRFieldAccess (literal, _) when isLiteral literal ->
                    let t = freshId ()
                    let over = IRVar (t, inferExprType literal)
                    let read = match n with IRTupleProj (_, i, flat) -> IRTupleProj (over, i, flat) | IRFieldAccess (_, field) -> IRFieldAccess (over, field) | n -> n
                    (match takeApart t literal read with
                     | Some apart -> changed.Value <- true; ValueSome (go apart)
                     | None -> ValueNone)
                | _ -> ValueNone)
        if not (existsIRExpr isLiteral f.Body) then None
        else
            let body = go f.Body
            if changed.Value then Some body else None
    // `let r = pick(k, x) in r`, where pick may hand x back: the return is the call, which
    // is what the return compares with this body's arrays (returnedOwnArms, gap G964)
    let lent = lazy (Blade.Lowering.lentParamIds modul)
    let returnsNamedCall (f: IRCallable) : IRExpr option =
        match f.RetType, deepUnrollBody f.Body with
        | ArrayElem _, (lets, IRVar (r, _)) when not lets.IsEmpty ->
            (match List.last lets with
             | (id, (IRApp (callee, args, _) as call))
                    when id = r && not (rebound.Force().Contains r)
                         && args |> List.exists (fun a -> match inferExprType a with ArrayElem _ -> true | _ -> false)
                         && resolveCallable callee |> Option.exists (fun c -> c.Params |> List.exists (fun p -> lent.Force().Contains p.VarId)) ->
                 Some (Blade.IRLift.wrapLets (lets |> List.take (lets.Length - 1) |> List.map (fun (l, v) -> (l, inferExprType v, v))) call)
             | _ -> None)
        | _ -> None
    let functions =
        modul.Functions |> List.map (fun f ->
            let placed =
                match returnsNamedCall f with
                | Some body -> { f with Body = body }
                | None ->
                    if not (holdsArray f.RetType || returnsMember f) then f
                    else
                        // (a tuple inside a tuple comes apart after the one around it)
                        let rec settle (f: IRFuncDef) (rounds: int) =
                            match place f with
                            | Some body when rounds > 0 -> settle { f with Body = body } (rounds - 1)
                            | Some body -> { f with Body = body }
                            | None -> f
                        settle f 16
            match namedMembers placed with Some body -> { placed with Body = body } | None -> placed)
    let placed =
        if List.forall2 (fun (a: IRFuncDef) (b: IRFuncDef) -> obj.ReferenceEquals (a, b)) modul.Functions functions then modul
        else { modul with Functions = functions }
    (placed, Set.ofSeq computedMaps)

/// The one let a name has, when no other array takes its storage over (scratch reuse).
let private soleLet (scopeLets: (IRId * IRExpr) list) (id: IRId) : IRExpr option =
    let reused = Blade.OptimizePlans.PoolReuseTable.donors () |> Map.exists (fun reuser donor -> reuser = id || donor = id)
    match scopeLets |> List.filter (fun (l, _) -> l = id) with
    | [ (_, v) ] when not reused -> Some v
    | _ -> None

/// `pick(k, x)` as a returned value, where pick may hand x back (LentOrNew) and every
/// array it may hand back is a whole one this body made (gap G964): those arrays.
let lentLocals (scopeLets: (IRId * IRExpr) list) (facts: Map<IRId, FreshReturn>) (call: IRExpr) : IRId list option =
    let freshCallable (c: IRCallable) = Map.tryFind c.Id facts = Some FreshPool
    let fresh (f: IRExpr) = resolveCallable f |> Option.exists freshCallable
    let ragged = match inferExprType call with ArrayElem at -> isTwoLevelRagged at | _ -> false
    let comparable =
        ragged || isPlainDensePool (inferExprType call)
        || (match inferExprType call with ArrayElem at -> isFreeableKeyedArrayType at | _ -> false)
    let rankOf (e: IRExpr) = match inferExprType e with ArrayElem at -> arrayRank at | _ -> 0
    match call with
    | IRApp (f, args, _) ->
        (match resolveCallable f |> Option.bind (fun c -> Map.tryFind c.Id facts |> Option.map (fun fact -> (c, fact))) with
         | Some (c, LentOrNew (positions, _)) when args.Length = c.Params.Length && (rowDestPlanOf f).IsNone && comparable ->
             let locals =
                 positions |> List.map (fun i ->
                     match List.item i args with
                     | IRVar (id, _) as arg when rankOf arg = rankOf call
                                                 && soleLet scopeLets id |> Option.exists (isFreshPoolFormWith fresh)
                                                 && (not ragged || bindsRaggedPoolWith freshCallable scopeLets arg) -> Some id
                     | _ -> None)
             if locals |> List.forall Option.isSome then Some (List.choose id locals) else None
         | _ -> None)
    | _ -> None

/// `let r = pick(k, x); x = halved(x); r`: the return is the OTHER name of an array of
/// this body, or an array the call made (gap G964). r, and the arrays the call may have
/// handed back: what they hold at the end, and every array kept for them, is freed unless
/// it is r's.
let returnedOtherName (scopeLets: (IRId * IRExpr) list) (retExpr: IRExpr) (facts: Map<IRId, FreshReturn>) : (IRId * IRId list) option =
    match retExpr with
    | IRVar (r, _) when not ((reboundVarIdsCell ()).Value.Contains r) && not (returnedTypeOwnsTable (inferExprType retExpr)) ->
        (match inferExprType retExpr, soleLet scopeLets r |> Option.bind (lentLocals scopeLets facts) with
         | ArrayElem at, Some (_ :: _ as locals) when not (isTwoLevelRagged at) -> Some (r, List.distinct locals)
         | _ -> None)
    | _ -> None

/// The members of a returned tuple or struct that are what a call handed back or made
/// (`let r = pick(k, x) in (r, 1.0)`, gap G964), where every array it may hand back is one
/// of this body that no other member names: the member's let, and those arrays. Each of
/// them stays behind unless it is the member (genFuncBodyScoped compares them). None is
/// assigned: the name would then hold another array at the return than the call was given.
let lentMembers (scopeLets: (IRId * IRExpr) list) (retExpr: IRExpr) (facts: Map<IRId, FreshReturn>) : (IRId * IRId list) list =
    if not (retExpr.IsIRTuple || retExpr.IsIRStructLit) then []
    else
        let named = returnedMembers retExpr |> List.choose (fun (_, e) -> match e with IRVar (id, _) -> Some id | _ -> None)
        let rebound = (reboundVarIdsCell ()).Value
        let lent =
            named |> List.distinct |> List.choose (fun id ->
                match soleLet scopeLets id |> Option.bind (lentLocals scopeLets facts) with
                | Some (_ :: _ as locals) when not (id :: locals |> List.exists rebound.Contains) -> Some (id, List.distinct locals)
                | _ -> None)
        let all = named @ (lent |> List.collect snd)
        lent |> List.filter (fun (id, locals) -> id :: locals |> List.forall (fun l -> (all |> List.filter ((=) l)).Length = 1))

/// The arrays this body made that its return may hand on beside other storage (`if up
/// then x else b`, x a `mut` parameter; the buffer of `if up then x else [7.0, 8.0]`;
/// `pick(k, b)`, which may hand b back; gap G964). At most one of them leaves: the
/// return is evaluated first, and each is then freed unless it is the array returned.
/// [] for a choice the body copies, and for cells that could name other storage.
let returnedOwnArms (scopeLets: (IRId * IRExpr) list) (retExpr: IRExpr) (facts: Map<IRId, FreshReturn>) : IRId list =
    let ty = inferExprType retExpr
    let freshCallable (c: IRCallable) = Map.tryFind c.Id facts = Some FreshPool
    let freshCallee (f: IRExpr) = resolveCallable f |> Option.exists freshCallable
    let plain =
        match retExpr, ty with
        | (IRIf _ | IRMatch _ | IRApp _), ArrayElem at ->
            namesNoStorage false at.ElemType && (isFreeableKeyedArrayType at || isTwoLevelRagged at || isPlainDensePool ty)
        | _ -> false
    if not plain || copiedChoiceWith freshCallable scopeLets retExpr || freshCallChoice freshCallee retExpr then []
    else
        returnedArms retExpr |> List.collect (fun arm ->
            match arm with
            | IRVar (id, _) ->
                (match soleLet scopeLets id with
                 | Some v when isFreshPoolFormWith freshCallee v || (mayBeNewCall v).IsSome -> [ id ]
                 | _ -> [])
            | _ -> lentLocals scopeLets facts arm |> Option.defaultValue [])
        |> List.distinct

/// Is no array in this type a dense or a packed one? (A keyed or a ragged array is returned
/// whole or not at all.)
let holdsNoDenseArray (ty: IRType) : bool =
    let rec go (seen: Set<string>) (t: IRType) =
        namesNoStorage false t
        || (match stripUnits t with
            | ArrayElem at -> isFreeableKeyedArrayType at || isTwoLevelRagged at
            | IRTTuple ts -> ts |> List.forall (go seen)
            | IRTNamed n when not (seen.Contains n) ->
                IR.tryLookupStructFieldsByName n |> Option.exists (List.forall (snd >> go (seen.Add n)))
            // (what a closure reads it owns by itself, computeClosureFrames)
            | FuncElem _ -> true
            | _ -> false)
    go Set.empty ty

/// WHICH FUNCTIONS KNOW THAT NO ARRAY OUTLIVES A CALL OF THEIRS, but in what it returns
/// (gaps G705, G710, G981). An array whose last name cannot be placed -- an assignment, a
/// view, a closure or an alias may hold it after the statement that made it -- used to be
/// left alone. In such a function every one of those names dies with the call, so the array
/// is handed to the function's `frame_pools` where it is made (holdPinned) and freed when
/// the call ends, unless the return names it.
///   * nothing the body runs keeps a reference beyond the call: no store into a module
///     variable, a captured one or a parameter's cells, no call that keeps an argument
///     (Optimize.callKeepsNothingWith). A closure the body makes may assign the body's own
///     lets: it dies with them, since
///   * what is returned holds no function, and each of its arrays is a pool the return can
///     be compared with (a dense, packed or keyed one, its cells free of storage);
///   * no provider writes one of its lets, no planned caller lends it a row to fill
///     (OptimizeRowDest), and it is no device kernel.
/// The second part: the functions of which the same holds and that bind no let.
/// The third: the lets such a closure assigns, each with "its maker returns no
/// dense or packed array" (FramePools.AnyShape). The closure takes the maker's
/// `frame_pools` as a hidden argument.
let private closedFramesOf (withFunctions: bool) (modul: IRModule) : Set<IRId> * Set<IRId> * Map<IRId, bool> =
    let exprsOf (f: IRCallable) = f.Body :: Blade.Optimize.embeddedExtentExprs f.Body
    let letsOf (es: IRExpr list) =
        let ids = System.Collections.Generic.HashSet<IRId>()
        for e in es do e |> iterIRExpr (function IRLet (id, _, _) -> ids.Add id |> ignore | _ -> ())
        Set.ofSeq ids
    let bodies = modul.Functions |> List.map (fun f -> (f, letsOf (exprsOf f)))
    let written = modul.ProviderWrites |> Map.toList |> List.map (fun (_, spec) -> spec.SourceId) |> Set.ofList
    // every callable a body names, called or not, and what its callbacks may be
    let named =
        bodies |> List.map (fun (f, _) ->
            let ids = System.Collections.Generic.HashSet<IRId>()
            for e in exprsOf f do
                e |> iterIRExpr (fun n ->
                    resolveCallable n |> Option.iter (fun c -> ids.Add c.Id |> ignore)
                    match n with
                    | IRVar (id, _) ->
                        (programCallbackArgsCell ()).Value |> Map.tryFind id
                        |> Option.iter (List.iter (fun a -> resolveCallable a |> Option.iter (fun c -> ids.Add c.Id |> ignore)))
                    | _ -> ())
            (f.Id, ids))
        |> dict
    // One call of `f` under another could meet its closures only as a function handed in
    let callsMayMix (f: IRCallable) =
        let takesFunctions =
            lazy (modul.Functions |> List.filter (fun c -> c.Params |> List.exists (fun p -> not (Blade.Optimize.holdsNoStorage p.Type) && (match stripUnits p.Type with ArrayElem at -> not (Blade.Optimize.holdsNoStorage at.ElemType) | _ -> true)))
                  |> List.map _.Id |> Set.ofList)
        let seen = System.Collections.Generic.HashSet<IRId>()
        let work = System.Collections.Generic.Stack<IRId>([ f.Id ])
        while work.Count > 0 && not (seen.Contains f.Id) do
            match named.TryGetValue (work.Pop()) with
            | true, next -> for id in next do if seen.Add id then work.Push id
            | _ -> ()
        seen.Contains f.Id && not (Set.isEmpty takesFunctions.Value)
    let rec returnable (seen: Set<string>) (t: IRType) =
        namesNoStorage false t
        || (match stripUnits t with
            | ArrayElem at as ty -> Blade.Optimize.holdsNoStorage at.ElemType && (isPlainDensePool ty || packedOwnedType ty || isFreeableKeyedArrayType at || isTwoLevelRagged at)
            | IRTTuple ts -> ts |> List.forall (returnable seen)
            | IRTNamed n when not (seen.Contains n) ->
                (match IR.tryLookupStructFieldsByName n with
                 | Some fields -> fields |> List.forall (snd >> returnable (seen.Add n))
                 | None -> false)
            | FuncElem _ -> withFunctions
            | _ -> false)
    let returned (f: IRCallable) = match f.RetType with IRTInfer _ -> inferExprType f.Body | t -> t
    let (withoutLets, closed) =
        bodies |> List.filter (fun (f, lets) ->
            not f.IsCudaKernel
            && (isUnitExpr f.Body || returnable Set.empty (returned f))
            && (rowDestParams f.Id).IsEmpty
            && Set.isEmpty (Set.intersect lets written)
            && callKeepsNothing (if callsMayMix f then Set.empty else lets) f)
        |> List.partition (snd >> Set.isEmpty)
    let ids = closed |> List.map (fun (f, _) -> f.Id) |> Set.ofList
    // a let of a clone, or of main, is a let of several bodies: each of them must be closed
    let elsewhere =
        (bodies |> List.filter (fun (f, _) -> not (ids.Contains f.Id)) |> List.map snd)
        @ (modul.Bindings |> List.map (fun b -> letsOf [ b.Value ]))
        |> Set.unionMany
    // WALKER: spine -- an assignment's target down to the name it re-points; default None = "a store into cells, no name", safe because such a store keeps a reference and the maker is not closed
    let rec root (e: IRExpr) =
        match e with
        | IRVar (id, _) -> Some id
        | IRFieldAccess (b, _) | IRTupleProj (b, _, _) -> root b
        | _ -> None
    let targets =
        closed |> List.collect (fun (f, lets) ->
            let bare = isUnitExpr f.Body || holdsNoDenseArray (returned f)
            modul.Functions |> List.collect (fun c ->
                let captured = c.Captures |> List.map _.Id |> Set.ofList |> Set.intersect lets
                if captured.IsEmpty then []
                else
                    exprsOf c |> List.collect (fun e ->
                        let found = ResizeArray<IRId * bool>()
                        e |> iterIRExpr (function
                            | IRAssign (target, value) when not (namesNoStorage false (inferExprType value)) ->
                                (match root target with
                                 | Some id when captured.Contains id && not (elsewhere.Contains id) -> found.Add (id, bare)
                                 | _ -> ())
                            | _ -> ())
                        List.ofSeq found)))
        |> List.groupBy fst |> List.map (fun (id, all) -> (id, all |> List.forall snd)) |> Map.ofList
    (ids, withoutLets |> List.map (fun (f, _) -> f.Id) |> Set.ofList, targets)

let computeClosedFrames (modul: IRModule) : Set<IRId> * Set<IRId> * Map<IRId, bool> =
    // A closed function whose closure stores into the function's own lets keeps nothing, which
    // the walk of a caller cannot see (WriteFacts.KeepsNothing): its callers are asked again.
    let known = (emission ()).Facts.ClosedFrames
    let rec settle (rounds: int) =
        let (closed, _, _) as found = closedFramesOf false modul
        let grown = Set.difference closed known.Value
        let hidden = rounds > 0 && modul.Functions |> List.exists (fun f -> grown.Contains f.Id && callableMayRetain f)
        known.Value <- closed
        if hidden then settle (rounds - 1) else found
    settle 16

/// THE FUNCTIONS WHOSE CLOSURES OUTLIVE THEM (gap G641; the owner's decision, option A): the
/// conditions of computeClosedFrames, but the returned value holds functions. A closure the
/// function made copies the wrappers of the arrays it reads, and copies of the closure may be
/// kept anywhere, so no place of the program is known to hold the last one. The arrays are
/// counted: the function's `frame_pools` lies on the heap under a `std::shared_ptr`, every
/// closure value over an array of the body owns it too, and the last owner frees them. An
/// array that is returned beside the closure is one more owner's (leave_shared).
///
/// What a closure returns must not name what it captured, or that would outlive the last
/// copy: a value without storage, an array it made, or a closure of its own (keep_alive).
/// A closure in a cell of an array is not covered: nothing says when the cells die.
///
/// A closure another function made may read an array of this one it was handed
/// (`let t = make(k); over(t)`), and its captures say nothing of the holder. Where the body
/// has such closures (holdsForeignClosures) every function in the returned value is made an
/// owner on its way out (CodeGen.withFramePools). What a closure made elsewhere returns is
/// known by its type only, so that has to be without storage.
let rec private holdsFunction (seen: Set<string>) (t: IRType) =
    match stripUnits t with
    | FuncElem _ -> true
    | ArrayElem at -> holdsFunction seen at.ElemType
    | IRTTuple ts -> ts |> List.exists (holdsFunction seen)
    | IRTNamed n when not (seen.Contains n) ->
        IR.tryLookupStructFieldsByName n |> Option.orElseWith (fun () -> IR.tryLookupPayloadsByName n)
        |> Option.exists (List.exists (snd >> holdsFunction (seen.Add n)))
    | _ -> false

/// Does a body hold a function value that is no closure of its own: the result of a call, a
/// composition? Names, and the forms that hand on what their parts hold, are answered by
/// those parts; a function handed in reads no array of the body. A call that hands back an
/// array of functions or a case that carries one counts, so the name a pattern gives the
/// function needs no case here. (Such a body is no closure frame today: closedFramesOf
/// refuses to return those types, and the retention walk takes a function under a pattern's
/// name for one that may keep its arguments. memfree/9407.)
let holdsForeignClosures (body: IRExpr) : bool =
    body |> existsIRExpr (fun n ->
        match n with
        | IRVar _ | IRParam _ | IRLet _ | IRIf _ | IRMatch _ | IRTuple _ | IRStructLit _ | IRTupleProj _ | IRFieldAccess _ -> false
        | _ -> holdsFunction Set.empty (inferExprType n))

let computeClosureFrames (modul: IRModule) : Set<IRId> =
    let (closed, _, _) = closedFramesOf true modul
    let returned (f: IRCallable) = match f.RetType with IRTInfer _ -> inferExprType f.Body | t -> t
    let rec functionsYieldNoStorage (seen: Set<string>) (t: IRType) =
        match stripUnits t with
        | FuncElem (_, r) -> Blade.Optimize.holdsNoStorage r || (match stripUnits r with FuncElem _ -> functionsYieldNoStorage seen r | _ -> false)
        | IRTTuple ts -> ts |> List.forall (functionsYieldNoStorage seen)
        | IRTNamed n when not (seen.Contains n) ->
            IR.tryLookupStructFieldsByName n |> Option.forall (List.forall (snd >> functionsYieldNoStorage (seen.Add n)))
        | _ -> true
    let rec yieldsNoStorage (t: IRType) =
        match stripUnits t with
        | FuncElem (_, r) -> yieldsNoStorage r
        | t -> Blade.Optimize.holdsNoStorage t
    let readsStorage (c: IRCallable) = c.Captures |> List.exists (fun cap -> not (Blade.Optimize.holdsNoStorage cap.Type))
    let keepsItsCaptures (c: IRCallable) =
        yieldsNoStorage c.RetType || (match freshReturnOf (IRVar (c.Id, IRTUnit)) with FreshPool | FreshMembers _ -> true | _ -> false)
    // the closures of a body that are values there, not the kernel of a loop or a callee
    let closuresOf (f: IRCallable) : IRCallable list =
        let found = ResizeArray<IRCallable>()
        // (every node; a kernel slot's and a call's own name is no value, and is left out)
        let rec walk (e: IRExpr) =
            StackGuard.check "closures of a function" Blade.Ast.noSpan
            match e with
            | IRVar _ -> resolveCallable e |> Option.iter found.Add
            | _ ->
                let (ExprShape (parts, _)) = e
                let runs (p: IRExpr) =
                    p.IsIRVar
                    && (match e with
                        | IRApp (h, _, _) -> obj.ReferenceEquals (h, p)
                        | IRApplyCombinator info -> obj.ReferenceEquals (info.Kernel, p)
                        | IRObjectFor o -> obj.ReferenceEquals (o.Kernel, p)
                        | IRReduce (_, k, _) | IRReduceCompute (_, k, _) | IRSort (_, k) | IRMask (_, k) -> obj.ReferenceEquals (k, p)
                        | _ -> false)
                for p in parts do if not (runs p) then walk p
        walk f.Body
        List.ofSeq found
    modul.Functions |> List.filter (fun f ->
        closed.Contains f.Id && holdsFunction Set.empty (returned f)
        && (let closures = closuresOf f |> List.filter readsStorage
            let foreign = holdsForeignClosures f.Body
            (foreign || not closures.IsEmpty) && closures |> List.forall keepsItsCaptures
            && (not foreign || functionsYieldNoStorage Set.empty (returned f))))
    |> List.map _.Id |> Set.ofList

/// Where an array a function hands on may come from (originsInCall): `Handed`, the parameters it
/// may stand in; `Places`, the places of the program that may have made it in the call.
type ArrayOrigins = { Handed: Set<int>; Places: Set<int> }

/// The place (originsInCall) of an array that may be one another place made too.
let private sharedPlace = -1

/// Is the array `e` stands for when a call of `f` ends one that the call made, whichever
/// value the names of it were given? Then it is the caller's, and in a function that knows
/// no array outlives its call (computeClosedFrames) no other name of it matters: they are
/// gone, and what the call holds to its end spares what it returns. `owns`: a value that
/// makes an array of its own, by the lane's own rules; `copies`: a let that copies an
/// array from outside. A local function that hands back an array of the body's own makes
/// none, and what it returns is judged by where it lies (gap G705).
/// The answer: the parameters whose array (whole, or a row) it may be, and the places of the
/// program that may have made it (None: something else may have). Two arrays the call made
/// whose places have none in common are two arrays, unless one of them is `sharedPlace`.
/// `carries`: a call or a join whose member at that path is an array it made. `lentBy`: the
/// arguments a call may hand back at that path ([]: whole), and whether it may make its
/// array instead (LentOrNew, LentMembers, gap G964).
let originsInCall (modul: IRModule) : (IRExpr -> bool) -> (IRId -> IRExpr -> bool) -> (IRExpr -> FreshReturnMember -> bool) -> (IRExpr -> FreshReturnMember -> (IRExpr list * bool) option) -> IRCallable -> IRExpr -> ArrayOrigins option =
    let bodyOf (f: IRCallable) = f.Body :: Blade.Optimize.embeddedExtentExprs f.Body
    // every value a let is given, by the let or an assignment to it anywhere (a closure's
    // included), and each body's lets
    let given =
        lazy (
            // (a let of a name may copy; an assignment of one is a pointer move)
            let values = System.Collections.Generic.Dictionary<IRId, ResizeArray<IRId option * IRExpr>>()
            // (what a member of a struct or a tuple is given, `h.a = w`)
            let stores = System.Collections.Generic.Dictionary<IRId, ResizeArray<FreshReturnMember * IRExpr>>()
            let note (id: IRId) (copyTo: IRId option) (v: IRExpr) =
                match values.TryGetValue id with
                | true, vs -> vs.Add (copyTo, v)
                | _ -> values[id] <- ResizeArray [ (copyTo, v) ]
            let lets =
                modul.Functions |> List.map (fun f ->
                    let own = System.Collections.Generic.HashSet<IRId>()
                    for e in bodyOf f do
                        e |> iterIRExpr (function
                            | IRLet (id, v, _) -> own.Add id |> ignore; note id (Some id) v
                            | IRAssign (LVVar id, v) -> note id None v
                            | IRAssign ((IRFieldAccess _ | IRTupleProj _) as target, v) ->
                                (match memberSelected target with
                                 | Some (id, path) ->
                                     (match stores.TryGetValue id with
                                      | true, vs -> vs.Add (path, v)
                                      | _ -> stores[id] <- ResizeArray [ (path, v) ])
                                 | None -> ())
                            | _ -> ())
                    (f, Set.ofSeq own))
            (values, stores, lets))
    // the lets of one call of `f`: its body's, and those of the closures made in it (one
    // that captures such a let is; an outer function's let is another call's)
    let letsOfCall (f: IRCallable) =
        let (_, _, lets) = given.Force()
        let own (c: IRCallable) = lets |> List.tryPick (fun (g, ids) -> if g.Id = c.Id then Some ids else None) |> Option.defaultValue Set.empty
        let rec grow (seen: Set<IRId>) (acc: Set<IRId>) =
            let inner =
                lets |> List.filter (fun (g, _) -> not (seen.Contains g.Id) && g.Captures |> List.exists (fun c -> acc.Contains c.Id))
            if inner.IsEmpty then acc
            else grow (inner |> List.fold (fun s (g, _) -> Set.add g.Id s) seen) (Set.unionMany (acc :: List.map snd inner))
        grow (Set.singleton f.Id) (own f)
    // (one free fits them all)
    let layout (t: IRType) =
        match t with
        | ArrayElem at ->
            let plain = isPlainDensePool t
            Some (at.ElemType, at.IndexTypes |> List.map (fun ix -> (ix.Rank, if plain then None else Some ix.Extent)), (plain, isFreeableKeyedArrayType at), buildSymmVec t)
        | _ -> None
    let shared = lazy (Blade.OptimizePlans.PoolReuseTable.donors () |> Map.toList |> List.collect (fun (reuser, donor) -> [ reuser; donor ]) |> Set.ofList)
    // one number for each place of the program that makes an array
    let numbers = System.Collections.Generic.Dictionary<IRExpr, int>(HashIdentity.Reference)
    let members = System.Collections.Generic.Dictionary<struct (int * FreshReturnMember), int>()
    let next () = numbers.Count + members.Count
    let place (v: IRExpr) =
        match numbers.TryGetValue v with
        | true, n -> n
        | _ -> let n = next () in numbers[v] <- n; n
    let memberPlace (v: IRExpr) (path: FreshReturnMember) =
        let key = struct (place v, path)
        match members.TryGetValue key with
        | true, n -> n
        | _ -> let n = next () in members[key] <- n; n
    let made (at: int) = Some { Handed = Set.empty; Places = Set.singleton at }
    let nothing = Some { Handed = Set.empty; Places = Set.empty }
    let every (parts: ArrayOrigins option seq) =
        parts |> Seq.fold (Option.map2 (fun a b -> { Handed = Set.union a.Handed b.Handed; Places = Set.union a.Places b.Places })) nothing
    fun owns copies carries lentBy f e ->
        let ty = inferExprType e
        let ownLets = lazy (letsOfCall f)
        // a parameter nothing assigns: the array its caller handed in
        let param (id: IRId) =
            f.Params |> List.tryFindIndex (fun p -> p.VarId = id && (match p.Type with ArrayElem _ -> true | _ -> false))
            |> Option.filter (fun _ -> not ((let (values, _, _) = given.Force() in values.ContainsKey id)))
            |> Option.map (fun i -> { Handed = Set.singleton i; Places = Set.empty })
        // WALKER: whitelist -- a value the call made, a name of one, a parameter or a row of one, an arm, a block ending in one, or what a call returns of it; default = `owns`, whose "no" keeps the array out of the caller's hands (a leak)
        let rec origins (seen: Set<IRId * FreshReturnMember>) (copyTo: IRId option) (v: IRExpr) : ArrayOrigins option =
            StackGuard.check "returned array" Blade.Ast.noSpan
            let v = snd (Blade.IRLift.peelLetChain v)
            if layout (inferExprType v) <> layout ty then None
            else
                match v with
                | IRVar (id, _) when seen.Contains (id, []) -> nothing
                | IRVar (id, _) when ownLets.Force().Contains id ->
                    let (values, _, _) = given.Force()
                    // (two names may stand for one pool where the scratch-reuse plan says so)
                    let alone = if shared.Force().Contains id then made sharedPlace else nothing
                    every (Seq.append [ alone ] (values[id] |> Seq.map (fun (copyTo, v) -> origins (seen.Add (id, [])) copyTo v)))
                | IRVar _ when copyTo |> Option.exists (fun n -> copies n v) -> made (place v)
                | IRVar (id, _) -> param id
                | IRFieldAccess _ | IRTupleProj _ ->
                    (match memberSelected v with
                     | Some (id, path) ->
                         (match memberOf seen id path with
                          | None when not (storedTo id) && owns v -> made sharedPlace
                          | known -> known)
                     | None ->
                         // (`f(k, x)[0]`: read off the call in place)
                         match offCall v with
                         | Some (call, path) -> partOf seen call path
                         | None -> if owns v then made sharedPlace else None)
                | _ when owns v -> made (place v)
                | IRCompute (IRVar (id, _)) -> param id
                // (a row of a parameter; one of an array of this call has no owner to name)
                | IRIndex (IRVar (id, _), _, _) when isCopiedSlice v -> param id
                | IRIf (_, a, b) -> every [ origins seen None a; origins seen None b ]
                | IRMatch (_, cases) when not cases.IsEmpty -> cases |> List.map (fun k -> origins seen None k.Body) |> every
                | IRApp (g, _, _) ->
                    (match resolveCallable g with
                     | Some c when seen.Contains (c.Id, []) -> nothing
                     | Some c when c.Captures |> List.exists (fun cap -> ownLets.Force().Contains cap.Id) ->
                         origins (seen.Add (c.Id, [])) None c.Body
                     | _ -> handed seen v [])
                | _ -> None
        // what a call makes, or hands back of its arguments
        and handed (seen: Set<IRId * FreshReturnMember>) (call: IRExpr) (path: FreshReturnMember) : ArrayOrigins option =
            lentBy call path |> Option.bind (fun (args, mayBeNew) ->
                let own = if mayBeNew then made (if path.IsEmpty then place call else memberPlace call path) else nothing
                every (own :: (args |> List.map (fun arg ->
                    match arg with
                    | IRVar (id, _) when (param id).IsSome -> param id
                    | _ -> origins seen None arg))))
        /// The member `path` of a tuple or struct the call holds: of each value its name is
        /// given, and each one stored to that member, or to a part of the carrier around it.
        and memberOf (seen: Set<IRId * FreshReturnMember>) (id: IRId) (path: FreshReturnMember) : ArrayOrigins option =
            if seen.Contains (id, path) then nothing
            elif not (ownLets.Force().Contains id) then None
            else
                let (values, stores, _) = given.Force()
                let seen = seen.Add (id, path)
                let stored = match stores.TryGetValue id with | true, vs -> List.ofSeq vs | _ -> []
                let reaches (at: FreshReturnMember) = at.Length <= path.Length && List.take at.Length path = at
                every (Seq.append (values[id] |> Seq.map (fun (_, v) -> partOf seen v path))
                                  (stored |> List.filter (fst >> reaches) |> Seq.map (fun (at, v) -> partOf seen v (List.skip at.Length path))))
        // WALKER: whitelist -- the literals, names, members, arms and calls a carrier may come from; default None = "storage of another origin", which the caller then never frees
        and partOf (seen: Set<IRId * FreshReturnMember>) (v: IRExpr) (path: FreshReturnMember) : ArrayOrigins option =
            StackGuard.check "returned member" Blade.Ast.noSpan
            match snd (Blade.IRLift.peelLetChain v), path with
            | v, [] -> origins seen None v
            | IRStructLit (_, fields), StructReturnMember f :: rest ->
                fields |> List.tryPick (fun (g, x) -> if g = f then Some x else None) |> Option.bind (fun x -> partOf seen x rest)
            | IRTuple es, TupleReturnMember i :: rest -> List.tryItem i es |> Option.bind (fun x -> partOf seen x rest)
            | IRVar (id, _), _ -> memberOf seen id path
            | (IRFieldAccess _ | IRTupleProj _) as v, _ -> memberSelected v |> Option.bind (fun (id, at) -> memberOf seen id (at @ path))
            | IRIf (_, a, b), _ -> every [ partOf seen a path; partOf seen b path ]
            | IRMatch (_, cases), _ when not cases.IsEmpty -> every (cases |> List.map (fun c -> partOf seen c.Body path))
            | v, _ when carries v path -> made (memberPlace v path)
            | (IRApp _ as call), _ -> handed seen call path
            | _ -> None
        // WALKER: spine -- projections and fields down to the call; default None = "off no call", safe because the array's origin is then not known
        and offCall (e: IRExpr) : (IRExpr * FreshReturnMember) option =
            match e with
            | IRTupleProj (b, i, isFlat) -> offCall b |> Option.map (fun (call, path) -> (call, path @ tupleSteps b i isFlat))
            | IRFieldAccess (b, field) -> offCall b |> Option.map (fun (call, path) -> (call, path @ [ StructReturnMember field ]))
            | IRApp _ -> Some (e, [])
            | _ -> None
        and storedTo (id: IRId) = (let (_, stores, _) = given.Force() in stores.ContainsKey id)
        if isPlainDensePool ty || packedOwnedType ty || (match ty with ArrayElem at -> isFreeableKeyedArrayType at | _ -> false)
        then origins Set.empty None e
        else None

/// Classify array returns, and literal carriers whose every array member is
/// proved fresh. Missing facts mean NotFresh. The monotone fixpoint also follows array calls;
/// a member fact is distinct from FreshPool and never licenses a whole-value free.
let computeFreshReturnFacts (modul: IRModule) : Map<IRId, FreshReturn> =
    let isLifted (e: IRExpr) =
        // The two return forms genFuncBody LIFTS into a named local before
        // returning it (10277 / 10282). Both allocate under that local's name,
        // so the storage is unaliased and the caller owns it.
        // So does an unfilled buffer a body writes cell by cell (`IRUninit`: the
        // column a ring keeps beside its recursion, OptimizeRecFold C3).
        match e with
        | IRCompute (IRApplyCombinator _ as map) ->
            isFreshPoolFormWith (fun _ -> false) map
        | IRArrayLit _ | IRUninit _ -> true
        // a plain range that is returned, or bound to a let and returned (`if p then 0..3 else 1..4`, whose arms
        // are such bodies): the array of its positions (materializeRangeForm), G1150
        | IRRange ([ ix ], _) | IRCompute (IRRange ([ ix ], _)) -> ix.IxKind = IxKPlain && ix.Symmetry = SymNone && ix.Rank = 1
        // both stages of a pipeline over a ragged array are maps of their own
        // (gap G628). A dense one keeps its operand's extents table, which the
        // return replaces by one of its own (returnedTypeOwnsTable).
        // a waiting map of the module, computed by this body (ComputedModuleMaps)
        | IRCompute (IRVar (g, _)) -> (emission ()).Facts.ComputedModuleMaps.Value.Contains g
        | IRCompute _ when forcedChoiceOwnsItsPool e -> true
        | IRCompute (IRComposeApply info as pipeline) ->
            isRaggedPipeline info
            || (isPlainDensePool (inferExprType pipeline) && isFreshPoolFormWith (fun _ -> false) pipeline)
        // sort, mask, transpose, ... (gap G710 d): one plain dense pool under the
        // form's own name, whether a let binds it or the return does. A packed one (a
        // `gram`) is freed by what its own allocation recorded (noteReturnedPacked). A
        // keyed one (`compound`, `sparse`, a mask over a compound) holds its cells and a
        // share of its index. (`gram(v, v) |> compute` is the product, gap G1107.)
        | IRCompute e | e ->
            isEagerArrayForm e
            && (let ty = inferExprType e in
                isPlainDensePool ty || packedOwnedType ty
                || (match ty with ArrayElem at -> isFreeableKeyedArrayType at | _ -> false))
    let unrolled =
        modul.Functions
        |> List.map (fun f -> (f, deepUnrollBody f.Body))
    // The value of a let that owns storage nothing else can name.
    let ownsItsPool (facts: Map<IRId, FreshReturn>) (lets: (IRId * IRExpr) list) (v: IRExpr) =
        let freshCallable (c: IRCallable) = Map.tryFind c.Id facts = Some FreshPool
        let freshCallee (f: IRExpr) = resolveCallable f |> Option.exists freshCallable
        // an array handed on by name: whose layout the caller frees by its type
        let handedOn (v: IRExpr) =
            match inferExprType v with
            | ArrayElem at -> isFreeableKeyedArrayType at || isFreeableDenseArrayType at
            | _ -> false
        // (a returned `<$>` stage is bound to a let of its own first, G628)
        isLifted v || stageOwnsItsPool lets v
        // built into a pool of its own, as the direct return of one below is
        // (gap G515)
        || v.IsIRStack || v.IsIRJoin || v.IsIRSubset
        || (handedOn v && (freshCallChoice freshCallee v || (match v with IRApp (f, _, _) -> freshCallee f | _ -> false)))
        // ... and a ragged one (G595)
        || isFreshCallArgumentWith freshCallable v
    // `let a = d; a`: an assignable name for an array from outside this body is a copy
    // (materializeArrayCopyForm; a let of this body may be aliased instead) (gap G1050)
    // (... and one for a view of an array of this body, which nobody owns, gap G716)
    let copiesOuterArray (lets: (IRId * IRExpr) list) (id: IRId) (v: IRExpr) =
        match v with
        | IRVar (src, (ArrayElem at as ty)) ->
            modul.MutableArrayLets.Contains id
            && lets |> List.forall (fun (i, value) -> i <> src || isCopiedSlice value)
            && isPlainDensePool ty && namesNoStorage false at.ElemType
        | _ -> false
    // A use that is the base of a FULL, scalar-typed element access
    // -- a cell store `r(i, j) = v` or a cell read `r(i, j)` -- makes
    // no second name for the pool, so it does not demote. Every
    // other mention (a row view, an alias, an argument, a whole-
    // array assign) still does. Without this, a function that fills
    // its result cell by cell (`let mut out = zeros; out(i, j) =
    // ...; out`, the spectra transforms' output since the batched
    // FFT rewrite) was NotFresh, and its caller never freed the
    // result: one 32 / 64 KB field per sp.ifft2 / sp.fft2 call on
    // examples/09_qg_atmosphere (1.25 GB over the run).
    let rec aliasingUse (facts: Map<IRId, FreshReturn>) (lets: (IRId * IRExpr) list) (rid: IRId) (v: IRExpr) =
        StackGuard.check "uses of a returned array" Blade.Ast.noSpan
        let subs = allSubExprsWithExtents v
        // G220: a whole-array REBINDING of r anywhere in the let
        // (a range bound included) hands r someone else's storage
        // (one that copies the cells into r's own pool does not, and an owned move hands
        // r an array nothing else names)
        let keepsOwner (target: IRExpr) (v: IRExpr) = (copyInPlaceAssign target v).IsSome || (ownedMoveAssign target v).IsSome
        let rebinds = subs |> List.exists (fun e -> match e with IRAssign (LVVar t as target, v) -> t = rid && not (keepsOwner target v) | _ -> false)
        let refs = subs |> List.sumBy (fun e -> match e with IRVar (i, _) when i = rid -> 1 | _ -> 0)
        let cellAccesses =
            subs |> List.sumBy (fun e ->
                match e with
                | IndexOfNamed (i, _, _, _) when i = rid ->
                    (match inferExprType e with
                     | IRTScalar _ | IRTUnitAnnotated (IRTScalar _, _) -> 1
                     | _ -> 0)
                // (the target of such an assignment)
                | IRAssign (LVVar t as target, v) when t = rid && keepsOwner target v -> 1
                // a length, which the check of a cell read of a
                // run-time axis asks for (gap G515)
                | IRExtent (IRVar (i, _), _) when i = rid -> 1
                // ... and the length of a ragged row (gap G625)
                | IRExtent (IRIndex (IRVar (i, ArrayElem at), _, _), _) when i = rid && isTwoLevelRagged at -> 1
                | _ -> 0)
        // gap G221 (Codex diff review d71e628b round 5): a callable
        // named here that CAPTURES r (transitively) may export it
        // (`function keep(k) = { saved.a = y; k }` then `keep(0)`):
        // a second holder the reference census cannot see
        let captured =
            let rec capturesR (seen: Set<IRId>) (id: IRId) =
                not (seen.Contains id)
                && (match resolveCallable (IRVar (id, IRTUnit)) with
                    | Some c ->
                        c.Captures |> List.exists (fun cap -> cap.Id = rid || capturesR (seen.Add id) cap.Id)
                    | None -> false)
            subs |> List.exists (fun e -> match e with IRVar (i, _) -> capturesR Set.empty i | _ -> false)
        // ... but only when the let may RETAIN through it (the
        // retention facts follow the capturing callable's body and
        // a closure handed to a storing callee): a pure local
        // reader (`let n = read(0)`) dies with the frame and keeps
        // the producer fresh (Codex diff review round 6)
        // A ROW view formed inside a statement that yields nothing and
        // keeps nothing (a recursion's time loop handing `w(n - 1)` to
        // its step) dies with the statement.
        // A value that holds no storage, or is a new pool of cells that
        // hold none, cannot name r's pool however it reads r (`let s =
        // reduce(r, (+))`, `let d = doubled(r)`, gap G715): when it also
        // writes nothing (a call could rebind r) and keeps nothing.
        let readsOnly () =
            let ty = inferExprType v
            (Blade.Optimize.holdsNoStorage ty && not (Blade.IRLift.isArrayStage v)
             || (ownsItsPool facts lets v
                 && (match stripUnits ty with
                     | ArrayElem at -> namesNoStorage false at.ElemType
                     | _ -> false)))
            && not (exprMayWrite v) && not (exprMayRetain v)
        let onlyIndexed () =
            (subs |> List.sumBy (fun e -> match e with IndexOfNamed (i, _, _, _) when i = rid -> 1 | _ -> 0)) = refs
        let passing () = isUnitExpr v && onlyIndexed () && not (exprMayRetain v)
        // A statement of several (`if n > 4 then { let t = f(x); x = t } else ..`) is
        // judged by its parts: a let of an arm as a let of the body.
        // Any other statement is one use, judged above.
        let byParts () =
            let parts =
                match v with
                | IRIf (c, a, b) when isUnitValue v -> [ c; a; b ]
                | IRLet (_, w, rest) when isUnitValue v -> [ w; rest ]
                | IRForRange (_, lo, hi, body) -> [ lo; hi; body ]
                | _ -> []
            parts.IsEmpty || parts |> List.exists (aliasingUse facts lets rid)
        (rebinds || (captured && exprMayRetain v) || (refs > cellAccesses && not (passing ()) && not (readsOnly ())))
        && byParts ()
    let movedBack (id: IRId) (target: IRId) =
        (emission ()).Facts.OwnedMoveLent.Value.Contains id && Map.tryFind id (ownedMoveAssignsCell ()).Value = Some target
    let classify (facts: Map<IRId, FreshReturn>) (lets: (IRId * IRExpr) list) (retExpr: IRExpr) : FreshReturn =
        let freshCallable (c: IRCallable) = Map.tryFind c.Id facts = Some FreshPool
        let freshCallee (f: IRExpr) =
            match resolveCallable f with
            | Some c -> freshCallable c
            | None -> false
        // a returned `<$>` stage is bound to a let of its own first (G628)
        let isLifted (e: IRExpr) = isLifted e || stageOwnsItsPool lets e
        if isLifted retExpr || copiedChoiceWith freshCallable lets retExpr || freshCallChoice freshCallee retExpr then FreshPool
        else
            match retExpr with
            | IRVar (rid, _) ->
                // `return r` where r is bound to a lifted form AND appears in no
                // OTHER let's value: the let's storage IS the return value, and
                // no second name can be holding it. An alias-shaped second use
                // (`let s = r(0)` before the return) demotes to NotFresh.
                // A recursion is bound twice: `let rec w` is `let w = { let buf =
                // uninit; ..; buf }`, one storage under two names that are both
                // this body's. The root carries the rule, its one alias aside.
                let root =
                    match lets |> List.tryPick (fun (id, v) -> if id = rid then Some v else None) with
                    | Some (IRVar (src, _) as named) when src <> rid && not (copiesOuterArray lets rid named) && lets |> List.exists (fun (id, _) -> id = src) -> src
                    | _ -> rid
                let boundToLifted = lets |> List.exists (fun (id, v) -> id = root && (ownsItsPool facts lets v || copiesOuterArray lets id v))
                // A second name that dies with the body (`let r = pick(k, x)`, a row of x)
                // is no holder once the body has returned: every use of it keeps nothing, or
                // makes another such name (gap G964).
                let rec diesHere (seen: Set<IRId>) (id: IRId, v: IRExpr) =
                    not (seen.Contains id) && not ((reboundVarIdsCell ()).Value.Contains id)
                    && (match v, inferExprType v with
                        | (IRApp (IRVar _, _, _) | IRIndex _), ArrayElem at -> Blade.Optimize.holdsNoStorage at.ElemType
                        | _ -> false)
                    && not (exprMayWrite v) && not (exprMayRetain v)
                    && lets |> List.forall (fun (j, w) -> j = id || not (aliasingUse facts lets id w) || diesHere (seen.Add id) (j, w))
                let otherUses =
                    lets |> List.filter (fun (id, v) ->
                        not (diesHere (Set.singleton rid) (id, v)) &&
                        // (`x = pick(k, x)`: what the call hands back of x goes back to x)
                        not (movedBack id root)
                        // (`let mut m = r`, r returned: m has a copy, since r is read after it)
                        && not (modul.MutableArrayLets.Contains id && (match v with IRVar (src, ty) -> (src = rid || src = root) && id <> rid && isPlainDensePool ty | _ -> false))
                        && ((id <> rid && aliasingUse facts lets rid v)
                            || (root <> rid && id <> root && id <> rid && aliasingUse facts lets root v)))
                if boundToLifted && List.isEmpty otherUses then FreshPool else NotFresh
            // An interior view of a scope-local array is no longer returned as
            // a view: genFuncBodyScoped's return arm copies the slice into its
            // own pool (see returnedInteriorView), so the caller DOES own the
            // storage it receives. Classifying it NotFresh here would leave the
            // caller-side free off and simply move the leak one frame out.
            | IRIndex _ when (returnedInteriorView lets retExpr).IsSome || returnedRowOfCall freshCallable retExpr -> FreshPool
            // A returned `stack(...)` / `join(...)` leaves in the fresh `__retN`
            // pool the statement-shaped return arm materializes (a dense alloc
            // plus per-source copies, spared from this frame's frees), so the
            // CALLER owns it. NotFresh here leaked one result per call: the
            // recursion step of examples/09_qg_atmosphere returns its stacked
            // state, and the time loop copied it into the trajectory row and
            // dropped it, every step (1.07 GB over the run).
            | IRStack _ | IRJoin _ | IRSubset _ -> FreshPool
            | IRApp (f, _, _) ->
                match resolveCallable f with
                | Some c when freshCallable c -> FreshPool
                | _ -> NotFresh
            // Params, captures, IRIndex/IRCurry views, IRIf/IRMatch,
            // IRTuple, materializer forms, unresolved callees: all NotFresh.
            | _ -> NotFresh
    let membersOf (facts: Map<IRId, FreshReturn>) = membersMadeWith (fun c -> Map.tryFind c.Id facts |> Option.defaultValue NotFresh)
    // The storage a call or a join makes for the members of its tuple: the types,
    // when each member is an array of its own (gap G963).
    let carrierMembers (facts: Map<IRId, FreshReturn>) (lets: (IRId * IRExpr) list) (id: IRId) : (FreshReturnMember * IRType) list =
        match lets |> List.filter (fun (l, _) -> l = id) with
        // (one whose members are stored to holds other arrays by now, gap G981)
        | [ (_, made) ] when (membersOf facts made).IsSome -> if isStoredTo lets id then [] else (membersOf facts made).Value
        | [ (_, join) ] when joinMakesItsArrays lets join && not (isStoredTo lets id) ->
            (match stripUnits (inferExprType join) with
             | IRTTuple ts -> ts |> List.mapi (fun i t -> ([ TupleReturnMember i ], t))
             | _ -> [])
        | _ -> []
    let closedFrames = (emission ()).Facts.ClosedFrames.Value
    let keepsNothing (c: IRCallable) = closedFrames.Contains c.Id || (emission ()).Facts.ClosedWithoutLets.Value.Contains c.Id
    let inCall = originsInCall modul
    let originsOf (facts: Map<IRId, FreshReturn>) (f: IRCallable) (lets: (IRId * IRExpr) list) (e: IRExpr) : ArrayOrigins option =
        // (a member of what a call or a join made: the rest of it is held to the end)
        let owns (v: IRExpr) =
            ownsItsPool facts lets v
            || (match v with
                | IRTupleProj _ | IRFieldAccess _ ->
                    (match memberOrigin lets v with
                     | Some (carrier, path) -> carrierMembers facts lets carrier |> List.exists (fst >> (=) path)
                     | None -> false)
                | _ -> false)
        let carries (v: IRExpr) (path: FreshReturnMember) =
            match membersOf facts v with
            | Some members -> members |> List.exists (fst >> (=) path)
            | None ->
                joinMakesItsArrays lets v
                && (match path, stripUnits (inferExprType v) with
                    | [ TupleReturnMember i ], IRTTuple ts -> i < ts.Length
                    | _ -> false)
        // the arguments a call may hand back, whole or as a member of what it returns
        let lentBy (v: IRExpr) (path: FreshReturnMember) : (IRExpr list * bool) option =
            match v with
            | IRApp (g, args, _) when (rowDestPlanOf g).IsNone ->
                let handed (positions: int list) = positions |> List.map (fun i -> List.item i args)
                (match resolveCallable g |> Option.filter (fun c -> c.Params.Length = args.Length) |> Option.bind (fun c -> Map.tryFind c.Id facts) with
                 | Some (LentOrNew (positions, mayBeNew)) when path.IsEmpty -> Some (handed positions, mayBeNew)
                 | Some (LentMembers members) ->
                     members |> List.tryFind (fun m -> m.Path = path) |> Option.map (fun m -> (handed m.Positions, m.MayBeNew))
                 | _ -> None)
            | _ -> None
        if keepsNothing f then inCall owns (copiesOuterArray lets) carries lentBy f e else None
    // ... where it is one the call made, whichever it is: the places that make it
    let sourcesOf (facts: Map<IRId, FreshReturn>) (f: IRCallable) (lets: (IRId * IRExpr) list) (e: IRExpr) : Set<int> option =
        originsOf facts f lets e |> Option.filter _.Handed.IsEmpty |> Option.map _.Places
    let madeByTheCall facts f lets e = (sourcesOf facts f lets e).IsSome
    // ... and nobody but the return names it: every let that reads the carrier, or a
    // name for a member of it, reads cells or keeps nothing (aliasingUse's rule).
    let carrierStaysPrivate (facts: Map<IRId, FreshReturn>) (lets: (IRId * IRExpr) list) (carrier: IRId) =
        let selects (v: IRExpr) = match v with IRVar _ -> false | _ -> (match memberOrigin lets v with Some (j, _) -> j = carrier | None -> false)
        let names = carrier :: (lets |> List.filter (snd >> selects) |> List.map fst)
        lets |> List.forall (fun (id, v) ->
            id = carrier || selects v || names |> List.forall (fun name -> not (aliasingUse facts lets name v)))
    // `let (a, b) = pair(x); b`: one member handed on whole, the others freed here
    // (ownUnreturnedMembers, asked where the function's array is the caller's)
    let handsOnMember (facts: Map<IRId, FreshReturn>) (lets: (IRId * IRExpr) list) (retExpr: IRExpr) =
        match memberOrigin lets retExpr, inferExprType retExpr with
        | Some (carrier, path), (ArrayElem at as ty) ->
            isPlainDensePool ty && namesNoStorage false at.ElemType
            && lets |> List.exists (fun (l, v) -> l = carrier && (membersOf facts v).IsSome)
            && carrierMembers facts lets carrier |> List.exists (fun (p, t) -> p = path && isPlainDensePool t && returnedTypeOwnsTable t = returnedTypeOwnsTable ty)
            && carrierStaysPrivate facts lets carrier
        | _ -> false
    // A TUPLE OR STRUCT WHOSE ARRAYS ONLY THE CALLER CAN TELL APART (gaps G829, G964): in a
    // function that knows no array outlives its call, each member is an array of the call or
    // one handed in, and two may be one. This body frees every array of its own that does
    // not leave (Scope.FramePools). Dense arrays of lengths the type fixes, and keyed ones.
    let lentMembersOf (facts: Map<IRId, FreshReturn>) (c: IRCallable) (lets: (IRId * IRExpr) list) (retExpr: IRExpr) : FreshReturn =
        let member' (path: FreshReturnMember, value: IRExpr) =
            let ty = inferExprType value
            let layout =
                match ty with
                | ArrayElem at -> namesNoStorage false at.ElemType && not (returnedTypeOwnsTable ty) && (isFreeableKeyedArrayType at || isPlainDensePool ty)
                | _ -> false
            if not layout then None
            else originsOf facts c lets value |> Option.map (fun from -> { Path = path; Type = ty; Positions = Set.toList from.Handed; MayBeNew = not from.Places.IsEmpty })
        let every (members: LentMember option list) = if members |> List.forall Option.isSome then Some (List.choose id members) else None
        let both (a: LentMember list option) (b: LentMember list option) =
            match a, b with
            | Some a, Some b when List.map _.Path a = List.map _.Path b ->
                Some (List.map2 (fun (a: LentMember) (b: LentMember) ->
                        { a with Positions = List.distinct (a.Positions @ b.Positions); MayBeNew = a.MayBeNew || b.MayBeNew }) a b)
            | _ -> None
        // WALKER: whitelist -- the literal each arm makes, a name for one, or what a call returned; default None = "storage of another origin", safe because the caller then frees nothing
        let rec members (seen: Set<IRId>) (e: IRExpr) : LentMember list option =
            StackGuard.check "returned members" Blade.Ast.noSpan
            match snd (Blade.IRLift.peelLetChain e) with
            | IRIf (_, a, b) -> both (members seen a) (members seen b)
            | IRMatch (_, cases) when not cases.IsEmpty -> cases |> List.map (fun k -> members seen k.Body) |> List.reduce both
            | IRTuple _ | IRStructLit _ as lit ->
                returnedMembers lit |> List.filter (fun (_, e) -> not (namesNoStorage false (inferExprType e))) |> List.map member' |> every
            | IRVar (id, _) when not (seen.Contains id) ->
                (match lets |> List.filter (fun (l, _) -> l = id) with
                 | [ (_, v) ] when not (isStoredTo lets id) && not ((reboundVarIdsCell ()).Value.Contains id) -> members (seen.Add id) v
                 // (one with a member stored to: by its members, each of which may be what was stored, gap G981)
                 | [ _ ] ->
                     (match literalOfMembers e with
                      | IRTuple _ | IRStructLit _ as literal -> members (seen.Add id) literal
                      | _ -> None)
                 | _ -> None)
            | IRApp (f, args, _) when (rowDestPlanOf f).IsNone ->
                (match resolveCallable f |> Option.filter (fun g -> g.Params.Length = args.Length) |> Option.bind (fun g -> Map.tryFind g.Id facts) with
                 | Some (FreshMembers made) when made |> List.forall (fun (_, ty) -> not (returnedTypeOwnsTable ty) && not (packedOwnedType ty)) ->
                     Some (made |> List.map (fun (path, ty) -> { Path = path; Type = ty; Positions = []; MayBeNew = true }))
                 | Some (LentMembers lent) ->
                     lent |> List.map (fun m ->
                         let given = m.Positions |> List.map (fun i -> originsOf facts c lets (List.item i args))
                         if given |> List.exists Option.isNone then None
                         else
                             let given = List.map Option.get given
                             Some { m with Positions = given |> List.map _.Handed |> Set.unionMany |> Set.toList; MayBeNew = m.MayBeNew || given |> List.exists (fun g -> not g.Places.IsEmpty) })
                     |> every
                 | _ -> None)
            | _ -> None
        if not (keepsNothing c) then NotFresh
        else
            match members Set.empty retExpr with
            | Some members when members |> List.exists _.MayBeNew -> LentMembers members
            | _ -> NotFresh
    let classifyMember facts (c: IRCallable) lets retExpr =
        let freshCallable (f: IRCallable) = Map.tryFind f.Id facts = Some FreshPool
        // `function outer(x) = kept(x)`: what the callee made is handed on (gap G963)
        match membersOf facts retExpr with
        | Some members -> FreshMembers members
        | None ->
        let storage = returnedMembers retExpr |> List.filter (fun (_, e) -> not (namesNoStorage false (inferExprType e)))
        let copied = copiedChoiceMembersWith freshCallable lets retExpr
        // Every storage-bearing leaf or none (gap G640): parameters and nested
        // carriers are not proved, and two members are two pools only when each is
        // a copy, or a name of its own whose pool `classify` finds no second name
        // for (`(y, y)` is one name, `let s = r; (r, s)` a second one of r).
        // the arrays of this body a member's call may hand back (gap G964)
        let lentBy (value: IRExpr) : IRId list =
            let call =
                match value with
                | IRVar (id, _) when not ((reboundVarIdsCell ()).Value.Contains id) -> soleLet lets id
                | IRApp _ -> Some value
                | _ -> None
            // (whose table of lengths, where one is on the heap, the return does not settle)
            match call |> Option.filter (fun _ -> not (returnedTypeOwnsTable (inferExprType value))) |> Option.bind (lentLocals lets facts) with
            | Some locals when locals |> List.forall (fun id ->
                                let others = lets |> List.filter (fun (l, _) -> match value with IRVar (v, _) -> l <> v | _ -> true)
                                let ty = lets |> List.find (fun (l, _) -> l = id) |> snd |> inferExprType
                                not ((reboundVarIdsCell ()).Value.Contains id) && classify facts others (IRVar (id, ty)) = FreshPool) -> locals
            | _ -> []
        // members of a struct or a tuple the body stored to (`h.a = w; h`, gap G981): each
        // is an array the call made, and no place that made one made another's
        let storedMembers =
            lazy (if not (storage |> List.choose (snd >> memberSelected) |> List.exists (fst >> isStoredTo lets)) then []
                  else
                      match storage |> List.map (fun (_, e) -> sourcesOf facts c lets e) with
                      | sources when sources |> List.forall Option.isSome ->
                          let sources = sources |> List.map Option.get
                          let all = Set.unionMany sources
                          if storage.Length = 1 || (all.Count = List.sumBy Set.count sources && not (all.Contains sharedPlace)) then List.map fst storage else []
                      | _ -> [])
        let proved (memberPath: FreshReturnMember, value: IRExpr) =
          let ty = inferExprType value
          // the caller frees by the type alone, and the cells hold nothing to free
          let layout =
            match ty with
            | ArrayElem at ->
                namesNoStorage false at.ElemType
                && (isFreeableKeyedArrayType at || isTwoLevelRagged at || isPlainDensePool ty || packedOwnedType ty)
            | _ -> false
          let ragged = match ty with ArrayElem at -> isTwoLevelRagged at | _ -> false
          // a packed pool is freed by what its own allocation recorded (noteReturnedPackedMembers),
          // which an assignment to the name or the member hides
          let recorded =
              packedOwnedType ty
              && (match value with
                  | IRVar (id, _) when not ((reboundVarIdsCell ()).Value.Contains id) ->
                      (match soleLet lets id with Some (IRApp _) -> false | Some v -> not (isEagerArrayForm v) | None -> true)
                  | _ -> true)
          match value with
          | _ when List.contains memberPath copied -> Some (memberPath, ty)
          // (a name's table of lengths may be another array's, which the return does not settle)
          | _ when layout && not ragged && not recorded && ((memberSelected value).IsSome || not (returnedTypeOwnsTable ty))
                   && storedMembers.Value |> List.contains memberPath -> Some (memberPath, ty)
          // the one array among numbers, whatever other names it has or had (gap G981);
          // two members could be one array under two of them
          | _ when layout && not ragged && not recorded && storage.Length = 1 && not (returnedTypeOwnsTable ty) && madeByTheCall facts c lets value -> Some (memberPath, ty)
          // a member of what a call or a join of this body made (gap G963)
          | _ when layout && (memberOrigin lets value).IsSome && not (isStoredTo lets (fst (memberOrigin lets value).Value)) ->
            let (carrier, path) = (memberOrigin lets value).Value
            let reused =
                Blade.OptimizePlans.PoolReuseTable.donors ()
                |> Map.exists (fun reuser donor -> reuser = carrier || donor = carrier)
            // (the callee's own type may state its axes otherwise: `-> (A, A)`)
            let sameLayout (t: IRType) =
                match t, ty with
                | ArrayElem made, ArrayElem at ->
                    made.ElemType = at.ElemType && arrayRank made = arrayRank at
                    && isFreeableKeyedArrayType made = isFreeableKeyedArrayType at
                    && isTwoLevelRagged made = isTwoLevelRagged at
                    && packedOwnedType t = packedOwnedType ty
                | _ -> false
            if not reused && carrierMembers facts lets carrier |> List.exists (fun (p, t) -> p = path && sameLayout t)
               && carrierStaysPrivate facts lets carrier then Some (memberPath, ty)
            else None
          // what a call made, or handed back out of this body's own (gap G964),
          // read by nothing that keeps it
          | IRVar (id, _) when layout && not (lentBy value).IsEmpty
                               && lets |> List.forall (fun (l, v) -> l = id || not (aliasingUse facts lets id v)) -> Some (memberPath, ty)
          | IRApp _ when layout && not (lentBy value).IsEmpty -> Some (memberPath, ty)
          | IRVar (rid, _) when layout && not (copiedChoiceWith freshCallable lets value) ->
            let reused =
                Blade.OptimizePlans.PoolReuseTable.donors ()
                |> Map.exists (fun reuser donor -> reuser = rid || donor = rid)
            if not reused
               && (not ragged || bindsRaggedPoolWith freshCallable lets value)
               && classify facts lets value = FreshPool then Some (memberPath, ty)
            else None
          // written in place (gap G715): bound to a let of its own before the
          // return (liftReturnedMembers)
          | _ when layout && isLiftedMember value && not ragged && classify facts lets value = FreshPool -> Some (memberPath, ty)
          | _ -> None
        let names =
            storage |> List.choose (fun (path, e) ->
                match e, memberOrigin lets e with
                | _ when List.contains path copied -> None
                | _, Some (carrier, p) -> Some (carrier, Some p)
                | IRVar (id, _), None -> Some (id, None)
                | _ -> None)
            |> List.append (storage |> List.collect (snd >> lentBy) |> List.map (fun id -> (id, None)))
        let owned = storage |> List.choose proved
        if not storage.IsEmpty && owned.Length = storage.Length && (List.distinct names).Length = names.Length
           && not (exprMayWrite retExpr) && (closedFrames.Contains c.Id || not (exprMayRetain c.Body)) then FreshMembers owned
        else lentMembersOf facts c lets retExpr
    // A FUNCTION THAT MAY HAND A PARAMETER BACK (gap G964): `if k > 0 then x else
    // halved(x)`. Every value the return can be is either storage of such a parameter (the
    // parameter, a row of it, what a call hands back of it), or an array this body made
    // for the return alone. The caller then tells the two apart by comparing pools, so
    // the fact is claimed only when nothing else can come back.
    let classifyLent (facts: Map<IRId, FreshReturn>) (c: IRCallable) (lets: (IRId * IRExpr) list) (retExpr: IRExpr) : FreshReturn =
        let freshCallable (f: IRCallable) = Map.tryFind f.Id facts = Some FreshPool
        let retTy = inferExprType retExpr
        let ragged = match retTy with ArrayElem at -> isTwoLevelRagged at | _ -> false
        let layout =
            match retTy with
            | ArrayElem at -> namesNoStorage false at.ElemType && (isFreeableKeyedArrayType at || ragged || isPlainDensePool retTy)
            | _ -> false
        let subs = lazy (retExpr :: List.map snd lets |> List.collect allSubExprsWithExtents)
        let rebound (id: IRId) =
            (reboundVarIdsCell ()).Value.Contains id
            || subs.Force () |> List.exists (function IRAssign (LVVar t as target, v) -> t = id && (copyInPlaceAssign target v).IsNone | _ -> false)
        let both a b = Option.map2 (fun (p, fresh) (q, fresh') -> (Set.union p q, fresh || fresh')) a b
        let made (e: IRExpr) =
            match e with
            | IRVar _ -> not ragged || bindsRaggedPoolWith freshCallable lets e
            | IRApp (f, _, _) -> not ragged || returnsRaggedPoolWith freshCallable f
            | _ -> false
        let wholeOf (e: IRExpr) =
            match inferExprType e, retTy with
            | ArrayElem at, ArrayElem ret -> arrayRank at = arrayRank ret && isTwoLevelRagged at = ragged
            | _ -> false
        // (positions handed back, may it be new); None: anything else may come back
        // WALKER: whitelist -- the values a returned array may be: arms, names, calls, rows of a parameter; default None = "storage of another origin", safe because the caller then frees nothing
        let rec value (seen: Set<IRId>) (e: IRExpr) : (Set<int> * bool) option =
            StackGuard.check "returned parameter" Blade.Ast.noSpan
            match e with
            | IRIf (_, a, b) -> both (value seen a) (value seen b)
            | IRMatch (_, cases) when not cases.IsEmpty && not (returnedTypeOwnsTable c.RetType) ->
                cases |> List.map (fun k -> value seen k.Body) |> List.reduce both
            | IRVar (id, _) when not (seen.Contains id) ->
                (match c.Params |> List.tryFindIndex (fun p -> p.VarId = id) with
                 // (a parameter that is not `mut` comes back too: `function snap(x: A) =
                 // x |> compute` returns x's storage, and its caller copies where it must)
                 | Some i when (match c.Params[i].Type with ArrayElem _ -> true | _ -> false) && not (rebound id) -> Some (Set.singleton i, false)
                 | Some _ -> None
                 | None ->
                     match lets |> List.filter (fun (l, _) -> l = id) with
                     | [ (_, v) ] ->
                         (match v with
                          // (a choice between the parameter and a new array, under a name, gap G1107)
                          | IRIf _ | IRMatch _ when not (rebound id) && not (returnedTypeOwnsTable c.RetType) && not (freshCallChoice (fun f -> resolveCallable f |> Option.exists freshCallable) v) ->
                              (match value (seen.Add id) v with
                               | Some (_, true) when lets |> List.exists (fun (l, v) -> l <> id && aliasingUse facts lets id v) -> None
                               | known -> known)
                          | IRApp (f, _, _) when not (rebound id) && not (resolveCallable f |> Option.exists freshCallable) ->
                              (match value (seen.Add id) v with
                               // an array the call may have made: this name is the only one
                               | Some (_, true) when lets |> List.exists (fun (l, v) -> l <> id && aliasingUse facts lets id v) -> None
                               | known -> known)
                          | IRIndex _ when not (rebound id) -> value (seen.Add id) v
                          | _ -> if classify facts lets e = FreshPool && made e then Some (Set.empty, true) else None)
                     | _ -> None)
            | IRCompute (IRVar (id, _) as v) when c.Params |> List.exists (fun p -> p.VarId = id) -> value seen v
            | IRApp (f, args, _) ->
                (match resolveCallable f with
                 | Some callee ->
                     (match Map.tryFind callee.Id facts with
                      | Some FreshPool when made e -> Some (Set.empty, true)
                      // (whose new array brings a table exactly when this function's must)
                      | Some (LentOrNew (positions, mayBeNew))
                              when args.Length = callee.Params.Length && (rowDestPlanOf f).IsNone
                                   && returnedTypeOwnsTable callee.RetType = returnedTypeOwnsTable c.RetType ->
                          positions |> List.map (fun i -> value seen (List.item i args))
                          |> List.zip (positions |> List.map (fun i -> List.item i args))
                          |> List.fold (fun acc (arg, known) ->
                              match acc, known with
                              // the argument is the parameter's storage for certain ...
                              | Some (ps, fresh), Some (qs, false) -> Some (Set.union ps qs, fresh)
                              // ... or an array of this body, which nothing else then names:
                              // whichever comes back, the return hands it on (returnedOwnArms)
                              | Some (ps, _), Some (qs, true) when qs.IsEmpty && arg.IsIRVar && wholeOf arg && not (returnedTypeOwnsTable c.RetType) -> Some (ps, true)
                              | _ -> None) (Some (Set.empty, mayBeNew))
                      | _ -> None)
                 | None -> None)
            | IRIndex (IRVar _ as b, _, _) when not ragged && isCopiedSlice e ->
                (match value seen b with
                 | Some (_, false) as whole -> whole
                 | _ -> None)
            | _ -> None
        if not layout then NotFresh
        else
            match value Set.empty retExpr with
            | Some (positions, mayBeNew) when not positions.IsEmpty -> LentOrNew (Set.toList positions, mayBeNew)
            // (`function f(k) = { let mut x = ..; pick(k, x) }`: x's array or a new one;
            // `if up then b else twice(b)`, b a let: b's or the call's; the other name of x)
            | Some (_, true) when not (returnedOwnArms lets retExpr facts).IsEmpty || (returnedOtherName lets retExpr facts).IsSome -> FreshPool
            | _ -> NotFresh
    let rec fix (facts: Map<IRId, FreshReturn>) =
        let facts' =
            unrolled |> List.fold (fun acc (c, (lets, retExpr)) ->
                if Map.containsKey c.Id acc then acc
                else
                    let fact =
                        match c.RetType with
                        | ArrayElem _ ->
                            (match classify acc lets retExpr with
                             | NotFresh when handsOnMember acc lets retExpr && not (exprMayRetain c.Body) -> FreshPool
                             | NotFresh when madeByTheCall acc c lets retExpr -> FreshPool
                             | NotFresh -> classifyLent acc c lets retExpr
                             | fact -> fact)
                        | _ -> classifyMember acc c lets retExpr
                    match fact with
                    | NotFresh -> acc
                    | FreshPool | FreshMembers _ | LentOrNew _ | LentMembers _ -> Map.add c.Id fact acc) facts
        if facts' = facts then facts else fix facts'
    fix Map.empty

/// THE FUNCTIONS THAT HAND UP WHAT THEY RETURN (gaps G964, G981, G1107). The facts above are
/// proofs about one form of return each, and where none holds the caller of the function
/// cannot tell an array the call made from one it handed in, or one member from another. The
/// call itself knows at run time: every array it makes is in its `frame_pools`, those of the
/// return included (popAllocScopeFrees), so when no array outlives the call but in what it
/// returns (computeClosedFrames), the ones the return names are given to the holder of the
/// caller, a hidden last argument, instead of being let go. The caller frees them where that
/// holder ends: the function, the step of a loop, or the one expression the call stands in.
/// If the caller returns them in turn they go up once more. That covers lengths only the run
/// knows, packed and ragged arrays, two members that are one array, and recursion alike.
///
/// Not a function something names other than by calling it: a caller through a function value
/// passes no holder.
let computeHandsUp (modul: IRModule) : Set<IRId> =
    let facts = (emission ()).Facts
    let holdsArray (ty: IRType) = not (Blade.Optimize.holdsNoStorage ty)
    // (a closure alone needs no holder of the caller's)
    let rec holdsAnArray (t: IRType) =
        match stripUnits t with
        | ArrayElem _ -> true
        | IRTTuple ts -> ts |> List.exists holdsAnArray
        | IRTNamed n -> IR.tryLookupStructFieldsByName n |> Option.exists (List.exists (snd >> stripUnits >> function ArrayElem _ -> true | _ -> false))
        | _ -> false
    let candidates =
        modul.Functions |> List.filter (fun f ->
            (facts.ClosedFrames.Value.Contains f.Id || facts.ClosedWithoutLets.Value.Contains f.Id
             || (facts.ClosureFrames.Value.Contains f.Id && holdsAnArray (match f.RetType with IRTInfer _ -> inferExprType f.Body | t -> t)))
            && freshReturnOf (IRVar (f.Id, IRTUnit)) = NotFresh
            && holdsArray (match f.RetType with IRTInfer _ -> inferExprType f.Body | t -> t)
            && f.NativeBody.IsNone
            // (a closure that assigns its maker's arrays holds what it makes in the maker's holder)
            && not (f.Captures |> List.exists (fun c -> facts.FrameTargets.Value.ContainsKey c.Id)))
        |> List.map _.Id |> Set.ofList
    if candidates.IsEmpty then candidates
    else
        let (named, called) = (System.Collections.Generic.Dictionary<IRId, int>(), System.Collections.Generic.Dictionary<IRId, int>())
        let count (table: System.Collections.Generic.Dictionary<IRId, int>) (id: IRId) =
            table[id] <- (match table.TryGetValue id with | true, n -> n + 1 | _ -> 1)
        let visit (e: IRExpr) =
            e |> Blade.IRLift.iterWithTypeChannel (fun n ->
                match n with
                | IRApp (IRVar (f, _), _, _) when candidates.Contains f -> count called f
                | IRVar (f, _) when candidates.Contains f -> count named f
                // the kernel of a map of rows is called by name, and the row is copied where it
                // is made (holdRowArrays); its loop names it a second time
                | IRApplyCombinator info when (match info.OutputType with ArrayElem _ as ty -> isPlainDensePool ty | _ -> false) ->
                    let kernel (k: IRExpr) = match k with IRVar (f, _) when candidates.Contains f -> count called f | _ -> ()
                    kernel info.Kernel
                    (match info.Loop with IRObjectFor o -> kernel o.Kernel | _ -> ())
                | _ -> ())
        for f in modul.Functions do
            visit f.Body
            for x in Blade.IRLift.callableTypeExtentExprs f do visit x
        for b in modul.Bindings do
            visit b.Value
            for x in Blade.IRLift.moduleSideOperands modul b.Id do visit x
        candidates |> Set.filter (fun f ->
            match named.TryGetValue f, called.TryGetValue f with
            | (true, n), (true, c) -> n = c
            | _ -> false)

/// Caller ownership of the arrays a call hands over in a tuple or a struct
/// (FreshMembers), or a choice between such calls. Each member is registered THROUGH
/// the carrier, once, as the storage of the carrier's let, so the escape analysis
/// answers for it as for any array a let owns (computeScopeEscapes: a name for a
/// member reads the carrier, so what pins the name pins the carrier). Declined here is
/// what that analysis does not ask: a carrier or a member some assignment re-points,
/// and one handed to a call that may write, whose `mut` parameter could re-point the
/// wrapper the free reads.
let ownedReturnMembers (scopeLets: (IRId * IRExpr) list) (retExpr: IRExpr)
        : Map<IRId, (FreshReturnMember * IRType) list> =
    let carriers =
        scopeLets |> List.choose (fun (id, v) ->
            membersMade v
            // (those only this scope can tell from what it handed in, registerReturnedMembers)
            |> Option.orElseWith (fun () -> mayBeNewMembers v |> Option.map (List.map (fun (m, _) -> (m.Path, m.Type))))
            |> Option.map (fun members -> (id, members)))
    if carriers.IsEmpty then Map.empty
    else
    let subs = (scopeLets |> List.map snd) @ [ retExpr ] |> List.collect allSubExprsWithExtents
    let selections = (scopeLets @ (subs |> List.choose (function IRLet (id, v, _) -> Some (id, v) | _ -> None)))
    let repointed = (reboundVarIdsCell ()).Value
    let admit (cid: IRId) =
        // the carrier, and the names of its members
        let names =
            let rec grow (names: Set<IRId>) =
                let more = selections |> List.fold (fun (s: Set<IRId>) (id, v) -> if (returnedMemberPath s.Contains v).IsSome then Set.add id s else s) names
                if more.Count = names.Count then names else grow more
            grow (Set.singleton cid)
        let whole (e: IRExpr) = (returnedMemberPath names.Contains e).IsSome && not (Blade.Optimize.holdsNoStorage (inferExprType e))
        Set.isEmpty (Set.intersect names repointed)
        && not (subs |> List.exists (function IRApp (_, args, _) as call -> List.exists whole args && exprMayWrite call | _ -> false))
    carriers |> List.filter (fst >> admit) |> Map.ofList

/// Does this let's value OWN a freshly allocated pool that nothing else in the
/// scope can reach? Only such a value STOPS escape propagation: when the binding
/// escapes, its inputs need not also be pinned. The classification is the ONE
/// exhaustive definition in IR.fs (`isFreshPoolFormWith`, shared with the
/// optimizer's pool-reuse planner); a call is fresh when its callee's fresh-
/// return fact says so.
let isFreshPoolForm (e: IRExpr) : bool =
    isFreshPoolFormWith (fun f -> freshReturnOf f = FreshPool) e || forcedChoiceOwnsItsPool e || returnsFreshChoice e

/// May a binding whose value is a bare reference to a scope-local STAGING let be
/// emitted as a plain ALIAS, instead of genVarAliasBinding's defensive deep copy?
///
/// The copy exists because an ASSIGNABLE binding must not share storage with a
/// value some other name can still reach: `let mut a = Z` followed by
/// `a(i) = ...` would otherwise corrupt `Z`. When the source is a scope-local
/// staging let that SOLELY OWNS a freshly allocated pool, there is no `Z` to
/// protect and the copy is pure duplication -- and that is precisely the
/// recursive-array elaboration's shape (`{ let buf = zeros(...); ...; buf }`),
/// whose double materialization cost 2x the resident footprint of every
/// `let rec` trajectory.
///
/// `scopeLets` is the enclosing let list: a block's own chain at module level,
/// or the FLATTENED function body inside a frame (genFuncBody's deepUnroll
/// dissolves the block, so the same shape arrives as an ordinary sibling let).
/// `selfId` is the alias binding's own id where it appears in that list, so it
/// is not counted as a rival name. Conditions:
///  (1) the staging let OWNS its pool (isFreshPoolForm: a view/alias value could
///      be sharing a USER binding's storage, which the copy exists to protect);
///  (2) no assign in the scope can have leaked that storage to a target OUTSIDE
///      the scope (an outer whole-array or row assign aliases pools; assigns
///      whose target is scope-internal die with the scope); and
///  (3) no OTHER let in the scope is a bare reference to the same staging let.
///      Two aliases of one pool would each act as its owner, so a write through
///      either would be visible through the other. A block chain cannot pose
///      this (it has exactly one value, which is not itself one of `scopeLets`);
///      a flattened function body can.
///  (4) nothing evaluated AFTER the alias reads the staging let, directly or
///      through a let derived from it (a deferred combinator or lambda bound
///      before the alias reads its operand only where it is consumed). After
///      the alias, a write through it is a write to the source's pool, so a
///      later read of the source would see it (N1: `let q = x * 2.0; let mut
///      q2 = q; q2(0) = 100.0; q(0)` returned 100.0 where the interpreter's
///      copy gives 2.0). "After" is the lets following `selfId` in `scopeLets`
///      plus `tailExprs` (a function body's return expression). A block chain
///      (selfId = None) is the source's last mention by construction: its value
///      IS the reference and nothing in the chain follows it. Derivation is
///      over-approximated (any let whose value mentions the source or a
///      derived let, before or after), which can only keep a copy.
let canAliasStagingLet (scopeLets: (IRId * IRExpr) list) (selfId: IRId option) (srcId: IRId) (tailExprs: IRExpr list) : bool =
    let scopeIds = scopeLets |> List.map fst |> Set.ofList
    // G220 (Codex diff review): a read inside a type-carried expression (a
    // range bound the C++ lane evaluates) is a read too
    // Gap G221 (Codex diff review d71e628b round 4): a CALLABLE named here
    // reads its captures whenever it runs -- a closure built before the alias
    // (`let read = lambda(k) -> reduce(boxes(k).a, (+))`) observes the source
    // after it -- so the reads close over captures, transitively.
    let refsWithExtents (e: IRExpr) =
        let direct = (e :: Blade.Optimize.embeddedExtentExprs e) |> List.map collectVarRefsIR |> Set.unionMany
        let rec close (acc: Set<IRId>) (work: IRId list) =
            match work with
            | [] -> acc
            | id :: rest ->
                match resolveCallable (IRVar (id, IRTUnit)) with
                | Some c ->
                    let fresh = c.Captures |> List.map (_.Id) |> List.filter (fun x -> not (acc.Contains x))
                    close (Set.union acc (Set.ofList fresh)) (fresh @ rest)
                | None -> close acc rest
        close direct (Set.toList direct)
    let derived =
        let rec grow (acc: Set<IRId>) =
            let acc' =
                scopeLets |> List.fold (fun s (id, v) ->
                    if Some id = selfId || Set.contains id s then s
                    elif Set.isEmpty (Set.intersect (refsWithExtents v) s) then s
                    else Set.add id s) acc
            if acc' = acc then acc else grow acc'
        grow (Set.singleton srcId)
    let readAfterAlias =
        let laterLets =
            match selfId with
            | Some sid ->
                match List.tryFindIndex (fun (id, _) -> id = sid) scopeLets with
                | Some k -> scopeLets |> List.skip (k + 1) |> List.map snd
                | None -> scopeLets |> List.map snd   // self not in scope: assume everything follows
            | None -> []
        (laterLets @ tailExprs)
        |> List.exists (fun e -> not (Set.isEmpty (Set.intersect (refsWithExtents e) derived)))
    let srcOwnsPool =
        scopeLets |> List.exists (fun (id, v) -> id = srcId && isFreshPoolForm v)
    let assignLeaksSrc =
        scopeLets
        |> List.collect (fun (_, v) -> allSubExprsWithExtents v)
        |> List.exists (fun e ->
            match e with
            // A scalar (or storage-free tuple) store cannot export the pools
            // its RHS only reads. In a nested let-rec this target belongs to
            // the inner loop, so targetInScope alone falsely pins the outer
            // buffer. Use the shared storage judgment; retainedElsewhere still
            // checks the complete RHS for retaining calls, and the deep scan
            // below still sees any nested storage-bearing assignments.
            | IRAssign (_, value) when Blade.Optimize.holdsNoStorage (inferExprType value) -> false
            | IRAssign (target, value) when Set.contains srcId (collectVarRefsIR value) ->
                let targetInScope =
                    match target with
                    | LVVar tid -> Set.contains tid scopeIds
                    | LVIndex (IRVar (tid, _), _) -> Set.contains tid scopeIds
                    | _ -> false
                not targetInScope
            | _ -> false)
    let rivalAlias =
        scopeLets
        |> List.exists (fun (id, v) ->
            Some id <> selfId
            && (match v with IRVar (vid, _) -> vid = srcId | _ -> false))
    // (5) gap G221 (m8): no statement of the scope that may RETAIN storage it
    // names (a call storing its argument in a module mut, a retaining kernel;
    // Blade.Optimize.retentionAnalyzer) names the source or a let derived from
    // it -- the retainer would share the pool a write through the alias
    // lands in (`let n = keep(y); let mut z = y; z(0) = 100.0` rewrote saved)
    let retainedElsewhere =
        let retains = retentionChecker ()
        let privates = Set.empty
        ((scopeLets |> List.filter (fun (id, _) -> Some id <> selfId) |> List.map snd) @ tailExprs)
        |> List.exists (fun e ->
            not (Set.isEmpty (Set.intersect (refsWithExtents e) derived))
            && retains scopeIds privates e)
    Set.contains srcId scopeIds && srcOwnsPool && not assignLeaksSrc && not rivalAlias
    && not readAfterAlias && not retainedElsewhere

// Whole-array mut reassignment as copy-into-place.
//
// `STG = t` inside a step function REBINDS the wrapper by default (`STG.data`
// repointed at t's pool, original abandoned), making a captured mut a per-call
// allocation sink: the RHS temp must be escape-seeded, so every step leaks a
// whole array. When the mut is the SOLE OWNER of its pool (no other binding
// names its wrapper, no sub-view, never returned), rebinding and copying are
// OBSERVATIONALLY IDENTICAL -- copy t's elements INTO the mut's existing pool
// (allocated once at main level, never scope-freed) and the RHS temp stays
// iteration-owned, dying with its own scope.
//
// Sole ownership is the entire safety argument, so the position analysis is an
// ALLOWLIST: the mut may occur only as (1) a whole-array assign target, (2) a
// FULL scalar-index base, (3) an `extents` read base, or (4) a reduce/prodsum
// operand. Everything else -- a bare `IRVar` anywhere, a PARTIAL index (a
// sub-view aliasing the pool), any unlisted form -- disqualifies. A missed
// disqualification silently changes numbers; a spurious one only leaves the
// leak in place.
//
// Scope is module-level `let mut` only: a block-local mut is already
// scope-freed at its own frame's exit, with far less to gain.

/// The per-slot literal extents of a plain-dense, statically-shaped array type.
/// None whenever ANY slot is symmetric, compact, ragged, dep-indexed, virtual,
/// dependent, rank>1, or has a non-literal extent -- in all of those the pool
/// cardinality is not the product of the extents, so neither the shape-identity
/// test nor the `std::copy_n` count would be sound.
let internal staticDenseExtents (at: IRArrayType) : int list option =
    if not (isFreeableDenseArrayType at) || at.IsVirtual then None
    else
        let slots =
            at.IndexTypes |> List.map (fun ix ->
                if ix.Rank = 1 && ix.Symmetry = SymNone && ix.IxKind = IxKPlain
                   && List.isEmpty ix.Dependencies then
                    match ix.Extent with
                    | IRLit (IRLitInt n) when n > 0L && n <= int64 System.Int32.MaxValue -> Some (int n)
                    | _ -> None
                else None)
        if List.isEmpty slots || slots |> List.exists Option.isNone then None
        else Some (slots |> List.map Option.get)

/// Values that emit as a REAL C++ array variable owning a fresh pool under the
/// binding's own name -- so `pool_base(<name>.data)` is meaningful. Note the
/// deliberate absence of a bare `IRApplyCombinator` / `IRComposeApply`: those are
/// DEFERRED (their statement arms emit nothing), so the name does not exist yet.
let internal isMaterializedFreshArray (v: IRExpr) : bool =
    match v with
    | IRCompute inner -> isFreshPoolForm inner
    | IRArrayLit _ -> true
    | _ -> isEagerArrayForm v

/// Does `IRVar(mid)` occur anywhere in `e` OUTSIDE the four blessed positions?
/// See the allowlist rationale above; the trailing generic arm recurses through
/// ExprShape, and reaching a bare `IRVar(mid)` there IS the disqualification.
let rec internal occursOutsideBlessedPositions (mid: IRId) (e: IRExpr) : bool =
    let scan (c: IRExpr) = occursOutsideBlessedPositions mid c
    // A slot in which a BARE `IRVar(mid)` is a transient read: accept it there,
    // but keep scanning any other expression that occupies the slot.
    let blessed (c: IRExpr) =
        match c with
        | IRVar (id, _) when id = mid -> false
        | _ -> scan c
    // A blessed slot whose SIBLINGS may write is not a transient read: the
    // reference reading takes the name's storage before the sibling runs (L10,
    // decision-6 reviewer N1), and the C++ lane keeps that order by copying
    // the wrapper ahead of the sibling (`auto __ord1 = arr3; __ord1[swap3(0)]`,
    // renderIndexExpr's write order) -- a copy that shares the pool, so a
    // rebinding copied INTO that pool would show through it (`arr3(swap3(0))`
    // read 7 for 3). Such an occurrence disqualifies, as a bare name does.
    let blessedUnlessSiblingsWrite (c: IRExpr) (siblings: IRExpr list) =
        match c with
        | IRVar (id, _) when id = mid -> siblings |> List.exists exprMayWrite
        | _ -> scan c
    match e with
    | IRVar (id, _) -> id = mid
    | IRAssign (target, value) ->
        (match target with
         | LVVar _ -> false                              // the whole-array write itself
         | LVIndex (b, idxs) -> blessedUnlessSiblingsWrite b idxs || (idxs |> List.exists scan)
         | _ -> scan target)
        || scan value
    | IRIndex (b, idxs, _) ->
        // A FULL read yields a scalar and copies the cell out; a PARTIAL read
        // yields a sub-view that ALIASES the pool (memfree/016's `brow = STG(0)`).
        let isFullRead = (inferExprType e).IsIRTScalar
        (if isFullRead then blessedUnlessSiblingsWrite b idxs else scan b) || (idxs |> List.exists scan)
    | IRExtent (b, _) -> blessed b
    | IRReduce (a, k, i) ->
        blessedUnlessSiblingsWrite a (k :: Option.toList i) || scan k || (match i with Some x -> scan x | None -> false)
    | IRReduceCompute (c, k, i) -> blessedUnlessSiblingsWrite c [ k; i ] || scan k || scan i
    | IRProdSum args ->
        args |> List.indexed |> List.exists (fun (j, a) ->
            blessedUnlessSiblingsWrite a (args |> List.indexed |> List.filter (fun (m, _) -> m <> j) |> List.map snd))
    | ExprShape (children, _) -> children |> List.exists scan

/// Module-level mut array bindings eligible for copy-into-place, mapped to the
/// static element count of their pool. Installed alongside computeFreshReturnFacts
/// (it needs the facts for `isFreshPoolForm`'s IRApp arm, so it must run after).
let computeCopyInPlaceMuts (modul: IRModule) : Map<IRId, int> =
    let exprs =
        (modul.Bindings |> List.map (_.Value))
        @ (modul.Functions |> List.map (_.Body))
    // Both whole-module walks are LAZY: a program with no mut array bindings --
    // the overwhelming majority -- must not pay a tree traversal for a candidate
    // set that turns out empty.
    let allValues =
        lazy ((modul.Bindings |> List.map (fun b -> (b.Id, b.Value)))
              @ (exprs |> List.collect letValuesIn))
    let valueOf (id: IRId) =
        allValues.Force () |> List.tryPick (fun (i, v) -> if i = id then Some v else None)
    let subs = lazy (exprs |> List.collect allSubExprsWithExtents)
    // A `compound`'s operands sit in a side table `exprs` does not hold. Its
    // gather reads a named operand cell by cell; the one alias there is a
    // SNAPSHOT (`let s = arr`, IRLift.snapshotTraversedNames), which a copy
    // into arr's own pool while the predicate runs would show through (G410).
    let compoundSnapshots =
        lazy (modul.CompoundInits |> Map.toList |> List.collect (fun (_, (dense, mask)) -> letValuesIn dense @ letValuesIn mask)
              |> List.choose (fun (_, v) -> match v with IRVar (src, _) -> Some src | _ -> None) |> Set.ofList)
    // (a) array-typed, dense, statically shaped, and owning a pool of its own.
    let candidates =
        modul.Bindings
        |> List.choose (fun b ->
            if not b.IsMutable then None
            else
                match b.Type with
                | ArrayElem at ->
                    match staticDenseExtents at with
                    | Some dims ->
                        let ownsPool =
                            Map.containsKey b.Id modul.RandomInits
                            || (match b.Value with
                                // `let mut a = Z` deep-copies (site 6), so the
                                // binding owns the copy, not Z's pool.
                                | IRVar _ -> true
                                | v -> isMaterializedFreshArray v)
                        if ownsPool then Some (b.Id, (at, dims)) else None
                    | None -> None
                | _ -> None)
    // (c) every whole-array assign to it takes a plain IRVar of a MATERIALIZED
    // array with identical static shape and element type.
    let assignsOk (mid: IRId) (at: IRArrayType) (dims: int list) =
        let rhss =
            subs.Force ()
            |> List.choose (fun e ->
                match e with
                | IRAssign (LVVar tid, value) when tid = mid -> Some value
                | _ -> None)
        not (List.isEmpty rhss)
        && rhss |> List.forall (fun v ->
            match v with
            | IRVar (rid, _) ->
                (match inferExprType v with
                 | ArrayElem rat ->
                     staticDenseExtents rat = Some dims && rat.ElemType = at.ElemType
                 | _ -> false)
                && (match valueOf rid with
                    | Some rv -> isMaterializedFreshArray rv
                    | None -> false)
            | _ -> false)
    candidates
    |> List.choose (fun (mid, (at, dims)) ->
        // (b) sole ownership: no alias-shaped occurrence anywhere in the module.
        if exprs |> List.collect (fun e -> e :: Blade.Optimize.embeddedExtentExprs e) |> List.exists (occursOutsideBlessedPositions mid) then None
        elif (compoundSnapshots.Force ()).Contains mid then None
        elif not (assignsOk mid at dims) then None
        else Some (mid, dims |> List.fold (*) 1))
    |> Map.ofList

/// The unfilled buffers of function bodies that are assigned whole arrays (`own =
/// <a copy of snap(x)>`, an arm of Lowering.fillAskedArms; gap G964), mapped to their
/// cell counts: each such assignment copies the cells into the pool the buffer has.
/// As a pointer move it left that pool to nobody. The buffer is minted unfilled, so
/// no name shares it before; a copy instead of a shared array is what the assignment
/// means (formalism 2.7). Shapes known at compile time only, the value a name of the
/// same shape, outside loops (where the move is the cheaper form), and named in one
/// body.
let computeCopiedBuffers (modul: IRModule) : Map<IRId, int> =
    let homes = System.Collections.Generic.Dictionary<IRId, int>()
    let buffers = System.Collections.Generic.Dictionary<IRId, IRArrayType * int list>()
    let assigned = ResizeArray<IRId * IRExpr * bool>()
    let rec walk (home: int) (inLoop: bool) (e: IRExpr) : unit =
        StackGuard.check "copied buffers" Blade.Ast.noSpan
        match e with
        | IRVar (id, _) ->
            homes[id] <- (match homes.TryGetValue id with | true, h when h <> home -> -1 | _ -> home)
        | IRForRange (_, lo, hi, body) -> walk home inLoop lo; walk home inLoop hi; walk home true body
        | _ ->
            (match e with
             | IRLet (id, IRUninit (ArrayElem at), _) ->
                 (match staticDenseExtents at with Some dims -> buffers[id] <- (at, dims) | None -> ())
             | IRAssign (LVVar t, v) -> assigned.Add ((t, v, inLoop))
             | _ -> ())
            let (ExprShape (kids, _)) = e
            for k in kids do walk home inLoop k
    modul.Functions |> List.iteri (fun k f ->
        for e in f.Body :: Blade.Optimize.embeddedExtentExprs f.Body do walk k false e
        for c in f.Captures do walk k false (IRVar (c.Id, c.Type)))
    assigned |> Seq.groupBy (fun (t, _, _) -> t)
    |> Seq.choose (fun (t, sites) ->
        match buffers.TryGetValue t, homes.TryGetValue t with
        | (true, (at, dims)), (true, home) when home >= 0 ->
            let copies =
                sites |> Seq.forall (fun (_, v, inLoop) ->
                    not inLoop
                    && (match v, inferExprType v with
                        | IRVar (r, _), ArrayElem rat -> r <> t && staticDenseExtents rat = Some dims && rat.ElemType = at.ElemType
                        | _ -> false))
            if copies then Some (t, dims |> List.fold (*) 1) else None
        | _ -> None)
    |> Map.ofSeq

// Whole-array reassignment as an OWNED MOVE (gap G92).
//
// `T = R` on an array binding compiled to a raw wrapper move (`T = R;`): T's
// previous pool was dropped on the floor, and because the move made T and R
// share storage, computeScopeEscapes pinned BOTH -- so neither was freed at
// the scope's exit either. A `let mut` reassigned in a function leaked every
// pool it ever held; the leading-axis fold desugar (`acc = nxt` per step)
// leaked one slice per step. Copy-into-place (above) covers only module-level
// muts that are never even READ by a map.
//
// The owned move frees T's previous pool, THEN takes R's: `deallocate(T);
// T = R;`. R's storage now belongs to T, so R is spared from its own scope's
// frees and T is freed at ITS scope's exit like any owned pool (whatever it
// then holds). Sound exactly when T's previous pool has no other holder and R's
// pool has no other name -- an ALLOWLIST, every condition positive, fail
// closed (a refused candidate keeps the pointer move and both pins):
//   * T is a let / module binding in ONE home (main's top level, or one
//     function / lambda body) whose value OWNS a dense `allocate<>` pool: a
//     computed map (`IRCompute` of a combinator), an array literal, or a call
//     whose callee's fresh-return fact is FreshPool (site 3's trust); dense,
//     plain, no symmetry, not virtual. Never a parameter, never an alias.
//   * T occurs only in its home, or in the narrow synchronous reference-capture
//     regime certified by capturedOwner below, and in each body only (1) as a
//     whole-array assign target whose value is an admitted R, (2) the base of a
//     FULL scalar read or an element store, an `extents` read, a fold / prodsum
//     operand, (3) anywhere inside the value of a let that is itself a
//     materialized fresh pool (`isMaterializedFreshArray`: T is read into a new
//     pool, never aliased), except as an assign value or an argument of a call
//     that may write, (4) an argument of a write-free call whose result is a
//     scalar or a FreshPool dense array, (5) a function body's bare return
//     value, or (C++) one member of its returned literal. Every other position -- an alias `let b = T`, a row view `T(0)`,
//     a deferred map, a tuple, a branch value -- refuses.
//   * every R is a let of the SAME home whose value owns a dense `allocate<>`
//     pool of T's element type and rank, referenced EXACTLY ONCE in the module
//     (by the assign), and bound under the same enclosing loops as the assign
//     (so R is fresh every time the assign runs).
//   * neither is a scratch-reuse donor / reuser (PoolReuseTable) or a
//     provider / random / compound / sparse constructor site.
// The emitter re-verifies at the site (both registrations are dense
// `deallocate<..., nullptr>` pools) and otherwise falls back to the pointer
// move with T pinned again -- the pre-G92 emission. `blade plan` rule
// `owned-move v1`; BLADE_OWNED_MOVE=0 restores the pointer move everywhere.

/// The values of a struct literal's fields.
let private (|NamedValues|) (fields: (string * IRExpr) list) : IRExpr list = List.map snd fields

/// The admitted owned moves, `R -> T`; the targets a kernel captures; the values that
/// may be the target's own array handed back (OwnedMoveLent); the targets whose previous
/// array another name of the body may stand for (OwnedMoveHeld); and the targets' names
/// in the plan.
type OwnedMoves =
    { Moves: Map<IRId, IRId>; Captured: Set<IRId>; Lent: Set<IRId>; Held: Set<IRId>; Ragged: Set<IRId>; Subjects: Map<IRId, string> }

/// The G92 analysis: admitted owned moves (see above). `lends`: admit `x = pick(k, x)`
/// too, where the call may hand x's own array back (mayBeNewCall, gap G964) and the
/// emitter compares the two at the move; and `x = fresh(x)` where another name of the
/// same function body may stand for the array x held (`let r = pick(k, x)`, a row, a
/// kernel that reads x): the emitter keeps that array until the body ends, where
/// computeScopeEscapes proves that nothing of it leaves. `report`: tell the plan.
let computeOwnedMoveAssigns (lends: bool) (report: bool) (modul: IRModule) : OwnedMoves =
    let recordCodegenDecision (rule: string) (subject: string) (outcome: Blade.Effects.DecisionOutcome) (evidence: string list) =
        if report then recordCodegenDecision rule subject outcome evidence
    // Every whole-array assign anywhere, by home (0 = main's top level, k > 0
    // the k-th function body), with the loops enclosing it. A specialized
    // clone shares its origin's let ids, so every fact is keyed by HOME.
    let homes : (int * string * IRExpr list) list =
        (0, "main", modul.Bindings |> List.collect (fun b ->
            Blade.Optimize.bindingPayload modul b @ Blade.Optimize.irTypeExtentExprs b.Type))
        :: (modul.Functions |> List.mapi (fun k f ->
            let types = f.RetType :: (f.Params |> List.map _.Type) @ (f.Captures |> List.map _.Type)
            (k + 1, f.SourceName, f.Body :: (types |> List.collect Blade.Optimize.irTypeExtentExprs))))
    let assigns = System.Collections.Generic.List<int * IRId * IRExpr * IRId list>()
    let lets = System.Collections.Generic.Dictionary<int * IRId, IRExpr * IRId list>()
    let refHomes = System.Collections.Generic.Dictionary<IRId, Set<int>>()
    let refCount = System.Collections.Generic.Dictionary<int * IRId, int>()
    let letBodies = System.Collections.Generic.Dictionary<int * IRId, IRExpr>()
    let rec walk (home: int) (loops: IRId list) (e: IRExpr) =
        StackGuard.check "owned moves" Blade.Ast.noSpan
        match e with
        | IRVar (id, _) ->
            refCount[(home, id)] <- (match refCount.TryGetValue((home, id)) with | true, n -> n + 1 | _ -> 1)
            refHomes[id] <- (match refHomes.TryGetValue id with | true, s -> Set.add home s | _ -> Set.singleton home)
        | IRForRange (vid, lo, hi, body) ->
            walk home loops lo; walk home loops hi; walk home (vid :: loops) body
        | IRLet (id, v, body) ->
            if not (lets.ContainsKey((home, id))) then
                lets[(home, id)] <- (v, loops)
                letBodies[(home, id)] <- body
            walk home loops v; walk home loops body
        | _ ->
            (match e with
             | IRAssign (LVVar tid, v) ->
                 (match inferExprType v with
                  | ArrayElem _ -> assigns.Add((home, tid, v, loops))
                  | _ -> ())
             | _ -> ())
            let (ExprShape (kids, _)) = e
            for k in kids do walk home loops k
    for (home, _, es) in homes do
        // G220: the expressions a type carries (a range bound) run too
        for e in es do
            walk home [] e
            for x in Blade.Optimize.embeddedExtentExprs e do walk home [] x
    // The comparison in front of an assignment (Lowering.settleStatedLengths)
    // reads the value's length, not its pool: not a second use of it.
    let comparedOnly (home: int) (id: IRId) =
        // WALKER: spine -- the comparisons between a value's let and its assignment; default = "not that shape", safe because every reference then counts and the move declines
        let rec at (e: IRExpr) =
            match e with
            | IRLet (_, Blade.Lowering.StatedLengthCheck (struct (IRVar (v, _), _, _)), rest) -> (if v = id then 1 else 0) + at rest
            | IRLet (_, IRAssign (LVVar _, IRVar (v, _)), _) when v = id -> 0
            | _ -> System.Int32.MinValue / 2
        match letBodies.TryGetValue((home, id)) with
        | true, b -> max 0 (at b)
        | _ -> 0
    // A forwarded capture is a reference even if this body's syntax does not
    // read it directly. Callable bodies and type payloads are separate channels.
    for (k, f) in modul.Functions |> List.indexed do
        for c in f.Captures do
            refHomes[c.Id] <- Set.add (k + 1) (match refHomes.TryGetValue c.Id with true, hs -> hs | _ -> Set.empty)
    if assigns.Count = 0 then { Moves = Map.empty; Captured = Set.empty; Lent = Set.empty; Held = Set.empty; Ragged = Set.empty; Subjects = Map.empty }
    else
    let bindingById = modul.Bindings |> List.map (fun b -> (b.Id, b)) |> Map.ofList
    let replayedLets =
        lazy (modul.Bindings |> List.filter IR.isRecReplayBinding
              |> List.collect (fun b -> letValuesIn b.Value |> List.map fst) |> Set.ofList)
    let homeName (h: int) = homes |> List.pick (fun (k, n, _) -> if k = h then Some n else None)
    let nameOf (id: IRId) = match Map.tryFind id bindingById with Some b -> b.Name | None -> (localVarName id)
    // The definition of `id` in `home`: a module binding (main) or a let.
    let defIn (home: int) (id: IRId) : (IRExpr * IRId list) option =
        match Map.tryFind id bindingById with
        | Some b when home = 0 -> Some (b.Value, [])
        | _ ->
            match lets.TryGetValue((home, id)) with
            | true, d -> Some d
            | _ -> None
    let denseOwnedType (t: IRType) =
        match t with
        | ArrayElem at ->
            isFreeableKeyedArrayType at
            || (isFreeableDenseArrayType at && not at.IsVirtual
                && classifyOutputStorage t = AllocDense
                && not (hasRealSymmetry (buildSymmVec t)))
        | _ -> false
    // A value that OWNS a dense allocate<> pool (the forms the emitter
    // registers as `deallocate<..., nullptr>` storage).
    // (Through a block value's let prefix: `let acc = { let s = G(0); s <@> id
    // |> compute }` -- the leading-axis fold's private copy -- owns its tail's
    // pool; the prefix lets are scoped inside the value.)
    // WALKER: whitelist -- admits values that own a fresh dense pool (computed map, literal, FreshPool call, through a let prefix); default false = "not an owner", safe because the owned-move plan then declines and keeps the pointer move (leak, gap G92)
    let rec ownsDensePool (v: IRExpr) =
        match v with
        | IRLet (_, _, body) -> ownsDensePool body
        | IRCompute (IRApplyCombinator _ as map)
        | IRCompute (IRComposeApply _ as map) -> isFreshPoolForm map
        | IRArrayLit _ | IRFiltered _ -> true
        | IRApp (f, _, _) | IRCompute (IRApp (f, _, _)) -> freshReturnOf f = FreshPool
        | IRIf _ | IRMatch _ -> returnsFreshChoice v
        | _ -> false
    // A packed pool (gap G981) moves only between a target and a value that each own
    // theirs outright, of one type: the layout goes with the name that frees it.
    let packedPair (tv: IRExpr) (rv: IRExpr) =
        packedOwnedType (inferExprType tv) && ownsDensePool tv && ownsDensePool rv
        && (match inferExprType tv, inferExprType rv with
            | (ArrayElem ta as t), (ArrayElem ra as r) ->
                let extents (at: IRArrayType) = at.IndexTypes |> List.map (fun ix -> (ix.Rank, ix.Extent))
                ta.ElemType = ra.ElemType && extents ta = extents ra
                && classifyOutputStorage t = classifyOutputStorage r && buildSymmVec t = buildSymmVec r
            | _ -> false)
    let reuse = Blade.OptimizePlans.PoolReuseTable.donors () |> Map.toList
    let reuseIds = Set.ofList ((reuse |> List.map fst) @ (reuse |> List.map snd))
    let constructorSite (id: IRId) =
        Map.containsKey id modul.RandomInits || Map.containsKey id modul.CompoundInits
        || Map.containsKey id modul.SparseInits || Map.containsKey id modul.ProviderReads
    let homeExprs (h: int) =
        homes |> List.pick (fun (k, _, es) -> if k = h then Some es else None)
        |> List.collect (fun e -> e :: Blade.Optimize.embeddedExtentExprs e)
    // Is `tid = rid` an UNCONDITIONAL statement of rid's own let chain (no
    // branch between the let and the move)? A move under an `if` would spare
    // R on the path that never moves it.
    let movedDirectly (home: int) (rid: IRId) (tid: IRId) =
        let isMove (e: IRExpr) =
            match e with
            | IRAssign (LVVar t, IRVar (r, _)) -> t = tid && r = rid
            | _ -> false
        // WALKER: spine -- follows rid's own let chain looking for the unconditional move tid = rid; default isMove e = "the tail is or is not the move", safe because false makes movedDirectly decline the owned move
        let rec chain (e: IRExpr) =
            match e with
            | IRLet (_, v, b) -> isMove v || chain b
            | e -> isMove e
        match letBodies.TryGetValue((home, rid)) with
        | true, body -> chain body
        | _ -> false
    // `let r = pick(k, x) in .. x = r`: r is a new array or x's own one, told apart by
    // comparing their pools at the move. So x must hold the array it lent until then:
    // nothing between the two assigns it, and only its whole array of a shape known at
    // compile time (or a keyed one) is compared.
    let lentMove (home: int) (rid: IRId) (tid: IRId) (rv: IRExpr) =
        let rankOf (e: IRExpr) = match inferExprType e with ArrayElem at -> arrayRank at | _ -> 0
        let shape =
            match inferExprType rv with
            | ArrayElem at ->
                isFreeableKeyedArrayType at || ownedMoveStaticShape (IRVar (rid, inferExprType rv)) || newArrayOwnsTable rv
                || isTwoLevelRagged at
            | _ -> false
        let namesTarget =
            match handingBackCall false rv with
            | Some lent -> lent |> List.forall (function IRVar (id, _) as arg -> id = tid && rankOf arg = rankOf rv | _ -> false)
            | None -> false
        let assignsTarget (e: IRExpr) = e |> existsIRExpr (function IRAssign (LVVar t, _) -> t = tid | _ -> false)
        // WALKER: spine -- rid's own let chain up to the move; default false = "no move here", safe because the move is then declined
        let rec untouched (e: IRExpr) =
            match e with
            | IRLet (_, IRAssign (LVVar t, IRVar (r, _)), _) when t = tid && r = rid -> true
            | IRLet (_, v, b) -> not (assignsTarget v) && not (Blade.Optimize.embeddedExtentExprs v |> List.exists assignsTarget) && not (exprMayWrite v) && untouched b
            | IRAssign (LVVar t, IRVar (r, _)) -> t = tid && r = rid
            | _ -> false
        lends && shape && namesTarget
        && (match letBodies.TryGetValue((home, rid)) with
            | true, body -> untouched body
            | _ -> false)
    // G508: only direct, synchronously consumed scalar map kernels. No
    // closure value, callback or ordinary parameter may stand for this owner.
    // Restrict the new ABI proof to a single static rank-one local owner;
    // unlike a local move, a lifted capture has no allocation registration.
    let capturedOwner (tid: IRId) (uses: (int * (IRExpr * IRId list) option) list) =
        let owners = uses |> List.choose (fun (h, d) -> d |> Option.map (fun v -> h, v))
        let captures =
            modul.Functions |> List.mapi (fun k f -> k + 1, f)
            |> List.filter (fun (_, f) -> f.Captures |> List.exists (fun c -> c.Id = tid))
        let ids = captures |> List.map (fun (_, f) -> f.Id) |> Set.ofList
        let hasValueUse =
            let rec go (e: IRExpr) =
                let mapOperand (a: IRExpr) =
                    match a with
                    | IRApplyCombinator info
                    | IRCompute (IRApplyCombinator info) ->
                        match info.Kernel, info.Loop with
                        | IRVar (kid, _), IRMethodFor _ when ids.Contains kid ->
                            go info.Loop || List.exists go info.Arrays
                        | _ -> go a
                    | _ -> go a
                match e with
                | IRVar (id, _) -> ids.Contains id
                // Only synchronous slots: their scalar kernel cannot escape.
                // A traversed target reaches these through IRLift's owned
                // snapshot. The alias-use check below rejects borrowed ones.
                | IRSort (a, IRVar (kid, _))
                | IRMask (a, IRVar (kid, _)) when ids.Contains kid -> go a
                | IRCompute (IRApplyCombinator info) ->
                    mapOperand (IRApplyCombinator info)
                | IRReduce (a, k, seed) when (inferExprType e).IsIRTScalar ->
                    mapOperand a || go k || Option.exists go seed
                | IRReduceCompute (a, k, seed) when (inferExprType e).IsIRTScalar ->
                    mapOperand a || go k || go seed
                | _ ->
                    let (ExprShape (kids, _)) = e
                    List.exists go kids
            homes |> List.exists (fun (h, _, _) -> homeExprs h |> List.exists go)
        let allocation (v: IRExpr) =
            match v with
            | IRArrayLit _ -> true
            | IRApp (f, _, _) ->
                let keyed =
                    match inferExprType v with
                    | ArrayElem at -> isFreeableKeyedArrayType at
                    | _ -> false
                keyed && freshReturnOf f = FreshPool
            | IRVar (src, _) when modul.MutableArrayLets.Contains tid ->
                match Map.tryFind src bindingById with
                | Some b -> (Blade.OptimizeStorage.storedArrayProof modul b |> Result.isOk)
                // A local staging source can have its copy elided. Its own
                // registration must not survive a free through the capture.
                | None -> false
            | _ -> false
        Blade.OptimizeGates.admission {
            do! Blade.OptimizeGates.require (modul.ProviderWrites.IsEmpty) "a captured target is not admitted beside provider writes"
            do! Blade.OptimizeGates.require (owners.Length = 1) "a captured target needs exactly one defining body"
            let (owner, (value, _)) = owners.Head
            do! Blade.OptimizeGates.require (owner > 0) "a captured target at module scope is not admitted"
            do! Blade.OptimizeGates.require (allocation value) "a captured target needs a literal or a proved stored copy"
            let plainPool =
                match inferExprType value with
                | ArrayElem at when isFreeableKeyedArrayType at -> true
                | ArrayElem at ->
                    arrayRank at = 1 && Blade.Optimize.holdsNoStorage at.ElemType
                    && ownedMoveStaticShape (IRVar (tid, inferExprType value))
                | _ -> false
            do! Blade.OptimizeGates.require plainPool "a captured target needs a static rank-one pool with storage-free cells"
            do! Blade.OptimizeGates.require (modul.Functions |> List.forall (fun f ->
                            not (f.IsOmpParallel || f.IsCudaKernel || f.IsMpiParallel)))
                        "a captured target is not admitted in a module with a parallel licence"
            do! Blade.OptimizeGates.require (uses |> List.forall (fun (h, d) ->
                            d.IsSome || captures |> List.exists (fun (ch, _) -> ch = h)))
                        "a target reference is not its owner or an explicit reference capture"
            do! Blade.OptimizeGates.require (not captures.IsEmpty && captures |> List.forall (fun (_, f) ->
                            f.RetType.IsIRTScalar && f.Params |> List.forall (fun p -> Blade.Optimize.holdsNoStorage p.Type)))
                        "a capturing kernel needs scalar results and storage-free parameters"
            do! Blade.OptimizeGates.require (modul.Functions |> List.forall (fun f ->
                            f.Captures |> List.forall (fun c -> not (ids.Contains c.Id))))
                        "a capturing kernel is forwarded through another closure"
            do! Blade.OptimizeGates.require (not hasValueUse) "a capturing kernel is used outside a synchronous scalar map, sort or mask"
            return value
        }
    let callWriteFree (f: IRExpr) =
        match resolveCallable f with
        | Some c -> not (callableMayWrite c)
        | None -> false
    // The allowlist over `tid`'s occurrences in its home: Some why at the
    // first occurrence that could alias its pool.
    let retainsStmt = retentionChecker ()
    let aliasingUse (tid: IRId) (proposed: Set<IRId>) (admittedR: Set<IRId>) (h: int) : (string * bool) option =
        let mutable why : string option = None
        let mutable kept = false
        let flag (s: string) = if why.IsNone then why <- Some s
        // (storage outside the body may keep the target: nothing of it can wait here)
        let flagKept (s: string) = (if why.IsNone then why <- Some s); kept <- true
        let mentions (e: IRExpr) = Set.contains tid (collectVarRefsIR e)
        let isT (e: IRExpr) = match e with IRVar (id, _) -> id = tid | _ -> false
        // (3) inside a materialized fresh value: a bare read is transient, but
        // an assign VALUE or a writing call's argument could carry it out.
        let rec insideFresh (e: IRExpr) =
            (match e with
             | IRAssign (_, v) when mentions v -> flag "it is the value of an assignment inside a computed map"
             | IRApp (_, args, _) when args |> List.exists mentions && args |> List.exists exprMayWrite ->
                 flag "another argument may write while its wrapper is borrowed inside a computed map"
             | IRApp (f, args, _) when args |> List.exists mentions && not (callWriteFree f) ->
                 flag "it is an argument of a call that may write, inside a computed map"
             | _ -> ())
            let (ExprShape (kids, _)) = e
            for k in kids do insideFresh k
        // gap G221 (m8): a materialized value whose kernel may RETAIN what it
        // reads (`method_for(T) <@> keep |> compute`, keep storing its row)
        // leaves a second holder of T's pool (judged once per value, one
        // shared checker)
        // ... and a materialized value whose CELLS can hold storage
        // (`[Box { a = T }]`) keeps a reference to T's pool in its contents
        // (Codex diff review d71e628b round 3)
        let contentsHoldStorage (e: IRExpr) =
            match stripUnits (inferExprType e) with
            | ArrayElem at -> not (Blade.Optimize.holdsNoStorage at.ElemType)
            | t -> not (Blade.Optimize.holdsNoStorage t)
        let insideFreshTop (e: IRExpr) =
            let retains =
                if proposed.IsEmpty then retainsStmt
                else retentionCheckerMoving (proposed |> Seq.map (fun r -> (r, tid)) |> Map.ofSeq)
            if mentions e && retains Set.empty Set.empty e then
                flagKept "it is read inside a computed map whose kernel may retain it (gap G221)"
            elif mentions e && contentsHoldStorage e then
                flag "it is named by a fresh value whose cells can hold storage (gap G221: contents provenance)"
            insideFresh e
        let rec go (e: IRExpr) =
            let blessed (c: IRExpr) = if not (isT c) then go c
            match e with
            // an assignable `let c = T` deep-copies T's cells: a read, no second holder
            | IRLet (id, IRVar (src, ty), body) when src = tid && Set.contains id modul.MutableArrayLets && denseOwnedType ty -> go body
            | IRVar (id, _) when id = tid ->
                flag "it is read where its pool could be aliased (an alias, a row view, a deferred map, a tuple or a branch value)"
            // (1) the admitted reassignments themselves
            | IRAssign (LVVar t', IRVar (r, _)) when t' = tid && admittedR.Contains r -> ()
            | IRAssign (LVVar t', _) when t' = tid -> flag "a whole-array assignment whose value is not an admitted fresh array"
            // (2) in-place positions
            | IRAssign (LVIndex (b, idxs), v) ->
                if isT b && List.exists exprMayWrite (v :: idxs) then flag "a cell store may rebind its borrowed wrapper"
                blessed b; List.iter go idxs; go v
            | IRIndex (b, idxs, _) ->
                if isT b && List.exists exprMayWrite idxs then flag "a subscript may rebind its borrowed wrapper"
                (if (inferExprType e).IsIRTScalar then blessed b else go b)
                List.iter go idxs
            | IRExtent (b, _) -> blessed b
            | IRReduce (a, k, i) ->
                if isT a && exprMayWrite e then flag "a fold may rebind its borrowed wrapper"
                blessed a; go k; Option.iter go i
            | IRReduceCompute (c, k, i) ->
                if isT c && exprMayWrite e then flag "a fold may rebind its borrowed wrapper"
                blessed c; go k; go i
            | IRProdSum args ->
                if List.exists isT args && List.exists exprMayWrite args then flag "a product operand may rebind its borrowed wrapper"
                List.iter blessed args
            // (3)
            | IRLet (_, v, body) when isMaterializedFreshArray v -> insideFreshTop v; go body
            // ... behind the snapshots its operands are read through (IRLift.snapshotTraversedNames)
            | IRLet (_, (IRLet _ as v), body) when isMaterializedFreshArray (snd (Blade.IRLift.peelLetChain v)) ->
                // WALKER: spine -- the let chain in front of the value; the default is its tail, proved a materialized fresh array by the guard above
                let rec value (v: IRExpr) =
                    match v with
                    | IRLet (id, IRVar (src, ty), b) when src = tid && Set.contains id modul.MutableArrayLets && denseOwnedType ty -> value b
                    | IRLet (_, x, b) -> go x; value b
                    | tail -> insideFreshTop tail
                value v; go body
            // (3c) a call that may hand T back, its result read once, by the move that
            // tells the two apart (lentMove)
            | IRLet (r, (IRApp (f, args, _) as call), body)
                when admittedR.Contains r && List.exists isT args && lentMove h r tid call ->
                if args |> List.exists exprMayWrite then flag "another argument may write while its wrapper is borrowed"
                elif contentsHoldStorage call || retainsStmt Set.empty Set.empty call then flagKept "it is an argument of a call that may retain it"
                else
                    go f
                    List.iter blessed args
                    go body
            // ... or a choice with T on an arm (`x = if c then f(x) else x`, gap G1107)
            | IRLet (r, ((IRIf _ | IRMatch _) as choice), body) when admittedR.Contains r && lentMove h r tid choice ->
                // WALKER: spine -- the arms under ifs and matches; default = the walk every other expression gets
                let rec arms (e: IRExpr) =
                    match e with
                    | IRIf (c, a, b) -> go c; arms a; arms b
                    | IRMatch (s, cases) ->
                        go s
                        for k in cases do
                            Option.iter go k.Guard
                            arms k.Body
                    | IRVar (id, _) when id = tid -> ()
                    | IRApp (f, args, _) when List.exists isT args && freshReturnOf f <> FreshPool ->
                        if args |> List.exists exprMayWrite then flag "another argument may write while its wrapper is borrowed"
                        go f
                        List.iter blessed args
                    | e -> go e
                if contentsHoldStorage choice || retainsStmt Set.empty Set.empty choice then flagKept "it is an argument of a call that may retain it"
                else
                    arms choice
                    go body
            // (3b) a call that may hand T back, its result read once, by the copy that
            // follows it: no name of T's pool is left after the copy
            | IRLet (s, (IRApp (f, args, _) as call), IRLet (c, IRVar (s', _), body))
                when s = s' && List.exists isT args && modul.MutableArrayLets.Contains c
                     && (match refCount.TryGetValue((h, s)) with | true, n -> n = 1 | _ -> false) ->
                if args |> List.exists exprMayWrite then flag "another argument may write while its wrapper is borrowed"
                elif not (callWriteFree f) then flag "it is an argument of a call that may write"
                elif contentsHoldStorage call || retainsStmt Set.empty Set.empty call then flagKept "it is an argument of a call that may retain it"
                else
                    go f
                    List.iter blessed args
                    go body
            // (4) a write-free call whose result cannot alias its arguments
            | IRApp (f, args, ty) when args |> List.exists isT ->
                // gap G221 (Codex diff review d71e628b round 4): a FreshPool
                // result owns its outer pool, but cells that can hold storage
                // (`wrap(y) = [Box { a = y }]`) may still name T
                let resultOk =
                    match ty with
                    | IRTScalar _ -> true
                    | _ -> freshReturnOf f = FreshPool && (denseOwnedType (inferExprType e) || packedOwnedType (inferExprType e)) && not (contentsHoldStorage e)
                if args |> List.exists exprMayWrite then flag "another argument may write while its wrapper is borrowed"
                elif not (callWriteFree f) then flag "it is an argument of a call that may write"
                elif not resultOk then flag "it is an argument of a call whose result may alias it"
                elif retainsStmt Set.empty Set.empty e then flagKept "it is an argument of a call that may retain it"
                else
                    go f
                    List.iter blessed args
            | _ ->
                let (ExprShape (kids, _)) = e
                for k in kids do go k
        // (5) a function body's bare return value; a module binding whose
        // whole value is a materialized fresh pool reads T transiently.
        // At main, the TAIL of a block value that binds the target itself
        // (`let s = { let mut acc = ..; for .. { acc = nxt }; acc }`, the
        // leading-axis fold) hands the final pool to the binding: the block's
        // names are dead after it and main frees nothing. A bare module-level
        // alias `let b = a` is NOT such a tail (it binds nothing).
        // WALKER: spine -- follows a home's let-chain tail to spare the target's own final value; default go e = the full aliasing walk (ExprShape descent), so nothing is skipped
        let rec goTail (bound: bool) (e: IRExpr) =
            match e with
            | IRLet (id, v, body) ->
                go (IRLet (id, v, IRLit IRLitUnit))
                goTail (bound || id = tid) body
            | IRVar (id, _) when id = tid && (h > 0 || bound) -> ()
            // ... and as a member of the returned tuple or struct
            | IRTuple es | IRStructLit (_, NamedValues es) when h > 0 ->
                for m in es do (match m with IRVar (id, _) when id = tid -> () | m -> go m)
            // (3) for a function's returned computed map: it is built into `__retN`
            // before the scope's frees, as `let z = <map>; z` is (gap G78)
            | IRCompute (IRApplyCombinator _) when h > 0 && isMaterializedFreshArray e -> insideFreshTop e
            // ... or one member of a function's returned literal: its last array leaves in the
            // tuple (gap G963). In the C++ lane only: the LLVM lane inlines such a function,
            // and the target's slot is then the caller's frame's
            | IRTuple _ | IRStructLit _ when h > 0 && lends ->
                let (own, others) = returnedMembers e |> List.map snd |> List.partition isT
                if own.Length > 1 then flag "it is returned twice in one tuple"
                List.iter go others
            | e -> go e
        for e in homeExprs h do
            if h = 0 && isMaterializedFreshArray e then insideFreshTop e else goTail false e
        why |> Option.map (fun why -> (why, kept))
    let held = System.Collections.Generic.HashSet<IRId>()
    let raggedTargets = System.Collections.Generic.HashSet<IRId>()
    assigns
    |> Seq.groupBy (fun (_, tid, _, _) -> tid)
    |> Seq.choose (fun (tid, sites) ->
        let sites = List.ofSeq sites
        let subject = nameOf tid
        let decline (why: string) =
            recordCodegenDecision "owned-move" subject (Blade.Effects.Declined why)
                [ "the reassignment keeps the pointer move: the previous pool is not freed and both pools stay pinned (gap G92)" ]
            None
        // Include the defining body even when only its kernel names the target.
        // Every reference home must define it or satisfy the capture certificate.
        let defHomes =
            let refs = match refHomes.TryGetValue tid with true, hs -> hs | _ -> Set.empty
            homes |> List.choose (fun (h, _, _) ->
                let definition = defIn h tid
                if definition.IsSome || refs.Contains h then Some (h, definition) else None)
        let needsCaptureProof = defHomes |> List.exists (fun (_, d) -> d.IsNone)
        let captureProof = if needsCaptureProof then capturedOwner tid defHomes |> Result.map Some else Ok None
        if not (ownedMoveEnabled ()) then decline "disabled by BLADE_OWNED_MOVE"
        elif defHomes.IsEmpty then decline "the target has no defining body"
        else
        // every assignment stands in a function body that makes the target itself
        let mayHold =
            lends && defHomes |> List.forall (fun (h, _) -> h > 0)
            && sites |> List.forall (fun (h, _, _, _) -> (defIn h tid).IsSome)
        let captureRefusal = match captureProof with Error why -> Some why | Ok _ -> None
        if captureRefusal.IsSome && not mayHold then decline captureRefusal.Value
        else
        let capturedValue = match captureProof with Ok v -> v | Error _ -> None
        let defHomes = if captureRefusal.IsSome then defHomes |> List.filter (fun (_, d) -> d.IsSome) else defHomes
        let defHomes = defHomes |> List.map (fun (h, d) -> h, Option.orElse (capturedValue |> Option.map (fun v -> v, [])) d)
        let homeSet = defHomes |> List.map fst |> Set.ofList
        let perHome =
            defHomes |> List.map (fun (home, d) ->
                let (tv, _) = d.Value
                let tTy = inferExprType tv
                // An assignable `let mut a = Z` over a dense Z deep-copies Z
                // into a pool of its own (site 6; a block-level let through
                // MutableArrayLets, a module binding through IsMutable) -- the
                // leading-axis fold's private state copy is one.
                let deepCopied =
                    match tv with
                    | IRVar _ ->
                        Set.contains tid modul.MutableArrayLets
                        || (match Map.tryFind tid bindingById with Some b -> b.IsMutable | None -> false)
                    | _ -> false
                let packed = packedOwnedType tTy && ownsDensePool tv
                // a ragged array is freed row table and pool together, and its literal lies
                // in automatic storage: what the target gives up always waits
                let ragged =
                    mayHold
                    && (match tTy with ArrayElem at -> isTwoLevelRagged at && Blade.Optimize.holdsNoStorage at.ElemType | _ -> false)
                    && (tv.IsIRArrayLit || ownsReturnedRagged tv)
                if not (denseOwnedType tTy || packed || ragged) then Error "the target is not a plain dense, packed or owning keyed array"
                elif not (ownsDensePool tv || deepCopied) then Error $"the target's value ({tv.GetType().Name}) does not own a fresh dense pool (only a computed map, an array literal, a FreshPool call or an assignable copy does)"
                elif constructorSite tid || reuseIds.Contains tid then Error "the target is a constructor or scratch-reuse site"
                else
                let rCheck (value: IRExpr, sloops: IRId list) : Result<IRId, string> =
                    match value with
                    | IRVar (rid, _) when rid <> tid && Map.containsKey rid bindingById ->
                        // main's printer and the provider / constructor side
                        // tables read a module binding after every statement
                        // (fable review): only a block-local let may be moved
                        Error $"the value `{nameOf rid}` is a module binding (the printer and side tables read it after the move)"
                    | IRVar (rid, _) when rid <> tid ->
                        match defIn home rid with
                        | Some (rv, rloops) ->
                            let rn = nameOf rid
                            // (an assignable copy `let c = s` owns its pool as a target's does: the form a whole
                            // assignment of existing storage is lowered to, Lowering.detachReturnedStorage)
                            let copied = match rv with IRVar _ -> Set.contains rid modul.MutableArrayLets | _ -> false
                            let differentShape =
                                match inferExprType rv, tTy with
                                | ArrayElem ra, ArrayElem ta ->
                                    ra.ElemType <> ta.ElemType || arrayRank ra <> arrayRank ta
                                    || isSparseArrayType ra <> isSparseArrayType ta
                                | _ -> true
                            if ragged && not (ownsReturnedRagged rv || lentMove home rid tid rv) then Error $"the value `{rn}` is not a ragged array a call made"
                            elif not (ownsDensePool rv || copied || lentMove home rid tid rv) then Error $"the value `{rn}` does not own a fresh dense pool"
                            elif packed && not (packedPair tv rv) then Error $"the value `{rn}` is not a packed pool of the target's own layout"
                            elif not packed && not ragged && not (denseOwnedType (inferExprType rv)) then Error $"the value `{rn}` is not a plain dense array"
                            elif differentShape then Error $"the value `{rn}` has another element type or rank"
                            elif (match refCount.TryGetValue((home, rid)) with | true, n -> n - comparedOnly home rid <> 1 | _ -> true)
                                 || (match refHomes.TryGetValue rid with | true, hs -> not (Set.isSubset hs homeSet) | _ -> true) then
                                Error $"the value `{rn}` is named again besides the assignment"
                            elif needsCaptureProof && (match refHomes.TryGetValue rid with
                                                       | true, hs -> hs <> Set.singleton home
                                                       | _ -> true) then
                                Error $"the value `{rn}` is captured outside its defining body"
                            elif rloops <> sloops then Error $"the value `{rn}` is bound outside the loop that reassigns"
                            elif not (movedDirectly home rid tid) then Error $"the move of `{rn}` is not an unconditional statement of its own let chain"
                            elif constructorSite rid || reuseIds.Contains rid then Error $"the value `{rn}` is a constructor or scratch-reuse site"
                            else Ok rid
                        | None -> Error "the value is not a let of the target's own body"
                    | _ -> Error "the value is not a named fresh array"
                let checks =
                    sites |> List.filter (fun (h, _, _, _) -> h = home)
                          |> List.map (fun (_, _, v, loops) -> rCheck (v, loops))
                match checks |> List.tryPick (fun r -> match r with Error e -> Some e | Ok _ -> None) with
                | Some why -> Error why
                | None ->
                    let rs = checks |> List.choose (fun r -> match r with Ok r -> Some r | Error _ -> None) |> Set.ofList
                    let proposed = sites |> List.choose (fun (_, _, v, _) -> match v with IRVar (r, _) -> Some r | _ -> None) |> Set.ofList
                    let waits () = if ragged then Some "a ragged array's rows and row table go when the function ends" else None
                    let aliased = if captureRefusal.IsSome then None else aliasingUse tid proposed rs home
                    match captureRefusal |> Option.orElse (Option.map fst aliased) |> Option.orElseWith waits with
                    | Some why when not mayHold || (aliased |> Option.exists snd) -> Error why
                    | heldBy ->
                        if ragged then raggedTargets.Add tid |> ignore
                        Ok (home, rs, heldBy))
        match perHome |> List.tryPick (fun r -> match r with Error e -> Some e | Ok _ -> None) with
        | Some why -> decline why
        | None ->
            let oks = perHome |> List.choose (fun r -> match r with Ok x -> Some x | Error _ -> None)

            let rs = oks |> List.collect (fun (_, rs, _) -> Set.toList rs) |> List.distinct
            let heldBy = oks |> List.tryPick (fun (_, _, why) -> why)
            if heldBy.IsSome then held.Add tid |> ignore
            // (a recursion's print replay holds its sweep a second time, and the C++
            // writes one of the two)
            let written = rs |> List.filter (replayedLets.Force().Contains >> not)
            let wheres = oks |> List.map (fun (h, _, _) -> homeName h) |> List.distinct |> String.concat ", "
            let evidence =
                match heldBy with
                | Some why ->
                    [ $"C++ lane: no move at {written.Length} reassignment(s) in {wheres}: the previous pool is kept until the function ends and freed there; the target takes the fresh value's pool"
                      $"not freed at once: {why}"
                      "nothing the function returns or stores names the target; otherwise the emitter keeps the pointer move, and both pools stay pinned" ]
                | None ->
                    [ $"C++ lane: {written.Length} whole-array reassignment(s) in {wheres}: each frees the previous pool, then the target takes the fresh value's pool (the LLVM lane frees a rebound function-body pool itself and refuses an in-loop rebinding)"
                      "sole owner: the target is read only in place (cells, extents, folds, computed maps, write-free calls) with every capture confined to a synchronous scalar map; each value is single-use and fresh every time the assignment runs"
                      "the C++ emitter verifies the donor and the target registration or static reference-capture certificate; otherwise the target stays pinned" ]
            recordCodegenDecision "owned-move" subject Blade.Effects.Applied evidence
            Some (rs |> List.map (fun r -> (r, tid))))
    |> Seq.collect id
    |> Map.ofSeq
    |> fun moves ->
        let captures =
            moves |> Map.toList |> List.map snd |> Set.ofList
            |> Set.filter (fun tid ->
                match refHomes.TryGetValue tid with
                | true, hs -> hs |> Set.exists (fun h -> (defIn h tid).IsNone)
                | _ -> false)
        let lent = moves |> Map.filter (fun rid _ -> [ 0 .. homes.Length - 1 ] |> List.exists (fun h -> match defIn h rid with Some (rv, _) -> (handingBackCall false rv).IsSome && not (ownsDensePool rv) | None -> false))
        { Moves = moves; Captured = captures; Lent = lent |> Map.toList |> List.map fst |> Set.ofList
          Held = Set.ofSeq held
          Ragged = Set.ofSeq raggedTargets
          Subjects = moves |> Map.toList |> List.map (fun (_, tid) -> (tid, nameOf tid)) |> Map.ofList }

/// Does this value make every array its tuple or struct holds: a call that proves so
/// (FreshMembers) or a join of maps (gap G963)? None of its members is then storage
/// of what it read.
let makesItsMembers (scopeLets: (IRId * IRExpr) list) (value: IRExpr) : bool =
    match value with
    | IRApp _ | IRIf _ | IRMatch _ -> (membersMade value).IsSome
    | _ -> joinMakesItsArrays scopeLets value

/// THE MOVES AND THE RETURNS THEY PROVE (gap G981). `let mut w = [..]; w = fresh(w); w`
/// hands its caller a pool exactly when every rebinding is an admitted owned move, and
/// the moves are judged with the return facts. So both grow from none: each round admits
/// moves under the facts proved so far, and `settle` installs them and computes the facts
/// again. Every step rests on finished ones, so a circle of functions proves nothing about
/// itself. A move withdrawn under more facts: none is trusted, and the facts are those of
/// no move. Says nothing in the plan; the computeOwnedMoveAssigns after it answers as the
/// last round here did.
let foreseeOwnedMoves (lends: bool) (modul: IRModule) (settle: OwnedMoves -> unit) : unit =
    let rec grow (known: Map<IRId, IRId>) =
        let next = computeOwnedMoveAssigns lends false modul
        if not (known |> Map.forall (fun rid tid -> Map.tryFind rid next.Moves = Some tid)) then
            settle { Moves = Map.empty; Captured = Set.empty; Lent = Set.empty; Held = Set.empty; Ragged = Set.empty; Subjects = Map.empty }
        elif next.Moves.Count > known.Count then
            settle next
            grow next.Moves
    grow Map.empty

/// WHERE AN OUTLINED LAMBDA STANDS (gap G983). A guard is located at the declaration
/// being emitted; a lifted lambda (`__lambda_<id>`) is one of its own, which the source
/// does not name, so its guards had no line. Each takes the span of the declaration
/// that names it, directly or through other lambdas, as the LLVM lane's inlined body
/// does; one inside a block-local function, which has no recorded place, keeps none (gap
/// G76). One that declarations at two places name keeps none: which of them is running
/// is not known here. One that nothing names any more (its text is dropped) stands
/// where the lambdas of its source name do, so that `blade plan` states a fold once.
let placeLambdas (modul: IRModule) : unit =
    let spanOf (f: IRCallable) = guardSpanOf f.Name f.SourceName
    let unplaced =
        modul.Functions
        |> List.filter (fun f -> isAnonymousCallable f && (spanOf f).StartLine = 0)
        |> List.map (fun f -> (f.Id, f)) |> Map.ofList
    let places = Blade.Lowering.placesOf [ modul ] unplaced spanOf
    for KeyValue (id, span) in places do recordDeclSpan unplaced[id].Name span
    for KeyValue (id, f) in unplaced do
        if not (places.ContainsKey id) then
            match [ for KeyValue (other, span) in places do if span.StartLine > 0 && unplaced[other].SourceName = f.SourceName then span ] |> List.distinctBy (fun s -> (s.File, s.StartLine)) with
            | [ span ] -> recordDeclSpan f.Name span
            | _ -> ()

/// Which scope a frame is being computed for. A function scope may have a return
/// expression whose reachable ids must be pinned; a loop body never returns.
type ScopeKind =
    | FuncScope of retExpr: IRExpr option
    | LoopScope

/// May a statement of this scope leave a reference to storage it reads in
/// storage that outlives the scope (retentionSeeds below has the rule)?
/// `subs` are the scope's sub-expressions, its return's included.
let private scopeRetention (scopeLets: (IRId * IRExpr) list) (subs: IRExpr list) : IRExpr -> bool =
    let scopeIds = scopeLets |> List.map fst |> Set.ofList
    let rebound =
        subs |> List.choose (fun e -> match e with IRAssign (LVVar t, _) -> Some t | _ -> None) |> Set.ofList
    let privates =
        scopeLets
        |> List.filter (fun (id, v) -> isFreshPoolForm v && not (rebound.Contains id))
        |> List.map fst |> Set.ofList
    let retains = retentionChecker ()
    fun root -> retains scopeIds privates root

/// Can the CELLS of this value name other storage (gap G221 m7, see retSeeds in
/// computeScopeEscapes)?
let private contentsCarry (v: IRExpr) =
    match stripUnits (inferExprType v) with
    | ArrayElem at -> not (namesNoStorage false at.ElemType)
    | t -> not (namesNoStorage false t)

/// Is the returned value a tuple or a struct that holds no array and no function
/// (`(h(2.0), 1.0)`)? The body then evaluates it into a local ahead of its frees, as
/// it does a scalar (genFuncBodyScoped's return, whose test of a tuple this repeats:
/// a tuple that holds a struct is built after them; gap G705). Not a `<$>` stage,
/// whose node types as the stage's result.
let returnsPlainData (retExpr: IRExpr) : bool =
    not (Blade.IRLift.isArrayStage retExpr)
    && (match stripUnits (inferExprType retExpr) with
        | IRTTuple _ as ty -> Blade.Optimize.holdsNoStorage ty
        | IRTNamed _ as ty -> namesNoStorage false ty
        | _ -> false)

/// THE NUMBERS IN A RETURNED TUPLE, STRUCT OR ARRAY LITERAL (gap G54). Such a
/// literal is evaluated before the scope's frees, but a closure in it is no kernel
/// slot (`returnSlots`), so whatever the closures of a number beside an array read
/// (`(u, reduce(u, lambda(p, q) -> p + q * w(0)))`) was pinned, a pool a call. Each
/// number that reads storage or a closure of this scope is therefore bound to a
/// let of its own, in source order; it is then a statement like any other, ends
/// before the frees, and the literal names only what leaves. A member that is a
/// call making its own array (`(fresh(u), reduce(w, (+)))`) is bound in the same
/// order, and leaves under its let's name.
///
/// Declined (nothing moves, the pools leak) when a member that stays behind is
/// more than a name or a literal: moving a number ahead of it could change the
/// order of a write or of a failure.
let nameReturnedNumbers (ctx: CodeGenContext) (builder: IRBuilder) (scopeLets: (IRId * IRExpr) list) (retExpr: IRExpr)
        : (IRId * IRExpr) list * IRExpr =
    let ofScope = scopeLets |> List.map fst |> Set.ofList
    let holdsCaptures (e: IRExpr) =
        match resolveKernel e with
        | Some rk -> not rk.Callable.Captures.IsEmpty
        | None -> false
    let isLiteralArray = retExpr.IsIRArrayLit
    // what the frees could take away from a read; an array literal is itself
    // evaluated before them, so only its closures are in question
    let readsScope (e: IRExpr) =
        e |> existsIRExpr (fun n ->
            match n with
            | IRVar (id, t) ->
                holdsCaptures n || (not isLiteralArray && ofScope.Contains id && not (Blade.Optimize.holdsNoStorage t))
            | _ -> false)
    let staysPut (e: IRExpr) =
        match e with
        | IRLit _ | IRParam _ -> true
        | IRVar (id, _) -> not ((reboundVarIdsCell ()).Value.Contains id) && not (Map.containsKey id ctx.DeferredComputations)
        | _ -> false
    let isNumber (e: IRExpr) =
        not (Blade.IRLift.isArrayStage e) && not (Blade.IRLift.isDeferredValueForm e)
        && (match scalarElemOf (inferExprType e) with
            | Some ETUnit | None -> false
            | Some _ -> true)
    let makesItsArray (e: IRExpr) =
        match e with
        | IRApp (f, _, _) when not f.IsIRObjectFor -> freshReturnOf f = FreshPool && (inferExprType e |> function ArrayElem _ -> true | _ -> false)
        | _ -> false
    // WALKER: whitelist -- the members of nested tuple, struct and array literals; default [ e ] = "one member", which moves only when it is a number or a call that makes its array
    let rec members (e: IRExpr) : IRExpr list =
        match e with
        | IRTuple es | IRArrayLit (es, _) -> es |> List.collect members
        | IRStructLit (_, fields) -> fields |> List.collect (snd >> members)
        | _ -> [ e ]
    match retExpr with
    | IRTuple _ | IRStructLit _ | IRArrayLit _ ->
        let all = members retExpr
        if not (all |> List.exists (fun m -> isNumber m && not (staysPut m) && readsScope m))
           || not (all |> List.forall (fun m -> staysPut m || isNumber m || makesItsArray m)) then ([], retExpr)
        else
            let bound = ResizeArray<IRId * IRExpr>()
            // WALKER: rule -- the same members as `members`, in the same order; default = the member itself, or the name of its let
            let rec name (e: IRExpr) : IRExpr =
                match e with
                | IRTuple es -> IRTuple (es |> List.map name)
                | IRArrayLit (es, t) -> IRArrayLit (es |> List.map name, t)
                | IRStructLit (s, fields) -> IRStructLit (s, fields |> List.map (fun (f, v) -> (f, name v)))
                | _ when staysPut e -> e
                | _ ->
                    let tmp = builder.FreshId()
                    bound.Add (tmp, e)
                    IRVar (tmp, inferExprType e)
            let named = name retExpr
            (List.ofSeq bound, named)
    | _ -> ([], retExpr)

/// Binding ids in this scope whose allocations must NOT be freed at scope exit.
/// Seeds are intentionally over-approximate (a missed seed frees too early; an
/// extra seed only leaks), then propagated backwards through every non-barrier
/// let so that an escaping value pins whatever storage it may alias.
let computeScopeEscapes (ctx: CodeGenContext) (kind: ScopeKind) (scopeLets: (IRId * IRExpr) list) : Set<IRId> =
    // (the lets this lane added to the scope get their storage decided with the program's own)
    (match (emission ()).Facts.SmallArrays.Value with
     | Some small -> small.NoteScope ctx.MemoCallable scopeLets (match kind with FuncScope (Some value) -> value | _ -> IRLit IRLitUnit)
     | None -> ())
    let installed = (freshReturnFactsCell ()).Value
    // Deep, so an assign or a callable reference buried in a nested loop body,
    // match arm, or ApplyInfo subtree cannot be missed.
    // The RETURN expression is one of the scope's statements for the assign
    // and capture seeds below, WHATEVER its type (gap G54, the second Codex
    // look of W4-2, NEW 1): a scalar-returning call can export a closure
    // into caller-owned storage (`stash(out, lambda(k) -> reduce(y(0), (+))
    // * k) + s`), so its assigns and its callable references are scanned like
    // a let's, and its references COUNT toward a kernel's uniqueness.
    let retRoots =
        match kind with
        | FuncScope (Some retExpr) -> [ retExpr ]
        | _ -> []
    let letSubs = scopeLets |> List.collect (fun (_, v) -> allSubExprsWithExtents v)
    let subs = letSubs @ (retRoots |> List.collect allSubExprsWithExtents)
    // Seed 1 -- whole-array reassignment. `a = someOther;` makes a.data alias
    // someOther's pool, so BOTH sides must survive: the target because its
    // original pool is no longer the one it names, the RHS because the target now
    // shares it. Widened past LVVar-only to every assign shape with a
    // not-obviously-scalar RHS, which also covers `rec(i) = <row>`.
    let assignSeeds =
        subs |> List.collect (fun e ->
            match e with
            // Copy-in-place: an assign that will compile to `std::copy_n` into the
            // target's OWN pool creates no aliasing at all -- that is the whole
            // point of the transform -- so it seeds NEITHER side. The RHS temp
            // becomes ordinary scope-owned storage and is freed at scope exit;
            // the target keeps the single pool it has always had.
            | IRAssign (target, value) when (copyInPlaceAssign target value).IsSome -> []
            // Owned move (gap G92): the target frees its previous pool and
            // takes R's, so R's pool now belongs to the target -- R is spared
            // from this scope's frees, the target is NOT pinned (it is freed
            // at its own scope's exit, whatever it then holds).
            | IRAssign (target, value) when (ownedMoveAssign target value).IsSome ->
                [ snd (ownedMoveAssign target value).Value ]
            // a whole row's cells are copied: neither side is shared
            | IRAssign (target, _) when (match rowStoreOf target with Some (_, at, _) -> Blade.Optimize.holdsNoStorage at.ElemType | None -> false) -> []
            | IRAssign (target, value) ->
                let targetIds = match target with LVVar tid -> [tid] | _ -> []
                let valueIds =
                    match inferExprType value with
                    | IRTScalar _ | IRTUnit -> []
                    | _ -> collectVarRefsIR value |> Set.toList
                targetIds @ valueIds
            | _ -> [])
    // The same inside a block no scope opened (openRebindingBlock): its arrays are
    // stamped with the let the block is the value of.
    let assignSeeds =
        assignSeeds
        @ (scopeLets |> List.choose (fun (owner, v) ->
            if v.IsIRLet && allSubExprsWithExtents v |> List.exists (fun e ->
                match e with
                | IRAssign (LVVar _ as target, value) ->
                    (copyInPlaceAssign target value).IsNone && (ownedMoveAssign target value).IsNone
                    && not (Blade.Optimize.holdsNoStorage (inferExprType value))
                | _ -> false) then Some owner else None))
    // Seed 2 -- captures. A step function's `[&]` capture of an outer mut (and
    // any kernel lambda's captures) keeps reading that storage after the scope's
    // own use of it ends.
    // The RETURN expression counts too (it is in `subs`, whatever its type):
    // a closure returned from the function (`function mk(n) = { let v = ...;
    // lambda(k) -> reduce(v, (+)) + k }`) copies v's wrapper and keeps reading
    // v's pool after the frame is gone (CodeGenExprSupport, "CLOSURE VALUES
    // CAPTURE BY VALUE"), and a scalar-returning call can STORE one
    // (`stash(out, <closure>)`); the return seed below only sees ids, never
    // what a callable captured.
    let rec carriesFn (t: IRType) =
        match t with
        | IRTScalar _ | IRTUnit | IRTIdxTagged _ -> false
        | IRTUnitAnnotated (inner, _) -> carriesFn inner
        | ArrayElem at -> carriesFn at.ElemType
        | IRTTuple ts -> ts |> List.exists carriesFn
        | _ -> true
    // WHY WHAT IS NOT SEEDED MAY BE FREED (gap G54). The frees stand after the
    // scope's last statement, and after the return value where it is evaluated
    // into a local first. A pool of the scope can then still be named by four
    // things only, and each has its seed:
    //   1. the RETURNED VALUE: every name in the return is a seed, unless its
    //      type holds no storage and no function (`isScalarTy`), or it is a pool
    //      of its own built before the frees (the arms of `retSeeds`). A tuple or
    //      struct literal is evaluated before them too and seeds the members it
    //      hands on; the numbers beside those are lets by now
    //      (`nameReturnedNumbers`), so its text names only what leaves;
    //   2. a STORE into storage that outlives the scope: `assignSeeds` for the
    //      scope's own assignments, `retentionSeeds` for one inside a call;
    //   3. a CLOSURE over the pool: `captureSeeds` takes every callable the scope
    //      mentions, except `provedSync`. That exemption holds because (a) every
    //      mention is a slot, so the closure runs inside a statement of this
    //      scope or its value-first return, and the statement is over before the
    //      frees; (b) the loop nest, the fold or the callee that receives it
    //      drops it: a nest and a fold keep no kernel, and an argument is a slot
    //      only for a callee that retains nothing (`argSlots`); (c) no other
    //      callable captures it, unless that one is exempt too (`closed`); (d)
    //      what it computes cannot name the capture: the statement's value holds
    //      no storage or is a dense pool of plain cells the statement made, and
    //      the closure stores no reference (`callableMayRetain`);
    //   4. a PROVIDER WRITE, emitted elsewhere: `providerSeeds`.
    // A name reached from a seed is a seed (`propagate`): through every let but
    // one whose value is a number or a fresh pool of plain cells, whose storage
    // is its own. Anything the walks below do not recognise stays seeded, so an
    // unknown form leaks and is never freed early. `blade test owned-move` runs
    // the product of return shapes and capture uses under ASan.
    //
    // SYNCHRONOUS KERNEL SLOTS (a POSITIVE classification of every
    // statement root, slot by slot, fail closed). EVERY callable occurrence
    // in the scope -- each let's value and the return: an assign's value
    // (`out(0) = <closure>`: assignSeeds names only the callable's id, so its
    // captures are seeded HERE), a call argument (`stash(out, <closure>)`, in
    // a let or in the return), a deferred map, a returned closure, a direct
    // call of a local function -- pins its captures, EXCEPT an occurrence
    // proved to run and die inside its statement:
    //   * it is a KERNEL SLOT of a statement root:
    //       - of a scope LET (`letSlots`, gaps G515 and G680): the kernels of a
    //         fold, of a computed map, composition or `<$>` stage, of a sort or a
    //         mask, and the callee of a direct call, wherever the let's value
    //         EVALUATES them; an array result must be a fresh DENSE pool whose
    //         cells hold no storage: the statement runs the kernel to the end,
    //         and neither the cells it wrote nor an index table (a ragged or
    //         masked result's, which may be an input's) names a capture;
    //       - of a statement a scope let RUNS as part of itself (gap G675,
    //         `stmtSlots`): a statement of a counted loop's body (a `let rec`'s
    //         step, seed or copy nest), of a block nested as a value or of a
    //         conditional's arm, judged by the same whitelist, or a scalar value
    //         a store writes to its cell (by `slotsOf`). The loop is itself a
    //         statement of the scope: every trip has ended before the scope's
    //         frees;
    //       - of the RETURN: found by the GENERIC walk `slotsOf` below
    //         (every child of a scalar node; a fold's kernel legs and the
    //         kernels of the computation it consumes),
    //         or the kernel of the return's whole materialized map, sort or
    //         mask (run into `__retN` BEFORE the scope frees, CodeGen's
    //         statement-shaped return arm);
    //   * EVERY reference to the callable among the scope's sub-expressions, the
    //     return's included, is such a slot (an object_for application names its
    //     kernel twice, `Kernel` and the loop's provenance
    //     `IRObjectFor.Kernel`: one reference), and no callable that is not
    //     itself admitted captures it. The `let k = lambda ..` that binds it
    //     is no reference: it builds a closure and runs nothing;
    //   * it writes nothing outside itself (`callableMayWrite`: transitive
    //     through every callable it names, an unresolved callee a write), or
    //     what it writes keeps no reference to storage it was handed or
    //     captures (`callableMayRetain`, gap G221: a closure stored from its
    //     body is retained, a number stored in a cell is not);
    //   * its return type cannot hold a function.
    // Only such a callable's captures are not seeded; the captured array then
    // takes the ordinary scope-exit free beside its siblings. A let-bound map
    // with no `|> compute` is deferred: its kernel runs at a later statement,
    // so it is admitted only when that statement is known (`sharedMapSlots`).
    // POOL-FREE VALUE TYPES (the fifth Codex look of W4B-C: decided by what a
    // scope free covers, not by a list of "scalar" spellings). A node is
    // walked by the return classification iff its inferred type can hold
    // NEITHER array storage NOR a function. EVERY IRType constructor is named
    // (no wildcard), so a new one fails to compile here instead of silently
    // stopping the walk:
    //   * a plain scalar of any numeric / Bool element; a String too -- its
    //     C++ value owns heap characters but never an array POOL, so no scope
    //     free can cover or be pinned by it; ETUnit is the unit value
    //     (assignments) and is NOT walked;
    //   * a unit-annotated or INDEX-TAGGED type over a pool-free inner
    //     (`Float<meters>`, `Nat<I>`), peeled recursively;
    //   * NOT walked: an array / function (IRTArrow), a tuple (the joined-fold
    //     rule below is the one tuple admission), a loop object, a suspended
    //     computation, unit, an arity-polymorphic, type-level natural,
    //     distribution (erased to packed cumulant pools), named (a struct may
    //     hold arrays), group-keys or still-unresolved type.
    let rec isScalarTy (t: IRType) =
        match t with
        | IRTScalar et ->
            (match et with
             | ETInt32 | ETInt64 | ETNat32 | ETNat64 | ETFloat32 | ETFloat64 | ETComplex64 | ETComplex128 | ETBool | ETString -> true
             | ETUnit -> false)
        | IRTUnitAnnotated (inner, _) -> isScalarTy inner
        | IRTIdxTagged (inner, _) -> isScalarTy inner
        | IRTTuple _ | IRTLoop _ | IRTComputation _ | IRTUnit | IRTPoly _ | IRTNat _
        | IRTDist _ | IRTNamed _ | IRTInfer _ | IRTGroupKeys _ | IRTArrow _ -> false
    let legs (k: IRExpr) = match k with IRTuple ks -> ks | k -> [ k ]
    // LOOP OBJECTS AND COMPOSITIONS UNDER A NAME (`let f = object_for(k)`, `let p =
    // o1 >>@ o2`, `let both = f >> g`; gap G705): the let builds a value and runs
    // nothing. What it names runs where the name is applied, so its kernels are
    // slots exactly when every use of the name is one (`withObjects` below).
    let objectLets =
        (scopeLets @ (subs |> List.choose (fun e -> match e with IRLet (id, v, _) -> Some (id, v) | _ -> None)))
        |> List.filter (fun (_, v) -> match v with IRObjectFor _ | IRComposeObj _ | IRCompose _ -> true | _ -> false)
        |> Map.ofList
    // The kernels that run when a computation is FORCED, by `|> compute` or by the
    // fold that consumes it: a map's, a composition's stages, a `<$>` stage's own
    // and those of what it stands on, both sides of a choice, the leaves of a
    // joined traversal. A loop object or a composition applied under a name is
    // given as that name (`objectLets` below follows it).
    // WALKER: whitelist -- the kernels a forced computation runs; default [] = "no slot", safe because an unnamed occurrence stays in the scope's escape seeds (no free: a leak, never a dangle)
    let rec forcedKernels (e: IRExpr) : IRExpr list =
        match e with
        | IRCompute x -> forcedKernels x
        | IRApplyCombinator info -> info.Kernel :: (if info.Loop.IsIRVar then [ info.Loop ] else [])
        | IRComposeApply info -> forcedKernels info.Composition
        | IRVar (id, _) when objectLets.ContainsKey id -> [ e ]
        | IRComposeObj (l, r) | IRFusion (l, r) | IRParallel (l, r, _) | IRChoice (l, r) | IRFallback (l, r) ->
            forcedKernels l @ forcedKernels r
        | IRObjectFor o | IRApp (IRObjectFor o, _, _) -> [ o.Kernel ]
        | IRFunctorMap (f, x) -> f :: forcedKernels x
        | IRGuard (_, x) -> forcedKernels x
        | _ -> []
    // The callables and names a loop object or a composition is made of.
    // WALKER: whitelist -- objects, compositions and names; default [] = "no slot", safe because an unnamed occurrence stays seeded (no free)
    let rec objectParts (e: IRExpr) : IRExpr list =
        match e with
        | IRObjectFor o -> [ o.Kernel ]
        | IRComposeObj (l, r) | IRCompose (l, r) -> objectParts l @ objectParts r
        | IRVar _ -> [ e ]
        | _ -> []
    // A function-free TUPLE OF SCALARS (nested tuples of scalars included): the
    // accumulators of a joined fold, or a value a scope evaluates whole before its
    // frees (gap G705).
    let rec scalarTuple (t: IRType) =
        match t with
        | IRTTuple ts -> not ts.IsEmpty && ts |> List.forall (fun t -> isScalarTy t || scalarTuple t)
        | _ -> false
    // A result whose storage can name no capture: dense arrays of cells that hold
    // no storage, alone or in a tuple.
    let rec plainResult (t: IRType) =
        match stripUnits t with
        | ArrayElem at -> isFreeableDenseArrayType at && Blade.Optimize.holdsNoStorage at.ElemType
        | IRTTuple ts -> not ts.IsEmpty && ts |> List.forall (fun t -> isScalarTy t || plainResult t)
        | _ -> false
    // A partial fold's STATE is what its kernels hand back, copied nowhere: a
    // kernel that yields a row could hand back a view of a capture.
    let yieldsCell (k: IRExpr) =
        match resolveKernel k with
        | Some rk -> Blade.Optimize.holdsNoStorage rk.Callable.RetType
        | None -> false
    // THE RETURN WALK, GENERIC (the fourth Codex look of W4B-C: no container
    // list -- `if` / `match` / `let`, `fma`, complex constructors, casts,
    // comparisons, a call's scalar arguments, and any node added later). A
    // SCALAR-typed node is evaluated, whole, inside the return statement, which
    // a scalar return evaluates into a local BEFORE the scope frees (CodeGen's
    // value-first return shape; a branching return runs the arm it takes as an
    // immediately-invoked body there too), so it is walked through EVERY
    // ExprShape child; the walk stops at any child that is not scalar-typed --
    // a function-typed node (a callable VALUE: a call's callee, a callable
    // argument, a closure -- stays seeded), an array-typed node (an array call
    // argument, a deferred map), a unit-typed assignment -- and lambda / kernel
    // bodies are never children (lifted, IRVar leaves). A FOLD contributes its
    // kernel legs and the kernels of the computation it consumes as slots; a
    // JOINED fold (a function-free tuple of scalars, IRReduceCompute over an
    // `<&!>` IRFusion tree) is its own boundary: its legs and every fusion
    // leaf's map kernel. A block's lets (inside an arm) are statements of their
    // own. Nothing is hoisted or evaluated differently: this only classifies,
    // and every occurrence it does not name stays in `subs`.
    let rec slotsOf (e: IRExpr) : IRExpr list =
        StackGuard.check "kernel slots of an expression" Blade.Ast.noSpan
        let ty = inferExprType e
        // (a struct of scalars too; a tuple that holds one is no return's slot, returnsPlainData)
        if isScalarTy ty || scalarTuple ty || (ty.IsIRTNamed && namesNoStorage false ty) then
            match e with
            | IRCompute (IRReduce _ as inner) | IRCompute (IRReduceCompute _ as inner) -> slotsOf inner
            | IRReduce (arr, k, seed) -> legs k @ forcedKernels arr @ callSlots arr @ (seed |> Option.toList |> List.collect slotsOf)
            | IRReduceCompute (comp, k, seed) -> legs k @ forcedKernels comp @ slotsOf seed
            // A DIRECT CALL of a callable of this scope, an immediately invoked
            // lambda (the sixth Codex look of W4B-C) or a local function (gap
            // G680): the callee's body runs synchronously inside this pool-free
            // call, so the occurrence itself is a slot. A callable ARGUMENT is
            // one when the callee keeps nothing it is handed (`argSlots`).
            | IRApp (f, args, _) -> f :: argSlots f args
            | IRLet (_, stmt, rest) -> stmtSlots stmt @ slotsOf rest
            | _ ->
                let (ExprShape (kids, _)) = e
                kids |> List.collect slotsOf
        else callSlots e
    // A DIRECT CALL WHOSE ARRAY IS NEW (`let r = h(2.0)`, `reduce(h(2.0), (+))` with
    // `h` a local function that returns a map; gap G705): its body has run when the
    // call is done, and neither the array's cells nor its table are a capture's.
    // WALKER: whitelist -- one array call and its arguments; default [] = "no slot", safe because an unnamed occurrence stays seeded (no free)
    and callSlots (e: IRExpr) : IRExpr list =
        match e with
        | IRApp (f, args, _) | IRCompute (IRApp (f, args, _))
                when not f.IsIRObjectFor && freshReturnOf f = FreshPool && plainResult (inferExprType e) ->
            f :: (args |> List.collect slotsOf)
        | _ -> []
    // The arguments of a call whose result holds no storage (a number, or
    // nothing). A callable argument (`integrate(lambda(x) -> x * w(1), 2.0)`) is a
    // slot when the callee is known and may retain nothing it is handed
    // (`callableMayRetain`: a callee that stores it, hands it to an unknown
    // callee or puts it in a kernel slot does): the call has ended with the
    // statement, and neither its result nor any storage names the closure.
    and argSlots (f: IRExpr) (args: IRExpr list) : IRExpr list =
        let keepsNothing = lazy (match resolveKernel f with Some rk -> not (callableMayRetain rk.Callable) | None -> false)
        args |> List.collect (fun a ->
            match resolveKernel a with
            | Some _ -> if keepsNothing.Value then [ a ] else []
            | None -> slotsOf a)
    // The scope-let whitelist: what evaluating the let's value runs to its end
    // where the let stands. A deferring form (a bare guard, choice or stage,
    // whose node may type as a scalar, G339) runs where it is read: no slot.
    // WALKER: whitelist -- the slots of a let's value: members and elements, scalar expressions, folds, sorts, masks and forced computations with a plain result; default [] = "no slot", safe because an unnamed occurrence stays seeded (no free)
    and letSlots (value: IRExpr) : IRExpr list =
        let ty = inferExprType value
        match value with
        | IRLet _ -> stmtSlots value
        // evaluated where the tuple, the literal or the struct is built (a
        // tuple of deferred members only has no slot among them)
        | IRTuple es | IRArrayLit (es, _) -> es |> List.collect letSlots
        | IRStructLit (_, fields) -> fields |> List.collect (snd >> letSlots)
        // (an object_for application with no `|> compute` is a deferring form,
        // IRLift.isDeferredValueForm: no slot, by the arm below. Lead's review:
        // lowering forces only `<@>` and composition lets at their binding.)
        | _ when Blade.IRLift.isArrayStage value ->
            if value.IsIRCompute && Blade.Optimize.holdsNoStorage ty then forcedKernels value else []
        | _ when Blade.IRLift.isDeferredValueForm value -> []
        | _ when isScalarTy ty || scalarTuple ty || (ty.IsIRTNamed && namesNoStorage false ty) -> slotsOf value
        | IRReduce (arr, k, _) | IRCompute (IRReduce (arr, k, _))
        | IRReduceCompute (arr, k, _) | IRCompute (IRReduceCompute (arr, k, _)) when plainResult ty ->
            legs k @ forcedKernels arr |> List.filter yieldsCell
        | IRSort (_, k) | IRCompute (IRSort (_, k)) | IRMask (_, k) | IRCompute (IRMask (_, k)) when plainResult ty -> [ k ]
        | IRApp _ | IRCompute (IRApp _) when not (callSlots value).IsEmpty -> callSlots value
        | IRCompute _ when plainResult ty -> forcedKernels value
        | _ -> []
    // THE STATEMENTS A SCOPE LET RUNS (gap G675). A `let rec` in a function is
    // ONE let of its scope, the time loop, so a step whose value is a map
    // (`prefix :: method_for(range<I>) <@> lambda(i) -> prefix(n - 1, i) + w(i)
    // |> compute`) had its kernel seen by the capture seeds and by no slot:
    // `w` and the trajectory were pinned, one pool each a call. A loop body, a
    // nested block and a conditional's arm are statements like the scope's own
    // (genForRangeBinding, genLetChainBinding, renderUnitStmts: run to their end
    // where they stand, or not at all), so each is classified by the rule a
    // scope let has. What is only built (a deferred map, a closure, a callable
    // argument) is no statement here and stays seeded.
    and stmtSlots (value: IRExpr) : IRExpr list =
        StackGuard.check "kernel slots of a loop body" Blade.Ast.noSpan
        match value with
        | IRForRange (_, _, _, body) -> stmtSlots body
        | IRLet (_, stmt, rest) -> stmtSlots stmt @ stmtSlots rest
        | IRAssign (_, stored) -> slotsOf stored
        | IRConstraintCheck (cond, _, _, _) | IRBreakIf cond -> slotsOf cond
        | IRIf _ | IRMatch _ when isUnitValue value ->
            let (ExprShape (parts, _)) = value
            parts |> List.collect stmtSlots
        | IRApp (f, args, _) when isUnitValue value -> f :: argSlots f args
        | _ -> letSlots value
    let returnSlots (root: IRExpr) : IRExpr list =
        match root with
        | IRCompute (IRApplyCombinator info) when not (carriesFn (inferExprType root)) -> [ info.Kernel ]
        // a sort or a mask is built into `__retN` before the frees too
        | IRSort _ | IRCompute (IRSort _) | IRMask _ | IRFiltered _ | IRCompute (IRMask _)
                when isStatementShapedValue root && isFreshPoolForm root -> letSlots root
        // A JOINED fold as the whole return (the third Codex look of W4B-C):
        // evaluated into `__retN` by CodeGen's IRReduceCompute return arm
        // BEFORE the scope frees, as is a tuple or a struct of scalars (the
        // value-first arm, gap G705). A tuple or struct that holds an array takes
        // the generic arm (frees before `return`, suppressed only for the
        // allocation names its text mentions), so it gets no slot.
        // A returned literal of numbers is filled ahead of the frees too.
        | IRArrayLit (cells, _) when cells |> List.forall (inferExprType >> isScalarTy) -> cells |> List.collect slotsOf
        | _ -> slotsOf root
    // A MAP LEFT DEFERRED whose place of evaluation is known (gap G680), the two
    // exemptions of Lowering.forceBareCombinatorLets: one that only reduction
    // joins read runs inside those joins, and a closed-form domain map its fold
    // has spliced never runs. Each join must be a statement of this scope or its
    // whole return (evaluated before the frees), and no closure may capture the
    // map, which could run it later.
    let sharedMapSlots =
        if not (scopeLets |> List.exists (snd >> _.IsIRApplyCombinator)) then []
        else
            let roots = (scopeLets |> List.map snd) @ retRoots
            let isJoin (e: IRExpr) = match e with IRReduceCompute _ | IRCompute (IRReduceCompute _) -> true | _ -> false
            let elsewhere = roots |> List.filter (isJoin >> not) |> List.map collectVarRefsIR |> Set.unionMany
            let captured =
                subs |> List.choose resolveCallable |> List.collect (_.Captures) |> List.map (_.Id) |> Set.ofList
            let unread =
                Blade.Lowering.unreadDomainMapIdsOfLets scopeLets (retRoots |> List.tryHead |> Option.defaultValue (IRLit IRLitUnit))
            let known = Set.union (Set.difference (Blade.Lowering.joinDeferrableIdsMany roots) elsewhere) unread
            scopeLets |> List.collect (fun (id, v) ->
                if v.IsIRApplyCombinator && known.Contains id && not (captured.Contains id) then forcedKernels v else [])
    // The callables of this scope that hold storage: a lifted callable names what
    // it reads of the scope in its captures.
    let capturing (e: IRExpr) =
        resolveKernel e |> Option.map (_.Callable) |> Option.filter (fun c -> not c.Captures.IsEmpty)
    // References are counted by CALLABLE, not by name: `let k = lambda ..` gives
    // the lifted callable a second one. An object_for application's two are one,
    // and the let that binds a name to a callable runs nothing (a name nothing
    // uses again holds its captures for nobody).
    let provedSync : Set<IRId> =
        let tally (cs: IRCallable list) = cs |> List.countBy (_.Id) |> Map.ofList
        let referenced = subs |> List.filter (_.IsIRVar) |> List.choose capturing
        if referenced.IsEmpty then Set.empty else
        let applied = (scopeLets |> List.collect (snd >> stmtSlots)) @ sharedMapSlots @ (retRoots |> List.collect returnSlots)
        // The kernels of a loop object join the slots when its name does, every use
        // of it: a composition may name objects bound before it, so until nothing
        // is added. A name a callable captures is used elsewhere.
        let rec withObjects (slots: IRExpr list) (waiting: Map<IRId, IRExpr>) =
            let uses (id: IRId) (es: IRExpr list) =
                es |> List.filter (fun e -> match e with IRVar (v, _) -> v = id | _ -> false) |> List.length
            let captured (id: IRId) =
                subs |> List.exists (fun e ->
                    match resolveCallable e with
                    | Some c -> c.Captures |> List.exists (fun cap -> cap.Id = id)
                    | None -> false)
            let run = waiting |> Map.filter (fun id _ -> uses id slots = uses id subs && not (captured id))
            if run.IsEmpty then slots
            else
                let parts = run |> Map.toList |> List.collect (snd >> objectParts)
                withObjects (slots @ parts) (run |> Map.fold (fun m id _ -> Map.remove id m) waiting)
        let slots = withObjects applied objectLets |> List.choose capturing |> tally
        let references = tally referenced
        let notCounted =
            // only when the NAME it binds resolves to the same callable, so that
            // every later use of the name is counted (lead's review: a name this
            // table cannot follow must stay a reference that is no slot)
            let binder (id: IRId) (bound: IRExpr) =
                if not bound.IsIRVar then None else
                match capturing bound, capturing (IRVar (id, inferExprType bound)) with
                | Some c, Some viaName when c.Id = viaName.Id -> Some c
                | _ -> None
            (scopeLets |> List.choose (fun (id, bound) -> binder id bound))
            @ (subs |> List.choose (fun e ->
                match e with
                | IRLet (id, bound, _) -> binder id bound
                | IRApplyCombinator { Kernel = k; Loop = IRObjectFor o } ->
                    (match capturing k, capturing o.Kernel with
                     | Some c, Some twin when c.Id = twin.Id -> Some c
                     | _ -> None)
                | _ -> None))
            |> tally
        let named = referenced |> List.distinctBy (_.Id)
        let count (m: Map<IRId, int>) (c: IRCallable) = m |> Map.tryFind c.Id |> Option.defaultValue 0
        let candidates =
            named |> List.filter (fun c ->
                count slots c = count references c - count notCounted c
                && (not (callableMayWrite c) || not (callableMayRetain c))
                && not (carriesFn c.RetType))
        // One a callable outside the set captures is outside it too. (A callable
        // that calls c by its lifted name forwards c's captures, so they are its
        // own and seeded with it.)
        let names (holder: IRCallable) (c: IRCallable) =
            holder.Captures |> List.exists (fun cap ->
                match resolveCallable (IRVar (cap.Id, cap.Type)) with
                | Some x -> x.Id = c.Id
                | None -> false)
        let rec closed (admitted: IRCallable list) =
            let ids = admitted |> List.map (_.Id) |> Set.ofList
            let holders = named |> List.filter (fun h -> not (ids.Contains h.Id))
            let kept = admitted |> List.filter (fun c -> not (holders |> List.exists (fun h -> names h c)))
            if kept.Length = admitted.Length then ids else closed kept
        closed candidates
    let ownedTargets = (ownedMoveAssignsCell ()).Value |> Map.toList |> List.map snd |> Set.ofList
    let captureSeeds =
        subs |> List.collect (fun e ->
            match resolveCallable e with
            | Some c when not (provedSync.Contains c.Id) -> c.Captures |> List.map (_.Id)
            | _ -> [])
        // An admitted captured target has a whole-module synchronous-use
        // certificate; its last pool dies at the owner's exit, not per kernel.
        |> List.filter (fun id -> not (ownedTargets.Contains id))
    // Seed 3 -- provider write sources. Program-global and cheap; a written array
    // is flattened and handed to a provider writer emitted elsewhere.
    let providerSeeds =
        ctx.ProviderWrites |> Map.toList |> List.map (fun (_, spec) -> spec.SourceId)
    // Seed 4 -- RETENTION (gap G221). A statement that may leave a reference
    // to storage it reads in storage outliving the scope -- a call whose
    // callee stores its argument in a module mut or a captured outer `let
    // mut`, a kernel that does, an unresolved head given an array, a store of
    // a storage-bearing value anywhere but straight into a cell of one of the
    // scope's own fresh pools (Blade.Optimize.retentionAnalyzer, the shared
    // write facts, fail closed) -- pins EVERY binding the statement names,
    // the complete argument expressions of every invocation form (views,
    // tuples, kernel operands, compositions) and the extents its types carry.
    // Coarse on purpose: a retaining statement is rare, and the pinned pool
    // is then owned by the retainer (a leak, never a use after free).
    let retentionSeeds =
        let retains = scopeRetention scopeLets subs
        // the statement's OWN let id too: allocations made while a statement
        // renders (its nested lets' included) are stamped with that owner
        // (setAllocOwner), so pinning only the nested names spared nothing
        // (Codex diff review d71e628b round 2: a retaining call inside a let
        // rec step block)
        ((scopeLets |> List.map (fun (id, v) -> (Some id, v))) @ (retRoots |> List.map (fun r -> (None, r))))
        |> List.collect (fun (owner, root) ->
            if retains root then
                Option.toList owner
                @ (allSubExprsWithExtents root |> List.choose (fun e -> match e with IRVar (id, _) -> Some id | _ -> None))
            else [])
    // A `<$>` STAGE OVER AN ARRAY (gap G339) is an array, though its node types
    // as the stage's scalar result, so it is neither a scalar let nor a scalar
    // return below. Over a let of this scope that is stored, or over a map, it is
    // a map with a pool and an extents table of its own (stageOwnsItsPool), which
    // stops propagation; over a choice, a guard or a deferred name the result may
    // borrow an operand's extents, so what it reads is pinned.
    let isStage (v: IRExpr) = Blade.IRLift.isArrayStage v
    let stageOwnsPool (v: IRExpr) = stageOwnsItsPool scopeLets v
    // Function-scope return seed. A scalar/unit return provably cannot carry
    // array storage, so it contributes nothing -- without that narrowing
    // `return reduce(B, +)` would pin every `|> compute` temporary in the helper
    // and the whole feature would be inert inside functions. The two LIFTED
    // return forms are skipped too: they are handled by suppressing the `__retN`
    // NAME at the splice point, and seeding their inputs would defeat the point.
    // CONTENTS PROVENANCE (gap G221 m7): a fresh pool whose ELEMENTS can hold
    // storage (closures, structs or tuples holding arrays) is fresh as an
    // allocation, but its cells may name other storage (`[wrap(y)]`: a closure
    // over y). It stops no propagation, and returning it pins what it names.
    // (A fold may return a STRUCT or tuple holding an array, `reduce(boxes,
    // lambda(a, b) -> a)`: its storage is an operand's, not fresh -- Codex
    // diff review d71e628b round 2: `contentsCarry` above.)
    let retSeeds =
        match kind with
        | LoopScope | FuncScope None -> []
        // a tuple or struct literal (gaps G640, G715) is evaluated before the
        // frees: only the members handed on as they are leave with it
        | FuncScope (Some retExpr) when isReturnedLiteral retExpr ->
            handedOnMembers (copiedChoiceMembers scopeLets retExpr) retExpr |> List.collect (collectVarRefsIR >> Set.toList)
        | FuncScope (Some retExpr) when contentsCarry retExpr && not (makesItsMembers scopeLets retExpr) ->
            collectVarRefsIR retExpr |> Set.toList
        | FuncScope (Some retExpr) ->
            match retExpr with
            | IRCompute (IRApplyCombinator _ as map) when isFreshPoolForm map -> []
            | IRArrayLit _ -> []
            // a struct of scalars too is evaluated before the frees (gap G705)
            | e when returnsPlainData e -> []
            | e when copiedChoice scopeLets e || returnsFreshChoice e -> []
            // a choice with arms of this body's own beside storage it hands back: the
            // return keeps the one it took and frees the others (gap G964)
            | e when not (returnedOwnArms scopeLets e installed).IsEmpty ->
                let own = returnedOwnArms scopeLets e installed
                returnedArms e |> List.collect (fun arm ->
                    match arm with
                    | IRVar (id, _) when List.contains id own ->
                        (match scopeLets |> List.find (fun (l, _) -> l = id) with
                         | (_, v) when isFreshPoolForm v -> []
                         | (_, v) -> collectVarRefsIR v |> Set.toList)
                    | _ when (lentLocals scopeLets installed arm).IsSome -> []
                    | _ -> collectVarRefsIR arm |> Set.toList)
            | e when isStage e -> if stageOwnsPool e then [] else collectVarRefsIR e |> Set.toList
            // `return f(x, y, z)` where f is a FreshPool callee: the returned
            // wrapper is a fresh pool with its own extents, so it can alias
            // none of the argument bindings -- and the fallthrough return arm
            // evaluates the call into a local (`auto __rv = f(...);`) BEFORE
            // the scope frees are emitted, so x/y/z are dead by the time they
            // are freed. Seeding them only pinned one array per helper call
            // (measured on 09_qg_atmosphere: three 64x64 fields leaked per
            // H_single invocation, every timestep). NotFresh callees keep the
            // wide seeding: their return may hand back an argument itself.
            | IRApp (f, _, _) when freshReturnOf f = FreshPool -> []
            // ... or the arrays of a tuple or a struct the callee made (gap G963)
            | e when makesItsMembers scopeLets e -> []
            // An INTERIOR VIEW of a scope-local array (`return traj(k)`). The
            // return arm materializes the slice into its own pool before these
            // frees are emitted, so the base is ordinary scope-owned storage
            // from here on. Seeding it would pin the WHOLE array for the life
            // of the program -- and since a function frame runs per CALL, that
            // is an unbounded leak, not a one-off (measured: a 10000x4
            // trajectory per `integrate` invocation). Paired with
            // genFuncBodyScoped's matching arm through returnedInteriorView;
            // narrowing here WITHOUT that arm would be a use-after-free.
            | IRIndex _ when (returnedInteriorView scopeLets retExpr).IsSome -> []
            // A returned `stack(...)` / `join(...)`: genFuncBodyScoped's
            // statement-shaped return arm materializes it into a FRESH `__retN`
            // pool (genStackJoinBinding: a dense alloc plus a per-source copy;
            // never a view) and only THEN emits the scope frees, so every
            // source is dead before it is freed. Seeding the sources pinned the
            // whole step state a time-stepping function stacks (measured on
            // examples/09_qg_atmosphere: `bstep` returned `stack(q1n, q2n, h1n,
            // g1, h2n, j1)` and leaked its four computed fields, 64 KB each,
            // every step -- 1.4 GB over the run). `sequence` is NOT in this
            // arm: it ALIASES its children (isFreshPoolForm says so).
            | IRStack _ | IRJoin _ | IRSubset _ -> []
            // Every other STATEMENT-SHAPED FRESH form -- decompact, transpose,
            // negate / conjugate, gram, matmul, solve, eigh, sort, mask, the set
            // ops: the same statement-shaped return arm builds it into a fresh
            // `__retN` pool with its own extents table before the scope frees
            // (`isFreshPoolForm` holds out every form that borrows an operand's
            // storage or extents), so its operands are dead when freed. This is
            // the judgment a fresh-pool LET already gets from `propagate` below:
            // `let D = decompact(P, 0); D` freed P, while the direct `decompact(P,
            // 0)` return seeded P and leaked its packed pool every call (66 KB a
            // call for a 128 x 128 triangle; `transpose(<computed>, [0, 1])`
            // leaked its 128 KB operand the same way).
            | e when isStatementShapedValue e && isFreshPoolForm e -> []
            | _ ->
                if Blade.Optimize.holdsNoStorage (inferExprType retExpr) then []
                else collectVarRefsIR retExpr |> Set.toList
    // A SCALAR-typed let holds no storage, so nothing it read can be aliased
    // through it: propagation stops there exactly as at a fresh pool. Without
    // this barrier a kernel capturing `m` in `let m = reduce(y, (+)) / n`
    // seeded m (capture seed), propagation walked into m's value, and y --
    // merely READ to compute a scalar -- was pinned and leaked on every call
    // (measured: the demean / normalize shape leaked its input-sized pool
    // per invocation).
    let scalarValued (value: IRExpr) =
        if isStage value then false else
        match inferExprType value with
        | IRTScalar _ | IRTUnit -> true
        | t -> isScalarTy t
    // An owned-move donor that the function-body emitter DEEP-COPIES is a
    // barrier too, as is any other plain dense copy (a returned row, gap G716). Pin the donor (the target owns its pool after the move),
    // not the initializer it merely read. In particular, a NotFresh call's
    // single-use staging wrapper can die at this copy without pinning its
    // argument. Keep propagation when canAliasStagingLet elides the copy.
    let copiedMoveSource (id: IRId) (value: IRExpr) =
        match kind, value with
        | FuncScope _, IRVar (srcId, (ArrayElem at as ty))
                when Set.contains id ctx.MutableArrayLets
                     && (Map.containsKey id (ownedMoveAssignsCell ()).Value
                         || (isPlainDensePool ty && namesNoStorage false at.ElemType)) ->
            not (canAliasStagingLet scopeLets (Some id) srcId retRoots)
        | _ -> false
    let ownedLent = (emission ()).Facts.OwnedMoveLent.Value
    // (the return keeps such an array only where it is the member, spareReturnedName and
    // genFuncBodyScoped's literal; gap G964)
    let comparedMembers =
        match kind with
        | FuncScope (Some retExpr) ->
            (returnedOtherName scopeLets retExpr installed |> Option.map fst |> Option.toList)
            @ (lentMembers scopeLets retExpr installed |> List.map fst)
            |> Set.ofList
        | _ -> Set.empty
    let rec propagate (acc: Set<IRId>) =
        let acc' =
            scopeLets |> List.fold (fun s (id, value) ->
                let ownsPool = isFreshPoolForm value || copiedMoveSource id value || stageOwnsPool value
                if Set.contains id s && not (ownsPool && not (contentsCarry value)) && not (scalarValued value)
                   && not (makesItsMembers scopeLets value)
                   // (the move compares the two arrays, and the target frees what it holds)
                   && not (ownedLent.Contains id)
                   && not (comparedMembers.Contains id)
                then Set.union s (collectVarRefsIR value)
                else s) acc
        // Scratch reuse: an escaping reuser's storage IS its donor's, so the
        // donor escapes with it (chains resolve to the root by iteration).
        let acc'' =
            Blade.OptimizePlans.PoolReuseTable.donors ()
            |> Map.fold (fun s reuser donor -> if Set.contains reuser s then Set.add donor s else s) acc'
        if acc'' = acc then acc else propagate acc''
    propagate (Set.ofList (assignSeeds @ captureSeeds @ providerSeeds @ retSeeds @ retentionSeeds))

/// The lets of this scope (nested ones included) whose VALUE outlives it: the
/// scope returns it, stores it outside, or hands it to something that does (gap
/// G595). Asked for ragged literals, whose cells are automatic arrays: one that
/// leaves takes its storage from the heap instead.
///
/// `computeScopeEscapes` is not the question. It decides what may be FREED, so it
/// pins the captures of every callable the scope mentions, a kernel that runs and
/// dies here included; a literal a kernel reads would move to the heap and leak.
/// Here a capture counts only when the callable itself leaves. Every seed is one
/// of that function's too, so a literal moved to the heap is spared by its frees.
///
/// Empty at once for a scope with no ragged literal.
let literalsLeavingScope (ctx: CodeGenContext) (kind: ScopeKind) (scopeLets: (IRId * IRExpr) list) : Set<IRId> =
    let retRoots =
        match kind with
        | FuncScope (Some retExpr) -> [ retExpr ]
        | _ -> []
    let roots = (scopeLets |> List.map snd) @ retRoots
    let lets = scopeLets @ (roots |> List.collect letValuesIn)
    let isRaggedLiteral (v: IRExpr) =
        match v with
        | IRArrayLit (_, at) -> isRaggedArrayType at || isDepIdxArrayType at
        | _ -> false
    if not (lets |> List.exists (fun (_, v) -> isRaggedLiteral v)) then Set.empty
    else
    let rec withCaptures (acc: Set<IRId>) (id: IRId) : Set<IRId> =
        if acc.Contains id then acc
        else
            let acc = acc.Add id
            match resolveCallable (IRVar (id, IRTUnit)) with
            | Some c -> c.Captures |> List.fold (fun s cap -> withCaptures s cap.Id) acc
            | None -> acc
    let named (ids: Set<IRId>) = ids |> Set.fold withCaptures Set.empty
    // The names whose storage a value may still refer to.
    // Follows the forms that hand a named value through (tuple, struct, if, let tail) and stops at a value that holds no storage or is a pool of its own; default = every name below, with the captures of a callable among them (too many only moves a literal to the heap)
    let rec carried (e: IRExpr) : Set<IRId> =
        StackGuard.check "values leaving a scope" Blade.Ast.noSpan
        let stage = Blade.IRLift.isArrayStage e
        if not stage && Blade.Optimize.holdsNoStorage (inferExprType e) then Set.empty
        elif not stage && isFreshPoolForm e && not (contentsCarry e) then Set.empty
        else
            match e with
            | IRTuple es -> es |> List.map carried |> Set.unionMany
            | IRStructLit (_, fields) -> fields |> List.map (snd >> carried) |> Set.unionMany
            | IRIf (_, a, b) -> Set.union (carried a) (carried b)
            | IRLet (_, _, body) -> carried body
            | _ -> named (collectVarRefsIR e)
    // An assignable `let b = r` copies r's cells, except where the function-body
    // emitter keeps it as an alias.
    let copied (id: IRId) (value: IRExpr) =
        match value with
        | IRVar (srcId, _) when Set.contains id ctx.MutableArrayLets ->
            (match kind with
             | FuncScope _ -> not (canAliasStagingLet scopeLets (Some id) srcId retRoots)
             | LoopScope -> true)
        | _ -> false
    let subs = roots |> List.collect allSubExprsWithExtents
    let retains = scopeRetention scopeLets subs
    let edges =
        (scopeLets |> List.map (fun (id, v) -> (id, if copied id v then Set.empty else carried v)))
        @ (roots |> List.collect letValuesIn |> List.map (fun (id, v) -> (id, carried v)))
        @ (subs |> List.choose (fun e ->
            match e with
            | IRAssign (LVVar tid, value) -> Some (tid, carried value)
            | IRAssign (IndexOfNamed (tid, _, _, _), value) -> Some (tid, carried value)
            | _ -> None))
    let seeds =
        roots |> List.map (fun root ->
            if not (retains root) then Set.empty
            else
                match root with
                // `w = v` with w outside: what v refers to, not what it read
                | IRAssign (_, value) when not (retains value) -> carried value
                | _ -> allSubExprsWithExtents root |> List.map collectVarRefsIR |> Set.unionMany |> named)
    let returned =
        retRoots |> List.map (fun r ->
            if (returnedInteriorView scopeLets r).IsSome || copiedChoice scopeLets r then Set.empty
            else
                match copiedChoiceMembers scopeLets r with
                | [] -> carried r
                | copied -> handedOnMembers copied r |> List.map carried |> Set.unionMany)
    let rec grow (acc: Set<IRId>) =
        let acc' = edges |> List.fold (fun s (id, refs) -> if Set.contains id s then Set.union s refs else s) acc
        if acc'.Count = acc.Count then acc else grow acc'
    grow (Set.unionMany (seeds @ returned))

/// A LET WHOSE VALUE IS A BLOCK THAT POINTS A NAME OF ITS OWN AT ANOTHER ARRAY (`let row =
/// { let mut t = f(p); t = x; t + x }`, a recursion's step; gap G1161), as the lets of the
/// scope around it: every allocation of a let is stamped with that let's id
/// (setAllocOwner), so what escapes under a name inside the block has to be a let of the
/// scope to be spared. (A function body opens every block: deepUnrollBody.)
let openRebindingBlock (id: IRId, value: IRExpr) : (IRId * IRExpr) list =
    if not value.IsIRLet || not (value |> existsIRExpr (function IRAssign (LVVar _, v) -> not (Blade.Optimize.holdsNoStorage (inferExprType v)) | _ -> false)) then [ (id, value) ]
    else
        let (inner, last) = deepUnrollBody value
        let own = inner |> List.map fst |> Set.ofList
        if inner |> List.exists (snd >> existsIRExpr (function IRAssign (LVVar t, _) -> own.Contains t | _ -> false)) then inner @ [ (id, last) ]
        else [ (id, value) ]

/// Does this block name a tuple or a struct whose arrays a call makes (membersMade)?
let bindsCarrier (block: IRExpr) : bool =
    let (lets, _) = Blade.IRLift.peelLetChain block
    lets |> List.exists (fun (_, _, v) -> (membersMade v).IsSome || (mayBeNewMembers v).IsSome)

/// Hoist FreshPool-returning calls out of ARGUMENT position into fresh lets.
/// `g(f(x))` evaluates f's fresh array as a C++ temporary no let ever names,
/// so the scope tracker cannot register it and its pool leaks every call
/// (measured on 09_qg_atmosphere: `__spectra_1(uhat(ll, ph))` and
/// `__spectra_2(flux(u, 0.0, q))` each dropped a 64x64 field per timestep).
/// Hoisted into `let t = f(x)`, the binding takes the ordinary site-3/3b
/// registration and scope-exit free. isFreshCallArgument has the guards;
/// anything else stays inline (and keeps leaking rather than risking a wrong
/// free). The call may stand below other operands of the statement
/// (`x + total(make())`, gap G655): `eagerOperands` says which are walked. A
/// lambda in argument position must keep its body expression-shaped.
///
/// SOURCE ORDER (gap G682). A let runs ahead of the whole statement, so moving an
/// argument into one moves it ahead of every argument before it. In
/// `mix(bump(c), inner(c))`, with `bump` writing c, `inner` then read c too early.
/// The operands of a node are placed right to left (`inSourceOrder`): one that
/// stays behind while a later one moves is bound at its own position when either
/// of them may write, and where it cannot be bound nothing under that node moves
/// (the call stays as it was written, its arguments ordered by writeOrderedBinds,
/// and it leaks). Every caller has the rule: it is here, not in the caller.
///
/// TWO MORE STATEMENTS HOLD SUCH CALLS (gap G676). A BLOCK as the value of a
/// loop-body let (`prefix :: { let pp = prefix(n - 1); step(pp, outer(pp,
/// inner(pp)), s) }`; a function body's blocks are flattened before this runs)
/// is a chain genLetChainBinding emits as statements, so each call moves to a
/// let of its own right before the let of the block that needs it, never out of
/// the block, whose names it may read. A SCALAR STORE (`x(n) = total(f(..))`, a
/// scalar recursion's step) hoists as a call let does. When its value is a block
/// that makes such arrays (`x(n) = { let g = ..; total(f(g)) }`, gap G681), which
/// is one C++ expression inside the store, the block's lets become statements in
/// front of it, freed with the loop body's or the function's.
///
/// A NAMED ROW OF A CALL'S ARRAY (`let w = f()(1)`, gap G627) is a view into an
/// array no let names: the call moves to a let of its own, right before the row's
/// subscripts run, as the program would order `let t = f(); let w = t(1)`. The row
/// names `t`, so a row that leaves the scope keeps it (computeScopeEscapes).
///
/// A MEMBER OF A TUPLE OR A STRUCT (`let t = (f(x), f(y))`, gap G245) is such an array
/// too: under a let of its own it is freed with the scope, or leaves where t does.
///
/// A ROW OF A CHOICE (`let w = (if p then f(m) else m)(1)`, gap G1107) is named the same
/// way, and so is a choice that is a member of a tuple or a struct. `returned`: `e` is
/// what a function returns. Such a row may then be the caller's own (a `mut` parameter's,
/// formalism 2.7), and such a member is copied or judged where it stands
/// (copiedChoiceMembers), so both stay.
let private hoistCallArgs (returned: bool) (ctx: CodeGenContext) (builder: IRBuilder) (e: IRExpr) : (IRId * IRExpr) list * IRExpr =
    let isChoice (n: IRExpr) = n.IsIRIf || n.IsIRMatch
    // a row read off a fresh call's array, anywhere in the statement (gap G627)
    let namesRowOfCall =
        e |> existsIRExpr (fun n ->
            match n with
            | IRIndex (((IRApp _ | IRIf _ | IRMatch _) as call), _, _) -> isFreshCallArgument call
            | _ -> false)
    // a member read off a call that makes the arrays of its tuple or struct (gap G963), or
    // may have made them (gap G964)
    let bringsMembers (call: IRExpr) = makesItsMembers [] call || (mayBeNewMembers call).IsSome
    let namesMemberOfCall =
        e |> existsIRExpr (function IRTupleProj ((IRApp _ as call), _, _) | IRFieldAccess ((IRApp _ as call), _) -> bringsMembers call | _ -> false)
    // a store whose block names a tuple a call makes: the tuple's arrays are freed with
    // the statements of the scope, which a kernel of the block may read them in
    let storesOverCarrier = match e with IRAssignAt (_, (IRLet _ as value), _) -> bindsCarrier value | _ -> false
    // (the rows of an array literal are copied into it: `[f(x), f(y)]`)
    let isCarrier (n: IRExpr) =
        n.IsIRTuple || n.IsIRStructLit
        || (n.IsIRArrayLit && (match inferExprType n with ArrayElem at -> arrayRank at > 1 && Blade.Optimize.holdsNoStorage at.ElemType | _ -> false))
    let carriesFreshCall =
        e |> existsIRExpr (fun n -> isCarrier n && (let (ExprShape (members, _)) = n in members |> List.exists isFreshCallArgument))
    if not (holdsFreshCallArguments e) && not namesRowOfCall && not namesMemberOfCall && not storesOverCarrier && not carriesFreshCall then ([], e) else
    let writes = exprMayWriteIn ctx.DeferredComputations
    let isDeferred (id: IRId) = Map.containsKey id ctx.DeferredComputations
    let isScalar (v: IRExpr) =
        match scalarElemOf (inferExprType v) with
        | None | Some ETUnit -> false
        | Some _ -> true
    // Reads the same whatever runs before it. An array's name does too: it hands
    // the array over, and the call reads the cells. A deferred map's does not.
    // WALKER: whitelist -- literals, names nothing rebinds, scalar arithmetic over them; default false = "may read what a later operand writes", safe because it is then bound where it stands, or nothing moves
    let rec stays (r: IRExpr) : bool =
        StackGuard.check "operand order" Blade.Ast.noSpan
        match r with
        | IRLit _ | IRParam _ | IRObjectFor _ | IRMethodFor _ -> true
        | IRVar (id, _) -> not ((reboundVarIdsCell ()).Value.Contains id) && not (isDeferred id)
        | IRBinOp (_, _, a, b, _) -> isScalar a && isScalar b && stays a && stays b
        | IRUnaryOp (_, a) -> isScalar a && stays a
        | _ -> false
    let bindable (r: IRExpr) =
        match r with
        | IRVar (id, _) -> not (isDeferred id)
        | IRApp (f, _, _) -> not f.IsIRObjectFor && not (isUnitValue r)
        | _ -> isScalar r
    // Each operand is (the lets moved out of it, what is left in place).
    let inSourceOrder (operands: ((IRId * IRExpr) list * IRExpr) list) : ((IRId * IRExpr) list * IRExpr list) option =
        List.foldBack (fun (ls: (IRId * IRExpr) list, r: IRExpr) placed ->
            match placed with
            | None -> None
            | Some (later: (IRId * IRExpr) list, rest) ->
                if later.IsEmpty || stays r || not (writes r || later |> List.exists (snd >> writes)) then
                    Some (ls @ later, r :: rest)
                elif bindable r then
                    let tmp = builder.FreshId()
                    Some (ls @ [ (tmp, r) ] @ later, IRVar (tmp, inferExprType r) :: rest)
                else None) operands (Some ([], []))
    // Hoists a fresh call out of call ARGUMENT position, through the operands
    // eagerOperands lists. Any other form is left as it is: the call stays inline
    // and its pool leaks rather than risk a wrong free (a lambda or a
    // conditional's arm is never entered).
    let rec go (e: IRExpr) : (IRId * IRExpr) list * IRExpr =
        StackGuard.check "fresh call arguments" Blade.Ast.noSpan
        match e with
        // (the marked call stays under its marker)
        | KeptCall call -> (match go call, e with | (ls, call'), IRApp (keep, _, ty) -> (ls, IRApp (keep, [ call' ], ty)) | _ -> ([], e))
        | _ ->
        match eagerOperands writes e with
        | None -> ([], e)
        | Some (operands, rebuild) ->
            let isCall = match e with IRApp _ -> true | _ -> false
            let parts =
                operands |> List.mapi (fun i a ->
                    let (ls, r) = go a
                    // operand 0 of a call is its callee
                    // (a call in a tuple, a struct or an array literal built here is named
                    // too: the let of the whole owns no array, gaps G712 and G245)
                    if ((isCall && i > 0) || (isCarrier e && not (returned && isChoice a))) && isFreshCallArgument a then
                        let tmp = builder.FreshId()
                        (ls @ [ (tmp, r) ], IRVar (tmp, inferExprType r))
                    else
                        // (`half(pair(x)[0])`: the call of a tuple whose arrays it makes, gap G712)
                        match r with
                        | IRTupleProj ((IRApp _ as call), _, _) | IRFieldAccess ((IRApp _ as call), _)
                                when isCall && i > 0 && not (Blade.Optimize.holdsNoStorage (inferExprType r)) && bringsMembers call ->
                            let tmp = builder.FreshId()
                            let made = IRVar (tmp, inferExprType call)
                            (ls @ [ (tmp, call) ], match r with IRTupleProj (_, k, flat) -> IRTupleProj (made, k, flat) | IRFieldAccess (_, field) -> IRFieldAccess (made, field) | r -> r)
                        | _ -> (ls, r))
            if parts |> List.forall (fst >> List.isEmpty) then ([], e)
            else
                match inSourceOrder parts with
                | Some (ls, operands') -> (ls, rebuild operands')
                | None -> ([], e)
    // the target is found after the value ran, as in the store as written
    let inertTarget (target: IRExpr) =
        match target with
        | IRVar _ -> true
        | IRIndex (a, idxs, _) -> stays a && idxs |> List.forall stays
        | _ -> false
    let wrap (hoisted: (IRId * IRExpr) list) (rest: IRExpr) =
        List.foldBack (fun (id, v) acc -> IRLet (id, v, acc)) hoisted rest
    // WALKER: rule -- one scalar store; default ([], e) = "another statement, or a store that must stay whole", safe because it is emitted as written (a leak)
    let rec store (e: IRExpr) =
        match e with
        | IRAssignAt (target, value, loc)
                when isScalar value && not (writes target) && (inertTarget target || not (writes value)) ->
            let (hoisted, value') =
                match value with
                | IRLet _ when (not (holdsFreshCallArguments value) && not storesOverCarrier) || assignsWholeArrays value -> ([], value)
                | _ -> storedBlock value
            (hoisted, IRAssignAt (target, value', loc))
        | _ -> ([], e)
    // The lets of a stored block, in order, and the value it ends in.
    // WALKER: spine -- the let chain of a stored block; default = the value it ends in, handed to `go`
    and storedBlock (e: IRExpr) : (IRId * IRExpr) list * IRExpr =
        StackGuard.check "fresh call arguments of a stored block" Blade.Ast.noSpan
        match e with
        | IRLet (id, v, rest) ->
            let (hoisted, v') = statement v
            let (later, final) = storedBlock rest
            (hoisted @ [ (id, v') ] @ later, final)
        | final -> go final
    // One statement: a let's value, a store, or a value on its own.
    // (tells a block and a store from a value; a value goes to `go`)
    and statement (v: IRExpr) : (IRId * IRExpr) list * IRExpr =
        match v with
        | IRLet _ -> ([], block v)
        | IRAssign _ -> store v
        | _ -> (match row v with Some named -> named | None -> go v)
    // the row a statement names, off the array its call makes (gap G627)
    and row (e: IRExpr) : ((IRId * IRExpr) list * IRExpr) option =
        let isArray = match stripUnits (inferExprType e) with ArrayElem _ -> true | _ -> false
        match rowOfFreshCall returnsFreshPool e, e with
        | Some call, IRIndex (_, idxs, ident) ->
            // the call's own arguments move first, in source order (`go`)
            let (hoisted, call') = go call
            let tmp = builder.FreshId()
            Some (hoisted @ [ (tmp, call') ], IRIndex (IRVar (tmp, inferExprType call), idxs, ident))
        | _, IRIndex (((IRApp _ | IRIf _ | IRMatch _) as call), idxs, ident)
                when isArray && not returned && isFreshCallArgument call && not (idxs |> List.exists _.IsIRTuple)
                     && (match call with IRApp (f, _, _) -> (rowDestPlanOf f).IsNone | _ -> true) ->
            let (hoisted, call') = go call
            let tmp = builder.FreshId()
            Some (hoisted @ [ (tmp, call') ], IRIndex (IRVar (tmp, inferExprType call), idxs, ident))
        // an array of a call's tuple (`let a = mk(w).cells`): the call gets the name its
        // arrays are freed by
        | _, IRTupleProj ((IRApp _ as call), i, flat) when isArray && bringsMembers call -> Some (memberOf call (fun made -> IRTupleProj (made, i, flat)))
        | _, IRFieldAccess ((IRApp _ as call), field) when isArray && bringsMembers call -> Some (memberOf call (fun made -> IRFieldAccess (made, field)))
        | _ -> None
    and memberOf (call: IRExpr) (select: IRExpr -> IRExpr) =
        let (hoisted, call') = go call
        let tmp = builder.FreshId()
        (hoisted @ [ (tmp, call') ], select (IRVar (tmp, inferExprType call)))
    // The let chain of a block, nested blocks included. `statement` leaves a form
    // it does not know as it is (its calls stay inline: a leak, never a wrong free).
    and block (e: IRExpr) : IRExpr =
        StackGuard.check "fresh call arguments of a block" Blade.Ast.noSpan
        match e with
        | IRLet (id, v, rest) ->
            let (hoisted, v') = statement v
            wrap hoisted (IRLet (id, v', block rest))
        | tail ->
            let (hoisted, tail') = statement tail
            wrap hoisted tail'
    statement e

let hoistFreshPoolCallArgs (ctx: CodeGenContext) (builder: IRBuilder) (e: IRExpr) = hoistCallArgs false ctx builder e

/// ... of what a function returns.
let hoistReturnedCallArgs (ctx: CodeGenContext) (builder: IRBuilder) (e: IRExpr) = hoistCallArgs true ctx builder e

let internal trackedAllocName (t: TrackedAlloc) : string =
    match t with
    | PoolAlloc (n, _, _, _, _) -> n
    | RawAlloc (n, _) -> n
    | RawArrayData (n, _, _) -> n
    | ShapedAlloc (n, _, _, _) -> n

let internal trackedAllocOwner (t: TrackedAlloc) : IRId option =
    match t with
    | PoolAlloc (_, _, _, _, o) -> o
    | RawAlloc (_, o) -> o
    | RawArrayData (_, _, o) -> o
    | ShapedAlloc (_, _, _, o) -> o

/// The emission state's `Tables.AllocScopeStack` (CppEmission, CodeGenState.fs).
let allocScopeStackCell () : AllocScope list ref = (emission ()).Tables.AllocScopeStack

/// The emission state's `Tables.MainAllocLedger` (CppEmission, CodeGenState.fs).
let mainAllocLedgerCell () : Map<string, TrackedAlloc> ref = (emission ()).Tables.MainAllocLedger

/// Empty the allocation scope stack and main's ledger of THIS emission: the
/// genModule* belt (a previous module that raised mid-emission must not leave a
/// frame active for this one's bindings).
let resetAllocScopeStack () : unit =
    let tables = (emission ()).Tables
    tables.AllocScopeStack.Value <- []
    tables.MainAllocLedger.Value <- Map.empty

let currentAllocScope () : AllocScope option =
    match (allocScopeStackCell ()).Value with
    | top :: _ -> Some top
    | [] -> None

let allocScopeDepth () : int = (allocScopeStackCell ()).Value.Length

/// Drop any frames left above `depth`. A codegen path that raises (a
/// BladeDiagnosticException from a provider or backend limit) must not leave a
/// stale frame active: the NEXT module-level binding's allocations would register
/// into it and its frees would be emitted in the wrong scope.
let truncateAllocScopeStack (depth: int) : unit =
    let cell = allocScopeStackCell ()
    let n = cell.Value.Length
    if n > depth then
        // Frames dropped on an exception path still retire their streamed
        // fiber-buffer names from the program-wide dedup set (see
        // AllocScope.StreamBufNames) -- the declarations they cover were never
        // (or will never be) emitted into a scope the next binding can see.
        let sc = streamBufDeclsCell ()
        for f in cell.Value |> List.take (n - depth) do
            sc.Value <- Set.difference sc.Value f.StreamBufNames
        cell.Value <- cell.Value |> List.skip (n - depth)

let pushAllocScope (kind: AllocScopeKind) (escapes: Set<IRId>) : unit =
    let cell = allocScopeStackCell ()
    let frame = { Kind = kind; Allocs = []; Escapes = escapes
                  SuppressNames = Set.empty; HeapTables = Set.empty; Guards = Map.empty; CurrentOwner = None; Temporaries = Set.empty; StreamBufNames = Set.empty
                  Keeps = Set.empty; GivenUp = Set.empty; Returned = None; DeclaresGivenUp = false
                  Leaves = Set.empty; Holds = None; HandsUp = false; SparedAhead = None }
    cell.Value <- frame :: cell.Value

/// The frame just pushed is a function's own body, or statements whose value holds no
/// array: its pinned arrays may be held to the end of the function (AllocScope.Holds).
let holdHere (lets: (IRId * IRExpr) list) (retExpr: IRExpr) : unit =
    match currentAllocScope (), (emission ()).Scope.FramePools with
    | Some frame, Some pools ->
        let own = not pools.BodyOpen
        pools.BodyOpen <- true
        // (what a function that hands up returns is held like the rest, and leaves by name)
        frame.HandsUp <- own && (pools.HandsUp || pools.Shared)
        if isUnitExpr retExpr || frame.HandsUp || namesNoStorage false (inferExprType retExpr) then frame.Holds <- Some Set.empty
        elif own then
            let rebound (id: IRId) = (reboundVarIdsCell ()).Value.Contains id && not ((ownedMoveAssignsCell ()).Value |> Map.exists (fun _ t -> t = id))
            // WALKER: spine -- the names a returned literal is made of; default [] = "a value with no let of its own"
            let rec names (e: IRExpr) =
                match e with
                | IRVar (id, _) -> [ id ]
                | IRTuple es -> es |> List.collect names
                | IRStructLit (_, fields) -> fields |> List.collect (snd >> names)
                | _ -> []
            // a recursion's buffer leaves under its second name
            let source (id: IRId) =
                lets |> List.tryPick (fun (l, v) -> match v with IRVar (src, _) when l = id -> Some src | _ -> None) |> Option.toList
            frame.Holds <- names retExpr |> List.collect (fun id -> id :: source id) |> List.filter (rebound >> not) |> Set.ofList |> Some
    | _ -> ()

/// The `frame_pools` of one step of a loop whose body is the lets `body`, for the statements
/// of the step to hand their arrays to. Some (Some _): a holder of the step's own, where the
/// step gives no array to a name from outside and leaves no reference behind. Some None:
/// `threaded` steps that do hold nothing, since several threads would share the holder
/// around the loop. None: the step uses that one, as any statement of the function.
let stepHolder (threaded: bool) (body: (IRId * IRExpr) list) : FramePools option option =
    let outer = (emission ()).Scope.FramePools
    let keepsNone (ty: IRType) = try namesNoStorage false ty with ex when not (Blade.Failure.mustSurface ex) -> false
    if body |> List.forall (fun (_, v) -> isUnitValue v && not v.IsIRLet && not v.IsIRForRange && not v.IsIRIf && not v.IsIRMatch && not (v |> existsIRExpr isHandUpCall)) then
        (if threaded then Some None else None)
    else
        let values = body |> List.collect (snd >> allSubExprsWithExtents)
        let own = System.Collections.Generic.HashSet<IRId>(body |> List.map fst)
        for e in values do (match e with IRLet (id, _, _) -> own.Add id |> ignore | _ -> ())
        let targets = (emission ()).Facts.FrameTargets.Value
        let stays =
            values |> List.forall (fun e ->
                match e with
                | IRAssign (LVVar t, v) -> own.Contains t || keepsNone (inferExprType v)
                | IRAssign (IndexOfNamed (_, ArrayElem at, _, _), _) -> keepsNone at.ElemType
                | IRAssign (_, v) -> keepsNone (inferExprType v)
                // (a closure that assigns its maker's name is handed the maker's holder)
                | IRVar _ when not targets.IsEmpty ->
                    resolveCallable e |> Option.forall (fun c -> c.Captures |> List.forall (fun cap -> not (targets.ContainsKey cap.Id) || own.Contains cap.Id))
                | _ -> true)
            // (a function that holds arrays knows already that nothing it runs keeps one)
            && (outer.IsSome || blockKeepsNothing (Blade.IRLift.wrapLets (body |> List.map (fun (id, v) -> (id, IRTUnit, v))) (IRLit IRLitUnit)))
        if stays && not (inCudaDeviceDialect ()) then
            Some (Some { AnyShape = true; HandsUp = false; Shared = false; Holder = OtherHolder; Chain = Set.empty; BodyOpen = true; Held = Set.empty; Reports = [] })
        elif threaded then Some None
        else None

/// The lines of such a step, with its holder declared ahead of them when they use it.
let stepHolderLines (ind: string) (holder: FramePools option option) (body: string list) : string list =
    match holder with
    | Some (Some pools) ->
        settleFramePools (Some pools)
        if body |> List.exists (fun l -> containsIdentToken l "__fr_pools") then
            [ $"{ind}nested_array_utilities::frame_pools __fr_held;   // freed at the end of the step"
              $"{ind}auto* const __fr_pools = &__fr_held;" ]
            @ body
        else body
    | _ -> body

/// Name lets whose value outlives the innermost frame (literalsLeavingScope).
/// No frame (main's top level): nothing leaves, module storage lives to the end.
let noteLeavingLets (ids: Set<IRId>) : unit =
    match currentAllocScope () with
    | None -> ()
    | Some frame -> frame.Leaves <- Set.union frame.Leaves ids

/// Does this let's value outlive a frame it is emitted in?
let letLeavesItsFrame (id: IRId) : bool =
    (allocScopeStackCell ()).Value |> List.exists (fun f -> f.Leaves.Contains id)

let popAllocScope () : AllocScope option =
    let cell = allocScopeStackCell ()
    match cell.Value with
    | top :: rest -> cell.Value <- rest; Some top
    | [] -> None

// deallocArgsFor (the free-side mirror of emitAllocRhs) lives in CodeGenState.

/// Record an allocation against the innermost live scope. An EMPTY stack (main's
/// top level) is a silent no-op -- that single rule is what keeps module bindings
/// alive for auto-print / EXPECT pins without a per-site guard.
let registerAlloc (t: TrackedAlloc) : unit =
    match currentAllocScope () with
    | None ->
        // main's ledger (G92): recorded, never freed
        let led = mainAllocLedgerCell ()
        led.Value <- Map.add (trackedAllocName t) t led.Value
    | Some frame ->
        let stamped =
            match t with
            | PoolAlloc (n, r, a, ex, _) -> PoolAlloc (n, r, a, ex, frame.CurrentOwner)
            | RawAlloc (n, _) -> RawAlloc (n, frame.CurrentOwner)
            | RawArrayData (n, ex, _) -> RawArrayData (n, ex, frame.CurrentOwner)
            | ShapedAlloc (n, r, a, _) -> ShapedAlloc (n, r, a, frame.CurrentOwner)
        (match frame.CurrentOwner with
         // (asTemporaries: the cells are copied into the statement's own array)
         | Some owner when frame.Temporaries.Contains owner -> (emission ()).Tables.ScratchArrays.Add (trackedAllocName t) |> ignore
         | owner -> (emission ()).Tables.PoolOwners[trackedAllocName t] <- owner)
        (match t with
         | PoolAlloc (n, r, a, None, _) when not (a.EndsWith ", nullptr") ->
             (emission ()).Tables.PackedPools[n] <- (r, a, false)
         | _ -> ())
        frame.Allocs <- stamped :: frame.Allocs

/// The template arguments of a packed pool's free with each mask spelled as its
/// VALUES: two pools have one layout when these agree, whatever their masks are named.
let private packedLayoutArgs (args: string) : string =
    let decls = (symmDeclsCell ()).Value
    args.Split ", "
    |> Array.map (fun a ->
        let prefix = $"static constexpr const size_t {a}["
        match decls |> List.tryFind (fun d -> d.StartsWith (prefix, System.StringComparison.Ordinal)) with
        | Some d -> d.Substring prefix.Length
        | None -> a)
    |> String.concat ", "

/// The free of the packed pool registered under the C++ name `name`, when its table is
/// a static one of its own: `body` is the emitted text that declares it.
let private ownPackedPool (body: string list) (name: string) : (string * string) option =
    match (emission ()).Tables.PackedPools.TryGetValue name with
    | true, (routine, args, tableStatic) ->
        let ownTable () =
            body |> List.exists (fun l -> l.Contains $"static constexpr const size_t {name}_extents[")
            && body |> List.exists (fun l -> l.Contains $"> {name} = {{ allocate" && l.Contains $"({name}_extents), {name}_extents }}")
        if tableStatic || ownTable () then Some (routine, args) else None
    | _ -> None

/// What `funcDef`'s body returned, when it is a packed pool: the free of the pool the
/// one `return x;` names, or of the pool a returned call hands on. A table that is
/// not a static one of the pool's own is not recorded, and the caller leaks as before.
let noteReturnedPacked (funcDef: IRFuncDef) (body: string list) : unit =
    let returned =
        match body |> List.tryFindBack (fun l -> l.Trim() <> "") with
        | Some l ->
            let l = l.Trim()
            if l.StartsWith "return " && l.EndsWith ";" then Some (l.Substring(7, l.Length - 8)) else None
        | None -> None
    if packedOwnedType funcDef.RetType then
        let known =
            match returned with
            | Some x when (emission ()).Tables.PackedPools.ContainsKey x -> ownPackedPool body x
            | _ ->
                match snd (Blade.IRLift.peelLetChain funcDef.Body) with
                | IRApp (f, _, _) -> returnedPackedFree f None
                | _ -> None
        known |> Option.iter (fun free -> (emission ()).Tables.ReturnedPacked[struct (funcDef.Id, None)] <- free)

/// ... and the same for the packed members of the tuple or struct the function `id`
/// returns, every array of which its caller owns (FreshMembers, gap G980): a let of
/// the body, a member of what a call handed the body, or of a call returned whole.
let noteReturnedPackedMembers (id: IRId) (lets: (IRId * IRExpr) list) (retExpr: IRExpr) (body: string list) : unit =
    let note (path: FreshReturnMember) (free: (string * string) option) =
        free |> Option.iter (fun free -> (emission ()).Tables.ReturnedPacked[struct (id, Some path)] <- free)
    let packed (ty: IRType) = packedOwnedType ty
    match retExpr, freshReturnOf (match retExpr with IRApp (f, _, _) -> f | e -> e) with
    | IRApp (f, _, _), FreshMembers members ->
        for (path, ty) in members do
            if packed ty then note path (returnedPackedFree f (Some path))
    | _ ->
        for (path, e) in returnedMembers retExpr do
            if packed (inferExprType e) then
                match memberOrigin lets e, e with
                | Some (carrier, from), _ ->
                    (match lets |> List.tryFind (fun (l, _) -> l = carrier) with
                     | Some (_, IRApp (f, _, _)) -> note path (returnedPackedFree f (Some from))
                     | _ -> ())
                | None, IRVar (v, _) -> note path (ownPackedPool body (localVarName v))
                | _ -> ()

/// Register the packed pool a call returned (`let w = f(k)`, or the member `path` of
/// what it returned), read as `name`, under the free its callee recorded. The caller
/// has proved it a fresh pool.
let registerReturnedPacked (fn: IRExpr) (path: FreshReturnMember option) (name: string) : unit =
    match returnedPackedFree fn path with
    | Some (routine, args) when (currentAllocScope ()).IsSome ->
        registerAlloc (PoolAlloc (name, routine, args, None, None))
        (emission ()).Tables.PackedPools[name] <- (routine, args, true)
    | _ -> ()

/// The one call every allocation site makes. Template arguments are resolved
/// here, at the allocation, so the emitted free mirrors the emitted allocate
/// character for character. `extentsName` is consumed only for hoist naming, so
/// dense/`nullptr` sites may pass `<name>_extents` harmlessly.
let registerPoolAlloc
        (spec: AllocSpec) (elemType: string) (rank: int) (symmArg: string)
        (extentsName: string) (arrayName: string) (ownedExtents: string option) : unit =
    match currentAllocScope () with
    | None ->
        // main top level: nothing is scope-freed. Main's ledger (gap G92)
        // records the dense spec only -- its free arguments hoist nothing, so
        // the emission is unchanged.
        (match spec with
         | AllocDense ->
             registerAlloc (PoolAlloc (arrayName, "deallocate", $"typename promote<{elemType}, {rank}>::type, {symmArg}", ownedExtents, None))
         | _ -> ())
    | Some _ ->
        match deallocArgsFor spec elemType rank symmArg extentsName with
        | Ok (routine, args) -> registerAlloc (PoolAlloc (arrayName, routine, args, ownedExtents, None))
        | Error _ -> ()

/// Register the allocations a `materialize*Form` builder reported (site 7).
/// The template arguments come STRAIGHT from the descriptor -- the builder
/// already resolved SYMM / STRICT (hoisting the masks it needed), so this is a
/// character-for-character mirror of `EmitCpp.arrayAlloc` rather than a second
/// derivation from an AllocSpec. Statement-position consumers call this;
/// expression / IIFE consumers discard their descriptor list.
let registerMaterializedAllocs (ms: MaterializedAlloc list) : unit =
    // main top level: nothing is scope-freed; registerAlloc records main's
    // ledger (gap G92), and a spec'd pool's free arguments are resolved only
    // under a live frame or for the dense spec (they may hoist a mask).
    let atMain = (currentAllocScope ()).IsNone
    do
        for m in ms do
            match m with
            | MatPool (n, elem, rank, symm, strict, ownedExtents) ->
                let (routine, args) =
                    match strict with
                    | Some strictArg ->
                        ("deallocate_strict",
                         $"typename promote<{elem}, {rank}>::type, {symm}, {strictArg}")
                    | None ->
                        ("deallocate", $"typename promote<{elem}, {rank}>::type, {symm}")
                registerAlloc (PoolAlloc (n, routine, args, ownedExtents, None))
            | MatPoolSpec (_, spec, _, _, _, _, _) when atMain && (match spec with AllocDense -> false | _ -> true) -> ()
            | MatPoolSpec (n, spec, elem, rank, symm, extentsName, ownedExtents) ->
                match deallocArgsFor spec elem rank symm extentsName with
                | Ok (routine, args) -> registerAlloc (PoolAlloc (n, routine, args, ownedExtents, None))
                // The site emitted `#error`; there is no valid free for the pool.
                // The extents table IS valid (it was built before the refusal),
                // but a translation unit carrying `#error` never links, so
                // dropping it too keeps the two halves of a refused site
                // together rather than emitting a lone delete for a shape
                // nothing will read.
                | Error _ -> ()
            | MatRawData (n, ownedExtents) -> registerAlloc (RawArrayData (n, ownedExtents, None))
            | MatDomain n -> registerAlloc (ShapedAlloc (n, "deallocate_sparse", n, None))
            | MatRawBuf n -> registerAlloc (RawAlloc (n, None))
            | MatRaggedPool (n, pool) ->
                if not atMain then registerAlloc (ShapedAlloc (n, "deallocate_ragged_storage", $"{n}.data, {pool}", None))

/// Register a ragged/compound teardown (the W2 runtime routines). No
/// template-argument derivation: the emission site already knows the exact
/// call, and the rendered argument text is what keeps a site that SHARES its
/// input's tables (ragged map metadata, compound map idx) from being freed as
/// though it owned them. No-op with no live frame, exactly like
/// registerPoolAlloc (module bindings stay alive for auto-print / EXPECT pins).
let registerShapedAlloc (wrapperName: string) (routine: string) (args: string) : unit =
    match currentAllocScope () with
    // (main's ledger keeps a keyed array for its owned moves, gap G971)
    | None when routine = "deallocate_sparse" && args = wrapperName -> registerAlloc (ShapedAlloc (wrapperName, routine, args, None))
    | None -> ()
    | Some _ -> registerAlloc (ShapedAlloc (wrapperName, routine, args, None))

/// Register a call result `ownsReturnedRagged` accepts: its row table and the
/// pool row 0 starts, and never its length tables.
let registerReturnedRagged (name: string) : unit =
    registerShapedAlloc name "deallocate_ragged_storage" (raggedStorageArgs name)

/// Free the storage tracked as `name` only when `condition` holds at the frame's
/// exit (besides any condition it already waits for).
let guardAllocFree (name: string) (condition: string) : unit =
    match currentAllocScope () with
    | None -> ()
    | Some frame ->
        let condition = match Map.tryFind name frame.Guards with Some earlier -> $"{earlier} && {condition}" | None -> condition
        frame.Guards <- Map.add name condition frame.Guards

/// Register the pools of a carrier `ownedReturnMembers` admits, each read off the
/// carrier (`carrier`, spelled by `names`; `varName` is its C++ name; `call` made
/// it), and the shape tables that are theirs (returnsMemberTable). Nothing re-points a member
/// of an admitted carrier, so both are found through it at the free. The lines to emit right
/// after the call: of members only the caller can tell from what it handed in, or from one
/// another, which of them the call made (mayBeNewMembers, gap G964).
let registerReturnedMembers (ind: string) (names: Map<IRId, string>) (varName: string) (call: IRExpr) (carrier: IRExpr) (members: (FreshReturnMember * IRType) list) : string list =
  match mayBeNewMembers call, currentAllocScope () with
  | Some _, None -> []
  | Some mayBeNew, Some _ ->
    newMemberTests (exprToCpp names) varName mayBeNew |> List.map (fun (m, flag, test) ->
        let name = exprToCpp names (selectReturnedMember carrier m.Path)
        guardAllocFree name flag
        (match m.Type with
         | ArrayElem at when isFreeableKeyedArrayType at -> registerShapedAlloc name "deallocate_sparse" name
         | ArrayElem at -> registerPoolAlloc AllocDense (elemTypeToCpp at.ElemType) (arrayRank at) "nullptr" (varName + "_extents") name None
         | _ -> ())
        $"{ind}const bool {flag} = {test};")
  | None, _ ->
    for (path, ty) in members do
        let memberExpr = selectReturnedMember carrier path
        let memberName = exprToCpp names memberExpr
        match ty with
        | ArrayElem at when isFreeableKeyedArrayType at ->
            registerShapedAlloc varName "deallocate_sparse" memberName
        | ArrayElem at when isTwoLevelRagged at ->
            registerShapedAlloc varName "deallocate_ragged_storage" (raggedStorageArgs memberName)
        | ArrayElem _ when packedOwnedType ty ->
            (match call with
             | IRApp (f, _, _) -> registerReturnedPacked f (Some path) memberName
             | _ -> ())
        | ArrayElem at ->
            registerPoolAlloc AllocDense (elemTypeToCpp at.ElemType) (arrayRank at)
                "nullptr" (varName + "_extents") memberName
                (if returnsMemberTable call path ty then Some $"{memberName}.extents" else None)
        | _ -> ()
    []

/// Register the array of a call that may have made it or handed an argument's back
/// (mayBeNewCall, gap G964), bound to the C++ name `name`: the frame frees it when
/// the test, asked right after the call, says it is new. The lines to emit there.
let registerMayBeNew (ind: string) (render: IRExpr -> string) (name: string) (call: IRExpr) (lent: IRExpr list) : string list =
    match currentAllocScope (), inferExprType call with
    // (what outlives the frame is not its to free)
    // (but where the function holds it to its end, holdPinned)
    | Some frame, _ when frame.CurrentOwner |> Option.exists (fun oid ->
                            frame.Escapes.Contains oid
                            && ((emission ()).Scope.FramePools.IsNone || (match frame.Holds with Some leaving -> leaving.Contains oid | None -> true))) -> []
    | Some _, ArrayElem at ->
        let flag = isNewFlag name
        guardAllocFree name flag
        let test = $"{ind}const bool {flag} = {newArrayTest render call lent name};"
        if isFreeableKeyedArrayType at then
            registerShapedAlloc name "deallocate_sparse" name
            [ test ]
        elif isTwoLevelRagged at then
            registerReturnedRagged name
            [ test ]
        else
            let (lines, ownedExtents) = bindReturnedTable ind (newArrayOwnsTable call) name
            registerPoolAlloc AllocDense (elemTypeToCpp at.ElemType) (arrayRank at) "nullptr" (name + "_extents") name ownedExtents
            test :: lines
    | _ -> []

/// Register an allocation whose template arguments were emitted DIRECTLY through
/// `EmitCpp.arrayAlloc` (the CUDA / MPI host peels: their SYMM and STRICT masks
/// are hoisted locally, exactly like the materializer forms'). Mirrors arrayAlloc
/// argument for argument; `ownedExtents` is Some where the site did its own
/// `new size_t[R]`.
let registerArrayAlloc
        (arrayName: string) (elem: string) (rank: int)
        (symm: string) (strict: string option) (ownedExtents: string option) : unit =
    // main top level: nothing is scope-freed (main's ledger only, gap G92)
    do
        let (routine, args) =
            match strict with
            | Some strictArg ->
                ("deallocate_strict",
                 $"typename promote<{elem}, {rank}>::type, {symm}, {strictArg}")
            | None ->
                ("deallocate", $"typename promote<{elem}, {rank}>::type, {symm}")
        registerAlloc (PoolAlloc (arrayName, routine, args, ownedExtents, None))

/// Register the fiber destination buffers a streamedNestSetup call NEWLY
/// declared. Under a live frame each gets a scope-exit `delete[]`
/// (per-iteration recycle when the frame is a loop body) and is remembered for
/// dedup retirement at pop. With no frame (main top level) this is a no-op and
/// the buffer keeps its program lifetime. The buffers are plain host `new[]`
/// staging on every backend path, so the delete is uniformly safe.
let registerStreamBufDecls (names: string list) : unit =
    match currentAllocScope () with
    | None -> ()
    | Some frame ->
        for n in names do
            frame.StreamBufNames <- Set.add n frame.StreamBufNames
            registerAlloc (RawAlloc (n, None))

/// SCRATCH REUSE (Blade.Optimize.planPoolReuse, OptimizePlans.PoolReuseTable): turn
/// `name`'s pool declaration -- `Array<E, R> name = { allocate<typename
/// promote<E, R>::type, nullptr>(ext), ext };`, the one line every dense
/// allocation site emits for a plan-admitted shape -- into an alias of the
/// donor's data with the reuser's own extents table. Anchored on the NAME,
/// so it is indifferent to which emitter wrote the line. The flag says
/// whether a line matched: the caller spares a scope free ONLY then, so an
/// unexpected declaration shape keeps its own pool and its own free rather
/// than leaking.
let rewritePoolAlias (lines: string list) (name: string) (donor: string) : string list * bool =
    let pat =
        System.Text.RegularExpressions.Regex(
            @"^(\s*)(?:Dense)?Array<(.+?), (\d+)> " + System.Text.RegularExpressions.Regex.Escape name
            + @" = \{ (?:allocate<typename promote<.+?>::type, nullptr>|allocate_flat<.+?>)\((\w+)\), (\w+) \};\s*$")
    let mutable matched = false
    let out =
        lines |> List.map (fun l ->
            let m = pat.Match l
            if m.Success && not matched then
                matched <- true
                $"{m.Groups[1].Value}{denseType m.Groups[2].Value (int m.Groups[3].Value)} {name} = {{ {donor}.data, {m.Groups[4].Value} }}; /* pool reuse: {name} takes {donor}'s dead pool */"
            else l)
    (out, matched)

/// ROW DESTINATION (Blade.OptimizeRowDest) of a map computed in the time loop itself: its declaration takes the
/// row's storage. The flag says whether the declaration was found; any other shape keeps its pool and the copy.
let declareInRow (lines: string list) (name: string) (row: string) : string list * bool =
    let pat =
        System.Text.RegularExpressions.Regex(
            @"^(\s*)(?:Dense)?Array<(.+?), (\d+)> " + System.Text.RegularExpressions.Regex.Escape name
            + @" = \{ (?:allocate<typename promote<.+?>::type, nullptr>|allocate_flat<.+?>)\(\w+\), (\w+) \};\s*$")
    match lines |> List.filter pat.IsMatch with
    | [ _ ] ->
        (lines |> List.map (fun l ->
            let m = pat.Match l
            if m.Success then $"{m.Groups[1].Value}{denseType m.Groups[2].Value (int m.Groups[3].Value)} {name} = {{ {row}, {m.Groups[4].Value} }}; /* row-dest: its place in the row */"
            else l), true)
    | _ -> (lines, false)

/// ROW DESTINATION (Blade.OptimizeRowDest): the returned map `name` fills the
/// caller's row `__row_dest` when one was passed, else its own pool. The
/// declaration is rewritten as rewritePoolAlias does; a declaration of another
/// shape keeps its pool, and the finished cells are moved into the row.
let writeIntoRowDest (lines: string list) (name: string) (elem: string) (rank: int) : string list =
    let pat =
        System.Text.RegularExpressions.Regex(
            @"^(\s*)(?:Dense)?Array<(.+?), (\d+)> " + System.Text.RegularExpressions.Regex.Escape name
            + @" = \{ ((?:allocate<typename promote<.+?>::type, nullptr>|allocate_flat<.+?>)\(\w+\)), (\w+) \};\s*$")
    let mutable matched = false
    let out =
        lines |> List.map (fun l ->
            let m = pat.Match l
            if m.Success && not matched then
                matched <- true
                $"{m.Groups[1].Value}{denseType m.Groups[2].Value (int m.Groups[3].Value)} {name} = {{ __row_dest.data ? __row_dest.data : {m.Groups[4].Value}, {m.Groups[5].Value} }}; /* row-dest: the caller's row */"
            else l)
    if matched then out
    else
        let pool = "nested_array_utilities::pool_base"
        out
        @ [ "if (__row_dest.data) { /* row-dest: the cells move into the caller's row */"
            $"    std::copy_n({pool}({name}.data), count_leaves<typename promote<{elem}, {rank}>::type, nullptr>({name}.extents), {pool}(__row_dest.data));"
            $"    {denseFree elem rank name};"
            $"    {name}.data = __row_dest.data;"
            "}" ]

/// Exempt one emitted C++ name from this scope's frees (used for the lifted
/// `__retN` return temporaries, whose storage leaves with the return value).
let suppressAllocName (n: string) : unit =
    match currentAllocScope () with
    | None -> ()
    | Some frame -> frame.SuppressNames <- Set.add n frame.SuppressNames

/// SCRATCH REUSE (PM60, run-time shapes): a reuser whose declaration now
/// aliases its donor's data no longer owns a pool -- but it may still own the
/// run-time extents table its site `new`-ed (`size_t* r_extents = new
/// size_t[R]`), which the donor's free does not release. Spare the backing
/// and KEEP that table's `delete[]` in the frame (same position, same owner,
/// so an escaping owner still spares it); a reuser with a static extents
/// table is suppressed whole, exactly as before.
let spareReusedBacking (n: string) : unit =
    match currentAllocScope () with
    | None -> ()
    | Some frame ->
        let mutable kept = false
        frame.Allocs <-
            frame.Allocs |> List.map (fun a ->
                match a with
                | PoolAlloc (name, _, _, Some ex, owner) when name = n && not kept ->
                    kept <- true
                    RawAlloc (ex, owner)
                | a -> a)
        if not kept then frame.SuppressNames <- Set.add n frame.SuppressNames
/// A cursor into the live frame's registration list, and its companion that
/// spares EVERYTHING registered after it (`suppressAllocsSince`).
///
/// Why the pair exists rather than another `suppressAllocName` call. A RETURN
/// position lifts its value into a `__retN` and must spare that value's storage
/// from the scope's frees, but "that value's storage" is not always one pool
/// named `__retN`: `materializeEighForm` declares TWO under derived names
/// (`__retN__q` / `__retN__lam`) and binds `__retN` to a make_tuple of the two
/// wrappers, and `genSequenceBinding` declares one per child (`__retN_0`, ...).
/// Sparing only the binding name emitted `deallocate(...)` for the real pools
/// and then returned wrappers pointing at freed memory -- a use-after-free the
/// caller reads as garbage (eigh reproduces it whenever the BLAS route is live;
/// the synthesized Jacobi fallback hides it by never taking this arm).
///
/// Naming conventions are not a sound basis for the spare decision -- every
/// multi-pool form invents its own suffixes, and the next one to be added would
/// reintroduce the bug silently. What IS sound is the registration record
/// itself: an allocation emitted while the return binding was being rendered
/// belongs to the returned value. Mark the list, render, spare the delta.
///
/// The trade this makes is deliberate and one-directional. A form that
/// registers a genuine SCRATCH pool inside its own emission would now leak that
/// pool for the frame's lifetime instead of freeing it. A leak bounded by one
/// call is strictly preferable to handing the caller a dangling pointer, and
/// the frame's other allocations (everything registered before the mark) are
/// unaffected, so nothing that used to be freed on the ordinary let path stops
/// being freed.
///
/// The FRAME is captured with the cursor rather than re-read at the suppress
/// call: an emitter that pushed a nested scope and left it live would otherwise
/// stamp the suppression onto the wrong frame.
let allocRegistrationMark () : (AllocScope * int) option =
    match currentAllocScope () with
    | None -> None
    | Some frame -> Some (frame, List.length frame.Allocs)

let suppressAllocsSince (mark: (AllocScope * int) option) : unit =
    match mark with
    | None -> ()
    | Some (frame, before) ->
        let now = List.length frame.Allocs
        // Newest-FIRST list, so the delta is the prefix.
        if now > before then
            for a in frame.Allocs |> List.truncate (now - before) do
                if not (trackedAllocOwner a |> Option.exists frame.Temporaries.Contains) then
                    frame.SuppressNames <- Set.add (trackedAllocName a) frame.SuppressNames

let registeredAllocNames () : string list =
    match currentAllocScope () with
    | None -> []
    | Some frame -> frame.Allocs |> List.map trackedAllocName

/// The storage tracked as `from` is answered for by `name`, the let `owner`'s, from
/// here on: its frees and an owned move go through that name.
let handOverAlloc (from: string) (name: string) (owner: IRId) : unit =
    match currentAllocScope () with
    | Some frame when not (frame.SuppressNames.Contains from) && not (frame.Guards.ContainsKey from) ->
        frame.Allocs <-
            frame.Allocs |> List.map (fun a ->
                match a with
                | PoolAlloc (n, routine, args, ex, _) when n = from -> PoolAlloc (name, routine, args, ex, Some owner)
                | ShapedAlloc (n, routine, args, _) when n = from && args = from -> ShapedAlloc (name, routine, name, Some owner)
                | a -> a)
    | _ -> ()

/// The storage tracked as `name` answers to no let any more: the frame frees it, even
/// where the let it was made for leaves.
let disownAlloc (name: string) : unit =
    match currentAllocScope () with
    | None -> ()
    | Some frame ->
        frame.Allocs <-
            frame.Allocs |> List.map (fun a ->
                match a with
                | PoolAlloc (n, routine, args, ex, _) when n = name -> PoolAlloc (n, routine, args, ex, None)
                | a -> a)

/// The names of the storage the live frame holds for the let `id`.
let allocNamesOwnedBy (id: IRId) : string list =
    match currentAllocScope () with
    | None -> []
    | Some frame -> frame.Allocs |> List.filter (fun a -> trackedAllocOwner a = Some id) |> List.map trackedAllocName |> List.distinct

/// Stamp the owning binding id for allocations emitted from here on. Set ONLY by
/// the two scope drivers (genFuncBody's per-let fold, genForRangeBinding's body
/// fold) -- never re-stamped by genBinding -- so every allocation emitted while
/// one source-level let is being rendered (including __lhs / __rhs / __s1 /
/// __gbody sub-temporaries minted with fresh ids) carries THAT let's id.
/// Suppression is therefore all-or-nothing per let, which is what keeps a result
/// borrowing an operand's `.extents` pointer from outliving that operand's free.
let setAllocOwner (owner: IRId option) : unit =
    match currentAllocScope () with
    | None -> ()
    | Some frame -> frame.CurrentOwner <- owner

/// Emit `f` with what it allocates owned by nobody but the frame: the arrays a
/// statement builds its value from and the value does not refer to (the two sides of
/// a computed `<|>`, whose cells are copied into a pool with a table of its own).
/// They are freed where the value leaves, too.
let asTemporaries (builder: IRBuilder) (f: unit -> 'T) : 'T =
    match currentAllocScope () with
    | None -> f ()
    | Some frame ->
        let owner = frame.CurrentOwner
        let temporary = builder.FreshId ()
        frame.Temporaries <- Set.add temporary frame.Temporaries
        frame.CurrentOwner <- Some temporary
        try f () finally frame.CurrentOwner <- owner

/// The table of lengths `<name>_extents` of a dense array of type `ty` shaped like
/// the stored array `source`, and its name when it lies on the heap: a table of the
/// array's own, so that the array may outlive `source`.
let ownTableLike (ind: string) (name: string) (rank: int) (ty: IRType) (source: string) : string list * string option =
    let dims =
        [ for d in 0 .. rank - 1 ->
            match ty with
            | ArrayElem at -> extentDimOfArray at source d
            | _ -> ($"{source}.extents[{d}]", false) ]
    emitExtentsTable ind (name + "_extents") rank dims

/// Render one frame's frees at `ind`. Iteration is over the newest-first
/// list, i.e. registration-reverse order. An allocation is skipped when its
/// owning let escapes or its name was suppressed. An empty survivor list
/// emits no lines at all, so unaffected programs are byte-identical.
/// `mark`: what a dense pool's own free says of itself (plainFreeMark): at the frame's end, or ahead of a `break`.
let internal renderFrameFreesAs (mark: string -> string) (ind: string) (frame: AllocScope) : string list =
    frame.Allocs
    |> List.collect (fun a ->
        let ownerEscapes =
            match trackedAllocOwner a with
            | Some oid -> Set.contains oid frame.Escapes
            | None -> false
        if ownerEscapes || Set.contains (trackedAllocName a) frame.SuppressNames then []
        else
            let frees =
                match a with
                | PoolAlloc (n, routine, args, ownedExtents, _) ->
                    let plain = routine = "deallocate" && args.EndsWith ", nullptr" && ownedExtents.IsNone && not (frame.Guards.ContainsKey n)
                    [ $"{ind}{poolFree routine args n};" + (if plain then mark n else "") ]
                    @ (match ownedExtents with
                       | Some ex -> [$"{ind}delete[] {ex};"]
                       | None -> [])
                | RawAlloc (n, _) -> [$"{ind}delete[] {n};"]
                | RawArrayData (n, ownedExtents, _) ->
                    [ $"{ind}delete[] {n}.data;" ]
                    @ (match ownedExtents with
                       | Some ex -> [$"{ind}delete[] {ex};"]
                       | None -> [])
                | ShapedAlloc (_, routine, args, _) ->
                    [ $"{ind}nested_array_utilities::{routine}({args});" ]
            match Map.tryFind (trackedAllocName a) frame.Guards with
            | Some condition -> [ $"{ind}if ({condition}) {{" ] @ (frees |> List.map (fun l -> "    " + l)) @ [ ind + "}" ]
            | None -> frees)

let internal renderFrameFrees (ind: string) (frame: AllocScope) : string list = renderFrameFreesAs plainFreeMark ind frame

/// The arrays kept for a name that stood for them (GivenUp) go ahead of the frame's own:
/// a table of lengths one of them reads belongs to one of those.
let private keptFrees (ind: string) (frame: AllocScope) : string list =
    let returned = match frame.Returned with Some name -> storageAddress $"{name}.data" | None -> ""
    frame.GivenUp |> Set.toList |> List.map (fun n -> $"{ind}{n}.cells({returned});")

/// Let the innermost frame, a body of the lets `lets`, keep what the assignments of its
/// targets give up until it ends (gap G964): where nothing of the target leaves the body
/// (`escapes`), or nothing but what the return `ret` itself hands on, which is what the
/// target holds last. `escapesWith` is computeScopeEscapes for another return.
let keepGivenUpHere (lets: (IRId * IRExpr) list) (escapes: Set<IRId>) (ret: IRExpr option) (escapesWith: IRExpr option -> Set<IRId>) : unit =
    match currentAllocScope () with
    | None -> ()
    | Some frame ->
        frame.DeclaresGivenUp <- true
        let held = (emission ()).Facts.OwnedMoveHeld.Value
        let without (t: IRId) : IRExpr option option =
            let named (e: IRExpr) = match e with IRVar (id, _) -> id = t | _ -> false
            let unit' = IRLit IRLitUnit
            match ret with
            | Some e when named e -> Some None
            | Some (IRTuple es) when es |> List.exists named -> Some (Some (IRTuple (es |> List.map (fun e -> if named e then unit' else e))))
            | Some (IRStructLit (s, fields)) when fields |> List.exists (snd >> named) ->
                Some (Some (IRStructLit (s, fields |> List.map (fun (f, e) -> (f, (if named e then unit' else e))))))
            | _ -> None
        frame.Keeps <-
            lets |> List.map fst |> List.filter (fun t ->
                held.Contains t
                && (not (escapes.Contains t)
                    || (match without t with Some ret' -> not ((escapesWith ret').Contains t) | None -> false)))
            |> Set.ofList

/// The declarations of the stores the body of `frame` needs, for its top.
let givenUpStores (ind: string) (frame: AllocScope option) : string list =
    match frame with
    | Some f -> f.GivenUp |> Set.toList |> List.map (fun n -> $"{ind}nested_array_utilities::GivenUp {n};")
    | None -> []
/// A keyed array (sparse, compound) that owns its cells and a share of its index: the wrapper
/// to free. A compound one is registered under a name of its own by the sites that build the
/// index; `deallocate_sparse` frees either. Not the two `.._shared_index` routines, whose
/// array has no share.
[<return: Struct>]
let private (|KeyedAlloc|_|) (a: TrackedAlloc) : string voption =
    match a with
    | ShapedAlloc (_, ("deallocate_sparse" | "deallocate_compound"), args, _) -> ValueSome args
    | _ -> ValueNone

/// The hand-over of one tracked allocation to the end of the function (holdToEnd), "" where
/// it cannot be held.
let private holdAlloc (a: TrackedAlloc) : string =
    let n = trackedAllocName a
    match a with
    | PoolAlloc (_, routine, args, table, _) ->
        let cells = if routine = "deallocate" && args.EndsWith ", nullptr" then $"count_leaves<{args}>({n}.extents)" else "0"
        holdToEnd n (HeldPool cells) table [ $"{poolFree routine args n};" ]
    | RawArrayData (_, table, _) -> holdToEnd n (HeldPool $"{n}.extents[0]") table [ $"delete[] {n}.data;" ]
    | RawAlloc _ -> holdToEnd n HeldTable None [ $"delete[] {n};" ]
    // (a member of a carrier is tracked under the carrier's name)
    | KeyedAlloc args -> holdToEnd args HeldShape None [ $"nested_array_utilities::deallocate_sparse({args});" ]
    | ShapedAlloc (_, routine, args, _) when args.StartsWith $"{n}.data" -> holdToEnd n HeldShape None [ $"nested_array_utilities::{routine}({args});" ]
    | ShapedAlloc _ -> ""

/// The arrays registered since `mark` that `chosen` picks, each handed to the end of the
/// function: the lines that do it, for right behind the statement that made them, while
/// its name is still that array's.
let private holdSince (ind: string) (mark: (AllocScope * int) option) (chosen: AllocScope -> IRId -> bool) : string list =
    match (emission ()).Scope.FramePools, mark with
    | Some pools, Some (frame, before) when frame.Holds.IsSome && frame.Allocs.Length > before ->
        frame.Allocs |> List.truncate (frame.Allocs.Length - before) |> List.rev
        |> List.collect (fun a ->
            let n = trackedAllocName a
            let held =
                match trackedAllocOwner a with
                | Some oid -> not (frame.SuppressNames.Contains n) && not (storageIsPlanned oid) && chosen frame oid
                | None -> false
            let line = if held then holdAlloc a else ""
            // (one made in the function's own body, for the holder on its stack, lives as long as the call)
            let line = if line <> "" && pools.Holder = StackHolder && frame.Kind = SFunc && not (frame.Guards.ContainsKey n) then line + heldFreeMark n
                       elif line <> "" && pools.Holder <> StackHolder then line + keptFreeMark n
                       else line
            if line = "" then []
            else
                frame.SuppressNames <- Set.add n frame.SuppressNames
                match Map.tryFind n frame.Guards with
                | Some condition -> [ $"{ind}if ({condition}) {{ {line} }}" ]
                | None -> [ ind + line ])
    | _ -> []

/// holdSince for the arrays whose let the frame leaves alone (its owner is in Escapes)
/// and which do not simply leave with its value (AllocScope.Holds).
let holdPinned (ind: string) (mark: (AllocScope * int) option) : string list =
    holdSince ind mark (fun frame oid -> frame.Escapes.Contains oid && not (frame.Holds |> Option.exists (fun leaving -> leaving.Contains oid)))

/// The arrays of a returned tuple or struct bound to `varName`, when `ownedReturnMembers`
/// did not prove where their last name dies: held to the end of the function.
let holdReturnedMembers (ind: string) (names: Map<IRId, string>) (varName: string) (id: IRId) (value: IRExpr) : string list =
    match value, currentAllocScope () with
    | (IRApp _ | IRIf _ | IRMatch _), Some { Holds = Some leaving } when (emission ()).Scope.FramePools.IsSome && not (leaving.Contains id) ->
        (match membersMade value |> Option.orElseWith (fun () -> mayBeNewMembers value |> Option.map (List.map (fun (m, _) -> (m.Path, m.Type)))) with
         | Some members ->
             let mark = allocRegistrationMark ()
             let tests = registerReturnedMembers ind names varName value (IRVar (id, inferExprType value)) members
             let lines = holdSince ind mark (fun _ _ -> true)
             suppressAllocsSince mark
             if lines.IsEmpty then [] else tests @ lines
         | None -> [])
    | _ -> []

/// The other half of computeScopeEscapes' `comparedMembers` for a returned name: it does
/// not pin what `r = same(x)` may have handed back, because the frees at the end of the
/// scope ask whether r is one of those arrays (returnedOtherName, gap G964). Every
/// renderer of a scope that hands a value on says so here, before the frees are
/// rendered: a function's body, and an arm rendered as statements. `text`: the value;
/// `spell`: the C++ name of a let.
let spareReturnedName (lets: (IRId * IRExpr) list) (retExpr: IRExpr) (text: string) (spell: IRId -> string) : unit =
    match currentAllocScope (), returnedOtherName lets retExpr (freshReturnFactsCell ()).Value with
    | Some frame, Some (_, locals) ->
        frame.Returned <- Some text
        for id in locals do
            for n in allocNamesOwnedBy id do guardAllocFree n $"{text}.data != {spell id}.data"
    | _ -> ()

/// The rendering of the innermost frame's return begins: what is spared of its frees from
/// here on leaves with the value.
let returnBegins () : unit =
    match currentAllocScope () with
    | Some frame when frame.HandsUp -> frame.SparedAhead <- Some frame.SuppressNames
    | _ -> ()

/// The arrays a function that hands up leaves to its value, each handed to its holder like
/// any other (computeHandsUp): what the return made (`__retN`), and what the body moved or
/// reused storage for, which no statement could hold while it still changed hands.
let private heldForReturn (ind: string) (frame: AllocScope) : string list =
    match (emission ()).Scope.FramePools with
    | Some pools when frame.HandsUp ->
        let donors = (ownedMoveAssignsCell ()).Value
        let spared = frame.SuppressNames |> Set.filter (fun n -> not (frame.SparedAhead |> Option.exists (Set.contains n)))
        let seen = System.Collections.Generic.HashSet<string>()
        frame.Allocs |> List.rev |> List.collect (fun a ->
            let n = trackedAllocName a
            let leaves =
                if frame.SuppressNames.Contains n then spared.Contains n
                else trackedAllocOwner a |> Option.exists (fun o -> frame.Escapes.Contains o && not (donors.ContainsKey o))
            match (if leaves && not (pools.Held.Contains n) then holdAlloc a else "") with
            | "" -> []
            | line when not (seen.Add line) -> []
            | line ->
                match Map.tryFind n frame.Guards with
                | Some condition -> [ $"{ind}if ({condition}) {{ {line} }}" ]
                | None -> [ ind + line ])
    | _ -> []

/// The value of the let `id`, a choice between arrays some arm's call makes and arrays of
/// somebody else, where no rule frees the new ones by what the name holds (an arm that runs
/// a statement, an arm nobody can compare with, gap G1107): each such call hands its arrays
/// to the open `frame_pools` where it stands (keepChosenCalls).
let keepUnownedChoice (id: IRId) (value: IRExpr) : IRExpr =
    let isChoice = match snd (Blade.IRLift.peelLetChain value) with IRIf _ | IRMatch _ -> true | _ -> false
    if not isChoice || (emission ()).Scope.FramePools.IsNone || Blade.Optimize.holdsNoStorage (inferExprType value) then value
    // (... or a move frees them)
    elif storageIsPlanned id || isFreshPoolForm value || (mayBeNewCall value).IsSome || (membersMade value).IsSome || (mayBeNewMembers value).IsSome then value
    else keepChosenCalls value

/// The same for the arms and the members of what a function that hands up returns: none of
/// its calls' arrays has another owner.
let keepReturnedCalls (retExpr: IRExpr) : IRExpr =
    match currentAllocScope () with
    | Some frame when frame.HandsUp && not (copiedChoice [] retExpr) ->
        (match retExpr with
         | IRIf _ | IRMatch _ | IRTuple _ | IRStructLit _ -> keepChosenCalls retExpr
         | e -> e)
    | _ -> retExpr

/// Pop the innermost scope and render its frees at `ind`.
let popAllocScopeFrees (ind: string) : string list =
    match popAllocScope () with
    | None -> []
    | Some frame ->
        // Retire this frame's streamed fiber-buffer declarations from the
        // program-wide dedup set: their C++ names die at this scope's closing
        // brace, so a later nest must re-declare its own buffer.
        let sc = streamBufDeclsCell ()
        sc.Value <- Set.difference sc.Value frame.StreamBufNames
        heldForReturn ind frame @ keptFrees ind frame @ renderFrameFrees ind frame

/// Render the innermost frame's frees at `ind` WITHOUT popping -- the early-exit
/// path of a `while`-guarded rec-array loop (IRBreakIf) leaves the loop before
/// the bottom-of-body frees run, so the break emits the frees accumulated SO FAR
/// this iteration and then breaks. The frame stays live (the non-breaking path
/// still frees at the bottom), and streamed fiber-buffer declarations are NOT
/// retired (their C++ names remain in scope past the break).
let peekAllocScopeFrees (ind: string) : string list =
    match currentAllocScope () with
    | None -> []
    | Some frame -> keptFrees ind frame @ renderFrameFreesAs earlyFreeMark ind frame

/// A7c (gap G69, W2-4 review finding 2): free ONE pool now, at an inlined
/// callee's IRReleasePools return event, and spare it from
/// the scope's own frees.
///   * a live frame that tracks `n` (a function body / loop scope): its own
///     rendered free, the name then suppressed (no double free at scope exit);
///   * a live frame that does NOT track it (suppressed, escaping, unregistered)
///     : nothing -- whatever owned it before still owns it;
///   * no frame at all (main's top level, which frees nothing at exit): the
///     plain dense free `fallback` -- nothing else would ever free it.
let freeAllocNow (ind: string) (n: string) (fallback: string) : string list =
    match (allocScopeStackCell ()).Value with
    | [] -> [ ind + fallback ]
    | frames ->
        // innermost first: the frame that registered the pool owns its free
        match frames |> List.tryFind (fun f -> f.Allocs |> List.exists (fun a -> trackedAllocName a = n)) with
        | None -> []
        | Some frame ->
            if Set.contains n frame.SuppressNames then []
            else
                match frame.Allocs |> List.tryFind (fun a -> trackedAllocName a = n) with
                | Some a when (match trackedAllocOwner a with Some oid -> Set.contains oid frame.Escapes | None -> false) -> []
                | Some a ->
                    let lines = renderFrameFrees ind { frame with Allocs = [ a ]; Escapes = Set.empty; SuppressNames = Set.empty }
                    frame.SuppressNames <- Set.add n frame.SuppressNames
                    lines
                | None -> []

/// THE OWNED MOVE at its statement (gap G92; the analysis is
/// `computeOwnedMoveAssigns`): `T = R` -> `deallocate(T); T = R` -- T's
/// previous pool freed, then T takes R's (R is spared from its own frees by
/// computeScopeEscapes). Re-verified here, fail closed: both names must be
/// registered (a live frame, or main's ledger) as dense `deallocate<...,
/// nullptr>` pools with the same template arguments, and T not already
/// spared from its frame's frees; T's own extents table is left alone, and R's
/// table must outlive T (a static shape, or a table R's registration owns).
/// Otherwise the plain
/// pointer move, with T SUPPRESSED in its frame -- the pre-G92 emission (T's
/// previous pool leaks, nothing is freed early), and the plan says so. No trailing `;`.
/// `subject`: T as the plan names it. `lent`: R may be T's own array handed back; then T keeps it, and only a new one is
/// moved (T holds the array it lent until here, lentMove). `held`: another name of the body
/// may stand for T's previous pool, which T's frame then keeps until it ends (frame.Keeps
/// names the targets nothing of which leaves the frame; gap G964).
let renderOwnedMove (tid: IRId) (subject: string) (captured: bool) (lent: bool) (held: bool) (raggedMove: bool) (tName: string) (rName: string) (staticShape: bool) : string =
    let frames = (allocScopeStackCell ()).Value
    let find (n: string) : (AllocScope option * TrackedAlloc) option =
        match frames |> List.tryPick (fun f ->
                  f.Allocs |> List.tryFind (fun a -> trackedAllocName a = n) |> Option.map (fun a -> (Some f, a))) with
        | Some hit -> Some hit
        | None -> Map.tryFind n (mainAllocLedgerCell ()).Value |> Option.map (fun a -> (None, a))
    let guarded (n: string) = frames |> List.exists (fun f -> f.Guards.ContainsKey n)
    let densePool (a: TrackedAlloc) =
        match a with
        // (storage the frame owns on some runs only is not a move's to free)
        | PoolAlloc (n, _, _, _, _) when guarded n -> None
        | PoolAlloc (_, "deallocate", args, ex, _) when args.EndsWith ", nullptr" -> Some (args, ex)
        | _ -> None
    // R's pool is T's from this statement on, so R's own frame must not free it. computeScopeEscapes spares
    // R by its id, and an allocation carries the id of the frame's OUTER let: a donor bound inside a block
    // value (`p :: { keep = p(n - 1); .. }`) was freed at the end of the step (gap G757).
    (match find rName with
     | Some (Some frame, _) -> frame.SuppressNames <- Set.add rName frame.SuppressNames
     | _ -> ())
    let plain () =
        (match find tName with
         | Some (Some frame, _) -> frame.SuppressNames <- Set.add tName frame.SuppressNames
         | _ -> ())
        // the function frees both when it ends, where it can (Scope.FramePools)
        let hold (n: string) =
            match find n with
            | Some (Some _, a) when not (guarded n) -> (match holdAlloc a with "" -> "" | line -> line + " ")
            | _ -> ""
        let (heldT, heldR) = (hold tName, hold rName)
        let report (held: Set<string>) =
            withdrawCodegenDecision "owned-move" subject "the emitter cannot free the target's previous pool: one side's storage is not its own here (a shape table it borrows, or storage no name of this scope answers for)"
                [ (match held.Contains tName, held.Contains rName with
                   | true, true -> $"`{tName} = {rName}` stays a pointer move; the function frees both pools when the call ends (gap G705)"
                   | true, false -> $"`{tName} = {rName}` stays a pointer move; the function frees the pool of `{tName}` when the call ends, and that of `{rName}` stays pinned (gaps G705, G971)"
                   | false, true -> $"`{tName} = {rName}` stays a pointer move; the function frees the pool of `{rName}` when the call ends, and that of `{tName}` stays pinned (gaps G705, G971)"
                   | false, false -> $"`{tName} = {rName}` stays a pointer move, and both pools stay pinned (gap G971)") ]
        (match (emission ()).Scope.FramePools with
         | Some pools -> pools.Reports <- report :: pools.Reports
         | None -> report Set.empty)
        $"{heldT}{heldR}{tName} = {rName}"
    // a pool with no frame: a let of an expression block (Scope.InlinePools); its
    // extents table is static, or the pool is not listed there
    let poolOf (n: string) =
        match find n with
        | Some (_, a) -> densePool a
        | None ->
            let scope = (emission ()).Scope
            Map.tryFind n scope.InlinePools
            |> Option.map (fun args -> (args, (if scope.InlineTables.Contains n then Some $"{n}.extents" else None)))
    let sparsePool (n: string) =
        match find n with
        | Some (_, KeyedAlloc arg) -> arg = n && not (guarded n)
        | _ -> (emission ()).Scope.InlineSparsePools.Contains n
    let sparseSpared =
        match find tName with
        | Some (Some frame, _) -> frame.SuppressNames.Contains tName
        | _ -> false
    // the frame of the body that made T, where what T gives up can wait
    let keeper =
        match find tName with
        | Some (Some frame, ta) when frame.DeclaresGivenUp && not (guarded tName) -> Some (frame, ta)
        | _ -> None
    let store (frame: AllocScope) =
        let name = inlineGivenUp tName
        frame.GivenUp <- Set.add name frame.GivenUp
        name
    // T's table is from here on the one T holds when it is freed
    let tableFollows (frame: AllocScope) =
        frame.Allocs <-
            frame.Allocs |> List.map (fun a ->
                match a with
                | PoolAlloc (n, routine, args, Some _, owner) when n = tName -> PoolAlloc (n, routine, args, Some $"{tName}.extents", owner)
                | a -> a)
    // a packed pool (gap G981): both free by the arguments their own allocations were
    // made with, which must describe one layout; the static table of either serves both
    let packedPool (n: string) =
        match find n with
        | Some (Some frame, PoolAlloc (_, routine, args, None, _))
            when not (guarded n) && not (args.EndsWith ", nullptr") && (n = rName || not (frame.SuppressNames.Contains n)) ->
            Some (routine, args)
        | _ -> None
    let oldRagged = raggedStorageArgs "__old"
    if held then
        match keeper with
        | Some (frame, ta) when frame.Keeps.Contains tid && trackedAllocOwner ta = Some tid && not (frame.SuppressNames.Contains tName) ->
            let keep (free: string) (move: string) =
                let text = $"{store frame}.keep({addressOf tName}, [__old = {tName}]() mutable {{ {free}; }}); {move}"
                if lent then $"if ({rName}.data != {tName}.data) {{ {text}; }}" else text
            let ragged = match ta with ShapedAlloc (_, "deallocate_ragged_storage", _, _) -> true | _ -> false
            let owns = match ta with PoolAlloc (_, _, _, Some _, _) -> true | _ -> false
            // T's own table waits, or the new array's where T has none of its own
            let waiting () =
                if owns then
                    tableFollows frame
                    $"{store frame}.table({tName}.extents); {tName} = {rName}"
                else $"{store frame}.table({rName}.extents); {tName} = {rName}"
            match densePool ta, (if lent then None else poolOf rName) with
            | _ when ragged -> keep $"nested_array_utilities::deallocate_ragged_storage({oldRagged})" $"{tName} = {rName}"
            | _ when sparsePool tName && (lent || sparsePool rName) ->
                keep "nested_array_utilities::deallocate_sparse(__old)" $"{tName} = {rName}"
            | Some (targs, _), _ when lent ->
                keep (densePoolFree targs "__old") (if staticShape then $"{tName} = {rName}" else waiting ())
            | Some (targs, tEx), Some (rargs, rEx) when targs = rargs && (staticShape || rEx.IsSome) ->
                let move =
                    match tEx, rEx with
                    | _, None -> $"{tName} = {rName}"
                    | _, Some ex when staticShape -> $"{tName}.data = {rName}.data; delete[] {ex}"
                    | _, Some _ -> waiting ()
                keep (densePoolFree targs "__old") move
            | _ ->
                match packedPool tName, packedPool rName with
                | Some (routine, targs), Some (routineR, rargs) when routine = routineR && packedLayoutArgs targs = packedLayoutArgs rargs ->
                    keep $"{routine}<{targs}>(__old.data, __old.extents)" $"{tName} = {rName}"
                | _ -> plain ()
        | _ ->
            // a ragged literal lies in automatic storage, which nobody frees: the array it
            // is assigned waits instead, and is freed with the body
            match frames |> List.tryFind (fun f -> f.DeclaresGivenUp && f.Keeps.Contains tid) with
            | Some frame when raggedMove && (find tName).IsNone ->
                let text = $"{store frame}.keep({rName}.data, [__old = {rName}]() mutable {{ nested_array_utilities::deallocate_ragged_storage({oldRagged}); }}); {tName} = {rName}"
                if lent then $"if ({rName}.data != {tName}.data) {{ {text}; }}" else text
            | _ when (find tName).IsNone ->
                withdrawCodegenDecision "owned-move" subject "the target is a let of an expression block, which has no frame to keep an array in"
                    [ $"`{tName} = {rName}` is a pointer move; the block frees each array it owns at its end, under its first name" ]
                $"{tName} = {rName}"
            | _ -> plain ()
    elif lent then
        let spared = match find tName with Some (Some f, _) -> f.SuppressNames.Contains tName | _ -> false
        let free =
            if spared then None
            elif sparsePool tName then Some $"nested_array_utilities::deallocate_sparse({tName})"
            elif staticShape then poolOf tName |> Option.map (fun (args, _) -> densePoolFree args tName)
            else None
        match free with
        // (lengths only the run knows: the new array brings its table, lentMove)
        | None when not spared && not staticShape && keeper.IsSome && (poolOf tName).IsSome ->
            let (frame, ta) = keeper.Value
            let owns = match ta with PoolAlloc (_, _, _, Some _, _) -> true | _ -> false
            if owns then tableFollows frame
            let owned = if owns then "true" else "false"
            $"if ({rName}.data != {tName}.data) {{ {densePoolFree (fst (poolOf tName).Value) tName}; {store frame}.take({tName}, {rName}, {owned}); }}"
        | Some free -> $"if ({rName}.data != {tName}.data) {{ {free}; {tName} = {rName}; }}"
        | None -> plain ()
    else
    match packedPool tName, packedPool rName with
    | Some (routine, targs), Some (routineR, rargs) when routine = routineR && packedLayoutArgs targs = packedLayoutArgs rargs ->
        $"{routine}<{targs}>({tName}.data, {tName}.extents); {tName} = {rName}"
    | _ ->
    if (sparsePool tName || (captured && (find tName).IsNone)) && sparsePool rName && not sparseSpared then
        $"nested_array_utilities::deallocate_sparse({tName}); {tName} = {rName}"
    else
    // Lengths the type fixes are T's and R's alike: T keeps the table it has, and
    // R's own, which nothing names after the move, goes (gap G1050)
    let take (rEx: string option) =
        match rEx with
        | Some ex when staticShape -> $"{tName}.data = {rName}.data; delete[] {ex}"
        | _ -> $"{tName} = {rName}"
    match (emission ()).Scope.InlineKeeps |> Map.tryFind tName with
    // a let of an expression block that takes arrays of run-time length over: the block
    // frees what it holds last, and its GivenUp the tables (gap G1050)
    | Some owns when (find tName).IsNone && not staticShape && not captured && (poolOf tName).IsSome ->
        let args = fst (poolOf tName).Value
        let take = match poolOf rName with Some (_, Some _) -> "take" | _ -> "adopt"
        let owned = if owns then "true" else "false"
        $"{densePoolFree args tName}; {inlineGivenUp tName}.{take}({tName}, {rName}, {owned})"
    | _ ->
    match find tName, poolOf rName with
    | Some (tFrame, ta), Some rPool ->
        // (gap G221: a target a retaining statement or a storage-holding
        // fresh value names is declined by the planner,
        // computeOwnedMoveAssigns. frame.Escapes is deliberately NOT read
        // here: it also holds the RETURN's pins, and a returned target's
        // superseded pools must still be freed -- memfree/051; Codex diff
        // review d71e628b round 3)
        let spared = match tFrame with Some f -> Set.contains tName f.SuppressNames | None -> false
        match densePool ta, Some rPool with
        // EXTENTS TABLES (fable review): T's own table is never touched here
        // (a pool registered after T may BORROW it, `u.extents = t.extents`;
        // T's scope-exit free deletes it, as before). After the move T reads
        // R's table, which must outlive T: a static-shaped target's tables
        // are static; otherwise R must OWN its table (`new size_t[]`), which
        // its spared registration never deletes -- a borrowed `<input>.extents`
        // dies at its lender's free, before T's, and keeps the pointer move.
        | Some (targs, _), Some (rargs, rEx) when targs = rargs && not spared && (staticShape || rEx.IsSome) ->
            // The table T will not hold after the move waits until the body ends (an array
            // made from T may have borrowed it); T holds its own or R's, which goes with T
            // where T is returned (gap G1050).
            match keeper, rEx with
            | Some (frame, _), Some _ when not staticShape ->
                let owns = match ta with PoolAlloc (_, _, _, Some _, _) -> true | _ -> false
                if owns then tableFollows frame
                let owned = if owns then "true" else "false"
                $"{densePoolFree targs tName}; {store frame}.take({tName}, {rName}, {owned})"
            | _ ->
            // (in one other frame it is freed with T, after T's cells, whose free reads
            // it: the oldest entry is freed last)
            (match tFrame, find rName, rEx with
             | Some frame, Some (Some rFrame, _), Some table when obj.ReferenceEquals (frame, rFrame) && not staticShape ->
                 let entry = RawAlloc (table, trackedAllocOwner ta)
                 if not (List.contains entry frame.Allocs) then frame.Allocs <- frame.Allocs @ [ entry ]
             | _ -> ())
            $"{densePoolFree targs tName}; {take rEx}"
        | _ -> plain ()
    | None, Some (args, rEx) when staticShape && (captured || (poolOf tName |> Option.map fst) = Some args) ->
        // The target is an expression block's own let, or the whole-module
        // certificate proves the missing capture registration: the caller owns
        // a literal/copy pool and forwards its wrapper by reference.
        $"{densePoolFree args tName}; {take rEx}"
    | _ -> plain ()
/// IRReleasePools is a statement, shared by the module, function and loop
/// renderers. Reuse is excluded for lifetime regions by the planner. Missing
/// pool names are a compiler error, never a silently retained allocation.
let releaseInlinePools (ind: string) (names: Map<IRId, string>) (pools: IRExpr list) (call: string) : string list =
    // BL7005 (the user's decision): this lane RETAINED an opt-in A7c kept
    // inline; once per region. Other regions (join-driven inlines, early
    // releases) never warn.
    Blade.Optimize.noteReleaseRetained "cpp" pools call
    pools |> List.rev |> List.collect (function
        | IRVar (pid, pty) ->
            let n =
                match Map.tryFind pid names with
                | Some n -> n
                | None -> Blade.Failure.internalError "C++ generator (pool release)" $"IRReleasePools: pool v{pid} has no emitted name"
            let elem =
                match stripUnits pty with
                | ArrayElem at when arrayRank at = 1 -> elemTypeToCpp at.ElemType
                | _ -> Blade.Failure.internalError "C++ generator (pool release)" "IRReleasePools: only owned rank-one dense pools are released"
            let lines = freeAllocNow ind n $"deallocate<typename promote<{elem}, 1>::type, nullptr>({n}.data, {n}.extents);"
            // gap G221 (Codex design review d71e628b): a pool the frame's
            // escape analysis PINS (a retaining statement names it) is
            // deliberately kept -- the retainer owns it; only a pool no frame
            // registered at all is a compiler error
            let pinned () =
                (allocScopeStackCell ()).Value
                |> List.exists (fun f ->
                    f.Allocs |> List.exists (fun a ->
                        trackedAllocName a = n
                        && (match trackedAllocOwner a with Some oid -> Set.contains oid f.Escapes | None -> false)))
            if lines.IsEmpty && pinned () then
                [ $"{ind}// lifetime region `{call}` closes here; its pool `{n}` is RETAINED (gap G221: a statement of the scope may keep a reference to it)" ]
            elif lines.IsEmpty then
                Blade.Failure.internalError "C++ generator (pool release)" $"IRReleasePools: pool {n} is not owned by the current allocation frame"
            else
            $"{ind}// lifetime region `{call}` (an inlined call or an early release) closes here; its pool `{n}` is released at that return boundary" :: lines
        | _ -> Blade.Failure.internalError "C++ generator (pool release)" "IRReleasePools: an owned pool must be a binding reference")

/// The length of each row of a two-level (ragged / DepIdx) literal: a bracketed
/// row's own cell count, a computed row's (`[[1], xs]`) static extent. None for a
/// row whose length only the run knows, or that is not a plain rank-1 array.
let private raggedLiteralRowLengths (rows: IRExpr list) : int option list =
    rows |> List.map (fun row ->
        match row with
        | IRArrayLit (cells, _) -> Some cells.Length
        | _ ->
            match stripUnits (inferExprType row) with
            | ArrayElem { IndexTypes = [ ix ] } when ix.IxKind = IxKPlain && ix.Rank = 1 && ix.Symmetry = SymNone ->
                tryEvalIntIR ix.Extent |> Option.map int
            | _ -> None)

/// A RAGGED OR DEPIDX LITERAL OF COMPUTED CELLS (gap G572): tuples, structs,
/// sum-type values, Strings, complex values, names, calls, arithmetic, and rows
/// that are themselves computed. One statement a cell, in source order, exactly
/// as the rectangular path below stores such a cell: the store converts a
/// `make_tuple` of literals to the declared element, which a braced initializer
/// would refuse as narrowing. The cells live in one heap pool under a row table
/// -- the layout a ragged map's result has -- owned by the enclosing scope, so a
/// literal that is returned outlives the frame. The tables stay static.
///
/// Error: the literal has a shape the wrapper cannot hold (a third bracket
/// level, a row of unknown length).
let private genRaggedCells (ctx: CodeGenContext) (varName: string) (sourceName: string) (rows: IRExpr list) (arrType: IRArrayType) : Result<string list, string> =
    let ind = indentStr ctx
    let elemType = elemTypeToCpp arrType.ElemType
    let lengths = raggedLiteralRowLengths rows
    let nested =
        arrType.IndexTypes.Length <> 2
        || rows |> List.exists (fun row ->
            match row with
            | IRArrayLit (cells, _) ->
                cells |> List.exists (fun c -> match stripUnits (inferExprType c) with ArrayElem _ -> true | _ -> false)
            | _ -> false)
    if nested then Error "it nests deeper than its two levels of rows and cells"
    elif lengths |> List.exists Option.isNone then
        Error "one of its rows is a computed array whose length is not static -- write the row's cells in brackets, or give the row a static Idx<n> extent"
    else
        let lens = lengths |> List.map Option.get
        let offsets = lens |> List.scan (+) 0
        let n = lens.Length
        let table (xs: int list) = xs |> List.map string |> String.concat ", "
        let pool = $"{varName}__pool"
        let decls =
            [ $"{ind}static constexpr const size_t {varName}_extents[1] = {{{n}}};"
              $"{ind}static constexpr const size_t {varName}_lens[{n}] = {{{table lens}}};"
              $"{ind}static constexpr const size_t {varName}_offsets[{n + 1}] = {{{table offsets}}};"
              $"{ind}{elemType}* {pool} = new {elemType}[{max 1 (List.last offsets)}];"
              $"{ind}{elemType}** {varName}__rows = new {elemType}*[{max 1 n}];"
              $$"""{{ind}}for (size_t __ri = 0; __ri < {{n}}; __ri++) {"""
              $"{ind}    {varName}__rows[__ri] = {pool} + {varName}_offsets[__ri];"
              $"{ind}}}"
              $"{ind}Ragged<{elemType}> {varName} = {{ {varName}__rows, {varName}_extents, {varName}_lens, {varName}_offsets }};" ]
        let stores =
            List.zip3 rows lens (List.take n offsets)
            |> List.mapi (fun i (row, len, offset) ->
                match row with
                | IRArrayLit (cells, _) ->
                    cells |> List.mapi (fun j cell -> $"{ind}{pool}[{offset + j}] = {exprToCpp ctx.VarNames cell};")
                | _ ->
                    // A computed row is COPIED, guarded like the rectangular
                    // path's: its cells are the literal's own.
                    let src = $"__cpsrc_{i}"
                    [ $"{ind}{{"
                      $"{ind}    const auto& {src} = ({exprToCpp ctx.VarNames row});"
                      $"{ind}    if ({src}.extents[0] != {len}) {{ std::cerr << \"Blade runtime: array literal row [{i}] of '{sourceName}' has extent \" << {src}.extents[0] << \" in dim 0, but the declared type expects {len}\" << std::endl; blade_rt::panic(\"BL8006\", \"array literal extent mismatch\", {declPanicArgs ()}); }}"
                      $"{ind}    for (size_t __cp0 = 0; __cp0 < {len}; __cp0++) {pool}[{offset} + __cp0] = {src}[__cp0];"
                      $"{ind}}}" ])
            |> List.concat
        registerShapedAlloc varName "deallocate_ragged_storage" $"{varName}.data, {pool}"
        Ok (decls @ stores)

/// The cells and the empty row table of a two-level literal of plain numbers:
/// automatic arrays, or heap storage the scope tracker owns when the literal
/// `leaves` its frame (gap G595). Everything after these two lines, the row
/// pointers and the wrapper, reads the same either way.
let private raggedLiteralStorage (ind: string) (varName: string) (elemType: string) (total: int) (nRows: int) (flatValues: string) (leaves: bool) : string list =
    if leaves then
        registerShapedAlloc varName "deallocate_ragged_storage" $"{varName}.data, {varName}__flat"
        [ $"{ind}{elemType}* {varName}__flat = new {elemType}[{max 1 total}]{{{flatValues}}};"
          $"{ind}{elemType}** {varName}__rows = new {elemType}*[{max 1 nRows}];" ]
    else
        [ $"{ind}{elemType} {varName}__flat[{total}] = {{{flatValues}}};"
          $"{ind}{elemType}* {varName}__rows[{nRows}];" ]

/// Generate code to allocate and initialize an array from literal values
/// `leaves`: the value outlives its frame (letLeavesItsFrame).
/// `sourceName` is the binding's BLADE name, for the runtime guard's message
/// (the C++ spelling `varName` can be a rename, `a_extents_` / `M__x`).
let genArrayLiteral (ctx: CodeGenContext) (varName: string) (sourceName: string) (leaves: bool) (elements: IRExpr list) (arrType: IRArrayType) : string list =
    let ind = indentStr ctx
    let elemType = elemTypeToCpp arrType.ElemType
    let rank = arrayRank arrType
    
    // Ragged literal path (RaggedIdx-tagged inner index): emits offsets table,
    // flat backing buffer, and row-pointer table from the literal's structure.
    // A literal of plain numbers is STACK-allocated in the enclosing scope,
    // unless its value `leaves` that scope (raggedLiteralStorage, gap G595).
    // Any other literal is genRaggedCells', on the heap.
    //
    // DepIdx-annotated literal path (DepIdx-inner-tagged index): the lens table
    // comes from evaluating the inner record's Extent formula (e.g. `Idx<3-i>`)
    // for each i; once computed, the runtime layout matches ragged
    // (`_lens`/`_offsets`/flat backing/row pointers), so downstream codegen uses
    // the same machinery. evalDepIdxExtent only reduces static arithmetic with
    // the outer IRVar substituted for `i`; formulas referencing free/runtime
    // values surface as a codegen error (runtime-extent formulas deferred).
    if isDepIdxArrayType arrType then
        // Find the outer record (its IRId is the one substituted for `i` in
        // the inner extent) and the inner record (carries the formula).
        let outerOpt =
            arrType.IndexTypes |> List.tryFind (fun idx -> idx.IxKind = IxKDepOuter)
        let innerOpt =
            arrType.IndexTypes |> List.tryFind (fun idx -> idx.IxKind = IxKDepInner)
        match outerOpt, innerOpt with
        | Some outer, Some inner ->
            let outerExtentOpt = tryEvalIntIR outer.Extent
            match outerExtentOpt with
            | None ->
                [refusalErrorLine ind ($"Blade codegen: DepIdx outer extent is not a compile-time integer for binding '{varName}'")]
            | Some n when n > int64 elements.Length + 1000L ->
                [refusalErrorLine ind ($"Blade codegen: a DepIdx literal of {elements.Length} rows for an outer extent of {n} for binding '{varName}'")]
            | Some n ->
                // Evaluate the inner formula for each i in [0..n).
                let lenResults =
                    [0L .. n - 1L]
                    |> List.map (fun i -> evalDepIdxExtent outer.Id i inner.Extent)
                if lenResults |> List.exists Option.isNone then
                    [refusalErrorLine ind ($"Blade codegen: DepIdx inner extent formula not statically evaluable for binding '{varName}' (runtime-extent formulas are not yet supported)")]
                else
                    let formulaLens = lenResults |> List.map Option.get
                    // Verify literal row counts match the formula-computed lens.
                    // (a computed row of unknown length counts as -1: a mismatch)
                    let actualRowLengths = raggedLiteralRowLengths elements |> List.map (Option.defaultValue -1)
                    let mismatch =
                        List.map int64 actualRowLengths <> formulaLens
                    if mismatch then
                        let expected = formulaLens |> List.map string |> String.concat ", "
                        let actual = actualRowLengths |> List.map string |> String.concat ", "
                        [refusalErrorLine ind ($"Blade codegen: DepIdx literal row lengths [{actual}] do not match formula-computed lens [{expected}] for binding '{varName}'")]
                    else
                        let lens = actualRowLengths
                        let total = lens |> List.sum
                        let allValues = extractLiteralValues (IRArrayLit (elements, arrType))
                        if allValues.Length <> total then
                            match genRaggedCells ctx varName sourceName elements arrType with
                            | Ok lines -> lines
                            | Error why -> [refusalErrorLine ind ($"Blade codegen: the DepIdx literal of '{sourceName}' cannot be stored: {why}")]
                        else
                            // Layout is identical to ragged from here on.
                            let nRows = lens.Length
                            let lensList = lens |> List.map string |> String.concat ", "
                            let offsets = lens |> List.scan (fun acc len -> acc + len) 0
                            let offsetsList = offsets |> List.map string |> String.concat ", "
                            // Float elements need round-trip literals (see
                            // floatToCppLiteral); integral elements keep the
                            // bare spelling (a `.0` suffix would be a C++
                            // narrowing error in the braced initializer).
                            let renderFlat = renderLiteralLeaf elemType
                            let flatValues = allValues |> List.map renderFlat |> String.concat ", "
                            let extentsDecl = $"{ind}static constexpr const size_t {varName}_extents[1] = {{{nRows}}};"
                            let lensDecl = $"{ind}static constexpr const size_t {varName}_lens[{nRows}] = {{{lensList}}};"
                            let offsetsDecl = $"{ind}static constexpr const size_t {varName}_offsets[{nRows + 1}] = {{{offsetsList}}};"
                            // The Ragged wrapper holds a pointer to the row table.
                            let storage = raggedLiteralStorage ind varName elemType total nRows flatValues leaves
                            let rowPtrsInit =
                                [ $$"""{{ind}}for (size_t __ri = 0; __ri < {{nRows}}; __ri++) {"""
                                  // Reads from the static-constexpr global declared above; the wrapper isn't yet constructed.
                                  $"{ind}    {varName}__rows[__ri] = &{varName}__flat[{varName}_offsets[__ri]];"
                                  $"{ind}}}" ]
                            // Wrap into Ragged<T>: data + extents + lens + offsets.
                            let wrapperDecl = $"{ind}Ragged<{elemType}> {varName} = {{ {varName}__rows, {varName}_extents, {varName}_lens, {varName}_offsets }};"
                            [extentsDecl; lensDecl; offsetsDecl] @ storage @ rowPtrsInit @ [wrapperDecl]
        | _ ->
            [refusalErrorLine ind ($"Blade codegen: DepIdx array type missing outer or inner record for binding '{varName}' (typechecker bug)")]
    elif isRaggedArrayType arrType then
        let rowLengths = computeRaggedRowLengths elements
        let n = rowLengths.Length
        let total = rowLengths |> List.sum
        // Flat list of all element values, in row-major order
        let allValues = extractLiteralValues (IRArrayLit (elements, arrType))
        if allValues.Length <> total || n <> elements.Length then
            // A cell that is not a plain number, or a row that is not bracketed.
            match genRaggedCells ctx varName sourceName elements arrType with
            | Ok lines -> lines
            | Error why -> [refusalErrorLine ind ($"Blade codegen: the ragged literal of '{sourceName}' cannot be stored: {why}")]
        else
            let lensList = rowLengths |> List.map string |> String.concat ", "
            let offsets =
                rowLengths |> List.scan (fun acc len -> acc + len) 0
            let offsetsList = offsets |> List.map string |> String.concat ", "
            // Same float/integral literal split as the DepIdx branch above.
            let renderFlat = renderLiteralLeaf elemType
            let flatValues = allValues |> List.map renderFlat |> String.concat ", "
            let extentsDecl = $"{ind}static constexpr const size_t {varName}_extents[1] = {{{n}}};"
            let lensDecl = $"{ind}static constexpr const size_t {varName}_lens[{n}] = {{{lensList}}};"
            let offsetsDecl = $"{ind}static constexpr const size_t {varName}_offsets[{n + 1}] = {{{offsetsList}}};"
            // The row table has a separate name from the wrapper so they don't
            // collide. The Ragged<T> wrapper bundles it with the
            // lens/offsets/extents.
            let storage = raggedLiteralStorage ind varName elemType total n flatValues leaves
            let rowPtrsInit =
                [ $$"""{{ind}}for (size_t __ri = 0; __ri < {{n}}; __ri++) {"""
                  // Reads from the static-constexpr `<name>_offsets` global
                  // declared just above. The Ragged wrapper itself isn't yet
                  // in scope -- it's constructed AFTER this loop runs.
                  $"{ind}    {varName}__rows[__ri] = &{varName}__flat[{varName}_offsets[__ri]];"
                  $"{ind}}}" ]
            let wrapperDecl = $"{ind}Ragged<{elemType}> {varName} = {{ {varName}__rows, {varName}_extents, {varName}_lens, {varName}_offsets }};"
            [extentsDecl; lensDecl; offsetsDecl] @ storage @ rowPtrsInit @ [wrapperDecl]
    elif arrType.IndexTypes |> List.exists (fun ix ->
             ix.Rank >= 2 &&
             (match ix.Symmetry with
              | SymSymmetric | SymAntisymmetric | SymHermitian -> true
              | SymNone | SymWreath -> false)) then
        // COMPACT path: a SymIdx / AntisymIdx / HermitianIdx group is ONE axis
        // over r dimensions whose stored cells are a left-justified simplex.
        // Two things separate it from the rectangular path below:
        //
        //   1. The extents table is the group's COMPONENT extents (n repeated
        //      r times), not the literal's own row lengths. `computeArrayDims`
        //      reads the first row, which for a strict (antisym) group is n-1
        //      wide -- an extents table that would make every compact read
        //      compute the wrong storage bound.
        //   2. The allocation carries the group's SYMM mask (and DIAGONALS =
        //      false for antisym), so `allocate<>` builds the shrinking
        //      skeleton the literal was checked against.
        //
        // The ASSIGNMENTS are then the plain nested ones: `checkCompactArrayLit`
        // accepted the literal only in the storage's own shape, so the literal's
        // index path IS the storage coordinate -- `A[1][0]` is the canonical cell
        // (1,1) for SymIdx<2,n> (canon_left_justify: p1 = p0 + c1).
        let ty = mkArrayLike arrType
        let componentExtents =
            arrType.IndexTypes |> List.collect (fun ix -> List.replicate (max 1 ix.Rank) ix.Extent)
        let rank = componentExtents.Length
        let extentInts =
            componentExtents |> List.map (fun e ->
                match e with IRLit (IRLitInt n) -> Some (int n) | _ -> None)
        // WALKER: spine -- follows a compact array literal's bracket nesting; default [(path, leaf)] = "a leaf here", safe because the compact path refuses any leaf whose path length is not the rank
        let rec walkLeaves (idxPath: int list) (e: IRExpr) : (int list * IRExpr) list =
            match e with
            | IRArrayLit (children, _) ->
                children |> List.mapi (fun i c -> walkLeaves (idxPath @ [i]) c) |> List.concat
            | leaf -> [(idxPath, leaf)]
        let leaves = walkLeaves [] (IRArrayLit (elements, arrType))
        if extentInts |> List.exists Option.isNone then
            [refusalErrorLine ind ($"Blade codegen: compact array literal for '{varName}' needs compile-time extents")]
        elif leaves |> List.exists (fun (path, _) -> path.Length <> rank) then
            // Array-VALUED leaves (a computed row) would need a deep copy into a
            // shrinking row; the checker refuses that shape, so reaching here is
            // a front-end change, not user input.
            [refusalErrorLine ind ($"Blade codegen: compact array literal for '{varName}' has a leaf at the wrong depth (typechecker bug)")]
        else
            let extentsName = $"{varName}_extents"
            // `static constexpr`, exactly like the rectangular literal path
            // below and unlike the fill_random compact path (whose stack table
            // is safe only because fill_random is confined to a top-level let):
            // the Array wrapper keeps a POINTER to this table, and a literal is
            // also the statement form of a FUNCTION RETURN -- a stack table
            // would dangle the moment the frame died, handing the caller
            // garbage extents rather than a compile error.
            let extentsDecl =
                sprintf "%sstatic constexpr const size_t %s[%d] = { %s };" ind extentsName rank
                    (extentInts |> List.map (Option.get >> string) |> String.concat ", ")
            let symmVec = buildSymmVec ty
            let symmArg =
                if hasRealSymmetry symmVec then hoistSymmDecl ($"{varName}_symm") symmVec
                else "nullptr"
            let allocLines =
                match emitAllocRhs (classifyOutputStorage ty) elemType rank symmArg extentsName with
                | Ok rhs -> [$"{ind}{allocatedType (classifyOutputStorage ty) elemType rank symmArg} {varName} = {rhs};"]
                | Error msg -> [refusalErrorLine ind ($"compact literal '{varName}': {msg}")]
            let initCode =
                leaves |> List.map (fun (path, leaf) ->
                    let suffix = path |> List.map (sprintf "[%d]") |> String.concat ""
                    $"{ind}{varName}{suffix} = {(exprToCpp ctx.VarNames leaf)};")
            [extentsDecl] @ allocLines @ initCode
    else
        // Rectangular path: existing behavior.
        let structuralDims = computeArrayDims (IRArrayLit (elements, arrType))
        // Rows-of-computed-arrays: when the literal's nesting is shallower
        // than the declared rank -- elements are array-VALUED expressions
        // (e.g. `method_for(..) |> compute` results bound to names) rather
        // than nested bracket literals -- computeArrayDims only sees the
        // bracket levels. The missing inner extents come from the array
        // type's trailing IndexTypes (the typechecker has already verified
        // each element against exactly those index types). Without this,
        // the extents table was emitted short ({2} for a rank-2 array, so
        // extents[1] read as 0) and every downstream shape consumer -- the
        // auto-print loop, method_for fibers over rows -- saw zero-length
        // rows: a silent miscompile (M = [], prodsum = 0).
        let dims =
            if structuralDims.Length >= rank then structuralDims
            elif arrType.IndexTypes |> List.forall (fun ix -> ix.Rank = 1) then
                let tail =
                    arrType.IndexTypes
                    |> List.skip structuralDims.Length
                    |> List.map (fun ix ->
                        match ix.Extent with
                        | IRLit (IRLitInt n) when n <= int64 System.Int32.MaxValue -> Some (int n)
                        | _ -> None)
                if tail |> List.forall Option.isSome
                then structuralDims @ (tail |> List.map Option.get)
                else structuralDims
            else structuralDims
        if dims.IsEmpty then
            [$"{ind}// Empty array literal"]
        elif dims.Length < rank then
            // Inner extents couldn't be recovered statically (parametric or
            // compound index types). Refuse loudly rather than emit the
            // short-extents table that silently reads as empty.
            [refusalErrorLine ind ($"Blade codegen: array literal for '{varName}' nests {dims.Length} level(s) but the declared rank is {rank}, and the missing inner extents are not static -- bind the rows to a fully-literal array or annotate with static Idx<n> extents")]
        else
            // Generate extents declaration
            let extentsValues = dims |> List.map string |> String.concat ", "
            let extentsDecl = $"{ind}static constexpr const size_t {varName}_extents[{rank}] = {{{extentsValues}}};"
            
            // Generate allocation as Array<T,N> wrapper. Single brace-init
            // bundles the data pointer (from allocate<>) with the extents
            // pointer (the static-constexpr global emitted above).
            let allocDecl =
                arrayAlloc { Ind = ind; Elem = elemType; Rank = rank; Name = varName
                             Symm = "nullptr"; Strict = None; Extents = varName + "_extents" }
            // Deterministic deallocation, site 4: the rectangular literal path
            // only. The extents table is `static constexpr` (never owned); the
            // ragged/DepIdx literal paths above and the #error paths never reach
            // here. Symm is nullptr by construction, so the free mirrors trivially.
            if isFreeableDenseArrayType arrType then
                registerPoolAlloc AllocDense elemType rank "nullptr" (varName + "_extents") varName None

            // Generate initialization
            let values = extractLiteralValues (IRArrayLit (elements, arrType))
            
            // Decide between fast scalar path and per-element expression path.
            // The fast path uses `%g` formatting and is correct only when all
            // elements extracted to a complete float list (length matches the
            // dim product). Struct literals, computed values, or any element
            // that extractLiteralValues returns nothing for falls into the
            // expression path, which renders via exprToCpp (handles
            // IRStructLit, IRApp, etc. uniformly).
            //
            // Pre-Phase-D, the fast path was the only path: when any element
            // wasn't a scalar literal, no init was emitted at all (silent
            // miscompile reading uninitialized memory).
            let totalExpected = dims |> List.fold (*) 1
            let useFastScalarPath = values.Length = totalExpected && totalExpected > 0
            
            // Generalize over rank N. The two paths diverge only in how each
            // leaf is rendered:
            //   - fast path: %g-formatted floats from extractLiteralValues,
            //     in row-major order
            //   - per-element path: walk the nested IRArrayLit, render each
            //     leaf via exprToCpp (covers struct lits, computed values)
            // Both produce assignments of the form `name[i_0][i_1]...[i_n-1] = E;`.
            //
            // Pattern follows extractLiteralValues / computeArrayDims -- recurse
            // through IRArrayLit nesting, treating non-IRArrayLit nodes as
            // leaves. The old rank-1 / rank-2 / TODO-for-higher dispatch is
            // gone; rank-3+ now works at parity with rank-1 and rank-2.
            let rec enumerateIndexPaths (ds: int list) : int list list =
                match ds with
                | [] -> [[]]
                | n :: rest ->
                    let tails = enumerateIndexPaths rest
                    [for i in 0 .. n - 1 do
                        for t in tails do
                            yield i :: t]
            // WALKER: spine -- follows a rectangular literal's bracket nesting; default [(path, leaf)] = "a leaf here", safe because the per-element path renders a full-depth leaf via exprToCpp and deep-copies a shallower array-valued leaf
            let rec walkLeaves (idxPath: int list) (e: IRExpr) : (int list * IRExpr) list =
                match e with
                | IRArrayLit (children, _) ->
                    children
                    |> List.mapi (fun i c -> walkLeaves (idxPath @ [i]) c)
                    |> List.concat
                | leaf -> [(idxPath, leaf)]
            let formatIndexPath (path: int list) : string =
                path |> List.map (sprintf "[%d]") |> String.concat ""
            
            // A literal of CONSTANT scalar leaves (a baked table: spectra's
            // twiddles and chirps, a data literal) is one `static const`
            // initializer copied into the pool, not one statement per element
            // (F6): O(1) statements, the table lives in read-only data, and a
            // function that bakes one initializes it once. Dense rectangular
            // pools are contiguous in row-major order (pool_base), so the
            // flat initializer is the cell order.
            let constLeaf (e: IRExpr) =
                match e with
                | IRLit _ -> true
                | IRUnaryOp (IRNeg, IRLit _) -> true
                | IRComplex ((IRLit _ | IRUnaryOp (IRNeg, IRLit _)), (IRLit _ | IRUnaryOp (IRNeg, IRLit _))) -> true
                | _ -> false
            let leaves = walkLeaves [] (IRArrayLit (elements, arrType))
            let staticInit =
                isFreeableDenseArrayType arrType && totalExpected >= 2
                && (match stripUnits arrType.ElemType with
                    | IRTScalar et -> et <> ETString
                    | _ -> false)
                && (useFastScalarPath
                    || (leaves.Length = totalExpected
                        && leaves |> List.forall (fun (path, leaf) -> path.Length = rank && constLeaf leaf)))
            let initCode =
                if staticInit then
                    let cells =
                        if useFastScalarPath then values |> List.map (renderLiteralLeaf elemType)
                        else leaves |> List.map (fun (_, leaf) -> exprToCpp ctx.VarNames leaf)
                    let joined = String.concat ", " cells
                    [ $"{ind}static const {elemType} {varName}__init[{totalExpected}] = {{ {joined} }};"
                      $"{ind}std::copy_n({varName}__init, {totalExpected}, nested_array_utilities::pool_base({varName}.data));" ]
                elif useFastScalarPath then
                    // Row-major enumeration of (i0,...,i(n-1)) tuples zipped with
                    // the flat value list. extractLiteralValues already walks
                    // in row-major order, so the alignment is exact.
                    let paths = enumerateIndexPaths dims
                    List.zip paths values |> List.map (fun (path, v) ->
                        // Exact per-domain spelling (renderLiteralLeaf): an
                        // integer leaf never detours through double (the
                        // old float list stored 2^53+1 as 2^53).
                        $"{ind}{varName}{(formatIndexPath path)} = {(renderLiteralLeaf elemType v)};")
                else
                    // Per-element path: walk the nested IRArrayLit. Index path
                    // accumulates as we descend; leaves render via exprToCpp.
                    walkLeaves [] (IRArrayLit (elements, arrType))
                    |> List.collect (fun (path, leaf) ->
                        if path.Length >= rank then
                            [$"{ind}{varName}{(formatIndexPath path)} = {(exprToCpp ctx.VarNames leaf)};"]
                        else
                            // Array-valued leaf (a computed row): deep-copy the
                            // remaining dims elementwise. Assigning the Array
                            // wrapper into the row slot would alias the row to
                            // the source's buffer instead of copying (and for
                            // deeper rank gaps doesn't even compile).
                            //
                            // The loop bounds come from the DECLARED extents;
                            // annotation-vs-actual extent mismatches are not
                            // (yet) rejected by unify for computed arrays, so
                            // guard each copied dim at runtime -- a mismatch
                            // must be a loud exit(1), not an OOB read.
                            let subDims = dims |> List.skip path.Length
                            let srcName = $"""__cpsrc_{(path |> List.map string |> String.concat "_")}"""
                            let loopVars = subDims |> List.mapi (fun j _ -> $"__cp{j}")
                            let idxSuffix = loopVars |> List.map (sprintf "[%s]") |> String.concat ""
                            let srcDecl =
                                $"{ind}    const auto& {srcName} = ({(exprToCpp ctx.VarNames leaf)});"
                            let guards =
                                subDims |> List.mapi (fun j n ->
                                    $"{ind}    if ({srcName}.extents[{j}] != {n}) {{ std::cerr << \"Blade runtime: array literal row {(formatIndexPath path)} of '{sourceName}' has extent \" << {srcName}.extents[{j}] << \" in dim {j}, but the declared type expects {n}\" << std::endl; blade_rt::panic(\"BL8006\", \"array literal extent mismatch\", {(declPanicArgs ())}); }}")
                            let opens =
                                List.zip loopVars subDims
                                |> List.mapi (fun j (v, n) ->
                                    $$"""{{ind}}    {{(String.replicate j "    ")}}for (size_t {{v}} = 0; {{v}} < {{n}}; {{v}}++) {""")
                            let body =
                                sprintf "%s    %s%s%s%s = %s%s;"
                                    ind (String.replicate subDims.Length "    ")
                                    varName (formatIndexPath path) idxSuffix
                                    srcName idxSuffix
                            let closes =
                                [for j in subDims.Length - 1 .. -1 .. 0 -> $"""{ind}    {(String.replicate j "    ")}}}"""]
                            [$"{ind}{{"] @ [srcDecl] @ guards @ opens @ [body] @ closes @ [$"{ind}}}"])
            
            [extentsDecl; allocDecl] @ initCode

/// Generate code for a scalar binding
let rec genScalarBinding (ctx: CodeGenContext) (name: string) (value: IRExpr) (ty: IRType) : string list =
    genScalarBindingWith (exprToCppCtx ctx) ctx name value ty

/// genScalarBinding with the value's text from `exprToCppCtx` as given (a value
/// with statement arms, gap G591).
and internal genScalarBindingWith (exprToCppOf: IRExpr -> string) (ctx: CodeGenContext) (name: string) (value: IRExpr) (ty: IRType) : string list =
    let ind = indentStr ctx
    // Defense for upstream type-inference cache misses: when the binding's
    // declared type is IRTInfer or IRTUnit but the value isn't actually
    // unit-valued, re-derive the type from the value via inferExprType.
    // This catches cases where the lift pass's structFieldsCache may have
    // missed an IRFieldAccess and labeled the binding IRTUnit.
    let resolvedTy = 
        match ty with 
        | IRTInfer _ -> inferExprType value 
        | IRTUnit when not (isUnitExpr value) ->
            let inferred = inferExprType value
            if inferred = IRTUnit then ty else inferred
        | t -> t
    // No `auto <name> = <expr>;` fallback for a shape-bearing RHS (IRMask/
    // IRSort/IRVar/IRFieldAccess/IRIntersect/IRUnion) that resolves to
    // IRTUnit: those RHS shapes always resolve to a non-IRTUnit type by this
    // point (there is ONE struct-fields cache -- IR.fs's AsyncLocal registry,
    // which `setCodegenStructFieldsCache` merely forwards into -- and it is
    // per-flow specifically so parallel tasks can't race and return a stale
    // IRTUnit). If a regression reaches this branch anyway, the
    // expression-statement form below deliberately produces invalid C++
    // rather than papering over it with auto-deduction -- diagnose the
    // upstream resolution bug instead.
    // A reference to a variable that IS unit -- the result of a provider write
    // (`let saved = csv.write(...)`), or a name bound to one. Such a variable
    // has no C++ declaration (the write is a statement, not a value), so the
    // expression-statement form below would name a symbol that does not exist:
    // `let again = saved`, or a bare `saved` at top level (its `__exprN`
    // desugar), passed typecheck and died in g++ as BL9002. There is nothing
    // to evaluate and nothing to print, so it emits nothing.
    //
    // Keyed on the VARIABLE's own type, not the binding's: that keeps the
    // deliberate tripwire below intact for the case it exists for, a binding
    // mislabeled unit whose value is really a shape-bearing variable.
    let isUnitVarRef =
        match value with
        | IRVar (_, (IRTUnit | IRTScalar ETUnit)) -> true
        | IRVar (id, _) when Map.containsKey id ctx.ProviderWrites -> true
        | _ -> false
    match resolvedTy with
    | IRTUnit | IRTScalar ETUnit when isUnitVarRef -> []
    | IRTUnit ->
        if isUnitExpr value && not (value.IsIRAssignAt || value.IsIRForRange) then
            []
        elif (value.IsIRIf || value.IsIRAssignAt || value.IsIRForRange) && isUnitValue value then
            // a write under `|> compute` reaches this point as the write itself;
            // arms of different C++ types (a write, a call returning nothing)
            // are no ternary: an `if` statement, as in a function body
            [ ind + renderUnitStmts emptySubst ctx.VarNames value ]
        else
            // Genuinely unit-valued: emit as expression statement
            let valueStr = exprToCppOf value
            [$"{ind}{valueStr};"]
    | _ ->
        // Array-typed bindings render as Array<T,N>/Ragged<T> wrappers when the
        // RHS produces one (IRFieldAccess, IRVar resolving to a wrapper,
        // IRMask/IRSort/IRIntersect/IRUnion, and IRApp -- function calls
        // returning IRTArray emit `Array<T, N>` at genFuncDef, so the let-bound
        // result must match, not the raw `promote<T, N>::type` pointer that
        // would lose `.extents`). RHSes producing bare pointers (IRIndex
        // peeling a sub-array, IRApp returning T*) render bare instead, to
        // avoid a brace-init mismatch.
        //
        // Rank-1 ragged-family SUB-VIEW binding (`let row = r(i)` on a ragged/
        // DepIdx parent, or `let g0 = grouped(i)` on group_by): binding as a
        // raw T* would lose the row LENGTH, so downstream length-dependent ops
        // (reduce, extents, print) lack accessors. Bind as RaggedRow<T>
        // instead: a ragged/DepIdx parent's operator[] already returns
        // RaggedRow{ptr,len}; a grouped parent's length comes from the
        // group_keys offsets table (ctx.GroupedArrays), same as the peel path.
        let raggedRowSubview =
            match value, resolvedTy with
            | IRIndex (parent, [idxExpr], _), ArrayElem rowTy when isRaggedRowType rowTy ->
                let valueStr = exprToCppCtx ctx value
                let elemStr = elemTypeToCpp rowTy.ElemType
                let isGroupRow = rowTy.IndexTypes[0].IxKind = IxKGroupMember
                if isGroupRow then
                    let parentName = exprToCppCtx ctx parent
                    match Map.tryFind parentName ctx.GroupedArrays with
                    | Some gkName ->
                        let idxStr = exprToCppCtx ctx idxExpr
                        Some [$"{ind}RaggedRow<{elemStr}> {name} = {{ {valueStr}, {gkName}__offsets[({idxStr}) + 1] - {gkName}__offsets[{idxStr}] }};"]
                    | None -> None  // grouped parent not registered (non-var producer): fall through to raw
                else
                    Some [$"{ind}RaggedRow<{elemStr}> {name} = {valueStr};"]
            | _ -> None
        if raggedRowSubview.IsSome then raggedRowSubview.Value
        else
        // Plain dense PARTIAL positional read: `let r0 = A(i)` supplies FEWER
        // subscripts than the array's rank, so the result is a row/slab sub-view
        // (residual rank >= 1), not a scalar. The raw path below would bind it as
        // `promote<T, R>::type` -- a bare data pointer that has lost `.extents`,
        // so every downstream `.extents` consumer (auto-print, method_for/zip)
        // fails to compile. Bind the Array<T, R> wrapper directly, mirroring the
        // loop-peel slice idiom (genElementBindingNew): the data pointer steps
        // through the consumed leading dims and the extents pointer shifts past
        // them, e.g. `Array<double,1> r0 = { A.data[0L], A.extents + 1 };`.
        //
        // Scoped by subviewAxesOk: consumed axes plain rank-1 (so the
        // consumed-dims count equals the subscript count and the extents shift
        // is exact), residual axes plain or WHOLE compact groups (`T(r)` of
        // `Idx<m>, SymIdx<2, n>` is the packed row a standalone group holds; it
        // used to fall to the raw path and bind a `promote<>::type` pointer,
        // BL9002). Compound partial reads take the IRTuple arm in
        // producesWrapper; ragged/dep-idx rows take raggedRowSubview above; and
        // a subscript INTO a compact group is refused at typecheck
        // (compactCoordWalk) -- all excluded by the axis predicate.
        // NOT gated on `ix.Kind = SDimension` -- Kind describes one apply, not
        // the value's storage (see densePartialSubviewExpr's note; both twins
        // must answer identically or a let-bound slice and an inline slice
        // diverge in shape).
        let densePartialSubview =
            match value, resolvedTy with
            | IRIndex (arr, indices, _), ArrayElem residTy
                    when not (List.isEmpty indices)
                         && indices |> List.forall (function IRTuple _ -> false | _ -> true) ->
                // Residual axes may also be WHOLE compact groups
                // (subviewAxesOk, shared with densePartialSubviewExpr).
                match inferExprType arr with
                | ArrayElem arrTy when subviewAxesOk arrTy indices.Length ->
                    let arrStr = exprToCppCtx ctx arr
                    let subscripts =
                        indices
                        |> List.map (fun i -> $"[{(exprToCppCtx ctx i)}]")
                        |> String.concat ""
                    Some [ind + blockDecl residTy name $"{arrStr}.data{subscripts}" $"{arrStr}.extents + {indices.Length}"]
                | _ -> None
            | _ -> None
        if densePartialSubview.IsSome then densePartialSubview.Value
        else
        // The trailing row of a compound or sparse array, a view as well
        // (CodeGenExpr.tabulatedRowView): a raw pointer had no `.extents` (G890).
        let tabulatedRow =
            match value, resolvedTy with
            | IRIndex (arr, key :: _, _), ArrayElem residTy ->
                (match inferExprType arr with
                 | ArrayElem ({ IndexTypes = head :: _ :: _ } as arrTy)
                        when isCompoundArrayType arrTy || isSparseArrayType arrTy ->
                     let partial =
                         match key with
                         | IRTuple coords -> (classifyCompoundIndexTuple head.Rank coords).IsCompoundPartial
                         | _ -> false
                     if partial then None
                     else Some [ $"{ind}{cppArrayTypeStr residTy} {name} = {exprToCppOf value};" ]
                 | _ -> None)
            | _ -> None
        if tabulatedRow.IsSome then tabulatedRow.Value
        else
        // WALKER: evaluator -- decides whether a let's C++ declaration is the Array wrapper (names, calls, set ops, fields, projections, agreeing selects); default false = the raw promote<>::type declaration of every other producer, and site-3 pool registration requires true, so an unlisted value is never registered for a free
        let rec producesWrapperOf value =
            match value with
            | IRFieldAccess _ -> true
            | IRVar _ -> true                // assume wrapper (most producers migrated)
            | IRMask _ | IRFiltered _ | IRSort _ | IRIntersect _ | IRUnion _ | IRUnique _ -> true
            // (the let of a block arm: `| 1 -> { let q = transpose(g, [0, 1]); q }`)
            // (... and a range's, `| 3 -> 5..8`, which the lift binds in the arm, G1150)
            | IRTranspose _ | IRStack _ | IRJoin _ | IRSubset _ | IRRange _ -> true
            | IRApp _ -> true                // function-call returns wrapped Array
            | IRTupleProj _ -> true          // tuple elements carry wrappers (irTypeToCpp IRTTuple)
            // An array-valued SELECT is a wrapper exactly when both branches
            // are -- it renders as a C++ ternary, whose type is the branches'
            // common type. This is what a recursive array's out-of-prefix lag
            // read binds (`if n - 3 >= 0 then __lag0_m else __zs0_m`, both
            // Array<T, N> wrappers); declaring it on the raw `promote<>::type`
            // path instead would drop the extents every `.data`/`.extents`
            // consumer downstream needs. Branch DISAGREEMENT keeps the raw
            // path, so no arm gets a wrapper it cannot produce.
            | IRIf (_, t, e) -> armIsWrapper t && armIsWrapper e
            // A match value renders as nested ternaries over its case bodies: the same rule (G420).
            | IRMatch (_, cases) -> not cases.IsEmpty && cases |> List.forall (fun c -> armIsWrapper c.Body)
            // A row bound where it is read (`{ let r = u(k); r }`, a prefix read in an
            // arm, TypeCheckInferRecArray.localPartialRead) is what the name holds (G830),
            // a check of it in between or not.
            | IRLet (id, v, (IRVar (tail, _) | IRLet (_, IRConstraintCheck _, IRVar (tail, _)))) when tail = id -> armIsWrapper v
            | IRLet (_, _, body) -> armIsWrapper body
            // One row of a ragged array is a RaggedRow<T> with its length, so a
            // choice of rows is one too (raggedRowSubview above takes a single
            // read; as a bare pointer the choice had no `.len`, G656).
            | IRIndex (_, [ idx ], _) when not idx.IsIRTuple
                                          && (match inferExprType value with ArrayElem row -> declaresAsRaggedRow row | _ -> false) -> true
            | IRIndex (a, (IRTuple coords) :: _, _) ->
                // A PARTIAL sparse read (formalism 3.5) produces a wrapper:
                // Sparse<T, RR> for a residual-rank >= 2 read
                // (make_partial_sparse_gather) or Array<T, 1|2> for a dense
                // rank-1 residual (make_sparse_gather_dense[_trail]). A FULL
                // tabulated read is a scalar here (its row is tabulatedRow's);
                // ordinary positional peeling on non-tabulated arrays stays on
                // the raw path. (Compound heads
                // never classify as partial since the flat-subscript
                // conversion -- the compound arm here is vestigial but
                // harmless, and keeps the predicate kind-agnostic.)
                (match inferExprType a with
                 | ArrayElem at when isCompoundArrayType at || isSparseArrayType at ->
                     let k =
                         at.IndexTypes
                         |> List.tryFind (fun ix -> ix.IxKind = IxKCompound || ix.IxKind = IxKSparse)
                         |> Option.map (_.Rank)
                         |> Option.defaultValue coords.Length
                     (match classifyCompoundIndexTuple k coords with
                      | CompoundPartial _ -> true
                      | CompoundFull -> false)
                 | _ -> false)
            | _ -> false
        // A row of a dense array renders as its wrapper in an expression
        // (densePartialSubviewExpr), so a choice of rows is one too (G720).
        and armIsWrapper value =
            match value with
            | IRIndex (arr, indices, _) when not indices.IsEmpty && indices |> List.forall (fun i -> not i.IsIRTuple) ->
                producesWrapperOf value
                || (match inferExprType arr with ArrayElem at -> subviewAxesOk at indices.Length | _ -> false)
            // A stored array with a `|> compute` of its own renders as its name (gap G1072).
            | IRCompute (IRVar _ as stored) -> producesWrapperOf stored
            | _ -> producesWrapperOf value
        let producesWrapper = producesWrapperOf value
        let cppType =
            match resolvedTy with
            | ArrayElem arr when producesWrapper -> cppArrayTypeStr arr
            | _ -> irTypeToCpp resolvedTy
        let freshChoice = producesWrapper && returnsFreshChoice value && isPlainDensePool resolvedTy
        let (valueStr, choiceOwnsTable) =
            if freshChoice then freshChoiceText exprToCppOf value else (exprToCppOf value, false)
        // Deterministic deallocation, site 3: `let r = f(a)` where the CALLEE
        // allocated the pool. Restricted to FreshPool callees -- a NotFresh return
        // may hand back its own parameter, so `r.data == a.data` and registering
        // `r` would double-free. Sparse uses its wrapper teardown; dense is restricted to AllocDense with no real
        // symmetry (a packed one is registered with the arguments the callee's own
        // allocation recorded): the callee allocated with ITS output type and we only know the
        // binding's, and for a symmetric/strict return a disagreement is heap
        // corruption rather than a compile error. Dense + nullptr is the one
        // combination that cannot disagree. G515: returned-join heap extents
        // travel with the wrapper and share this pool's escape protection.
        // (one an owned move takes is told apart at the move)
        let lentToMove = (emission ()).Facts.OwnedMoveLent.Value |> Set.exists (fun rid -> localVarName rid = name)
        // The `IRVar` arm of producesWrapper (plain `let b = a`, a wrapper copy
        // sharing the pool) is deliberately NOT covered.
        let extentBind =
            match value, resolvedTy with
            | IRApp (fn, _, _), ArrayElem at
                    when producesWrapper && freshReturnOf fn = FreshPool && isFreeableKeyedArrayType at ->
                registerShapedAlloc name "deallocate_sparse" name
                []
            | (IRApp _ | IRIf _ | IRMatch _), ArrayElem _ when producesWrapper && (ownsReturnedRagged value || choosesReturnedRagged value) ->
                registerReturnedRagged name
                []
            // ... or that may have handed an argument's back (gap G964)
            // ... or a choice between such an array and a new one (gap G1107)
            | (IRApp _ | IRIf _ | IRMatch _), ArrayElem _ when producesWrapper && (mayBeNewCall value).IsSome && not lentToMove ->
                registerMayBeNew ind exprToCppOf name value (mayBeNewCall value).Value
            | IRApp (fn, _, _), ArrayElem at when
                   producesWrapper
                   && freshReturnOf fn = FreshPool
                   && isFreeableDenseArrayType at
                   && classifyOutputStorage resolvedTy = AllocDense
                   && not (hasRealSymmetry (buildSymmVec resolvedTy)) ->
                let (lines, ownedExtents) = bindReturnedTable ind (returnsOwnTable fn) name
                registerPoolAlloc AllocDense (elemTypeToCpp at.ElemType) (arrayRank at)
                    "nullptr" (name + "_extents") name ownedExtents
                lines
            // ... and an `if` between such calls (gap G701)
            | (IRIf _ | IRMatch _), ArrayElem at when producesWrapper && isFreeableKeyedArrayType at && returnsFreshChoice value ->
                registerShapedAlloc name "deallocate_sparse" name
                []
            | (IRIf _ | IRMatch _), ArrayElem at when freshChoice ->
                let (lines, ownedExtents) = bindReturnedTable ind choiceOwnsTable name
                registerPoolAlloc AllocDense (elemTypeToCpp at.ElemType) (arrayRank at)
                    "nullptr" (name + "_extents") name ownedExtents
                lines
            | IRApp (fn, _, _), ArrayElem _
                    when producesWrapper && packedOwnedType resolvedTy && freshReturnOf fn = FreshPool ->
                registerReturnedPacked fn None name
                []
            | _ -> []
        // Deterministic deallocation, partial SPARSE reads: `let g = S((k, _))`
        // binds a gather that deep-copied into storage it OWNS (a fresh
        // buffer, plus a fresh index / row table / extents per shape), so the
        // binding owns it outright and its teardown is the producer's own
        // routine. Escapes and `return g;` spare it exactly as they spare a
        // pool (owner-id stamping + return-token suppression).
        (match partialSparseGatherTeardown value with
         | Some routine when producesWrapper -> registerShapedAlloc name routine name
         | _ -> ())
        [$"{ind}{cppType} {name} = {valueStr};"] @ extentBind

// Loop Application Code Generation

/// Build a simple (no symmetry) ApplyInfo for applying a unary kernel to arrays.
/// Used by >>@ and @>> to construct stage-2 pipeline applications.
let defaultIndexType () = { Id = 0; Rank = 1; Extent = IRLit (IRLitInt 0L);Symmetry = SymNone; Tag = None; IxKind = IxKPlain; Kind = SDimension; Dependencies = [] }
/// Build a default IRArrayType.
let defaultArrayType (et: IRType) = { ElemType = et; IndexTypes = [defaultIndexType ()]; IsVirtual = false; Identity = None }

let buildSimpleApplyInfo (arrays: IRExpr list) (kernel: IRExpr) (outputType: IRType) : ApplyInfo =
    let arrayTypes = arrays |> List.map (fun a -> 
        match inferExprType a with 
        | ArrayElem arr -> arr 
        | _ -> defaultArrayType (IRTScalar ETFloat64))
    let identities = arrays |> List.mapi (fun i _ -> AIDLiteral i)
    let sDims = arrayTypes |> List.map arrayRank
    let totalSDims = List.sum sDims
    {
        Loop = IRMethodFor {
            Arrays = arrays
            Identities = identities
            ArrayTypes = arrayTypes
            SDimsPerArray = sDims
            TotalSDims = totalSDims
            SharedIndexTypes = []
        }
        Kernel = kernel
        Arrays = arrays
        Identities = identities
        ArrayTypes = arrayTypes
        SharedIndexTypes = []
        SymcomStates = List.replicate totalSDims SCNeither
        TriangularLevels = List.replicate totalSDims false
        SDimsPerArray = sDims
        KernelInputRanks = List.replicate (List.length arrays) 0
        KernelOutputRank = 0
        KernelTDims = []
        SpeedupFactor = 1L
        ReynoldsSpeedup = 1L
        HasReynolds = false
        OutputType = outputType
        IsCoIteration = false
    }


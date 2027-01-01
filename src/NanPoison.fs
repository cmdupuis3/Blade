// The NaN rule (decision G848; docs/plans/plan-nan-poison.md, formalism 2.4).
//
// A NaN is not a value a Blade program holds: an operation may make one or carry
// one, and the program stops (BL8018) where it would be stored, shown or used to
// decide something. This file decides WHERE that is and writes the tests into
// the IR, once, before the optimizer: `IRUnaryOp (IRNanTest site, x)` around a
// scalar on its way to a store or a decision, and a check statement
// (`IRConstraintCheck (! isnan x)`) behind a value that has no scalar of its
// own to test (a module-level tuple, the product of a solver).
//
// Every lane runs the marked tree, so no lane has an opinion of its own about
// what a store is, and a pass that moves a kernel moves its tests. A pass that
// does not know the operator declines, as for any cell that may stop.
//
// Off (the default) nothing here runs and the IR is the one it always was.
//
// WHAT IS A STORE (plan 2.1), as this pass reads it:
//   * the value of a module-level `let`, member by member; an assignment to one;
//   * a cell of a map that is computed: the kernel's result is tested, in a copy
//     of the kernel that belongs to that map;
//   * a cell of an array literal, an element assignment, the cells of a recursive
//     array (which are element assignments by now);
//   * the product of an array operation that computes (gram, matmul, solve, lu,
//     eigh, an array of folds): scanned behind it;
//   * a scalar on its way into JSON text.
// NOT a store: a scalar `let`, an argument, a result inside a function, kernel or
// block; an operand a map or a fold reads in place (formalism 10.2: it forces
// nothing). So every stored array is clean, and a comparison of its cells needs
// no test.
module Blade.NanPoison

open Blade.Types
open Blade.IR

/// What an operator does with a NaN operand (plan 2.2). The two classifications
/// below have no catch-all arm: a new operator does not build until someone
/// decides, because a missing entry is a silent wrong answer.
type NanFate =
    /// NaN in, NaN out: the next store sees it.
    | Carries
    /// Its result can be a value that is not a NaN, or steers the program: the operands are tested.
    | Decides
    /// It stops on a NaN by itself, under its own code.
    | Stops

let private isComplexElem (t: IRType) =
    match stripUnits t with IRTScalar (ETComplex64 | ETComplex128) -> true | _ -> false

/// A literal exponent under which `nan ^ e` is a NaN: every one but zero.
let private keepsNan (exponent: IRExpr) =
    match exponent with
    | SizedIntLit n -> n <> 0L
    | NegIntLit n -> n <> 0L
    | IRLit (IRLitFloat f) -> f <> 0.0
    | IRLit (IRLitFloat32 f) -> f <> 0.0f
    | _ -> false

/// Over scalar operands; `l` and `r` are read for their types and for a literal exponent.
let binaryFate (op: IRBinOp) (l: IRExpr) (r: IRExpr) : NanFate =
    match op with
    | IRAdd | IRSub | IRMod -> Carries
    // C99's product and quotient recover an infinity out of (inf, nan)
    | IRMul | IRDiv -> if isComplexElem (typeOf l) || isComplexElem (typeOf r) then Decides else Carries
    // x ^ 0 is 1 and 1 ^ y is 1, whatever the other operand
    | IRCaret -> if keepsNan r && not (isComplexElem (typeOf l)) then Carries else Decides
    | IREq | IRNeq | IRLt | IRLe | IRGt | IRGe -> Decides
    // (their operands are Bools)
    | IRAnd | IROr -> Carries
    | IRMath2 name ->
        match mathBaseName name with
        // IEEE 754-2019 minimum and maximum give the NaN back
        | "min" | "max" | "atan2" | "log_base" -> Carries
        // hypot(inf, nan) is inf; and a name this list does not hold is not trusted
        | _ -> Decides

/// The real functions of one argument that give a NaN for a NaN (IEEE, libm,
/// Blade's own); a name outside the list is tested before the call.
let private carryingMath =
    set [ "sqrt"; "exp"; "log"; "log2"; "log10"; "log1p"; "expm1"; "sin"; "cos"; "tan"; "sinh"; "cosh"; "tanh"
          "asin"; "acos"; "atan"; "erf"; "abs"; "floor"; "ceil"; "round"; "trunc"; "sign" ]

let unaryFate (op: IRUnaryOp) (x: IRExpr) : NanFate =
    match op with
    | IRNeg | IRConj | IRArg -> Carries
    // (drops the other part, which decides nothing)
    | IRReal | IRImag -> Carries
    | IRNot -> Carries
    | IRMath ("lgamma" | "digamma") -> Stops
    | IRMath name ->
        if isComplexElem (typeOf x) then Decides      // abs((inf, nan)) is inf; sqrt, tanh and exp lose one too
        elif carryingMath.Contains (mathBaseName name) then Carries
        else Decides
    | IRCast ((ETInt32 | ETInt64 | ETNat32 | ETNat64), _) -> Stops
    | IRCast ((ETFloat32 | ETFloat64 | ETComplex64 | ETComplex128 | ETBool | ETString | ETUnit), _) -> Carries
    | IRNanTest _ -> Stops
    | IRIsNan -> Decides

/// Can this operation have a NaN for its result (BLADE_NAN_POISON=trace looks at those)?
let makesNan (op: IRBinOp) (l: IRExpr) (r: IRExpr) : bool =
    match op with
    | IRAdd | IRSub | IRMul | IRDiv | IRMod | IRCaret | IRMath2 _ ->
        let floaty (e: IRExpr) = match stripUnits (typeOf e) with IRTScalar (ETFloat32 | ETFloat64 | ETComplex64 | ETComplex128) -> true | _ -> false
        floaty l || floaty r
    | IREq | IRNeq | IRLt | IRLe | IRGt | IRGe | IRAnd | IROr -> false
let mathMakesNan (e: IRExpr) : bool = match stripUnits (typeOf e) with IRTScalar (ETFloat32 | ETFloat64 | ETComplex64 | ETComplex128) -> true | _ -> false

/// What is known of a scalar's value here.
type private Fact =
    /// neither a NaN nor an infinity
    | Finite
    /// not a NaN
    | NotNan
    | MayBeNan

let private isFloaty (t: IRType) =
    match stripUnits t with
    | IRTScalar (ETFloat32 | ETFloat64 | ETComplex64 | ETComplex128) -> true
    | _ -> false

let private isArrayType (t: IRType) = match stripUnits t with ArrayElem _ -> true | _ -> false

type private Position =
    /// The value goes into an array (or a module binding) of this name.
    | Stored of string option
    /// A map or a fold reads the value in place.
    | InFlight

/// What one declaration's tests say.
type private Owner =
    { /// The binding or function a decision computes, as the program names it.
      Computing: string option
      /// Where a test without a position of its own is reported.
      Span: Blade.Ast.Span
      /// Tests written, for `blade plan`: stores, decisions.
      Stores: int ref
      Decisions: int ref }

type private Pass =
    { Builder: IRBuilder
      Callables: System.Collections.Generic.Dictionary<IRId, IRCallable>
      NewCallables: ResizeArray<IRCallable * IRId>
      ModuleNames: Map<IRId, string>
      /// Bindings and lets that hold a waiting map, and those of them something forces.
      Waiting: Set<IRId>
      Forced: Set<IRId>
      /// A forced waiting map that a map or a fold also reads in place: its unmarked twin.
      RawTwins: Map<IRId, IRId>
      /// The names inside bodies (parameters, captures, lets) as the program spells them: what a
      /// callable made here has to capture. A name of a module, this one or another, is not among them.
      Locals: System.Collections.Generic.Dictionary<IRId, string>
      /// Lets that only name a function: `let k = lambda(x) -> ...`.
      FunctionLets: System.Collections.Generic.Dictionary<IRId, IRExpr>
      /// Names an assignment rebinds (`let mut s`): what their `let` says is not known of them later.
      Assigned: Set<IRId>
      /// The scalar parameters every use of a callable gives a clean value.
      CleanParams: System.Collections.Generic.HashSet<IRId>
      /// Only names below this id are the program's own; an array a later pass made was never tested.
      IdFloor: IRId
      StructFields: string -> (string * IRType) list option
      SumCases: string -> (string * IRType option) list option }

/// The name a stop gives a module binding: the program's own, or the mark of a line that prints.
let private storeName (name: string) : string option =
    if isSynthesizedName name && not (name.StartsWith "__expr") then None else Some name

let private siteSpan (loc: SrcLoc) (owner: Owner) : SrcLoc =
    if loc.Span.StartLine > 0 then loc
    elif owner.Span.StartLine > 0 then SrcLoc.Of owner.Span
    else SrcLoc.Nowhere

// ---------------------------------------------------------------------------
// Which maps wait, and which uses force them
// ---------------------------------------------------------------------------

/// Does a value of this form wait to be computed (formalism 10.2)? `waiting` answers for a name.
// WALKER: spine -- the last expression of a value; default false = "computed where it stands", safe because the map is then treated as stored and tested
let rec private waits (waiting: Set<IRId>) (e: IRExpr) : bool =
    match e with
    | IRApplyCombinator _ | IRComposeApply _ | IRParallel _ | IRFusion _ | IRFunctorMap _ | IRFallback _
    | IRComposeMeth _ | IRSequence _ | IRReplicate _ | IRBind _ -> true
    | IRChoice _ | IRGuard _ -> isArrayType (typeOf e)
    | IRVar (id, _) -> waiting.Contains id
    | IRLet (_, _, body) -> waits waiting body
    | IRTuple es -> not es.IsEmpty && es |> List.forall (waits waiting)
    | _ -> false

/// The children of `e` that `e` reads in place, by position among ExprShape's
/// children: the operands of a map, a fold and a join. `flight` says whether `e`
/// itself is read in place, which the wrappers hand on.
let private readsInPlace (flight: bool) (e: IRExpr) (child: int) : bool =
    match e with
    // [ loop; kernel; operands ]
    | IRApplyCombinator _ -> child >= 2
    | IRComposeApply _ -> child >= 1
    // [ computation; kernel; seed ], [ array; kernel; seed ]
    | IRReduceCompute _ | IRReduce _ -> child = 0
    | IRProdSum _ -> true
    | IRParallel _ | IRFusion _ | IRChoice _ | IRFallback _ | IRComposeMeth _ | IRSequence _ | IRZip _ -> flight
    | IRFunctorMap _ | IRGuard _ | IRReplicate _ -> child = 1 && flight
    | IRLet _ -> child = 1 && flight
    | IRCompute _ -> false
    | _ -> false

/// Calls `f id` for every waiting name that `e` reads otherwise than in place.
let rec private forcedNames (waiting: Set<IRId>) (f: IRId -> unit) (flight: bool) (e: IRExpr) : unit =
    StackGuard.check "forcing uses of waiting maps" Blade.Ast.noSpan
    match e with
    | IRVar (id, _) -> if not flight && waiting.Contains id then f id
    // (an extent or a rank evaluates nothing)
    | IRExtent _ | IRRank _ -> ()
    | IRLet (id, value, body) ->
        // a second name for a waiting map is the same waiting map
        forcedNames waiting f (waiting.Contains id) value
        forcedNames waiting f flight body
    | IRApplyCombinator info -> info.Arrays |> List.iter (forcedNames waiting f true)
    | ExprShape (children, _) -> children |> List.iteri (fun i c -> forcedNames waiting f (readsInPlace flight e i) c)

// ---------------------------------------------------------------------------
// Facts
// ---------------------------------------------------------------------------

/// Are the cells an operand hands to a kernel known not to be NaN? A stored
/// array is, whatever made it.
// WALKER: whitelist -- operands that are stored arrays or ranges; default false = "may hold a NaN", safe because the kernel's comparisons are then tested
let rec private cleanOperand (p: Pass) (e: IRExpr) : Fact =
    match e with
    | IRVar (id, t) when isArrayType t && id < p.IdFloor && not (p.Waiting.Contains id && not (p.Forced.Contains id)) && not (p.RawTwins.ContainsKey id) -> NotNan
    | IRRange _ | IRVirtualReverse _ -> Finite
    | IRIndex (a, _, _) | IRCurry (a, _, _) -> cleanOperand p a
    | _ -> MayBeNan

let private meet (a: Fact) (b: Fact) =
    match a, b with
    | MayBeNan, _ | _, MayBeNan -> MayBeNan
    | NotNan, _ | _, NotNan -> NotNan
    | Finite, Finite -> Finite

/// A finite number other than zero, written in the program.
let private nonzeroLiteral (e: IRExpr) =
    match e with
    | IRLit (IRLitFloat f) -> System.Double.IsFinite f && f <> 0.0
    | IRLit (IRLitFloat32 f) -> System.Single.IsFinite f && f <> 0.0f
    | SizedIntLit n -> n <> 0L
    | _ -> false

/// What is known of a scalar. The few facts that keep a comparison of stored
/// cells free of tests; the proofs of plan section 6 are not built.
// WALKER: whitelist -- literals, names, reads of stored cells and arithmetic that cannot make a NaN; default MayBeNan = "tested", safe because a test too many changes no value
let rec private factOf (p: Pass) (env: Map<IRId, Fact>) (e: IRExpr) : Fact =
    StackGuard.check "NaN facts of an expression" Blade.Ast.noSpan
    let fact = factOf p env
    match e with
    | _ when not (isFloaty (typeOf e)) -> Finite
    | IRLit (IRLitFloat f) -> if System.Double.IsFinite f then Finite elif System.Double.IsNaN f then MayBeNan else NotNan
    | IRLit (IRLitFloat32 f) -> if System.Single.IsFinite f then Finite elif System.Single.IsNaN f then MayBeNan else NotNan
    // (an assignment to a module-level name is tested; one to a local scalar is not a store)
    | IRVar (id, _) when p.Assigned.Contains id && not (p.ModuleNames.ContainsKey id) -> MayBeNan
    | IRVar (id, _) ->
        (match env.TryFind id with
         | Some f -> f
         | None -> if p.ModuleNames.ContainsKey id || p.CleanParams.Contains id then NotNan else MayBeNan)
    | IRIndex (a, _, _) -> (match cleanOperand p a with MayBeNan -> MayBeNan | _ -> NotNan)
    | NanTested _ -> NotNan
    | IRUnaryOp (IRCast _, x) -> (match factOf p env x with Finite when isFloaty (typeOf x) -> NotNan | f -> f)
    | IRUnaryOp ((IRNeg | IRConj | IRReal | IRImag), x) -> fact x
    | IRUnaryOp (IRMath ("abs" | "floor" | "ceil" | "round" | "trunc" | "sign"), x) when not (isComplexElem (typeOf x)) -> fact x
    | IRUnaryOp (IRMath name, x) when not (isComplexElem (typeOf x)) && (mathBaseName name = "exp" || mathBaseName name = "tanh") ->
        (match fact x with MayBeNan -> MayBeNan | _ -> NotNan)
    | IRBinOp (_, (IRAdd | IRSub), a, b, _) when not (isComplexElem (typeOf e)) ->
        // inf - inf needs two infinities
        (match fact a, fact b with
         | Finite, f | f, Finite -> meet f NotNan
         | _ -> MayBeNan)
    | IRBinOp (_, (IRMul | IRDiv), a, b, _) when nonzeroLiteral b && not (isComplexElem (typeOf e)) -> meet (fact a) NotNan
    | IRBinOp (_, IRMul, a, b, _) when nonzeroLiteral a && not (isComplexElem (typeOf e)) -> meet (fact b) NotNan
    | IRBinOp (_, IRMath2 ("min" | "max"), a, b, _) -> meet (fact a) (fact b)
    | IRIf (_, a, b) -> meet (fact a) (fact b)
    | IRLet (id, v, body) -> factOf p (Map.add id (fact v) env) body
    | _ -> MayBeNan

// ---------------------------------------------------------------------------
// The tests
// ---------------------------------------------------------------------------

/// `x` with a test in front of what uses it; `x` itself where it cannot be a NaN.
let private tested (p: Pass) (env: Map<IRId, Fact>) (owner: Owner) (site: NanSite) (loc: SrcLoc) (x: IRExpr) : IRExpr =
    match factOf p env x with
    | Finite | NotNan -> x
    | MayBeNan ->
        (match site with
         | NanStored _ -> owner.Stores.Value <- owner.Stores.Value + 1
         | NanDecides _ -> owner.Decisions.Value <- owner.Decisions.Value + 1)
        IRUnaryOp (IRNanTest (site, siteSpan loc owner), x)

/// `value` holds no NaN, as a Bool expression over a named value of type `ty`;
/// None where the type has no number to test. A member that is an array was
/// tested where its cells were stored.
let rec private holdsNoNan (p: Pass) (depth: int) (ty: IRType) (value: IRExpr) : IRExpr option =
    let all (parts: (IRType * IRExpr) list) =
        match parts |> List.choose (fun (t, e) -> holdsNoNan p (depth + 1) t e) with
        | [] -> None
        | tests -> Some (tests |> List.reduce (fun a b -> IRBinOp (IRElementwise, IRAnd, a, b, SrcLoc.Nowhere)))
    match stripUnits ty with
    | _ when depth > 16 -> None
    | t when isFloaty t -> Some (IRUnaryOp (IRNot, IRUnaryOp (IRIsNan, value)))
    | IRTTuple ts -> all (ts |> List.mapi (fun i t -> (t, IRTupleProj (value, i, false))))
    | IRTNamed name ->
        (match p.StructFields name, p.SumCases name with
         | Some fields, _ -> all (fields |> List.map (fun (f, t) -> (t, IRFieldAccess (value, f))))
         | None, Some cases ->
             // the payload of the constructor the value has
             let arms =
                 cases |> List.choose (fun (ctor, payload) ->
                     payload |> Option.bind (fun t ->
                         let id = p.Builder.FreshId()
                         holdsNoNan p (depth + 1) t (IRVar (id, t))
                         |> Option.map (fun ok -> { Pattern = IRPatVariant (ctor, hash ctor, Some (IRPatVar id), false); Guard = None; Body = ok })))
             if arms.IsEmpty then None
             else Some (IRMatch (value, arms @ [ { Pattern = IRPatWild; Guard = None; Body = IRLit (IRLitBool true) } ]))
         | None, None -> None)
    | _ -> None

let private checkOf (owner: Owner) (name: string option) (ok: IRExpr) : IRExpr =
    owner.Stores.Value <- owner.Stores.Value + 1
    IRConstraintCheck (ok, "BL8018", nanSiteMessage (NanStored (Option.toList name)), owner.Span)

/// The value a kernel hands to a store, tested: a scalar in place, a tuple or a
/// struct behind a name.
let private testedCell (p: Pass) (env: Map<IRId, Fact>) (owner: Owner) (name: string option) (ty: IRType) (body: IRExpr) : IRExpr =
    /// The test goes to the value itself, past the lets that name its parts.
    // WALKER: spine -- a body's last expression; default = "tested as a whole", which is the rule itself
    let rec last (env: Map<IRId, Fact>) (e: IRExpr) =
        match e with
        | IRLet (id, v, rest) -> IRLet (id, v, last (Map.add id (factOf p env v) env) rest)
        | _ when isFloaty ty -> tested p env owner (NanStored (Option.toList name)) SrcLoc.Nowhere e
        | _ ->
            let id = p.Builder.FreshId()
            match holdsNoNan p 0 ty (IRVar (id, ty)) with
            | None -> e
            | Some ok -> IRLet (id, e, IRLet (p.Builder.FreshId(), checkOf owner name ok, IRVar (id, ty)))
    last env body

/// `e`, an array operation that computes, with a scan of its product behind it.
let private scanned (p: Pass) (owner: Owner) (name: string option) (e: IRExpr) : IRExpr =
    let ty = typeOf e
    let product = p.Builder.FreshId()
    let part (t: IRType) (x: IRExpr) =
        match stripUnits t with
        | ArrayElem at when isFloaty at.ElemType -> Some (IRUnaryOp (IRNot, IRUnaryOp (IRIsNan, x)))
        | _ -> None
    let parts =
        match stripUnits ty with
        | IRTTuple ts -> ts |> List.mapi (fun i t -> part t (IRTupleProj (IRVar (product, ty), i, false))) |> List.choose id
        | t -> Option.toList (part t (IRVar (product, ty)))
    match parts with
    | [] -> e
    | _ ->
        let checks = parts |> List.map (checkOf owner name)
        IRLet (product, e, List.foldBack (fun c rest -> IRLet (p.Builder.FreshId(), c, rest)) checks (IRVar (product, ty)))

/// `scanned`'s value taken apart: the operation, and its checks over the name the
/// caller binds it to. So `let c = gram(a, b)` stays that binding, with the scan a statement behind it.
let private splitScan (v: IRExpr) : (IRExpr * (IRId -> IRExpr list)) option =
    // WALKER: spine -- the check lets `scanned` writes behind its product; default None = "no scan", safe because the value is then bound as it is
    let rec checks (product: IRId) (acc: IRExpr list) (e: IRExpr) =
        match e with
        | IRLet (_, (IRConstraintCheck (_, "BL8018", _, _) as c), rest) -> checks product (c :: acc) rest
        | IRVar (id, _) when id = product && not acc.IsEmpty -> Some (List.rev acc)
        | _ -> None
    match v with
    | IRLet (product, e, rest) ->
        checks product [] rest
        |> Option.map (fun cs ->
            (e, fun id -> cs |> List.map (mapIRExpr (function IRVar (x, t) when x = product -> IRVar (id, t) | n -> n))))
    | _ -> None

/// A map whose cells are folds, stored in plain or packed order: its product is
/// scanned, like gram's, and its kernel stays as written. The scan is nothing beside
/// the folds, and every recognizer of contractions, tiles and row folds sees its shape.
let private foldsPerCell (p: Pass) (info: ApplyInfo) : bool =
    let rec holdsFold (fuel: int) (e: IRExpr) =
        e |> existsIRExpr (function
            | IRReduce _ | IRReduceCompute _ | IRProdSum _ -> true
            | CallOfNamed (f, _, _, _) when fuel > 0 -> (match p.Callables.TryGetValue f with | true, c -> holdsFold (fuel - 1) c.Body | _ -> false)
            | _ -> false)
    (match stripUnits info.OutputType with
     | ArrayElem at -> isFloaty at.ElemType && at.IndexTypes |> List.forall (fun ix -> ix.IxKind = IxKPlain && ix.Symmetry <> SymWreath)
     | _ -> false)
    && (match info.Kernel with
        | IRVar (k, _) -> (match p.Callables.TryGetValue k with | true, c -> holdsFold 4 c.Body | _ -> false)
        | _ -> false)

/// The one-parameter function that hands a cell on, tested: `f <$> c` applies it
/// to the cells of a computation that has no kernel of its own to test.
let private cellTest (p: Pass) (owner: Owner) (name: string option) (elem: IRType) : IRExpr =
    let x = p.Builder.FreshId()
    let prm = { Name = "x"; Type = elem; Index = 0; VarId = x; Stated = [] }
    let c = mkLambdaCallable p.Builder [ prm ] (testedCell p Map.empty owner name elem (IRVar (x, elem))) elem [] false [] [] false false 256 false
    let c = { c with SourceName = anonymousCallableName owner.Computing "lambda" }
    p.NewCallables.Add (c, c.Id)
    p.Callables[c.Id] <- c
    IRVar (c.Id, mkFuncArrow [ elem ] elem)

/// Does this kernel's result hold a number to test?
let private resultTestable (p: Pass) (ty: IRType) = isFloaty ty || (holdsNoNan p 0 ty (IRLit IRLitUnit)).IsSome

/// The text a decision's message names it by.
let private decisionName (op: IRBinOp) = match op with IRMath2 name -> mathBaseName name | _ -> (operatorFunctionName op).Trim ('(', ')')

/// Is `target` a place a NaN is stored in: a cell of an array, or anything of a
/// module-level binding (Some, with its name if it has one)? Only a local scalar,
/// tuple or struct is not (None): what it holds is tested where it is stored or decides.
// WALKER: whitelist -- the targets known to be locals; default Some None = "a store without a name", safe because the value is then tested
let rec private storesInto (p: Pass) (target: IRExpr) : string option option =
    match target with
    | IRIndex (IRVar (id, _), _, _) ->
        Some (p.ModuleNames.TryFind id |> Option.orElse (match p.Builder.LetNames.TryGetValue id with | true, n -> Some n | _ -> None))
    | IRVar (id, _) -> p.ModuleNames.TryFind id |> Option.map Some
    | IRFieldAccess (a, _) | IRTupleProj (a, _, _) -> storesInto p a
    | _ -> Some None

let private nameOf (p: Pass) (id: IRId) : string option =
    match p.ModuleNames.TryFind id with
    | Some n when not (isSynthesizedName n) -> Some n
    | Some _ -> None
    | None -> match p.Builder.LetNames.TryGetValue id with | true, n -> Some n | _ -> None

/// `lambda(p, q) -> if p > q then p else q`, any comparison, either way round.
let private picksAnOperand (p: Pass) (k: IRId) : bool =
    match p.Callables.TryGetValue k with
    | true, { Params = [ a; c ]; Body = IRIf (IRBinOp (_, (IRLt | IRLe | IRGt | IRGe), IRVar (x, _), IRVar (y, _), _), IRVar (s, _), IRVar (t, _)); RetType = ty } ->
        let own = set [ a.VarId; c.VarId ]
        isFloaty ty && set [ x; y ] = own && set [ s; t ] = own
    | _ -> false

/// Does this node compute the cells of the array (or arrays) it gives, in an operation without
/// a kernel of its own? Then its product is scanned. The table has no default on purpose: a new
/// node does not build until somebody has said here which it is, because nothing fails when a
/// product goes unscanned.
let private makesCells (e: IRExpr) : bool =
    match e with
    | IRUnaryOp ((IRCast _ | IRNeg | IRNot | IRConj | IRReal | IRImag), _) -> false
    // `a [*] b`, and whole-array arithmetic that lowering left an operator
    | IRBinOp _ | IRUnaryOp _ | IRFma _ | IRComplex _ -> true
    | IRReduce _ | IRReduceCompute _ | IRProdSum _ | IRGram _ | IRGramApply _ | IRMatmul _ | IRSolve _ | IREigh _ | IRLu _ | IRLuSolve _ -> true
    // (a draw's parameters must be finite, BL8001, and then it is a number)
    | IRRandAt _ -> false
    // a computation: its kernel is tested, or a stage over it, or its legs (their arms in `mark`)
    | IRMethodFor _ | IRObjectFor _ | IRApplyCombinator _ | IRComposeApply _ | IRBind _ | IRParallel _ | IRFusion _ | IRChoice _
    | IRFallback _ | IRArrayProduct _ | IRComposeObj _ | IRComposeMeth _ | IRCompose _ | IRFunctorMap _ | IRPure _ | IRCompute _
    | IRReynolds _ | IRGuard _ | IRSequence _ | IRReplicate _ -> false
    // (`object_for(f)(a, b)`, `a [*] b`: an application of a loop object, whose kernel is tested; its arm)
    | IRAppAt (IRObjectFor _, _, _, _) -> false
    // cells written one by one, each tested in its arm
    | IRArrayLit _ | IRAssignAt _ -> false
    // a call's result was stored, and tested, in the callee
    | IRAppAt _ -> false
    // the value is another expression's, which is visited
    | IRIf _ | IRMatch _ | IRLet _ | IRTuple _ | IRTupleProj _ | IRTupleCons _ | IRTupleDecons _ | IRFieldAccess _ | IRStructLit _ -> false
    // the cells of an operand that is stored, moved, selected or negated: a NaN is not made
    | IRIndex _ | IRCurry _ | IRMask _ | IRFiltered _ | IRIntersect _ | IRUnion _ | IRUnique _ | IRGroupBy _ | IRUngroupGrid _
    | IRUngroupRows _ | IRUngroup _ | IRSort _ | IRZip _ | IRAlign _ | IRStack _ | IRTranspose _ | IRDecompact _ | IRArrayNegate _
    | IRArrayConjugate _ | IRReverse _ | IRShift _ | IRDiag _ | IRJoin _ | IRSubset _ | IRReplayRow _ | IRPolyIndex _ | IRPolyTail _
    | IRUnseededSeed _ | IRNonEmptySeed _ -> false
    // names, literals, shapes, keys, text and statements: no array of floats is computed
    | IRLit _ | IRVar _ | IRParam _ | IRBeginPoolScope _ | IRReleasePools _ | IRContains _ | IRDisplayEmit _ | IRDisplayJson _
    | IRDisplayNum _ | IRDisplayStr _ | IRGroupKeys _ | IRGroupBucket _ | IRSegments _ | IRSegmentsGrid _ | IRGroupSizes _
    | IRRange _ | IRVirtualReverse _ | IRHaloUnhash _ | IRArity _ | IRNth | IRZero _ | IRUninit _ | IRRank _ | IRExtent _
    | IRRaggedLookup _ | IRCompoundMask _ | IRCompoundProject _ | IRSparseKeys _ | IROrbitClass _ | IROpaqueExtent | IRForRange _
    | IRConstraintCheck _ | IRBreakIf _ -> false

/// The bodies already marked, and those being marked now (a function that maps itself over rows).
type private Bodies =
    { Marked: System.Collections.Generic.Dictionary<IRId, IRCallable>
      Marking: System.Collections.Generic.HashSet<IRId>
      OwnerOf: IRCallable -> Owner }

// Places the tests: a store or a decision has an arm of its own, every other node hands its children on (an operand read in place stays unmarked, the rest is stored); a node this pass misreads is tested once too often, never silently passed, and an array operation that computes is scanned by `makesCells`, a table without a default
let rec private mark (p: Pass) (b: Bodies) (owner: Owner) (env: Map<IRId, Fact>) (pos: Position) (e: IRExpr) : IRExpr =
    match pos with
    | Stored name when makesCells e -> scanned p owner name (markNode p b owner env pos e)
    | _ -> markNode p b owner env pos e

and private markNode (p: Pass) (b: Bodies) (owner: Owner) (env: Map<IRId, Fact>) (pos: Position) (e: IRExpr) : IRExpr =
    StackGuard.check "placing the NaN tests" Blade.Ast.noSpan
    let go = mark p b owner env
    let value = go (Stored None)
    let place = match pos with Stored name -> name | InFlight -> None
    match e with
    | IRVar (id, ty) when pos = InFlight && p.RawTwins.ContainsKey id -> IRVar (p.RawTwins[id], ty)
    | IRLit _ | IRVar _ -> e

    // -- maps -----------------------------------------------------------------
    | IRApplyCombinator info ->
        let info = { info with Arrays = info.Arrays |> List.map (go InFlight) }
        (match pos with
         | InFlight -> IRApplyCombinator info
         | Stored name -> storedMap p b owner name info)
    | IRCompute (IRVar _) -> e
    | IRCompute (IRApplyCombinator info) when pos <> InFlight && foldsPerCell p info ->
        scanned p owner place (IRCompute (go InFlight (IRApplyCombinator info)))
    | IRCompute inner -> IRCompute (go pos inner)
    // each cell is a cell of one leg, and is tested there (no lane has a stage over a fallback)
    | IRFallback (a, c) when pos <> InFlight -> IRFallback (go pos a, go pos c)
    | IRChoice (a, c) when pos <> InFlight && isArrayType (typeOf e) -> IRChoice (go pos a, go pos c)
    // `a [*] b` and `a * s` over a stored array: a loop object applied where it stands
    | IRAppAt (IRObjectFor o, args, ty, loc) ->
        let args = args |> List.map (function IRTuple es -> IRTuple (es |> List.map (go InFlight)) | a -> go InFlight a)
        let whole kernel = IRAppAt (IRObjectFor { o with Kernel = kernel }, args, ty, loc)
        (match pos with
         | InFlight -> whole o.Kernel
         | Stored name ->
             let cellTy = match stripUnits ty with ArrayElem at -> at.ElemType | t -> t
             match storedKernel p b owner name cellTy o.Kernel with
             | Some kernel -> whole kernel
             | None -> scanned p owner name (whole o.Kernel))
    // each member (of a replicate, the body) is a cell, or a computation of its own. Not a stage over
    // the whole: the C++ lane drops one over a sequence
    | IRReplicate (count, body) when pos <> InFlight -> IRReplicate (value count, cellOrWhole p b owner env pos body)
    | IRSequence members when pos <> InFlight -> IRSequence (members |> List.map (cellOrWhole p b owner env pos))
    // computations without a kernel of their own to test
    | IRComposeApply _ | IRFunctorMap _ | IRComposeMeth _ | IRBind _
        when pos <> InFlight && (match stripUnits (typeOf e) with ArrayElem at -> resultTestable p at.ElemType | _ -> false) ->
        let elem = match stripUnits (typeOf e) with ArrayElem at -> at.ElemType | t -> t
        IRFunctorMap (cellTest p owner place elem, go InFlight e)

    // -- folds and array operations -------------------------------------------
    // A fold that picks one of its two operands compares every cell: the cell is
    // tested as the map makes it, and the kernel stays the maximum it was written as.
    | IRReduceCompute (IRApplyCombinator info, IRVar (k, kty), init)
        when picksAnOperand p k && factOf p env init <> MayBeNan
             && (match info.Kernel with IRVar (m, _) -> p.Callables.ContainsKey m | _ -> false)
             && not (p.CleanParams.Contains p.Callables[k].Params[1].VarId) ->
        let info = { info with Arrays = info.Arrays |> List.map (go InFlight) }
        (match info.Kernel with
         | IRVar (m, mty) ->
             (match markedCallable p b m with
              | Some c when isFloaty c.RetType ->
                  let what = match p.Callables[k].Body with IRIf (IRBinOp (_, op, _, _, _), _, _) -> decisionName op | _ -> "a fold"
                  let copy (origin: IRId) (c: IRCallable) (body: IRExpr) =
                      let id = p.Builder.FreshId()
                      let c' = { c with Id = id; Name = $"{c.Name}__nan{id}"; Body = body }
                      p.NewCallables.Add (c', origin); p.Callables[id] <- c'; b.Marked[id] <- c'
                      id
                  let cells = tested p Map.empty owner (NanDecides (what, owner.Computing)) SrcLoc.Nowhere c.Body
                  let kernel = IRVar (copy m c cells, mty)
                  let loop = match info.Loop with IRObjectFor o -> IRObjectFor { o with Kernel = kernel } | other -> other
                  let pick = p.Callables[k]
                  IRReduceCompute (IRApplyCombinator { info with Kernel = kernel; Loop = loop }, IRVar (copy k pick pick.Body, kty), init)
              | _ -> IRReduceCompute (IRApplyCombinator info, IRVar (k, kty), init))
         | _ -> IRReduceCompute (IRApplyCombinator info, IRVar (k, kty), init))
    | IRSort (a, key) -> IRSort (value a, sortKey p b owner (value key))
    | IRContains (a, x) -> IRContains (value a, tested p env owner (NanDecides ("contains", owner.Computing)) SrcLoc.Nowhere (value x))

    // -- cells and assignments ------------------------------------------------
    | IRArrayLit (cells, ty) ->
        IRArrayLit (cells |> List.map (fun c ->
            let c' = go (Stored place) c
            let cty = typeOf c
            if isArrayType cty then c' else testedCell p env owner place cty c'), ty)
    | IRAssignAt (target, v, loc) ->
        // (the place is not read, the subscripts on the way to it are: `c(i).x = v`)
        let rec place' (t: IRExpr) =
            match t with
            | IRVar _ -> t
            | IRIndex (a, idxs, ident) -> IRIndex (place' a, idxs |> List.map value, ident)
            | IRFieldAccess (a, f) -> IRFieldAccess (place' a, f)
            | IRTupleProj (a, i, flat) -> IRTupleProj (place' a, i, flat)
            | ExprShape (children, rebuild) -> rebuild (children |> List.map value)
        let target' = place' target
        let vty = typeOf v
        (match storesInto p target with
         | Some name when not (isArrayType vty) -> IRAssignAt (target', testedCell p env owner name vty (go (Stored name) v), loc)
         | Some name -> IRAssignAt (target', go (Stored name) v, loc)
         | None -> IRAssignAt (target', value v, loc))
    | IRDisplayNum x -> IRDisplayNum (tested p env owner (NanStored [ "JSON text" ]) SrcLoc.Nowhere (value x))

    // -- operators ------------------------------------------------------------
    | IRBinOp (mode, op, l, r, loc) ->
        // (`a [*] b [*] c`: the inner product is read in place, unless the operator decides)
        let operand (x: IRExpr) =
            match x with
            | IRBinOp (IROuter, _, _, _, _) when binaryFate op l r <> Decides -> go InFlight x
            | _ -> value x
        let l', r' = operand l, operand r
        (match binaryFate op l r with
         | Decides when not (isArrayType (typeOf l)) && not (isArrayType (typeOf r)) ->
             let test = tested p env owner (NanDecides (decisionName op, owner.Computing)) loc
             IRBinOp (mode, op, test l', test r', loc)
         | Decides | Carries | Stops -> IRBinOp (mode, op, l', r', loc))
    | IRUnaryOp (op, x) ->
        let x' = value x
        (match unaryFate op x with
         | Decides when not (isArrayType (typeOf x)) ->
             IRUnaryOp (op, tested p env owner (NanDecides (mathBaseName (unaryFunctionName op), owner.Computing)) SrcLoc.Nowhere x')
         | Decides | Carries | Stops -> IRUnaryOp (op, x'))
    | IRMatch (scrut, cases) ->
        let comparesFloat =
            let rec holds pat =
                match pat with
                | IRPatLit (IRLitFloat _ | IRLitFloat32 _) -> true
                | IRPatTuple ps -> ps |> List.exists holds
                | IRPatCons (a, c) -> holds a || holds c
                | IRPatVariant (_, _, Some q, _) -> holds q
                | IRPatStruct (_, fs) -> fs |> List.exists (snd >> holds)
                | IRPatVariant (_, _, None, _) | IRPatLit _ | IRPatWild | IRPatVar _ -> false
            cases |> List.exists (fun c -> holds c.Pattern)
        let scrut' = value scrut
        let scrut' =
            if not comparesFloat then scrut'
            elif isFloaty (typeOf scrut) then tested p env owner (NanDecides ("match", owner.Computing)) SrcLoc.Nowhere scrut'
            else
                let ty = typeOf scrut
                let id = p.Builder.FreshId()
                match holdsNoNan p 0 ty (IRVar (id, ty)) with
                | None -> scrut'
                | Some ok ->
                    owner.Decisions.Value <- owner.Decisions.Value + 1
                    let check = IRConstraintCheck (ok, "BL8018", nanSiteMessage (NanDecides ("match", owner.Computing)), owner.Span)
                    IRLet (id, scrut', IRLet (p.Builder.FreshId(), check, IRVar (id, ty)))
        IRMatch (scrut', cases |> List.map (fun c -> { c with Guard = c.Guard |> Option.map value; Body = go pos c.Body }))

    // -- names ----------------------------------------------------------------
    | IRLet (id, v, body) when p.Waiting.Contains id ->
        let forced = p.Forced.Contains id
        let marked = go (if forced then Stored (nameOf p id) else InFlight) v
        let body' = mark p b owner env pos body
        (match p.RawTwins.TryFind id with
         | Some twin -> IRLet (id, marked, IRLet (twin, go InFlight v, body'))
         | None -> IRLet (id, marked, body'))
    | IRLet (id, v, body) ->
        let v' = go (Stored (nameOf p id)) v
        let body' = mark p b owner (Map.add id (factOf p env v') env) pos body
        (match splitScan v' with
         | Some (operation, checks) ->
             IRLet (id, operation, List.foldBack (fun c rest -> IRLet (p.Builder.FreshId(), c, rest)) (checks id) body')
         | None -> IRLet (id, v', body'))
    | IRForRange (id, lo, hi, body) -> IRForRange (id, value lo, value hi, value body)

    // -- the arms and wrappers whose value is the node's own --------------------
    | IRIf (c, a, d) -> IRIf (value c, go pos a, go pos d)
    | IRGuard (c, body) -> IRGuard (value c, go pos body)
    | IRPure x -> IRPure (go pos x)
    | IRParallel (a, c, depth) -> IRParallel (go pos a, go pos c, depth)
    | IRFusion (a, c) -> IRFusion (go pos a, go pos c)
    | IRTuple es -> IRTuple (es |> List.map (go pos))
    | ExprShape (children, rebuild) ->
        rebuild (children |> List.mapi (fun i c -> go (if readsInPlace (pos = InFlight) e i then InFlight else Stored None) c))

/// A member of a sequence: an array or a waiting map stores its own cells, anything else is one cell.
and private cellOrWhole (p: Pass) (b: Bodies) (owner: Owner) (env: Map<IRId, Fact>) (pos: Position) (e: IRExpr) : IRExpr =
    let ty = typeOf e
    let e' = mark p b owner env pos e
    if isArrayType ty || waits p.Waiting e then e'
    else testedCell p env owner (match pos with Stored name -> name | InFlight -> None) ty e'

/// A map whose cells are stored under `name`: its kernel's result is tested, in
/// a copy of the kernel that is this map's own.
and private storedMap (p: Pass) (b: Bodies) (owner: Owner) (name: string option) (info: ApplyInfo) : IRExpr =
    let cellTy =
        match stripUnits info.OutputType with
        | ArrayElem at -> at.ElemType
        | t -> t
    match storedKernel p b owner name cellTy info.Kernel with
    | Some kernel when obj.ReferenceEquals (kernel, info.Kernel) -> IRApplyCombinator info
    | Some kernel ->
        let loop = match info.Loop with IRObjectFor o -> IRObjectFor { o with Kernel = kernel } | other -> other
        IRApplyCombinator { info with Kernel = kernel; Loop = loop }
    | None -> IRFunctorMap (cellTest p owner name cellTy, IRApplyCombinator info)

/// The kernel that hands on tested cells: a copy with the test, or `kernel` itself where there is nothing
/// to test or its own body stores its rows. None: it cannot be read, and the cells are tested outside.
// WALKER: evaluator -- the kernels with a readable body; default None = "not read", safe because every caller then tests the cells behind the kernel
and private storedKernel (p: Pass) (b: Bodies) (owner: Owner) (name: string option) (cellTy: IRType) (kernel: IRExpr) : IRExpr option =
    if not (resultTestable p cellTy) then Some kernel
    else
    match kernel with
    | IRVar (k, fty) when p.Callables.ContainsKey k ->
        (match markedCallable p b k with
         | Some c when not (isArrayType c.RetType) ->
             let id = p.Builder.FreshId()
             let before = owner.Stores.Value
             let body = testedCell p Map.empty owner name c.RetType c.Body
             if owner.Stores.Value = before then Some kernel
             else
                 let copy = { c with Id = id; Name = $"{c.Name}__nan{id}"; Body = body }
                 p.NewCallables.Add (copy, k)
                 p.Callables[id] <- copy
                 b.Marked[id] <- copy
                 Some (IRVar (id, fty))
         | Some _ -> Some kernel
         | None -> None)
    // (`reynolds`: the sum over the permutations is the cell, not one of its terms)
    | _ -> None

/// The callable with the tests of its own body; None for one of another module
/// or one that is being marked right now.
and private markedCallable (p: Pass) (b: Bodies) (id: IRId) : IRCallable option =
    match b.Marked.TryGetValue id with
    | true, c -> Some c
    | _ when b.Marking.Contains id -> None
    | _ ->
        match p.Callables.TryGetValue id with
        | true, c ->
            b.Marking.Add id |> ignore
            let c' = { c with Body = mark p b (b.OwnerOf c) Map.empty (Stored None) c.Body }
            b.Marking.Remove id |> ignore
            b.Marked[id] <- c'
            Some c'
        | _ -> None

/// A sort key that may be a NaN orders the cells: tested, in a copy of the key's function. A key
/// chosen by `if` or `match` is tested in each arm; a key that is no function of this module (a
/// parameter, a name of another module) is called by a function made here, which tests what it gives.
// WALKER: evaluator -- the function a key is; default = "called and tested here", safe because no key is then left out
and private sortKey (p: Pass) (b: Bodies) (owner: Owner) (key: IRExpr) : IRExpr =
    let test (body: IRExpr) = tested p Map.empty owner (NanDecides (nanSortKey, owner.Computing)) SrcLoc.Nowhere body
    let known =
        match key with
        | IRVar (k, _) -> markedCallable p b k
        | _ -> None
    match key, known with
    | IRVar (k, fty), Some c ->
        let body = if isFloaty c.RetType then test c.Body else c.Body
        if obj.ReferenceEquals (body, c.Body) then key
        else
            let id = p.Builder.FreshId()
            let copy = { c with Id = id; Name = $"{c.Name}__nan{id}"; Body = body }
            p.NewCallables.Add (copy, k)
            p.Callables[id] <- copy
            b.Marked[id] <- copy
            IRVar (id, fty)
    | IRVar (id, _), None when p.FunctionLets.ContainsKey id -> sortKey p b owner p.FunctionLets[id]
    | IRIf (c, x, y), _ -> IRIf (c, sortKey p b owner x, sortKey p b owner y)
    | IRMatch (scrut, cases), _ -> IRMatch (scrut, cases |> List.map (fun c -> { c with Body = sortKey p b owner c.Body }))
    | IRLet (id, v, body), _ -> IRLet (id, v, sortKey p b owner body)
    | _ ->
        match stripUnits (typeOf key) with
        | FuncElem ([ cell ], ret) ->
            if not (isFloaty ret) then key
            else
                let x = p.Builder.FreshId()
                let prm = { Name = "x"; Type = cell; Index = 0; VarId = x; Stated = [] }
                let captures = System.Collections.Generic.Dictionary<IRId, CaptureInfo>()
                key |> iterIRExpr (function
                    | IRVar (id, ty) when p.Locals.ContainsKey id ->
                        captures[id] <- { Id = id; Name = p.Locals[id]; Type = ty; IsMutable = p.Assigned.Contains id }
                    | _ -> ())
                let body = test (IRApp (key, [ IRVar (x, cell) ], ret))
                let c = mkLambdaCallable p.Builder [ prm ] body ret (List.ofSeq captures.Values) false [] [] false false 256 false
                let c = { c with SourceName = anonymousCallableName owner.Computing "lambda" }
                p.NewCallables.Add (c, c.Id)
                p.Callables[c.Id] <- c
                b.Marked[c.Id] <- c
                IRVar (c.Id, mkFuncArrow [ cell ] ret)
        | _ -> Blade.Failure.internalError "the NaN rule" "a sort key that is no function of one cell"

// ---------------------------------------------------------------------------
// The parameters every use gives a clean value
// ---------------------------------------------------------------------------

/// Fills `p.CleanParams`: the parameter of a kernel whose every map hands it the
/// cells of a stored array, and both parameters of a fold's kernel over one that
/// makes no NaN out of clean values. Any other mention of the callable (a call, a
/// value) leaves its parameters unproved. `foreign` are the ids other modules name.
let private noteCleanParams (p: Pass) (modul: IRModule) (foreign: Set<IRId>) (roots: IRExpr list) : unit =
    let unproved = System.Collections.Generic.HashSet<IRId>(foreign)
    let clean = System.Collections.Generic.Dictionary<struct (IRId * int), bool>()
    let folds = ResizeArray<IRId>()
    let note (k: IRId) (i: int) (ok: bool) =
        match clean.TryGetValue (struct (k, i)) with
        | true, was -> clean[struct (k, i)] <- was && ok
        | _ -> clean[struct (k, i)] <- ok
    let rec scan (e: IRExpr) =
        StackGuard.check "uses of a kernel" Blade.Ast.noSpan
        match e with
        | IRApplyCombinator ({ Kernel = IRVar (k, _) } as info) when p.Callables.ContainsKey k ->
            let c = p.Callables[k]
            if c.Params.Length <> info.Arrays.Length then unproved.Add k |> ignore
            else info.Arrays |> List.iteri (fun i a -> note k i (cleanOperand p a <> MayBeNan))
            info.Arrays |> List.iter scan
        | IRReduce (a, IRVar (k, _), init) when p.Callables.ContainsKey k && p.Callables[k].Params.Length = 2 ->
            let seeded = init |> Option.forall (fun s -> factOf p Map.empty s <> MayBeNan)
            folds.Add k
            note k 0 (seeded && cleanOperand p a <> MayBeNan)
            note k 1 (cleanOperand p a <> MayBeNan)
            scan a
            Option.iter scan init
        | IRVar (id, _) -> if p.Callables.ContainsKey id then unproved.Add id |> ignore
        | ExprShape (children, _) -> children |> List.iter scan
    roots |> List.iter scan
    let foldSet = System.Collections.Generic.HashSet<IRId>(folds)
    for f in modul.Functions do
        if not (unproved.Contains f.Id) then
            let isClean i = match clean.TryGetValue (struct (f.Id, i)) with | true, ok -> ok | _ -> false
            if foldSet.Contains f.Id then
                if isClean 0 && isClean 1 then
                    // clean in, clean out: then the accumulator stays clean
                    for q in f.Params do p.CleanParams.Add q.VarId |> ignore
                    if factOf p Map.empty f.Body = MayBeNan then p.CleanParams.Remove f.Params[0].VarId |> ignore
            else
                f.Params |> List.iteri (fun i q -> if isClean i then p.CleanParams.Add q.VarId |> ignore)

// ---------------------------------------------------------------------------
// The module
// ---------------------------------------------------------------------------

/// The operands a binding's side tables evaluate (random keys, masks, sparse values).
let private mapSideTables (f: IRExpr -> IRExpr) (modul: IRModule) : IRModule =
    { modul with
        RandomInits = modul.RandomInits |> Map.map (fun _ s ->
            match s with
            | FillModulus e -> FillModulus (f e)
            | RandGen (kind, key, pars, weights, address) ->
                RandGen (kind, f key, List.map f pars, weights |> Option.map (fun (w, n) -> (f w, n)), address |> Option.map (fun (a, o) -> (f a, f o))))
        CompoundInits = modul.CompoundInits |> Map.map (fun _ (d, m) -> (f d, f m))
        SparseInits = modul.SparseInits |> Map.map (fun _ v -> f v) }

/// The waiting maps of a module, what forces them, and the clean parameters: what
/// both passes below read. Also the bindings that are second names of waiting maps.
let private survey (builder: IRBuilder) (foreignRefs: Set<IRId>) (moduleNames: Map<IRId, string>) (idFloor: IRId)
                   (typeDefs: IRTypeDef list) (modul: IRModule) : Pass =
    let structs = typeDefs |> List.choose (function IRTDStruct (n, fs) -> Some (n, fs) | _ -> None) |> Map.ofList
    let sums = typeDefs |> List.choose (function IRTDVariant (n, vs) -> Some (n, vs) | _ -> None) |> Map.ofList
    let sideOperands =
        let acc = ResizeArray<IRExpr>()
        mapSideTables (fun e -> acc.Add e; e) modul |> ignore
        List.ofSeq acc
    let roots = (modul.Bindings |> List.map _.Value) @ (modul.Functions |> List.map _.Body) @ sideOperands
    // the names that hold a waiting map: the bindings, in order, and the lets
    let waiting =
        let atModule = modul.Bindings |> List.fold (fun acc b -> if waits acc b.Value then Set.add b.Id acc else acc) Set.empty
        let found = System.Collections.Generic.HashSet<IRId>(atModule)
        let rec lets (e: IRExpr) =
            match e with
            | IRLet (id, v, body) ->
                lets v
                if waits (Set.ofSeq found) v && isArrayType (typeOf v) then found.Add id |> ignore
                lets body
            | ExprShape (children, _) -> children |> List.iter lets
        roots |> List.iter lets
        Set.ofSeq found
    let aliases = System.Collections.Generic.Dictionary<IRId, IRId>()
    for b in modul.Bindings do match b.Value with IRVar (g, _) when waiting.Contains g -> aliases[b.Id] <- g | _ -> ()
    let forced =
        let seen = System.Collections.Generic.HashSet<IRId>()
        let rec note (id: IRId) = if seen.Add id then match aliases.TryGetValue id with | true, g -> note g | _ -> ()
        for b in modul.Bindings do forcedNames waiting note (waiting.Contains b.Id) b.Value
        for f in modul.Functions do forcedNames waiting note false f.Body
        sideOperands |> List.iter (forcedNames waiting note false)
        waiting |> Set.iter (fun id -> if foreignRefs.Contains id then note id)
        Set.ofSeq seen
    // read in place as well as forced: the readers in place take an unmarked twin
    let readInPlace =
        let seen = System.Collections.Generic.HashSet<IRId>()
        let rec scan (flight: bool) (e: IRExpr) =
            match e with
            | IRVar (id, _) -> if flight && forced.Contains id then seen.Add id |> ignore
            | IRLet (id, v, body) -> scan (waiting.Contains id) v; scan flight body
            | IRApplyCombinator info -> info.Arrays |> List.iter (scan true)
            | ExprShape (children, _) -> children |> List.iteri (fun i c -> scan (readsInPlace flight e i) c)
        for b in modul.Bindings do scan (waiting.Contains b.Id && not (aliases.ContainsKey b.Id)) b.Value
        for f in modul.Functions do scan false f.Body
        sideOperands |> List.iter (scan false)
        Set.ofSeq seen
    let callables = System.Collections.Generic.Dictionary<IRId, IRCallable>()
    for f in modul.Functions do callables[f.Id] <- f
    let assigned =
        let found = System.Collections.Generic.HashSet<IRId>()
        roots |> List.iter (iterIRExpr (function IRAssignAt (IRVar (id, _), _, _) -> found.Add id |> ignore | _ -> ()))
        Set.ofSeq found
    let locals = System.Collections.Generic.Dictionary<IRId, string>()
    let functionLets = System.Collections.Generic.Dictionary<IRId, IRExpr>()
    for f in modul.Functions do
        for q in f.Params do locals[q.VarId] <- q.Name
        for c in f.Captures do locals[c.Id] <- c.Name
    roots |> List.iter (iterIRExpr (function
        | IRLet (id, v, _) ->
            locals[id] <- (match builder.LetNames.TryGetValue id with | true, n -> n | _ -> $"local{id}")
            (match v with
             | IRVar (k, _) when callables.ContainsKey k && not (assigned.Contains id) -> functionLets[id] <- v
             | _ -> ())
        | _ -> ()))
    for b in modul.Bindings do locals.Remove b.Id |> ignore
    let p =
        { Builder = builder; Callables = callables; NewCallables = ResizeArray(); ModuleNames = moduleNames
          Locals = locals; FunctionLets = functionLets
          Waiting = waiting; Forced = forced
          Assigned = assigned
          RawTwins = readInPlace |> Seq.map (fun id -> (id, builder.FreshId())) |> Map.ofSeq
          CleanParams = System.Collections.Generic.HashSet<IRId>()
          IdFloor = idFloor; StructFields = structs.TryFind; SumCases = sums.TryFind }
    noteCleanParams p modul foreignRefs roots
    p

/// Write the tests into one module (BLADE_NAN_POISON on; the caller asks).
/// `foreignRefs`, `moduleNames`, `typeDefs`: the ids the other modules name, every
/// module's top-level names, every type declaration.
let markModule (builder: IRBuilder) (foreignRefs: Set<IRId>) (moduleNames: Map<IRId, string>)
               (typeDefs: IRTypeDef list) (modul: IRModule) : IRModule =
    let p = survey builder foreignRefs moduleNames System.Int32.MaxValue typeDefs modul
    let owners = System.Collections.Generic.Dictionary<string, Owner>()
    let ownerNamed (name: string) (span: Blade.Ast.Span) =
        match owners.TryGetValue name with
        | true, o -> o
        | _ ->
            let o = { Computing = (if isSynthesizedName name then None else Some name); Span = span; Stores = ref 0; Decisions = ref 0 }
            owners[name] <- o
            o
    let bodies =
        { Marked = System.Collections.Generic.Dictionary(); Marking = System.Collections.Generic.HashSet()
          OwnerOf = fun c ->
            // a lambda's tests are its declaration's: `lambda in y`
            let scope = if isAnonymousCallable c then (match c.SourceName.IndexOf " in " with -1 -> c.Name | i -> c.SourceName.Substring (i + 4)) else c.SourceName
            ownerNamed scope (guardSpanOf (if isAnonymousCallable c then scope else c.Name) scope) }
    let functions = modul.Functions |> List.map (fun f -> (markedCallable p bodies f.Id).Value)
    let checksBehind = ResizeArray<IRId * IRId>()
    let bindings =
        modul.Bindings |> List.collect (fun b ->
            let owner = ownerNamed b.Name (declSpanOf b.Name)
            let shown = storeName b.Name
            if p.Waiting.Contains b.Id then
                let marked = { b with Value = mark p bodies owner Map.empty (if p.Forced.Contains b.Id then Stored shown else InFlight) b.Value }
                match p.RawTwins.TryFind b.Id with
                | None -> [ marked ]
                | Some twin ->
                    checksBehind.Add (twin, b.Id)
                    [ { b with Id = twin; Name = $"__nan_raw_{b.Name}"; Value = mark p bodies owner Map.empty InFlight b.Value }; marked ]
            else
                let value = mark p bodies owner Map.empty (Stored shown) b.Value
                let settled = isFloaty b.Type && factOf p Map.empty value <> MayBeNan
                let checkBinding (check: IRExpr) =
                    let id = builder.FreshId()
                    checksBehind.Add (id, b.Id)
                    { Id = id; Name = $"__nan_check_{id}"; Type = IRTUnit; Value = check; IsConst = false; IsMutable = false }
                match splitScan value with
                | Some (operation, checks) -> { b with Value = operation } :: (checks b.Id |> List.map checkBinding)
                | None ->
                match (if settled || (stripUnits b.Type).IsIRTUnit then None else holdsNoNan p 0 b.Type (IRVar (b.Id, b.Type))) with
                | None -> [ { b with Value = value } ]
                | Some ok -> [ { b with Value = value }; checkBinding (checkOf owner shown ok) ])
    let modul = mapSideTables (mark p bodies (ownerNamed "__side" Blade.Ast.noSpan) Map.empty (Stored None)) modul
    // each copy stands right behind the kernel it copies
    let copies = p.NewCallables |> Seq.groupBy snd |> Seq.map (fun (k, cs) -> (k, cs |> Seq.map fst |> List.ofSeq)) |> Map.ofSeq
    let rec placed (f: IRCallable) : IRCallable list =
        f :: (copies.TryFind f.Id |> Option.defaultValue [] |> List.filter (fun c -> c.Id <> f.Id) |> List.collect placed)
    let functions = functions |> List.collect placed
    let stages = p.NewCallables |> Seq.filter (fun (c, k) -> c.Id = k) |> Seq.map fst |> List.ofSeq
    if Blade.Effects.Decisions.active () then
        for kv in owners do
            let o = kv.Value
            if o.Stores.Value + o.Decisions.Value > 0 then
                Blade.Effects.Decisions.record
                    { Rule = "nan-poison"; Version = 1; Span = o.Span; Subject = (o.Computing |> Option.defaultValue kv.Key)
                      Outcome = Blade.Effects.Applied
                      Evidence = [ $"{o.Stores.Value} stores and {o.Decisions.Value} decisions tested for a NaN (BL8018)" ] }
    { modul with
        Functions = functions @ (stages |> List.collect placed)
        Bindings = bindings
        MutableArrayLets = modul.MutableArrayLets
        DerivedFuncOrigins =
            let withCopies = p.NewCallables |> Seq.fold (fun m (c, k) -> if c.Id = k then m else Map.add c.Id (Map.tryFind k m |> Option.defaultValue k) m) modul.DerivedFuncOrigins
            checksBehind |> Seq.fold (fun m (id, origin) -> Map.add id (Map.tryFind origin m |> Option.defaultValue origin) m) withCopies }

// ---------------------------------------------------------------------------
// The tests nobody needs (BLADE_NAN_PROVE)
// ---------------------------------------------------------------------------
//
// The optimizer fuses maps, so a cell that was stored and tested on its own may now
// be an operand of the next one. Its test is redundant where the later test sees every
// NaN it would have seen: the value reaches it through arithmetic that carries a NaN,
// on every path. The later test then names both stores. (One thing changes: which of
// the two statements a stop names. Nothing observable stands between them, or no pass
// would have fused them.) A test of a value that cannot be a NaN goes too.

/// Is the value of `e` a NaN, or does the program stop, whenever the variable `id` holds one?
// WALKER: whitelist -- arithmetic that carries a NaN; default false = "may lose it", safe because the test of the variable is then kept
let rec private handsNanOn (id: IRId) (e: IRExpr) : bool =
    StackGuard.check "does a NaN reach the later test" Blade.Ast.noSpan
    match e with
    | IRVar (v, _) -> v = id
    | NanTested (_, x) -> handsNanOn id x
    | IRUnaryOp ((IRReal | IRImag), _) -> false
    | IRUnaryOp (op, x) -> isFloaty (typeOf e) && unaryFate op x = Carries && handsNanOn id x
    | IRBinOp (_, op, a, b, _) -> isFloaty (typeOf e) && binaryFate op a b = Carries && (handsNanOn id a || handsNanOn id b)
    | IRFma (a, b, c) -> handsNanOn id a || handsNanOn id b || handsNanOn id c
    | IRComplex (a, b) -> handsNanOn id a || handsNanOn id b
    | IRIf (_, a, b) -> handsNanOn id a && handsNanOn id b
    | IRLet (x, v, body) -> handsNanOn id body || (handsNanOn id v && handsNanOn x body)
    | _ -> false

/// Does every NaN that a test in `e` would stop at reach the value of `e`? Then the
/// value answers for all of them. False where a test stands under a decision.
// (any other shape: only if no test is inside)
let rec testsReachValue (e: IRExpr) : bool =
    StackGuard.check "do the NaN tests reach the value" Blade.Ast.noSpan
    let none (x: IRExpr) = not (existsIRExpr (function NanTested _ -> true | _ -> false) x)
    match e with
    | NanTested (_, x) -> testsReachValue x
    | IRUnaryOp ((IRReal | IRImag), x) -> none x
    | IRUnaryOp (op, x) when unaryFate op x = Carries -> testsReachValue x
    | IRBinOp (_, op, a, b, _) when binaryFate op a b = Carries -> testsReachValue a && testsReachValue b
    | IRIf (c, a, b) -> none c && testsReachValue a && testsReachValue b
    | IRLet (x, v, body) -> testsReachValue body && (none v || (testsReachValue v && handsNanOn x body))
    | _ -> none e

/// Is a NaN in either operand of this fold's kernel a NaN in its result, always?
let foldCarriesNan (kernel: IRCallable) : bool =
    match kernel.Params with
    | [ a; c ] -> handsNanOn a.VarId kernel.Body && handsNanOn c.VarId kernel.Body
    | _ -> false

/// Is every use of `id` in `e` an operand of carrying arithmetic? A cast, a subscript or a
/// comparison of it would use a NaN before the later test saw it.
// (any other shape: only if it does not mention the name)
let rec private onlyCarried (id: IRId) (e: IRExpr) : bool =
    StackGuard.check "is a value only carried to the later test" Blade.Ast.noSpan
    let absent (x: IRExpr) = not (existsIRExpr (function IRVar (v, _) -> v = id | _ -> false) x)
    let go = onlyCarried id
    match e with
    | IRVar _ -> true
    | NanTested (_, x) -> go x
    | IRUnaryOp ((IRReal | IRImag), x) -> absent x
    | IRUnaryOp (op, x) when unaryFate op x = Carries -> go x
    | IRBinOp (_, op, a, b, _) when binaryFate op a b = Carries -> go a && go b
    | IRFma (a, b, c) -> go a && go b && go c
    | IRComplex (a, b) -> go a && go b
    | IRIf (c, a, b) -> absent c && go a && go b
    | IRLet (x, v, body) -> go body && (absent v || (go v && onlyCarried x body))
    | _ -> absent e

/// The test of a store that the value of `e` passes through last, given other names by `names`.
// WALKER: spine -- the last expression behind lets; default None = "no such test", safe because the earlier test is then kept
let rec private storedLast (names: string list -> string list) (e: IRExpr) : IRExpr option =
    match e with
    | IRLet (x, v, body) -> storedLast names body |> Option.map (fun b -> IRLet (x, v, b))
    | NanTested (IRNanTest (NanStored mine, loc), x) -> Some (nanRetest (IRNanTest (NanStored (names mine), loc)) x)
    | _ -> None

type private Dropped = { Covered: int ref; Proved: int ref }

/// `e` without its redundant tests. `under`: a later test sees every NaN of this
/// value; the names of the stores it then stands for go into it.
// Drops a test only on a path of carrying arithmetic below another test, or by a fact; every other child is visited as uncovered, so its tests stay
let rec private withoutRedundant (p: Pass) (d: Dropped) (env: Map<IRId, Fact>) (under: ResizeArray<string> option) (e: IRExpr) : IRExpr =
    StackGuard.check "dropping redundant NaN tests" Blade.Ast.noSpan
    let go = withoutRedundant p d env
    match e with
    | NanTested (test, x) ->
        (match under, test with
         | Some names, IRNanTest (NanStored mine, _) ->
             d.Covered.Value <- d.Covered.Value + 1
             for n in mine do if not (names.Contains n) then names.Add n
             go under x
         | _ when factOf p env (withoutNanTests x) <> MayBeNan ->
             d.Proved.Value <- d.Proved.Value + 1
             go None x
         | _, IRNanTest (NanStored mine, loc) ->
             let covered = ResizeArray<string>()
             let x' = go (Some covered) x
             nanRetest (IRNanTest (NanStored (List.ofSeq covered @ mine |> List.distinct), loc)) x'
         // a decision names what it decides: the stores below it keep their own tests
         | _ -> nanRetest test (go None x))
    | IRUnaryOp ((IRReal | IRImag) as op, x) -> IRUnaryOp (op, go None x)
    | IRUnaryOp (op, x) -> IRUnaryOp (op, go (if unaryFate op x = Carries then under else None) x)
    | IRBinOp (mode, op, a, b, loc) ->
        let sub = if binaryFate op a b = Carries then under else None
        IRBinOp (mode, op, go sub a, go sub b, loc)
    | IRFma (a, b, c) -> IRFma (go under a, go under b, go under c)
    | IRComplex (a, b) -> IRComplex (go under a, go under b)
    | IRIf (c, a, b) -> IRIf (go None c, go under a, go under b)
    | IRLet (id, v, body) ->
        let carried = handsNanOn id body && onlyCarried id body
        let rest v' under = withoutRedundant p d (Map.add id (factOf p env v') env) under body
        if carried && under.IsNone && (storedLast (fun ns -> ns) body).IsSome then
            // `let u = test(x) in test(u - u * 2)`: a spliced map, whose own test the host's covers
            let covered = ResizeArray<string>()
            let v' = go (Some covered) v
            let body' = rest v' None
            IRLet (id, v', storedLast (fun mine -> List.ofSeq covered @ mine |> List.distinct) body' |> Option.defaultValue body')
        else
            let v' = go (if carried then under else None) v
            IRLet (id, v', rest v' under)
    | ExprShape ([], _) -> e
    | ExprShape (children, rebuild) -> rebuild (children |> List.map (go None))

/// Drop the redundant tests of one optimized module. `idFloor`: the first id the
/// optimizer could have minted, so an array it made is not taken for a tested one.
let dropRedundant (builder: IRBuilder) (foreignRefs: Set<IRId>) (moduleNames: Map<IRId, string>) (idFloor: IRId)
                  (typeDefs: IRTypeDef list) (modul: IRModule) : IRModule =
    if not (Blade.OptimizeGates.nanProveEnabled ()) then modul else
    let p = survey builder foreignRefs moduleNames idFloor typeDefs modul
    let d = { Covered = ref 0; Proved = ref 0 }
    // `let s = reduce(<map>, (+))` with s tested behind it: the fold carries every NaN
    // of the map's cells into s
    let uses = System.Collections.Generic.Dictionary<IRId, int>()
    let rec count (e: IRExpr) =
        match e with
        | IRApplyCombinator info -> count info.Kernel; info.Arrays |> List.iter count
        | IRVar (id, _) -> uses[id] <- (match uses.TryGetValue id with | true, n -> n + 1 | _ -> 1)
        | ExprShape (children, _) -> children |> List.iter count
    for b in modul.Bindings do count b.Value
    for f in modul.Functions do count f.Body
    let testedBehind =
        modul.Bindings |> List.choose (fun b ->
            match b.Value with
            | IRConstraintCheck (IRUnaryOp (IRNot, IRUnaryOp (IRIsNan, IRVar (id, _))), "BL8018", _, _) -> Some (id, b.Id)
            | _ -> None) |> Map.ofList
    let coveredKernels =
        modul.Bindings |> List.choose (fun b ->
            match testedBehind.TryFind b.Id, b.Value with
            | Some check, IRReduceCompute (IRApplyCombinator { Kernel = IRVar (k, _) }, IRVar (f, _), _)
                when uses.TryGetValue k = (true, 1) && p.Callables.ContainsKey k ->
                (match p.Callables.TryGetValue f with
                 | true, fold when foldCarriesNan fold ->
                     Some (k, (check, b.Name))
                 | _ -> None)
            | _ -> None) |> Map.ofList
    let renamed = System.Collections.Generic.Dictionary<IRId, string list>()
    let functions =
        modul.Functions |> List.map (fun f ->
            let covered = ResizeArray<string>()
            let under = if coveredKernels.ContainsKey f.Id then Some covered else None
            let body = withoutRedundant p d Map.empty under f.Body
            (match coveredKernels.TryFind f.Id with
             | Some (check, name) when covered.Count > 0 ->
                 renamed[check] <- List.ofSeq covered @ Option.toList (storeName name)
             | _ -> ())
            { f with Body = body })
    let bindings =
        modul.Bindings |> List.map (fun b ->
            match renamed.TryGetValue b.Id, b.Value with
            | (true, names), IRConstraintCheck (c, code, _, span) -> { b with Value = IRConstraintCheck (c, code, nanSiteMessage (NanStored names), span) }
            | _ -> { b with Value = withoutRedundant p d Map.empty None b.Value })
    if Blade.Effects.Decisions.active () && d.Covered.Value + d.Proved.Value > 0 then
        Blade.Effects.Decisions.record
            { Rule = "nan-prove"; Version = 1; Span = Blade.Ast.noSpan; Subject = modul.Name; Outcome = Blade.Effects.Applied
              Evidence = [ $"{d.Covered.Value} NaN tests dropped because a later one sees the same NaN"; $"{d.Proved.Value} dropped because the value cannot be a NaN" ] }
    { modul with Functions = functions; Bindings = bindings }

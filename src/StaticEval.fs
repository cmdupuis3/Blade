module Blade.StaticEval

open Blade.Ast

// Static Value Types

/// Compile-time evaluated values
type StaticValue =
    | SVInt of int64
    | SVFloat of float
    | SVBool of bool
    | SVString of string
    | SVUnit
    | SVTuple of StaticValue list
    /// The value of an array: its cells, a row being an array again. `length`, a spec table and
    /// the other readers that only want the members take either (`SVCells`); `rank`, `a(i)` and
    /// the type of the static do not.
    | SVArray of StaticValue list
    /// A folded struct literal: the type name plus (field, value) pairs in
    /// DECLARATION order (when the struct registry is in scope). Keeping
    /// the name and field names lets splice-back emit a designated struct
    /// literal instead of a tuple, so runtime field access on a
    /// `let static` struct stays well-typed.
    | SVStruct of name: string * fields: (string * StaticValue) list
    /// Float32 / Int32 values DURING a fold (round 6): the width-correct
    /// results of float32 operations (rounded after every operation) and of
    /// 32-bit wrapping integer operations, so a static agrees bit for bit with
    /// the same expression evaluated at run time. They never leave the
    /// evaluator: `evalExpr` / `resolveStatics` NORMALIZE them to SVFloat /
    /// SVInt (the value is already rounded / wrapped), which is all every
    /// consumer reads; the width survives in `StaticEnv.Widths`.
    | SVFloat32 of float32
    | SVInt32 of int32
    /// The unsigned integers during a fold, wrapping at their width as the run does.
    /// Normalized to SVInt like the narrow widths, but for a value from 2^63 up,
    /// which has no SVInt and stays an SVNat64.
    | SVNat32 of uint32
    | SVNat64 of uint64
    /// A number that carries a UNIT, during a fold (G770): `let static s = d + h`
    /// converts metres to kilometres as the same `let` does. Like the two narrow
    /// widths it never leaves the evaluator in a VALUE (`normalizeStatic` drops
    /// it); the unit survives in `StaticEnv.Quantities`.
    | SVQuantity of StaticValue * Blade.Types.UnitSig

/// Is this value, or a member of it, a NaN?
let rec holdsNan (v: StaticValue) : bool =
    match v with
    | SVFloat x -> System.Double.IsNaN x
    | SVFloat32 x -> System.Single.IsNaN x
    | SVTuple vs | SVArray vs -> vs |> List.exists holdsNan
    | SVStruct (_, fields) -> fields |> List.exists (snd >> holdsNan)
    | SVQuantity (x, _) -> holdsNan x
    | SVInt _ | SVBool _ | SVString _ | SVUnit | SVInt32 _ | SVNat32 _ | SVNat64 _ -> false

/// The members of a folded tuple or array.
[<return: Struct>]
let (|SVCells|_|) (v: StaticValue) : StaticValue list voption =
    match v with
    | SVTuple vs | SVArray vs -> ValueSome vs
    | _ -> ValueNone

/// A static function definition (unevaluated -- applied during evaluation)
type StaticFuncDef = {
    Name: string
    Params: string list
    Body: Expr
    /// R28: the DECLARED scalar width of each parameter and of the return
    /// (None = unannotated or not a bit-sized scalar). A static function
    /// computes at its declared widths, as its run-time twin does.
    ParamWidths: Blade.Types.ElemType option list
    RetWidth: Blade.Types.ElemType option
    /// The declared types themselves, which also say the unit a parameter and
    /// the result have (`meetAnnotation`).
    ParamTypes: TypeExpr option list
    RetType: TypeExpr option
}

/// The scalar width a declared type names, if it is one of the bit-sized
/// numeric types (units ride along: `Float32<m>` is a Float32), through its bounds
/// and through the type aliases in scope: `type P = Float64<min=0.0, max=1.0>`
/// names the Float64 it is written with (G841).
let declaredWidth (aliases: Map<string, TypeExpr>) (t: TypeExpr option) : Blade.Types.ElemType option =
    let rec width fuel (t: TypeExpr) =
        match t with
        | TyFloat32 | TyNamed ("Float32", _) -> Some Blade.Types.ETFloat32
        | TyFloat64 | TyNamed ("Float64", _) -> Some Blade.Types.ETFloat64
        | TyInt32 | TyNamed ("Int32", _) -> Some Blade.Types.ETInt32
        | TyInt64 | TyNamed ("Int64", _) -> Some Blade.Types.ETInt64
        // (with an argument, a unit or an index type: declaredOrNatWithUnit)
        | TyNamed (("Nat" | "Nat64"), []) -> Some Blade.Types.ETNat64
        | TyNamed ("Nat32", []) -> Some Blade.Types.ETNat32
        | TyBounded (inner, _, _) -> width fuel inner
        | TyNamed (n, []) when fuel > 0 -> Map.tryFind n aliases |> Option.bind (width (fuel - 1))
        | _ -> None
    t |> Option.bind (width 32)

/// The StaticFuncDef of a `static function` declaration (both registries --
/// resolveStatics and the checker's static-count fold -- build it here), under the
/// type aliases its module has.
let staticFuncDefOf (aliases: Map<string, TypeExpr>) (fd: FunctionDecl) : StaticFuncDef =
    { Name = fd.Name
      Params = fd.Params |> List.map (_.Name)
      Body = fd.Body
      ParamWidths = fd.Params |> List.map (fun p -> declaredWidth aliases p.Type)
      RetWidth = declaredWidth aliases fd.ReturnType
      ParamTypes = fd.Params |> List.map _.Type
      RetType = fd.ReturnType }

/// Struct constraint info for fold-time checks: field names in declaration
/// order plus the FULL conjunct list (declared where-conjuncts + desugared
/// field bounds, built with Ast.structConjuncts, the same helper the type
/// checker uses, so the two worlds cannot drift).
type StructStaticInfo = {
    Fields: string list
    Conjuncts: Expr list
    /// Declaration-order field declarations, retained verbatim: the index
    /// fence needs field TYPES and the raw bound expressions, neither of
    /// which survives into the flattened conjunct list.
    FieldDecls: FieldDecl list
    /// The DECLARED where-conjuncts alone (no desugared field bounds). The
    /// enumeration reading runs over a box that already enforces the
    /// bounds, so folding them again at every cell is pure cost; keeping
    /// the two halves separate lets the fence hand out the residual list
    /// without re-deriving it (`Conjuncts = structConjuncts FieldDecls
    /// Declared` is an invariant, pinned by Test_StructIdxFence).
    Declared: Expr list
    /// `static struct Name { ... }` -- the declared static-eligibility
    /// fence, irrelevant to folding; read by the index-type fence, for
    /// which it is the FIRST eligibility question.
    IsStatic: bool
}

/// What the compiler knows of a value only the run has: enough for the reads that
/// ask its TYPE (`rank`, `extents`, `arity`), nothing else.
type RuntimeFacts = {
    Type: Blade.IR.IRType
    /// The members of an argument pack (`arity(p)`), None for any other value.
    Arity: int option
}

/// Environment for static evaluation
type StaticEnv = {
    Values: Map<string, StaticValue>
    /// The MODULE-LEVEL static values -- the lexical environment every
    /// `static function` body closes over. `Values` grows with call-frame
    /// parameters and block-local lets as evaluation descends; a static
    /// function's body must NOT see those (it was declared at module scope),
    /// so a call evaluates its body in `Globals` plus its own parameters.
    /// Before this split a callee read the CALLER's bindings: `static
    /// function f() = a` invoked from `static function g(a) = f()` returned
    /// g's argument at compile time and the module's `a` at runtime.
    /// `resolveStatics` keeps it equal to the top-level `Values` as statics
    /// fold; every other constructor seeds it with its `Values`.
    Globals: Map<string, StaticValue>
    Functions: Map<string, StaticFuncDef>
    /// The static environment of the module that DECLARES each function an
    /// import brought in, under the name it is called by (`f` or `Lib.f`): its
    /// body is evaluated there, over that module's statics, functions and
    /// structs (G617). A function of this module has no entry.
    Homes: Map<string, StaticEnv>
    /// Accumulates names of functions called during evaluation
    CalledFunctions: ref<Set<string>>
    /// Provider-backed roots in scope: binding name (`sample` from
    /// `let sample = nc.load("f.nc")`) -> (provider module name, store
    /// path). Consulted by the provider-read fold: a closed input is an
    /// argument the program was applied to, so a `let static` read may
    /// fold its payload at compile time.
    ProviderRoots: Map<string, string * string>
    /// `import ml as m`: the alias of each module imported whole -> its name. A size
    /// the `ml` layer registers (`m.total_dim(S)`) folds under it at every stage.
    DomainAliases: Map<string, string>
    /// Constrained-struct registry for fold-time conjunct checks. Empty in
    /// contexts that never fold user struct literals (angle-bracket args).
    Structs: Map<string, StructStaticInfo>
    /// `type A = Chunked<I, K>` declarations in scope, by alias: the run
    /// boundaries `[0; ..; N]` (docs/plans/structural/07, decision D2:
    /// `segments(A)` is statically evaluable). Literal `Idx<n>` inners with
    /// a literal edge only; anything else is absent here and stays a
    /// runtime grouping.
    Segments: Map<string, int64 list>
    /// The narrow width of each static NAME whose folded value is a Float32
    /// or an Int32 (round 6). `Values` holds the normalized SVFloat / SVInt;
    /// a read of the name re-narrows it, so a later static computes at that
    /// width (`let static sw = si + 1` wraps when `si` is an Int32). Empty
    /// outside `resolveStatics` (a consumer that rebuilds an env from folded
    /// values sees the wide spelling of the same value).
    Widths: Map<string, Blade.Types.ElemType>
    /// The module's statics whose value carries a unit, or members or fields of a
    /// narrow width, by name, as they were folded: read back as `Widths` reads a width.
    Quantities: Map<string, StaticValue>
    /// Names bound inside the fold (a parameter, a local, a pattern's variable):
    /// their value in `Values` is the whole value, and nothing recorded for a
    /// module static of the same name applies.
    Locals: Set<string>
    /// The units and the type aliases in scope, which say what a written type's
    /// unit is.
    Units: Map<string, Blade.Types.UnitSig>
    Aliases: Map<string, TypeExpr>
    /// The unit an enclosing annotation asks for (TypeEnv.UnitTarget): the
    /// operands of `+`, `-` and a comparison convert straight to it.
    UnitTarget: Blade.Types.UnitSig option
    /// Names bound inside the fold to a value only the run has: a parameter of a
    /// static function applied to one, a local of its body made from one. Reading
    /// the value is refused; a read of its type is answered.
    RuntimeLocals: Map<string, RuntimeFacts>
    /// The type of a bound name whose folded value does not say it: an array folds to
    /// the tuple of its cells.
    LocalTypes: Map<string, Blade.IR.IRType>
    /// Is the expression a static function's body? Its free names are then the
    /// module's, whatever the caller calls by the same name.
    InCallee: bool
    /// Who answers the reads of a type: the checker (TypeCheckInfer.staticTypeReader),
    /// None before it runs. A `let static` that needs one is settled when the checker
    /// reaches it (`settleStatic`).
    TypeReads: StaticTypeReader option
    /// The module's statics that wait for that, by name: a use ahead of the
    /// declaration is refused with the reason.
    Unsettled: Set<string>
}

/// The type-level reads (formalism 5.4), each over an expression of the fold's
/// scope. An Error is the reason it is not statically evaluable.
and StaticTypeReader = {
    /// `rank(e)`: the operand is never run.
    Rank: StaticEnv -> Expr -> Result<int64, string>
    /// `extents(e)`, or its member k: the lengths asked for, each static in the type.
    Extents: StaticEnv -> int option -> Expr -> Result<int64 list, string>
    /// An argument (or a local's value) only the run has, whose evaluation the fold
    /// may leave out: it writes nothing and cannot fail.
    Argument: StaticEnv -> Expr -> Result<RuntimeFacts, string>
    /// A call the fold makes with such an argument, judged as the call it is.
    Call: StaticEnv -> Expr -> Result<unit, string>
}

/// An environment that knows no name (a literal-only expression needs none).
let emptyStaticEnv () : StaticEnv =
    { Values = Map.empty; Globals = Map.empty; Functions = Map.empty; Homes = Map.empty
      CalledFunctions = ref Set.empty; ProviderRoots = Map.empty; DomainAliases = Map.empty
      Structs = Map.empty; Segments = Map.empty; Widths = Map.empty
      Quantities = Map.empty; Locals = Set.empty; Units = Map.empty; Aliases = Map.empty; UnitTarget = None
      RuntimeLocals = Map.empty; LocalTypes = Map.empty; InCallee = false; TypeReads = None; Unsettled = Set.empty }

/// Normalize a fold result for consumers: Float32 / Int32 values as the
/// SVFloat / SVInt of the same (rounded / wrapped) value, recursively.
let rec normalizeStatic (v: StaticValue) : StaticValue =
    match v with
    | SVFloat32 f -> SVFloat (float f)
    | SVInt32 n -> SVInt (int64 n)
    | SVNat32 n -> SVInt (int64 n)
    | SVNat64 n when n <= uint64 System.Int64.MaxValue -> SVInt (int64 n)
    | SVQuantity (x, _) -> normalizeStatic x
    | SVTuple vs -> SVTuple (vs |> List.map normalizeStatic)
    | SVArray vs -> SVArray (vs |> List.map normalizeStatic)
    | SVStruct (n, fs) -> SVStruct (n, fs |> List.map (fun (k, x) -> (k, normalizeStatic x)))
    | other -> other

/// The integer a folded value is, whatever its width.
let private integerOf (v: StaticValue) : bigint option =
    match v with
    | SVInt n -> Some (bigint n)
    | SVInt32 n -> Some (bigint n)
    | SVNat32 n -> Some (bigint n)
    | SVNat64 n -> Some (bigint n)
    | _ -> None

/// The unsigned type a folded value has, if it has one.
let private unsignedOf (v: StaticValue) : Blade.Types.ElemType option =
    match v with
    | SVNat32 _ -> Some Blade.Types.ETNat32
    | SVNat64 _ -> Some Blade.Types.ETNat64
    | _ -> None

/// `n` in the unsigned type `et`, modulo its range.
let private unsignedValue (et: Blade.Types.ElemType) (n: bigint) : StaticValue =
    let size = bigint (Blade.Types.LiteralDefaults.unsignedMax et) + bigint.One
    let r = bigint.Remainder (n, size)
    let r = if r.Sign < 0 then r + size else r
    if et = Blade.Types.ETNat32 then SVNat32 (uint32 r) else SVNat64 (uint64 r)

/// Does a value, or a component of it, carry a unit?
let rec carriesUnit (v: StaticValue) : bool =
    match v with
    | SVQuantity _ -> true
    | SVCells vs -> vs |> List.exists carriesUnit
    | SVStruct (_, fs) -> fs |> List.exists (snd >> carriesUnit)
    | _ -> false

let rec holdsArray (v: StaticValue) : bool =
    match v with
    | SVArray _ -> true
    | SVTuple vs -> vs |> List.exists holdsArray
    | SVStruct (_, fs) -> fs |> List.exists (snd >> holdsArray)
    | _ -> false

/// Does the plain spelling of `v` (`normalizeStatic`) drop something a later read needs: a unit,
/// or the width of a member or a field? (A scalar's own width goes to `StaticEnv.Widths`.)
let private losesParts (v: StaticValue) : bool =
    match v with
    | SVCells _ | SVStruct _ -> normalizeStatic v <> v
    | _ -> carriesUnit v

/// A folded number and its unit.
let private quantityParts (v: StaticValue) : StaticValue * Blade.Types.UnitSig option =
    match v with
    | SVQuantity (x, u) -> x, Some u
    | _ -> v, None

let private withUnit (u: Blade.Types.UnitSig option) (v: StaticValue) : StaticValue =
    match u, v with
    | Some u, (SVInt _ | SVInt32 _ | SVNat32 _ | SVNat64 _ | SVFloat _ | SVFloat32 _) -> SVQuantity (v, u)
    | _ -> v

/// The width a folded scalar carries that its normalized value does not say
/// (Float32, Int32, an unsigned type), if any.
let narrowWidthOf (v: StaticValue) : Blade.Types.ElemType option =
    match fst (quantityParts v) with
    | SVFloat32 _ -> Some Blade.Types.ETFloat32
    | SVInt32 _ -> Some Blade.Types.ETInt32
    | v -> unsignedOf v

/// A literal's DEFAULT width when nothing adapts it (round 6 rule 4): the
/// checker's one table, `Blade.Types.LiteralDefaults`, so the static fold and
/// the checker cannot disagree.
let private litIntDefault (n: int64) : Blade.Types.ElemType = Blade.Types.LiteralDefaults.intDefault n
let private litFloatDefault (f: float) : Blade.Types.ElemType = Blade.Types.LiteralDefaults.floatDefault f

/// A real intrinsic in a static fold: the function the running program calls (formalism 2.4), so Blade's own where the
/// build has it, else `f`, the platform library's. A static value belongs to the BUILD: a `where repro` function that
/// reads one reads this value.
let private mathOfBuild (name: string) (f: float -> float) : float -> float =
    match Blade.BladeMath.tryFind name with
    | Some own when not (Blade.Toolchain.platformMath ()) -> own
    | _ -> f

let private litMathNames : Set<string> =
    Set.union Blade.GradCommon.mathIntrinsics (Set.union Blade.GradCommon.binaryMathIntrinsics (set [ "abs"; "complex" ]))

/// THE literal-only (LO) predicate on the SURFACE -- the one every surface
/// reader shares (the static fold here, the checker's pushes
/// TypeCheckSupport.surfaceLiteralClass, the defaulted-literal report): numeric
/// literals, unary minus, `+ - * / % ^` and atan2 / log_base, the real math
/// intrinsics and `abs`, and `complex(..)`, over literal-only operands -- the
/// subtree that adapts AS A WHOLE to the width its context fixes (round 6
/// rule 5). Its TYPED twin is TypeCheckSupport.isLiteralOnly (the same shapes
/// on the checked tree).
let rec isLitOnly (e: Expr) : bool =
    match e.Kind with
    | ExprKind.ExprLit (LitInt _ | LitFloat _) -> true
    | ExprKind.ExprUnaryOp (OpNeg, x) -> isLitOnly x
    | ExprKind.ExprBinOp (Elementwise, (OpAdd | OpSub | OpMul | OpDiv | OpMod | OpCaret | OpMath2 _), l, r) ->
        isLitOnly l && isLitOnly r
    | ExprKind.ExprApp ({ Kind = ExprKind.ExprVar f }, args) when not args.IsEmpty && litMathNames.Contains f ->
        args |> List.forall isLitOnly
    | _ -> false

/// The default (float, int) widths of a literal-only subtree: per class the
/// WIDER of what its nodes need (an integer / a float default where the class is
/// absent -- irrelevant then).
///
/// Every NODE is asked, not only the root, because the checker widens at every
/// node (TypeCheckSupport.widenLiteralOnlyByValue): in `100000 * 100000 /
/// 100000` the product is past Int32, so the whole tree is Int64 although its
/// value fits (G779). One pass, bottom-up: the exact value of a node (integers
/// as arbitrary-precision integers, floats in double, as in
/// TypeCheckSupport.literalOnlyValue), None for a shape neither evaluates.
/// Answers the value of the root too.
let private litWidthsAndValue (e: Expr) : (Blade.Types.ElemType * Blade.Types.ElemType) * Choice<bigint, float> option =
    let mutable f32 = true
    let mutable i32 = true
    // a literal past Int64's range: a Nat64 and nothing else
    let mutable wide = false
    let asF (v: Choice<bigint, float>) = match v with Choice1Of2 i -> float i | Choice2Of2 f -> f
    // The node's own width test, on its value.
    let judged (v: Choice<bigint, float> option) =
        (match v with
         | Some (Choice1Of2 i) ->
             if i < bigint System.Int32.MinValue || i > bigint System.Int32.MaxValue then i32 <- false
         | Some (Choice2Of2 f) ->
             if not (Blade.Types.LiteralDefaults.floatFits Blade.Types.ETFloat32 f) then f32 <- false
         | None -> ())
        v
    let rec value (e: Expr) : Choice<bigint, float> option =
        // TAILCALLS-OFF: grows with the depth of a nested literal expression.
        StackGuard.check "static evaluation" e.Span
        match e.Kind with
        | ExprKind.ExprLit (LitInt n) when WideIntLiterals.isWide e.Span ->
            wide <- true
            Some (Choice1Of2 (bigint (uint64 n)))
        | ExprKind.ExprLit (LitInt n) ->
            if litIntDefault n <> Blade.Types.ETInt32 then i32 <- false
            Some (Choice1Of2 (bigint n))
        | ExprKind.ExprLit (LitFloat x) ->
            if Blade.Types.LiteralDefaults.floatDefaultAt x e.Span <> Blade.Types.ETFloat32 then f32 <- false
            Some (Choice2Of2 x)
        // (the smallest Int64, whose literal holds its own negation: Ast.negated)
        | AstNegIntLit System.Int64.MinValue ->
            Some (Choice1Of2 (bigint System.Int64.MinValue)) |> judged
        | ExprKind.ExprUnaryOp (op, x) ->
            let v = value x
            if op = OpNeg then
                v |> Option.map (function Choice1Of2 i -> Choice1Of2 (-i) | Choice2Of2 f -> Choice2Of2 (-f)) |> judged
            else None
        | ExprKind.ExprBinOp (_, op, l, r) ->
            let vl, vr = value l, value r
            judged (
                match vl, vr with
                | Some (Choice1Of2 a), Some (Choice1Of2 b) ->
                    (match op with
                     | OpAdd -> Some (Choice1Of2 (a + b))
                     | OpSub -> Some (Choice1Of2 (a - b))
                     | OpMul -> Some (Choice1Of2 (a * b))
                     | OpDiv when not b.IsZero -> Some (Choice1Of2 (bigint.Divide (a, b)))
                     | OpMod when not b.IsZero -> Some (Choice1Of2 (bigint.Remainder (a, b)))
                     | OpCaret when b.Sign >= 0 && b <= bigint 4096 -> Some (Choice1Of2 (bigint.Pow (a, int b)))
                     | OpMath2 "min" -> Some (Choice1Of2 (min a b)) | OpMath2 "max" -> Some (Choice1Of2 (max a b))
                     | OpMath2 name -> floatOp (OpMath2 name) (float a) (float b)
                     | _ -> None)
                | Some a, Some b ->
                    floatOp op (asF a) (asF b)
                | _ -> None)
        | ExprKind.ExprApp ({ Kind = ExprKind.ExprVar "abs" }, [ x ]) ->
            value x |> Option.map (function Choice1Of2 i -> Choice1Of2 (abs i) | Choice2Of2 f -> Choice2Of2 (abs f)) |> judged
        | ExprKind.ExprApp ({ Kind = ExprKind.ExprVar (("min" | "max") as name) }, [ a; b ]) -> value (inheritSpan e (ExprKind.ExprBinOp (Elementwise, OpMath2 name, a, b)))
        | ExprKind.ExprApp ({ Kind = ExprKind.ExprVar name }, [ a; b ]) when Blade.GradCommon.isBinaryMathIntrinsic name ->
            (match value a, value b with
             | Some x, Some y -> floatOp (OpMath2 name) (asF x) (asF y) |> judged
             | _ -> None)
        | ExprKind.ExprApp ({ Kind = ExprKind.ExprVar name }, args) ->
            (match args |> List.map value with
             | [ Some v ] ->
                 // A real intrinsic of an integer is a Float64.
                 (match v with Choice1Of2 _ -> f32 <- false | Choice2Of2 _ -> ())
                 Blade.Types.LiteralDefaults.realIntrinsic name (asF v) |> Option.map Choice2Of2 |> judged
             | _ -> None)
        | _ -> None
    and floatOp op x y : Choice<bigint, float> option =
        (match op with
         | OpAdd -> Some (x + y) | OpSub -> Some (x - y) | OpMul -> Some (x * y)
         | OpDiv -> Some (x / y) | OpMod -> Some (x % y) | OpCaret -> Some (x ** y)
         | OpMath2 "atan2" -> Some (atan2 x y) | OpMath2 "log_base" -> Some (log x / log y)
         | OpMath2 name -> Map.tryFind name Blade.RealFns.binary |> Option.map (fun f -> f x y)
         | _ -> None)
        |> Option.map Choice2Of2
    let root = value e
    ((if f32 then Blade.Types.ETFloat32 else Blade.Types.ETFloat64),
     (if wide then Blade.Types.ETNat64 elif i32 then Blade.Types.ETInt32 else Blade.Types.ETInt64)), root
let private litDefaultWidths (e: Expr) : Blade.Types.ElemType * Blade.Types.ElemType = fst (litWidthsAndValue e)

// Dependency Analysis

/// Collect all free variable names referenced in an expression.
/// Does NOT descend into type annotations (those are handled in Phase 4).
let rec collectFreeNames (expr: Expr) : Set<string> =
    match expr.Kind with
    | ExprKind.ExprLit _ -> Set.empty
    | ExprKind.ExprVar name -> Set.singleton name
    | ExprKind.ExprBinOp (_, _, l, r) -> Set.union (collectFreeNames l) (collectFreeNames r)
    | ExprKind.ExprUnaryOp (_, e) -> collectFreeNames e
    | ExprKind.ExprApp (f, args) ->
        Set.union (collectFreeNames f) (args |> List.map collectFreeNames |> Set.unionMany)
    | ExprKind.ExprIf (c, t, e) ->
        [c; t; e] |> List.map collectFreeNames |> Set.unionMany
    | ExprKind.ExprTuple es | ExprKind.ExprArrayLit es ->
        es |> List.map collectFreeNames |> Set.unionMany
    | ExprKind.ExprField (obj, _) -> collectFreeNames obj
    | ExprKind.ExprLet (binding, body) ->
        let valRefs = collectFreeNames binding.Value
        let boundName = match binding.Pattern.Kind with PatternKind.PatVar n -> Set.singleton n | _ -> Set.empty
        Set.union valRefs (Set.difference (collectFreeNames body) boundName)
    | ExprKind.ExprMatch (scrut, cases) ->
        let scrutRefs = collectFreeNames scrut
        let caseRefs = cases |> List.map (fun c ->
            let patBinds = collectPatternBindings c.Pattern
            let guardRefs = c.Guard |> Option.map collectFreeNames |> Option.defaultValue Set.empty
            let bodyRefs = collectFreeNames c.Body
            Set.union guardRefs (Set.difference bodyRefs patBinds)) |> Set.unionMany
        Set.union scrutRefs caseRefs
    | ExprKind.ExprBlock (stmts, finalExpr) ->
        let stmtRefs = stmts |> List.map collectStmtNames |> Set.unionMany
        let finalRefs = finalExpr |> Option.map collectFreeNames |> Option.defaultValue Set.empty
        Set.union stmtRefs finalRefs
    | ExprKind.ExprStruct (_, fields, spread) ->
        let spreadRefs = spread |> Option.map collectFreeNames |> Option.defaultValue Set.empty
        Set.union spreadRefs (fields |> List.map (snd >> collectFreeNames) |> Set.unionMany)
    | ExprKind.ExprTyped (e, _) | ExprKind.ExprRank e | ExprKind.ExprExtents e -> collectFreeNames e
    | ExprKind.ExprTupleIndex (t, i) -> Set.union (collectFreeNames t) (collectFreeNames i)
    | ExprKind.ExprArity name -> Set.singleton name
    | ExprKind.ExprLambda (_, _, body) -> collectFreeNames body  // params are local
    | _ -> Set.empty  // conservative for loop/combinator forms

and collectPatternBindings (pat: Pattern) : Set<string> =
    match pat.Kind with
    | PatternKind.PatVar name -> Set.singleton name
    | PatternKind.PatTuple pats -> pats |> List.map collectPatternBindings |> Set.unionMany
    | PatternKind.PatVariant (_, Some p) -> collectPatternBindings p
    | PatternKind.PatStruct (_, fields) -> fields |> List.map (snd >> collectPatternBindings) |> Set.unionMany
    | PatternKind.PatGuarded (p, _) -> collectPatternBindings p
    | PatternKind.PatTyped (p, _) -> collectPatternBindings p
    | _ -> Set.empty

and collectStmtNames (stmt: Stmt) : Set<string> =
    match stmt with
    | StmtSpanned (inner, _) -> collectStmtNames inner
    | StmtLet binding -> collectFreeNames binding.Value
    | StmtAssign (lhs, _, rhs) -> Set.union (collectFreeNames lhs) (collectFreeNames rhs)
    | StmtExpr e -> collectFreeNames e
    | StmtForIn (_, range, body) ->
        Set.union (collectFreeNames range) (body |> List.map collectStmtNames |> Set.unionMany)

/// Struct TYPE names occurring as LITERALS (`R { ... }`) anywhere in an
/// expression.
///
/// `collectFreeNames` deliberately does not report these, and must not
/// start: a struct name is not a variable reference, and surfacing it there
/// would make the checker's field-bound scope check reject a bound that
/// merely mentions a struct. But the static dependency graph genuinely
/// needs them -- CONSTRUCTING `R { ... }` runs R's conjuncts, which may
/// name statics the literal itself never mentions. This is the
/// construction-reading twin of the mention edge in Phase 2 below (that one
/// keys off `ExprVar`; an `ExprStruct` node's name is not one, so neither
/// covers the other).
///
/// Conservative by construction: a form this walker misses simply yields no
/// edge, the pre-existing behavior, never a worse one.
let rec collectStructLitNames (expr: Expr) : Set<string> =
    let u (xs: Set<string> list) = xs |> List.fold Set.union Set.empty
    let opt f o = o |> Option.map f |> Option.defaultValue Set.empty
    match expr.Kind with
    | ExprKind.ExprStruct (name, fields, spread) ->
        u [ Set.singleton name
            fields |> List.map (snd >> collectStructLitNames) |> u
            opt collectStructLitNames spread ]
    | ExprKind.ExprBinOp (_, _, l, r) -> Set.union (collectStructLitNames l) (collectStructLitNames r)
    | ExprKind.ExprUnaryOp (_, e) -> collectStructLitNames e
    | ExprKind.ExprApp (f, args) -> u (collectStructLitNames f :: (args |> List.map collectStructLitNames))
    | ExprKind.ExprIf (c, t, e) -> u [collectStructLitNames c; collectStructLitNames t; collectStructLitNames e]
    | ExprKind.ExprTuple es | ExprKind.ExprArrayLit es -> es |> List.map collectStructLitNames |> u
    | ExprKind.ExprField (o, _) -> collectStructLitNames o
    | ExprKind.ExprLet (b, body) -> Set.union (collectStructLitNames b.Value) (collectStructLitNames body)
    | ExprKind.ExprMatch (s, cases) ->
        u (collectStructLitNames s
           :: (cases |> List.collect (fun c ->
                   [ collectStructLitNames c.Body; opt collectStructLitNames c.Guard ])))
    | ExprKind.ExprBlock (stmts, fin) ->
        u ((stmts |> List.map collectStructLitNamesStmt) @ [ opt collectStructLitNames fin ])
    | ExprKind.ExprTyped (e, _) -> collectStructLitNames e
    | ExprKind.ExprLambda (_, _, body) -> collectStructLitNames body
    | _ -> Set.empty

and collectStructLitNamesStmt (stmt: Stmt) : Set<string> =
    match stmt with
    | StmtSpanned (inner, _) -> collectStructLitNamesStmt inner
    | StmtLet b -> collectStructLitNames b.Value
    | StmtAssign (l, _, r) -> Set.union (collectStructLitNames l) (collectStructLitNames r)
    | StmtExpr e -> collectStructLitNames e
    | StmtForIn (_, range, body) ->
        (collectStructLitNames range :: (body |> List.map collectStructLitNamesStmt))
        |> List.fold Set.union Set.empty

/// Topological sort: given a map of name -> dependencies, return an
/// evaluation order. Returns Error with cycle members if a cycle exists.
let topoSort (deps: Map<string, Set<string>>) : Result<string list, string list> =
    let mutable result = []
    let mutable remaining = deps

    let mutable changed = true
    while changed && not remaining.IsEmpty do
        changed <- false
        // Find all nodes whose dependencies are fully resolved (not in remaining)
        let ready =
            remaining |> Map.filter (fun _ depSet ->
                depSet |> Set.forall (fun d -> not (Map.containsKey d remaining)))
        if not (Map.isEmpty ready) then
            changed <- true
            for KeyValue(name, _) in ready do
                result <- result @ [name]
                remaining <- Map.remove name remaining

    if remaining.IsEmpty then Ok result
    else Error (remaining |> Map.toList |> List.map fst)

// External builtin registry

/// Extension point: domain layers register additional static builtins here
/// (name -> evaluated args -> result). The evaluator consults the registry
/// only after its own builtin table misses, so core names cannot be
/// overridden. Current registrant: the ML module's sizing builtins.
let private externalBuiltins =
    System.Collections.Concurrent.ConcurrentDictionary<string, StaticValue list -> Result<StaticValue, string>>()

/// Register (idempotently -- last write wins) an external static builtin.
let registerStaticBuiltin (name: string) (f: StaticValue list -> Result<StaticValue, string>) =
    externalBuiltins[name] <- f

/// Extension point: static builtins whose arguments must NOT be evaluated --
/// the argument NAMES A DECLARATION rather than denoting a value.
/// `idx_card(R)` is the first: R is a struct type name, so the
/// evaluate-args-first path above would fold it to "undefined variable"
/// before the builtin ever ran. The handler receives the environment, the
/// REMAINING STEP COUNT of the fold that reached it, and the raw argument
/// expressions, and may call `evalExpr` on whichever it wants evaluated.
///
/// A handler that re-enters `evalExpr` starts a FRESH budget, passed by
/// value, so it inherits neither the caller's pool nor its depth -- a
/// syntactic builtin is a compiler subroutine with its own cost model, and
/// also a LOADED GUN: one reachable from the declaration it is reading can
/// recur forever with the depth counter reset at every hop, unseen by
/// either guard below. Such a builtin owns its own cycle detection
/// (StructIdxSpec's enumeration-in-progress set is the worked example).
///
/// Consulted BEFORE the user's static functions and the evaluated-args
/// path, so a registered syntactic name is reserved; registrants are core
/// layers, not user code.
let private syntacticBuiltins =
    System.Collections.Concurrent.ConcurrentDictionary<string, StaticEnv -> int -> Expr list -> Result<StaticValue, string>>()

/// Register (idempotently -- last write wins) a static builtin that takes
/// its arguments UNEVALUATED.
let registerSyntacticStaticBuiltin (name: string) (f: StaticEnv -> int -> Expr list -> Result<StaticValue, string>) =
    syntacticBuiltins[name] <- f

let internal trySyntacticBuiltin (name: string) =
    match syntacticBuiltins.TryGetValue name with
    | true, f -> Some f
    | _ -> None

/// Names the static evaluator can call: the core builtin table (must match
/// evalBuiltin's arms) plus everything in the external and syntactic
/// registries. Used by constraint validation to reject calls that could never
/// fold.
let knownBuiltinNames () : Set<string> =
    let core =
        [ "exp"; "log"; "log10"; "sqrt"; "sin"; "cos"; "tan"
          "sinh"; "cosh"; "tanh"; "asin"; "acos"; "atan"
          "floor"; "ceil"; "atan2"; "log_base"; "fma"
          "abs"; "length"; "prodsum" ]
    Set.unionMany [ Set.ofList core
                    Blade.RealFns.unary.Keys |> Set.ofSeq
                    Blade.RealFns.binary.Keys |> Set.ofSeq
                    externalBuiltins.Keys |> Set.ofSeq
                    syntacticBuiltins.Keys |> Set.ofSeq ]

/// Extension point: the provider layer registers its compile-time DATA
/// reader here ((providerName, storePath, varName) -> folded value); see
/// ProviderStatics.install. Kept behind a hook so this module stays free of
/// provider/IR dependencies. When absent or failing, a
/// `let static ... |> alias.read` fails the fold assertion with the
/// reader's message.
let mutable private providerReader : (string -> string -> string -> Result<StaticValue, string>) option = None

let registerProviderReader (f: string -> string -> string -> Result<StaticValue, string>) =
    providerReader <- Some f

/// Extension point: the set of registered provider MODULE names ("netcdf",
/// "zarr", ...), used by resolveStatics to recognize provider imports
/// (`import netcdf as nc`) without referencing the provider registry here.
let mutable private providerModuleNames : Set<string> = Set.empty

let registerProviderNames (names: Set<string>) =
    providerModuleNames <- names

let isProviderModuleName (name: string) : bool =
    Set.contains name providerModuleNames

/// Extension point: the provider layer registers its compile-time AXIS
/// reader here ((providerName, storePath, rootBinding, dimName) -> static
/// extent); see ProviderStatics.install.
let mutable private providerIndexReader : (string -> string -> string -> string -> int option) option = None

let registerProviderIndexReader (f: string -> string -> string -> string -> int option) =
    providerIndexReader <- Some f

/// Resolve a provider axis type (`store.index.y`, which the parser hands
/// over as ONE name carrying the dotted path) to its extent.
///
/// The module elaborations (spectra/math/sgs/ppl) need these extents to
/// specialize their generated code, and they run BEFORE type checking
/// (where TypeEnv registers the provider's axis types), so they resolve
/// the path here instead, through the same (root -> provider, store) map
/// the payload fold uses. None when the name is not such a path, its root
/// is not a provider binding, no reader is installed, or the store has no
/// such dim -- callers then report their ordinary "extent not statically
/// known" steer.
let providerIndexExtent (env: StaticEnv) (name: string) : int option =
    match providerIndexReader with
    | None -> None
    | Some reader ->
        let marker = ".index."
        let i = name.IndexOf marker
        if i <= 0 then None
        else
            let root = name.Substring(0, i)
            let dim = name.Substring(i + marker.Length)
            if dim = "" || dim.Contains "." then None
            else
                match Map.tryFind root env.ProviderRoots with
                | Some (provider, path) -> reader provider path root dim
                | None -> None

// Expression Evaluator

/// A fold budget: TWO numbers, because a fold has two ways to run away and
/// neither bound implies the other.
///   Steps -- total node visits in one top-level fold, SHARED by sibling
///            subexpressions: the WORK bound. A depth bound alone does not
///            give you one -- `f(n) = g(n-1) + g(n-1)` does 2^depth work
///            inside any depth limit.
///   Depth -- maximum nesting of the evaluator's own recursion: the
///            SURVIVAL bound. A step bound alone does not give you one
///            either, since the counter cannot fire before the .NET stack
///            does unless something separately bounds nesting.
type Budget = {
    Steps: int
    Depth: int
}

/// Live state of ONE top-level fold. `Left` is mutable so that sibling
/// subexpressions draw from a single pool rather than each inheriting a
/// copy of the parent's remainder -- the whole difference between a step
/// budget and a depth budget wearing its name.
type private Fuel = {
    mutable Left: int
    MaxDepth: int
    /// Did an integer operation or a narrowing to Int32 leave its width
    /// (`leavesWidth`)? The value is the wrapped one either way; only a reader
    /// that must not act on a wrapped value asks (`foldExtent`,
    /// `resolveExactStatics`).
    mutable Wrapped: bool
}

/// Total node visits one ordinary `let static` fold may take.
///
/// THE NAME USED TO LIE: this number used to be threaded as `fuel - 1` into
/// every CHILD of a node, so both operands of a `+` received the same
/// `fuel - 1` from their parent -- it bounded evaluation DEPTH while being
/// documented as a step count. 100,000 nested `evalExpr` frames exhaust even
/// the 64 MB stack every compiler entry point then ran on
/// (`Runtime.largeStackBytes`), so the "step limit exceeded" error was
/// unreachable for exactly the input it was written for: `static function
/// bomb(n: Int) -> Int = bomb(n + 1)` killed the compiler process with an
/// uncatchable StackOverflowException instead of diagnosing. It is now a
/// genuine step count, charged once per node visit, and `maxDepth` is what
/// keeps the process alive long enough for it to matter.
let maxSteps = 100_000

/// Maximum nesting of the evaluator's recursion.
///
/// SIZED AGAINST THE STACK: one evaluation level costs well under 2 KB
/// across its `Result.bind` closures, so 4,096 levels is a few MB against
/// the compiler's stack (64 MB when this was sized; 256 MB since tail calls
/// went off, TAILCALLS-OFF), two orders of magnitude of headroom. Lowering that
/// thread's stack size without lowering this now meets StackGuard's BL7006
/// (evalCore's guard) instead of the crash described above.
///
/// A ceiling on NESTING, not on how many times a static function may
/// recurse in total: a static call costs one level, so it admits ~4,000
/// nested static calls -- far past anything a compile-time constant needs.
let maxDepth = 4_096

/// Ordinary `let static` folding: the whole budget, for one declaration.
let defaultBudget = { Steps = maxSteps; Depth = maxDepth }

/// A REAL base `^` an INTEGER exponent (docs/formalism.md section 2.4): the
/// exponent of `^` is polymorphic, and an integer one keeps the base's type and
/// is computed by REPEATED SQUARING -- libgcc's __powidf2 algorithm over a
/// 64-bit exponent: the product starts at `x` for an odd exponent (else 1.0),
/// each later set bit multiplies in the running square, and a negative
/// exponent is the reciprocal of the positive power. Only IEEE multiplies and
/// one divide, in a fixed order, so this compile-time fold IS the run-time
/// value. The ONE definition every F# lane runs (the interpreter's
/// Numerics.realPowInt calls it); its C twins are blade_arith::fpowi
/// (src/cpp/blade_runtime.hpp) and blade_fpowi (src/cpp/blade_llvm_shim.c).
let floatPowNat (x0: float) (e: uint64) : float =
    let mutable n = e
    let mutable x = x0
    let mutable y = if n &&& 1UL <> 0UL then x0 else 1.0
    n <- n >>> 1
    while n <> 0UL do
        x <- x * x
        if n &&& 1UL <> 0UL then y <- y * x
        n <- n >>> 1
    y
let floatPowInt (x0: float) (e: int64) : float =
    if e < 0L then 1.0 / floatPowNat x0 (0UL - uint64 e) else floatPowNat x0 (uint64 e)

/// The constrained-index counting layer's PER-CELL budget, spent afresh on
/// every conjunct at every box cell (StructIdxFence.evalConjunctsAtCell).
///
/// Much smaller than the default ON PURPOSE, by cost model, not caution: a
/// cell predicate is a boolean over a handful of already-bound integer
/// fields, a few dozen nodes at the outside, so 10,000 steps is already
/// three orders of magnitude of slack, while the default budget would let
/// one pathological conjunct do 100,000 steps' work at each of up to
/// `StructIdxSpec.maxBoxCells` cells. Depth 512 is likewise far past any
/// real conjunct and well under the stack.
let cellBudget = { Steps = 10_000; Depth = 512 }

/// PPL license conjuncts (`__ppl_indep(...)`) are static LICENSES, not
/// value predicates -- present only at the pre-elaborator Unfold call site
/// and never denoting a truth about field values. Both readings of a
/// struct's conjunct list skip them (the CONSTRUCTION reading below, and
/// the ENUMERATION reading in StructIdxFence), one definition, so a
/// licensed struct cannot be constructible in one world and empty in the
/// other.
let isPplLicenseConjunct (c: Expr) : bool =
    match c.Kind with
    | ExprKind.ExprApp ({ Kind = ExprKind.ExprVar f }, _) -> f.StartsWith "__ppl_"
    | _ -> false

/// Fold a provider read's operand (`root.vars.A` / `root.dims.x`) through
/// the registered compile-time reader. Shared by the qualified-application
/// form (`alias.read(inner)`) and the legacy ExprRead node.
let private foldProviderRead (env: StaticEnv) (inner: Expr) : Result<StaticValue, string> =
    let resolved =
        match inner.Kind with
        | ExprKind.ExprField ({ Kind = ExprKind.ExprField ({ Kind = ExprKind.ExprVar root }, _) }, varName)
        | ExprKind.ExprField ({ Kind = ExprKind.ExprVar root }, varName) ->
            Map.tryFind root env.ProviderRoots
            |> Option.map (fun (provider, path) -> (provider, path, varName))
        | _ -> None
    match resolved, providerReader with
    | Some (provider, path, varName), Some reader -> reader provider path varName
    | Some _, None ->
        Error "Static evaluation: no compile-time provider reader is installed (provider data folds need the provider's runtime loadable by the compiler)"
    | None, _ ->
        Error "Static evaluation: `alias.read(...)` folds only over a provider-backed variable (root.vars.<name> where root = alias.load(\"store\"))"

/// R19, THE STATIC HALF OF THE LITERAL-FIT RULE (LiteralDefaults.misfitMessage):
/// folding gives a literal-only subtree the width its partner or its static's
/// annotation fixes (evalLitTree at Int32 / Float32), and a leaf that does not
/// fit it was wrapped (`int32 n`) or overflowed (`float32 f`) silently. The
/// first such leaf -- a negated literal judged whole -- is raised and reported
/// by resolveStatics as the checker reports it (BL3020 at the literal). So is a
/// literal under a cast the user wrote, `Int32(5000000000)` (decision D15).
exception LiteralMisfit of Span * Blade.Types.ElemType * string

/// R28, A STATIC VALUE AT A DECLARED WIDTH (formalism 2.4: "A `let static`
/// value follows the same rules"): a value folding hands to a declared
/// Int32 / Float32 -- a `let static` annotation, a static function's
/// parameter or return, a struct field -- adapts only as its run-time twin
/// would: an integer value only when it fits (an integer static adapts its
/// width like a literal), a Float64 value never into a Float32 (a float
/// static is a constant of its own width; R11). Anything else folds as
/// before. Raised with the span to report and the whole message (BL3020).
exception StaticValueMisfit of Span * string

let private staticMisfitMessage (w: Blade.Types.ElemType) (v: StaticValue) (what: string) : string option =
    match w, v with
    | Blade.Types.ETInt32, SVInt n when not (Blade.Types.LiteralDefaults.intFits Blade.Types.ETInt32 n) ->
        Some ($"{what} is the compile-time value {n}, which does not fit Int32, the width declared here (Int32 holds -2147483648 .. 2147483647): "
              + "a static value takes a declared width only when it fits, as a literal does, and Blade never wraps it (formalism 2.4) -- "
              + "declare the width Int64, or convert explicitly with `Int32(..)` if the wrap is intended")
    | (Blade.Types.ETNat32 | Blade.Types.ETNat64), _ when (match integerOf v with
                                                             | Some n -> n.Sign < 0 || n > bigint (Blade.Types.LiteralDefaults.unsignedMax w)
                                                             | None -> false) ->
        let n = (integerOf v).Value
        let name = Blade.Types.castNameOf w
        Some ($"{what} is the compile-time value {n}, which does not fit {name}, the type declared here ({name} is unsigned: it holds 0 .. {Blade.Types.LiteralDefaults.unsignedMax w}): "
              + "a static value takes a declared type only when it fits, as a literal does, and Blade never wraps it (formalism 2.4) -- "
              + (if n.Sign < 0 then "declare the type Int64" else "declare the type Nat64"))
    | (Blade.Types.ETInt32 | Blade.Types.ETInt64), (SVNat32 _ | SVNat64 _)
            when (integerOf v).Value > bigint (if w = Blade.Types.ETInt32 then int64 System.Int32.MaxValue else System.Int64.MaxValue) ->
        Some ($"{what} is the compile-time value {(integerOf v).Value}, which does not fit {Blade.Types.castNameOf w}, the width declared here: "
              + "a static value takes a declared width only when it fits, as a literal does, and Blade never wraps it (formalism 2.4) -- "
              + "declare the type Nat64")
    | Blade.Types.ETFloat32, SVFloat f ->
        let text = f.ToString("R", System.Globalization.CultureInfo.InvariantCulture)
        Some ($"{what} is the Float64 value {text}, and the width declared here is Float32: a float static is a constant of its own width, "
              + "and Blade converts nothing implicitly (formalism 2.4) -- declare it Float32, or convert explicitly with `Float32(..)`")
    | _ -> None

/// Hand a folded value to a declared width: the misfit is raised, a fitting
/// integer narrows / widens exactly, a Float32 widens exactly into a Float64;
/// anything else is left as it is (the explicit-cast converter is not used).
let private adaptToDeclaredWith (fixedValue: bool) (w: Blade.Types.ElemType) (v: StaticValue) (span: Span) (what: string) : StaticValue =
    match staticMisfitMessage w v what with
    | Some msg -> raise (StaticValueMisfit (span, msg))
    | None ->
        // G275: a FLOAT static is a constant of its own width (formalism 2.4),
        // so a Float32 value handed to a declared Float64 converts -- refused,
        // as its run-time twin is (only an integer static adapts its width;
        // a literal-only value never reaches here, it adapts by its spelling).
        (match w, v with
         | Blade.Types.ETFloat64, SVFloat32 f when fixedValue ->
             let text = f.ToString("R", System.Globalization.CultureInfo.InvariantCulture)
             raise (StaticValueMisfit (span,
                     $"{what} is the Float32 value {text}, and the width declared here is Float64: a float static is a constant of its own width, "
                     + "and Blade converts nothing implicitly (formalism 2.4) -- declare it Float64, or convert explicitly with `Float64(..)`"))
         | _ -> ())
        match w, v with
        | Blade.Types.ETInt32, SVInt n -> SVInt32 (int32 n)
        | Blade.Types.ETInt64, SVInt32 n -> SVInt (int64 n)
        | (Blade.Types.ETNat32 | Blade.Types.ETNat64), _ when (integerOf v).IsSome -> unsignedValue w (integerOf v).Value
        | Blade.Types.ETInt32, (SVNat32 _ | SVNat64 _) -> SVInt32 (int32 (integerOf v).Value)
        | Blade.Types.ETInt64, (SVNat32 _ | SVNat64 _) -> SVInt (int64 (integerOf v).Value)
        | Blade.Types.ETFloat64, SVFloat32 f -> SVFloat (float f)
        | _ -> v

let private adaptToDeclared w v span what = adaptToDeclaredWith true w v span what

let private literalMisfitLeaf (fw: Blade.Types.ElemType) (iw: Blade.Types.ElemType) (e: Expr) : (Span * Blade.Types.ElemType * string) option =
    let fitsI n = Blade.Types.LiteralDefaults.intFits iw n
    let fitsF f sp = Blade.Types.LiteralDefaults.floatLiteralFits fw f sp
    let rec go (e: Expr) =
        match e.Kind with
        | ExprKind.ExprLit (LitInt n) when WideIntLiterals.isWide e.Span ->
            if iw = Blade.Types.ETNat64 then None else Some (e.Span, iw, Blade.Types.LiteralDefaults.intTextAt n e.Span)
        | ExprKind.ExprLit (LitInt n) when not (fitsI n) -> Some (e.Span, iw, Blade.Types.LiteralDefaults.intText n)
        | ExprKind.ExprLit (LitFloat f) when not (fitsF f e.Span) -> Some (e.Span, fw, Blade.Types.LiteralDefaults.floatTextAt f e.Span)
        | AstNegIntLit n ->
            if fitsI (-n) then None else Some (e.Span, iw, Blade.Types.LiteralDefaults.negIntText n)
        | ExprKind.ExprUnaryOp (OpNeg, ({ Kind = ExprKind.ExprLit (LitFloat f) } as fl)) ->
            if fitsF f fl.Span then None else Some (e.Span, fw, "-" + Blade.Types.LiteralDefaults.floatTextAt f fl.Span)
        | ExprKind.ExprUnaryOp (_, x) -> go x
        | ExprKind.ExprBinOp (_, _, l, r) -> go l |> Option.orElseWith (fun () -> go r)
        | ExprKind.ExprApp (_, args) -> List.tryPick go args
        | _ -> None
    go e |> Option.orElseWith (fun () ->
        // an unsigned type judges the expression's value too (`0 - 5`)
        match snd (litWidthsAndValue e) with
        | Some (Choice1Of2 n) when Blade.Types.isUnsigned iw && (n.Sign < 0 || n > bigint (Blade.Types.LiteralDefaults.unsignedMax iw)) ->
            Some (e.Span, iw, string n)
        | _ -> None)

/// An operation on unsigned values: its exact result (a power's only as far as it
/// leaves the type) and the type it is computed in. None for an operation that
/// cannot leave the type or fails for another reason.
let private unsignedResult (op: BinOp) (lv: StaticValue) (rv: StaticValue) : (Blade.Types.ElemType * bigint) option =
    match unsignedOf lv, unsignedOf rv, integerOf lv, integerOf rv with
    | Some w, _, Some a, Some b when op = OpCaret && b.Sign >= 0 ->
        // (past exponent 64 every base above 1 has left the type)
        Some (w, bigint.Pow (a, (if a <= bigint.One then min 1 (int (min b bigint.One)) else int (min b (bigint 65)))))
    | Some lw, Some rw, Some a, Some b ->
        let w = if lw = rw then lw else Blade.Types.ETNat64
        (match op with
         | OpAdd -> Some (w, a + b)
         | OpSub -> Some (w, a - b)
         | OpMul -> Some (w, a * b)
         | _ -> None)
    | _ -> None

/// Two integers of different types in one static operation, one of them unsigned:
/// they meet as they do at run time (TypeCheckSupport.staticOperandsAsLiterals). An
/// integer static NAME takes the type of a partner that is none; of two names, or of
/// neither, the signed one takes the unsigned type, and Nat32 widens to Nat64
/// (evalBinOp). A value the type does not hold is refused, as a literal is.
let private meetUnsigned (span: Span) (op: BinOp) (lName: bool, lv: StaticValue) (rName: bool, rv: StaticValue) : StaticValue * StaticValue =
    let typeOf (v: StaticValue) =
        match v with
        | SVInt _ -> Some Blade.Types.ETInt64
        | SVInt32 _ -> Some Blade.Types.ETInt32
        | _ -> unsignedOf v
    let adapt (w: Blade.Types.ElemType) (v: StaticValue) =
        let n = (integerOf v).Value
        let lo, hi =
            match w with
            | Blade.Types.ETInt32 -> bigint System.Int32.MinValue, bigint System.Int32.MaxValue
            | Blade.Types.ETInt64 -> bigint System.Int64.MinValue, bigint System.Int64.MaxValue
            | _ -> bigint.Zero, bigint (Blade.Types.LiteralDefaults.unsignedMax w)
        if n < lo || n > hi then
            let name = Blade.Types.castNameOf w
            raise (StaticValueMisfit (span,
                    $"the compile-time value {n} meets a {name} value in a static expression, and {name} does not hold it: an integer static takes "
                    + "its partner's type only when its value fits, as a literal does (formalism 2.4) -- convert one of them with the type in call position"))
        match w with
        | Blade.Types.ETInt32 -> SVInt32 (int32 n)
        | Blade.Types.ETInt64 -> SVInt (int64 n)
        | _ -> unsignedValue w n
    match op with
    | OpAdd | OpSub | OpMul | OpDiv | OpMod | OpEq | OpNeq | OpLt | OpLe | OpGt | OpGe ->
        let l, lu = quantityParts lv
        let r, ru = quantityParts rv
        (match typeOf l, typeOf r with
         | Some lt, Some rt when lt <> rt && (Blade.Types.isUnsigned lt || Blade.Types.isUnsigned rt) ->
             if lName && not rName then withUnit lu (adapt rt l), rv
             elif rName && not lName then lv, withUnit ru (adapt lt r)
             elif not (Blade.Types.isUnsigned lt) then withUnit lu (adapt rt l), rv
             elif not (Blade.Types.isUnsigned rt) then lv, withUnit ru (adapt lt r)
             else lv, rv
         | _ -> lv, rv)
    | _ -> lv, rv

/// Does this integer operation (`+ - * ^`, signed or unsigned) leave the width it
/// is computed at, so that its value is the wrapped one? An Int32 beside an Int64 is
/// computed at Int64, as evalBinOp computes it.
let private leavesWidth (op: BinOp) (lv: StaticValue) (rv: StaticValue) : bool =
    let leaves32 (r: int64) = int64 (int32 r) <> r
    let powLeaves (lo: int64) (hi: int64) (a: int64) (e: int64) =
        if e <= 1L || (a >= -1L && a <= 1L) then false
        elif e > 63L then true
        else
            let v = System.Numerics.BigInteger.Pow (System.Numerics.BigInteger a, int e)
            v < System.Numerics.BigInteger lo || v > System.Numerics.BigInteger hi
    let exponent = match rv with SVInt32 n -> Some (int64 n) | SVInt n -> Some n | _ -> None
    match unsignedResult op lv rv with
    | Some (w, n) -> n.Sign < 0 || n > bigint (Blade.Types.LiteralDefaults.unsignedMax w)
    | None ->
    match op, lv, rv, exponent with
    | OpAdd, SVInt32 a, SVInt32 b, _ -> leaves32 (int64 a + int64 b)
    | OpSub, SVInt32 a, SVInt32 b, _ -> leaves32 (int64 a - int64 b)
    | OpMul, SVInt32 a, SVInt32 b, _ -> leaves32 (int64 a * int64 b)
    | OpCaret, SVInt32 a, _, Some e -> powLeaves (int64 System.Int32.MinValue) (int64 System.Int32.MaxValue) (int64 a) e
    | OpCaret, SVInt a, _, Some e -> powLeaves System.Int64.MinValue System.Int64.MaxValue a e
    | (OpAdd | OpSub | OpMul), (SVInt _ | SVInt32 _), (SVInt _ | SVInt32 _), Some b ->
        let a = match lv with SVInt32 n -> int64 n | SVInt n -> n | _ -> 0L
        (match op with
         | OpAdd ->
             let r = a + b
             ((a ^^^ r) &&& (b ^^^ r)) < 0L
         | OpSub ->
             let r = a - b
             ((a ^^^ b) &&& (a ^^^ r)) < 0L
         | _ ->
             let mutable low = 0L
             let high = System.Math.BigMul (a, b, &low)
             high <> (low >>> 63))
    | _ -> false

/// A static's value read by name, at the width `Widths` and with the unit
/// `Quantities` record for it.
let atWidth (width: Blade.Types.ElemType option) (v: StaticValue) : StaticValue =
    match width, v with
    | Some Blade.Types.ETFloat32, SVFloat f -> SVFloat32 (float32 f)
    | Some Blade.Types.ETInt32, SVInt n -> SVInt32 (int32 n)
    | Some Blade.Types.ETNat32, SVInt n -> SVNat32 (uint32 n)
    | Some Blade.Types.ETNat64, SVInt n -> SVNat64 (uint64 n)
    | _ -> v

let atRecordedWidth (env: StaticEnv) (name: string) (v: StaticValue) : StaticValue =
    if env.Locals.Contains name then v else
    match Map.tryFind name env.Quantities with
    // (A reader that rebinds a name itself is answered by its own value.)
    | Some q when normalizeStatic q = normalizeStatic v -> q
    | _ -> atWidth (Map.tryFind name env.Widths) v

/// `__signed(e)`, written by signedStatics alone: an unsigned value as the signed one of the same
/// number, any other value as it is.
[<Literal>]
let signedCallMarker = "__signed"

let private signedValue (v: StaticValue) : StaticValue =
    let x, u = quantityParts v
    if (unsignedOf x).IsSome then withUnit u (normalizeStatic x) else v

/// The `where` clause of a `static struct` reads what it names as signed Int64, whatever
/// unsigned type it has (formalism 2.4, decision G827): one clause is one predicate, as a
/// domain, in a fold and on a value built at run time. The fields are the caller's to
/// read so. This writes `Int64(n)` for every unsigned static `n` of the clause; `past` hears
/// of one whose value Int64 does not hold. With `calls`, for the evaluator alone, the result of
/// a static function is read so too (signedCallMarker).
let signedStatics (env: StaticEnv) (calls: bool) (past: string -> StaticValue -> unit) (fields: Set<string>) (clause: Expr) : Expr =
    let unsignedStatic (name: string) =
        match Map.tryFind name env.Values with
        | Some v when not (env.Locals.Contains name) ->
            let v = fst (quantityParts (atRecordedWidth env name v))
            if (unsignedOf v).IsSome then Some v else None
        | _ -> None
    let read (e: Expr) (name: string) =
        match unsignedStatic name with
        | Some v ->
            (match normalizeStatic v with
             | SVInt _ -> ()
             | _ -> past name v)
            { e with Kind = ExprKind.ExprApp ({ e with Kind = ExprKind.ExprVar (Blade.Types.castNameOf Blade.Types.ETInt64) }, [ e ]) }
        | None -> e
    let rec go (e: Expr) =
        match e.Kind with
        | ExprKind.ExprVar n when not (fields.Contains n) -> read e n
        | ExprKind.ExprField ({ Kind = ExprKind.ExprVar o }, f) when not (fields.Contains o) -> read e $"{o}.{f}"
        | ExprKind.ExprField (o, f) -> { e with Kind = ExprKind.ExprField (go o, f) }
        | ExprKind.ExprApp (f, args) ->
            let call = { e with Kind = ExprKind.ExprApp (f, List.map go args) }
            (match f.Kind with
             | ExprKind.ExprVar name when calls && env.Functions.ContainsKey name ->
                 { e with Kind = ExprKind.ExprApp ({ e with Kind = ExprKind.ExprVar signedCallMarker }, [ call ]) }
             | _ -> call)
        | ExprKind.ExprBinOp (m, op, l, r) -> { e with Kind = ExprKind.ExprBinOp (m, op, go l, go r) }
        | ExprKind.ExprUnaryOp (op, x) -> { e with Kind = ExprKind.ExprUnaryOp (op, go x) }
        | ExprKind.ExprIf (c, t, f) -> { e with Kind = ExprKind.ExprIf (go c, go t, go f) }
        | ExprKind.ExprTuple es -> { e with Kind = ExprKind.ExprTuple (List.map go es) }
        | ExprKind.ExprArrayLit es -> { e with Kind = ExprKind.ExprArrayLit (List.map go es) }
        | ExprKind.ExprTyped (x, t) -> { e with Kind = ExprKind.ExprTyped (go x, t) }
        | _ -> e
    go clause

/// Bind a name inside the fold.
let private bindLocal (name: string) (v: StaticValue) (env: StaticEnv) : StaticEnv =
    { env with Values = Map.add name v env.Values; Locals = Set.add name env.Locals
               RuntimeLocals = Map.remove name env.RuntimeLocals; LocalTypes = Map.remove name env.LocalTypes }

/// Bind a name inside the fold to a value only the run has.
let private bindRuntimeLocal (name: string) (facts: RuntimeFacts) (env: StaticEnv) : StaticEnv =
    { env with Values = Map.remove name env.Values; Locals = Set.add name env.Locals
               RuntimeLocals = Map.add name facts env.RuntimeLocals; LocalTypes = Map.remove name env.LocalTypes }

/// Record the type of `name`, just bound to the folded value of `e`, where the value
/// does not say it.
let private withTypeOf (scope: StaticEnv) (name: string) (v: StaticValue) (e: Expr) (env: StaticEnv) : StaticEnv =
    match v, scope.TypeReads with
    | SVCells _, Some reads ->
        (match reads.Argument scope e with
         | Ok facts -> { env with LocalTypes = Map.add name facts.Type env.LocalTypes }
         | Error _ -> env)
    | _ -> env

/// The width a written type declares, where `declared` (its `declaredWidth`) could not
/// say: `Nat<u>` and `Nat32<u>` are the unsigned integers when `u` is a unit of the module,
/// and positions when it is an index type, signed and 64 and 32 bits wide.
let private declaredOrNatWithUnit (env: StaticEnv) (declared: Blade.Types.ElemType option) (t: TypeExpr option) : Blade.Types.ElemType option =
    let ofName (name: string) (isUnit: bool) =
        match name, isUnit with
        | "Nat32", true -> Some Blade.Types.ETNat32
        | "Nat32", false -> Some Blade.Types.ETInt32
        | _, true -> Some Blade.Types.ETNat64
        | _, false -> None
    let rec nat fuel (t: TypeExpr) =
        match t with
        | TyBounded (inner, _, _) -> nat fuel inner
        | TyNamed (("Nat" | "Nat32" | "Nat64") as n, [ TyUnitExpr _ ]) -> ofName n true
        | TyNamed (("Nat" | "Nat32" | "Nat64") as n, [ TyNamed (u, []) ]) | TyNamed (("Nat" | "Nat32" | "Nat64") as n, [ TyVar (u, Some _) ]) ->
            ofName n (env.Units.ContainsKey u)
        | TyNamed (n, []) when fuel > 0 ->
            (match Map.tryFind n env.Aliases with Some t' -> nat (fuel - 1) t' | None -> None)
        | _ -> None
    match declared, t with
    | None, Some t -> nat 32 t
    | _ -> declared

// ---- Units (G770) ----
// A fold computes on numbers WITH their units, by the rules the checker applies
// to the same expression at run time: `+`, `-` and comparisons convert to one
// magnitude, `*` and `/` compose, a transcendental and an exponent read a pure
// number, and an annotation converts, adopts or drops. A clash of DIMENSIONS is
// not judged here: the declaration is type-checked too, and that refusal is the
// one reported (TypeCheckInferDecl.checkStaticDecl).

/// What a written type says about the unit of a value.
type private WrittenUnit =
    /// Not a number's type, or one whose unit the fold cannot tell.
    | WuUnknown
    /// A number with no unit: the annotation drops the value's.
    | WuBare
    | WuUnit of Blade.Types.UnitSig

let rec private writtenUnit (env: StaticEnv) (fuel: int) (t: TypeExpr) : WrittenUnit =
    let ofArg (arg: TypeExpr) =
        let resolved =
            match arg with
            | TyNamed (n, []) when env.Units.ContainsKey n -> Ok env.Units[n]
            | TyNamed (n, []) -> Blade.Types.resolveUnitExpr env.Units (UnitNamed n)
            | TyUnitExpr ue -> Blade.Types.resolveUnitExpr env.Units ue
            | TyVar (n, Some k) -> Blade.Types.resolveUnitExpr env.Units (UnitPow (UnitNamed n, k))
            | _ -> Error (Blade.Types.UResolveUnknown "")
        match resolved with
        | Ok u -> WuUnit u
        | Error _ -> WuUnknown
    match t with
    | TyBounded (inner, _, _) -> writtenUnit env fuel inner
    | TyInt32 | TyInt64 | TyFloat32 | TyFloat64 | TyComplex64 | TyComplex128 -> WuBare
    | TyNamed (("Float32" | "Float64" | "Int32" | "Int64" | "Nat" | "Nat32" | "Nat64" | "Float" | "Int" | "Complex64" | "Complex128"), args) ->
        (match args with
         | [] -> WuBare
         | [ arg ] -> ofArg arg
         | _ -> WuUnknown)
    | TyNamed (n, []) when fuel > 0 ->
        (match Map.tryFind n env.Aliases with
         | Some t' -> writtenUnit env (fuel - 1) t'
         | None -> (match Map.tryFind n env.Units with Some u -> WuUnit u | None -> WuUnknown))
    | _ -> WuUnknown

/// `v`, of unit `src`, in the magnitude of `dst`: one factor, as
/// TypeCheckInferUnits.convertScaleFrom inserts. None where the checker refuses
/// (another dimension, a fraction of an integer).
let private convertMagnitude (src: Blade.Types.UnitSig) (dst: Blade.Types.UnitSig) (v: StaticValue) : StaticValue option =
    if not (Blade.Types.unitCompatible src dst) then None
    elif Blade.Types.unitSameScale src dst then Some v
    else
        let factor = Blade.Types.unitConversionFactor src dst
        let whole = factor.Den.IsOne && factor.Consts.IsEmpty && abs factor.Num <= bigint System.Int64.MaxValue
        match v with
        | SVFloat f -> Some (SVFloat (f * Blade.Types.scaleToFloat factor))
        | SVFloat32 f -> Some (SVFloat32 (f * float32 (Blade.Types.scaleToFloat factor)))
        | SVInt n when whole -> Some (SVInt (n * int64 factor.Num))
        | SVInt32 n when whole -> Some (SVInt32 (n * int32 (int64 factor.Num)))
        | SVNat32 _ | SVNat64 _ when whole -> Some (unsignedValue (unsignedOf v).Value ((integerOf v).Value * factor.Num))
        | _ -> None

/// A value under a written type: converted to its magnitude, given its unit when
/// it has none, and stripped by a type that names no unit.
let private meetAnnotation (env: StaticEnv) (annot: TypeExpr option) (v: StaticValue) : StaticValue =
    let rec meetIn (seen: Set<string>) (t: TypeExpr) (v: StaticValue) =
        let meet = meetIn seen
        match t, v with
        | TyTuple ts, SVTuple vs when ts.Length = vs.Length -> SVTuple (List.map2 meet ts vs)
        | TyArray (element, _), SVArray vs ->
            let rec cells v = match v with SVArray vs -> SVArray (List.map cells vs) | v -> meet element v
            SVArray (List.map cells vs)
        | TyNamed (n, []), SVArray _ when env.Aliases.ContainsKey n && not (Set.contains n seen) -> meetIn (Set.add n seen) env.Aliases[n] v
        | _ ->
            let x, u = quantityParts v
            match writtenUnit env 32 t, u with
            | WuUnknown, _ -> v
            | WuBare, _ -> x
            | WuUnit dst, None -> withUnit (Some dst) x
            | WuUnit dst, Some src ->
                (match convertMagnitude src dst x with
                 | Some x' -> withUnit (Some dst) x'
                 | None -> v)
    match annot with
    | Some t -> meetIn Set.empty t v
    | None -> v

/// A pure number from one that may carry a magnitude (a percentage, km / meter).
let private pureStatic (v: StaticValue) : StaticValue =
    match v with
    | SVQuantity (x, u) when (Blade.Types.unitNormalize u).Dims.IsEmpty ->
        let x = match x with SVInt n -> SVFloat (float n) | SVInt32 n -> SVFloat (float n) | SVNat32 n -> SVFloat (float n) | SVNat64 n -> SVFloat (float n) | _ -> x
        convertMagnitude { u with Nominal = None } Blade.Types.unitDimensionless x |> Option.defaultValue x
    | SVQuantity (x, _) -> x
    | _ -> v

/// The integer a `^` exponent is written as (the checker's staticPowExponent):
/// the only one that gives a power with a unit a unit.
let rec private writtenPower (e: Expr) : int option =
    match e.Kind with
    | ExprKind.ExprLit (LitInt n) when abs n <= 1024L -> Some (int n)
    | ExprKind.ExprLit (LitFloat f) when System.Double.IsFinite f && f = floor f && abs f <= 1024.0 -> Some (int f)
    | ExprKind.ExprUnaryOp (OpNeg, x) -> writtenPower x |> Option.map (~-)
    | _ -> None

let private refuseMisfit (fw: Blade.Types.ElemType) (iw: Blade.Types.ElemType) (e: Expr) =
    match literalMisfitLeaf fw iw e with
    | Some (sp, et, text) -> raise (LiteralMisfit (sp, et, text))
    | None -> ()

/// The registered name of a domain's static function (`ml`'s sizes, MLStatics.statName).
let private domainStatic (env: StaticEnv) (alias: string) (op: string) : string option =
    Map.tryFind alias env.DomainAliases
    |> Option.map (fun domain -> $"__{domain}_stat_{op}")
    |> Option.filter externalBuiltins.ContainsKey

/// The widths a literal-only expression folds at under a declared `w`: `w` in its own class, the
/// default in the other.
let private litWidthsUnder (w: Blade.Types.ElemType) (e: Expr) : Blade.Types.ElemType * Blade.Types.ElemType =
    let fw0, iw0 = litDefaultWidths e
    match w with
    | Blade.Types.ETFloat32 | Blade.Types.ETFloat64 -> w, iw0
    | Blade.Types.ETInt32 | Blade.Types.ETInt64 | Blade.Types.ETNat32 | Blade.Types.ETNat64 -> fw0, w
    | _ -> fw0, iw0

/// The evaluator proper. `depth` is the nesting level of THIS node; every
/// child is visited at `depth + 1`, and every visit costs one step out of
/// the shared pool. Both guards are checked before the node is looked at,
/// so a runaway is refused rather than half-evaluated.
let rec private evalCore (env: StaticEnv) (fuel: Fuel) (depth: int) (expr: Expr) : Result<StaticValue, string> =
    if depth > fuel.MaxDepth then
        Error $"Static evaluation: nesting depth limit exceeded ({fuel.MaxDepth} levels -- possible infinite recursion)"
    elif fuel.Left <= 0 then
        Error "Static evaluation: step limit exceeded (possible infinite recursion)"
    else
    // TAILCALLS-OFF: grows with the nesting of the folded expression and of static calls, under the
    // `maxDepth` budget above; the stack guard is the floor under that budget.
    StackGuard.check "static evaluation" expr.Span
    fuel.Left <- fuel.Left - 1
    match expr.Kind with
    // A LITERAL-ONLY subtree (literals, unary -, + - * / % ^, math
    // intrinsics over literal-only arguments) reached with nothing to adapt
    // it: each class at the WIDER of its leaves' defaults (round 6: two
    // literal-only operands join to the wider default), then evaluated at
    // that width throughout -- `0.1 * 3.0` under a Float32 default is two
    // float32 literals and a float32 product.
    | _ when isLitOnly expr ->
        let (fw, iw) = litDefaultWidths expr
        evalLitTree env fuel depth fw iw expr
    | ExprKind.ExprLit (LitBool b) -> Ok (SVBool b)
    | ExprKind.ExprLit (LitString s) -> Ok (SVString s)
    | ExprKind.ExprLit LitUnit -> Ok SVUnit

    | ExprKind.ExprVar name when env.RuntimeLocals.ContainsKey name ->
        Error $"Static evaluation: the value of '{name}' is known only at run time (a static expression may read its `rank`, its static `extents`, its `arity`)"

    // THE TYPE-LEVEL READS (formalism 5.4), answered by the checker.
    | ExprKind.ExprRank operand ->
        readType env (fun reads -> reads.Rank env operand |> Result.map SVInt)
    | ExprKind.ExprExtents operand ->
        readType env (fun reads ->
            reads.Extents env None operand |> Result.map (function
                | [ n ] -> SVInt n
                | ns -> SVTuple (ns |> List.map SVInt)))
    | ExprKind.ExprArity name ->
        match Map.tryFind name env.RuntimeLocals |> Option.bind _.Arity with
        | Some n -> Ok (SVInt (int64 n))
        | None -> Error $"Static evaluation: `arity({name})` is known only in an instance of the function whose pack '{name}' is"
    // `extents(e)[k]` asks for one length: the others may be known only at run time.
    | ExprKind.ExprTupleIndex (tuple, index) ->
        evalCore env fuel (depth + 1) index |> Result.map normalizeStatic |> Result.bind (fun k ->
            match k, tuple.Kind with
            | (SVInt32 _ | SVInt _), ExprKind.ExprExtents operand ->
                let k = match k with SVInt32 k -> int k | SVInt k -> int k | _ -> -1
                readType env (fun reads -> reads.Extents env (Some k) operand |> Result.map (fun ns -> SVInt ns.Head))
            | (SVInt32 _ | SVInt _), _ ->
                let k = match k with SVInt32 k -> int k | SVInt k -> int k | _ -> -1
                evalCore env fuel (depth + 1) tuple |> Result.bind (function
                    | SVTuple vs when k >= 0 && k < vs.Length -> Ok vs[k]
                    | SVTuple vs -> Error $"Static evaluation: member {k} of a tuple of {vs.Length}"
                    | SVArray _ -> Error "Static evaluation: an array is subscripted with parentheses: write `a(i)`. Square brackets `t[k]` read a component of a tuple"
                    | _ -> Error "Static evaluation: `[]` reads a member of a tuple")
            | _ -> Error "Static evaluation: a tuple's member is named by an integer")

    | ExprKind.ExprVar name ->
        match Map.tryFind name env.Values |> Option.orElse (Map.tryFind name env.Quantities) with
        // A Float32 / Int32 static reads back at its width.
        | Some v -> Ok (atRecordedWidth env name v)
        | None ->
            if env.Unsettled.Contains name && not (env.Locals.Contains name) then
                Error $"Static evaluation: the static '{name}' reads a type, so it has a value only from its declaration on -- declare it above this use"
            else
            // Could be a static function used as a value (shouldn't happen normally)
            Error $"Static evaluation: undefined variable '{name}'"

    // `&&` / `||` SHORT-CIRCUIT, exactly as the runtime does (the interpreter's
    // IRAnd/IROr arms and C++ `&&`/`||`): the right operand is not visited
    // when the left one decides. Evaluating both meant `false && (1 / 0 == 1)`
    // was a static division-by-zero error while the same text at runtime is
    // simply `false` -- a guard changed meaning by being moved into a
    // `let static`.
    | ExprKind.ExprBinOp (_, OpAnd, l, r) ->
        evalCore env fuel (depth + 1) l |> Result.bind (fun lv ->
            match lv with
            | SVBool false -> Ok (SVBool false)
            | SVBool true ->
                evalCore env fuel (depth + 1) r |> Result.bind (fun rv -> evalBinOp OpAnd lv rv)
            | _ -> Error (sprintf "Static evaluation: cannot apply %s to %s" (Blade.StableKey.text OpAnd) (Blade.StableKey.text lv)))
    | ExprKind.ExprBinOp (_, OpOr, l, r) ->
        evalCore env fuel (depth + 1) l |> Result.bind (fun lv ->
            match lv with
            | SVBool true -> Ok (SVBool true)
            | SVBool false ->
                evalCore env fuel (depth + 1) r |> Result.bind (fun rv -> evalBinOp OpOr lv rv)
            | _ -> Error (sprintf "Static evaluation: cannot apply %s to %s" (Blade.StableKey.text OpOr) (Blade.StableKey.text lv)))

    // A literal-only operand beside a non-literal one ADAPTS (as a whole) to
    // the width its partner fixes, within its class (round 6 rule 5): the
    // partner is evaluated first, then the literal subtree at its width.
    // `^` is NOT a partner seam: base and exponent keep their own widths
    // (the exponent is polymorphic; `x ^ int` keeps the base's type), so a
    // `^` with exactly one literal-only side falls to the plain arm below,
    // where that side folds at its own default -- the checker's typing.
    | ExprKind.ExprBinOp (_, op, l, r) when op <> OpCaret && isLitOnly l <> isLitOnly r ->
        let litSide, other = if isLitOnly l then l, r else r, l
        evalCore env fuel (depth + 1) other |> Result.bind (fun ov ->
            let (fw0, iw0) = litDefaultWidths litSide
            let fw = match fst (quantityParts ov) with SVFloat32 _ -> Blade.Types.ETFloat32 | SVFloat _ -> Blade.Types.ETFloat64 | _ -> fw0
            let iw = match fst (quantityParts ov) with SVInt32 _ -> Blade.Types.ETInt32 | SVInt _ -> Blade.Types.ETInt64 | v -> unsignedOf v |> Option.defaultValue iw0
            refuseMisfit fw iw litSide
            evalLitTree env fuel (depth + 1) fw iw litSide |> Result.bind (fun lv' ->
                let lv, rv = if isLitOnly l then lv', ov else ov, lv'
                evalQuantityOp env fuel op r lv rv))
    | ExprKind.ExprBinOp (_, op, l, r) ->
        // Both operands are visited at depth + 1 and BOTH draw from the same
        // step pool. Under the old `fuel - 1`-per-child threading they each
        // received a private copy of the parent's remainder, which is what
        // made the budget a depth bound with a step bound's name.
        evalCore env fuel (depth + 1) l |> Result.bind (fun lv ->
        evalCore env fuel (depth + 1) r |> Result.bind (fun rv ->
            // G275, THE MIXING RULE AT COMPILE TIME (formalism 2.4): two FIXED
            // values (neither literal-only) of different float widths, or an
            // integer beside a float, would be converted -- refused as the
            // run-time operator is (an integer static adapts its WIDTH, never
            // its class; `^` keeps its polymorphic exponent).
            (if not (isLitOnly l) && not (isLitOnly r) then
                let floatW (v: StaticValue) = match fst (quantityParts v) with SVFloat32 _ -> Some 32 | SVFloat _ -> Some 64 | _ -> None
                let isIntV (v: StaticValue) = (integerOf (fst (quantityParts v))).IsSome
                let mixMsg =
                    match op with
                    | OpAdd | OpSub | OpMul | OpDiv | OpMod
                    | OpEq | OpNeq | OpLt | OpLe | OpGt | OpGe ->
                        (match floatW lv, floatW rv with
                         | Some a, Some b when a <> b -> Some $"a Float{min a b} value meets a Float{max a b} value"
                         | Some a, None when isIntV rv -> Some $"an integer value meets a Float{a} value"
                         | None, Some b when isIntV lv -> Some $"an integer value meets a Float{b} value"
                         | _ -> None)
                    | _ -> None
                match mixMsg with
                | Some m ->
                    raise (StaticValueMisfit (expr.Span,
                            $"implicit numeric conversion at compile time: {m} in a static expression, and Blade converts nothing implicitly "
                            + "(formalism 2.4: a float static is a constant of its own width) -- convert one operand explicitly (`Float64(..)`)"))
                | None -> ())
            let isStaticName (e: Expr) =
                match e.Kind with
                | ExprKind.ExprVar n -> not (env.Locals.Contains n) && not (env.RuntimeLocals.ContainsKey n)
                | _ -> false
            let lv, rv = meetUnsigned expr.Span op (isStaticName l, lv) (isStaticName r, rv)
            evalQuantityOp env fuel op r lv rv))

    | ExprKind.ExprUnaryOp (op, e) ->
        evalCore env fuel (depth + 1) e |> Result.bind (fun v ->
            (match op, unsignedOf (fst (quantityParts v)) with
             | OpNeg, Some w when fst (quantityParts v) <> unsignedValue w bigint.Zero -> fuel.Wrapped <- true
             | _ -> ())
            evalNeg op v)

    // Syntactic builtins (`idx_card(R)`): the argument names a DECLARATION,
    // so it is handed over unevaluated. Checked before the static-function
    // and evaluated-args paths -- see registerSyntacticStaticBuiltin.
    | ExprKind.ExprApp ({ Kind = ExprKind.ExprVar fname }, args) when (trySyntacticBuiltin fname).IsSome ->
        (trySyntacticBuiltin fname).Value env fuel.Left args

    // A WIDTH CAST folds (round 6 rule 7): a literal-only operand takes the
    // cast's width within its class (`Float64(0.1)` is the double nearest
    // 0.1, never the Float32 0.1 widened) and must fit it; anything else converts once from
    // its own width -- the runtime's static_cast, BL8014's range refusal
    // included.
    | ExprKind.ExprApp ({ Kind = ExprKind.ExprVar ("Float32" | "Float64" | "Int32" | "Int64" | "Nat" | "Nat32" | "Nat64" as cast) }, [ arg ])
            when not (Map.containsKey cast env.Functions) ->
        let target = castTarget cast
        let operand =
            if isLitOnly arg then
                let fw, iw = litWidthsUnder target arg
                // (a literal under a cast the user wrote must fit it, as under an annotation: decision D15)
                if UserCasts.isUserCast expr.Span then refuseMisfit fw iw arg
                evalLitTree env fuel (depth + 1) fw iw arg
            else evalCore env fuel (depth + 1) arg
        operand |> Result.bind (fun v ->
            // (a cast changes the width, not the quantity)
            let v, u = quantityParts v
            (match target, v with
             | Blade.Types.ETInt32, SVInt n when int64 (int32 n) <> n -> fuel.Wrapped <- true
             | (Blade.Types.ETInt32 | Blade.Types.ETInt64 | Blade.Types.ETNat32 | Blade.Types.ETNat64), _
                     when (staticMisfitMessage target v "").IsSome -> fuel.Wrapped <- true
             | _ -> ())
            convertStatic target v |> Result.map (withUnit u))
    | ExprKind.ExprApp ({ Kind = ExprKind.ExprVar marker }, [ call ]) when marker = signedCallMarker ->
        evalCore env fuel (depth + 1) call |> Result.map signedValue
    // `a(i, j)`: an array is a function of its indices.
    | ExprKind.ExprApp ({ Kind = ExprKind.ExprVar name } as head, args) when namesArray env name ->
        evalCore env fuel (depth + 1) head |> Result.bind (evalSubscript env fuel depth args)
    | ExprKind.ExprApp ({ Kind = ExprKind.ExprVar fname }, args) ->
        match Map.tryFind fname env.Functions with
        | Some funcDef ->
            env.CalledFunctions.Value <- Set.add fname env.CalledFunctions.Value
            // An imported function's written types name the units and the types of the
            // module that declares it (`Homes`).
            let declEnv = Map.tryFind fname env.Homes |> Option.defaultValue env
            // R28: an argument meets its parameter's DECLARED width as at run
            // time -- a literal-only argument adapts to it (a leaf that does
            // not fit is refused at the leaf), a folded value adapts only when
            // it fits (adaptToDeclared); an unannotated parameter takes the
            // value as it is.
            let evalArg (i: int) (a: Expr) =
                match declaredOrNatWithUnit declEnv (List.tryItem i funcDef.ParamWidths |> Option.flatten) (List.tryItem i funcDef.ParamTypes |> Option.flatten) with
                | Some w when isLitOnly a ->
                    let fw, iw = litWidthsUnder w a
                    refuseMisfit fw iw a
                    evalLitTree env fuel (depth + 1) fw iw a
                | Some w ->
                    evalCore env fuel (depth + 1) a
                    |> Result.map (fun v ->
                        let x, u = quantityParts v
                        withUnit u (adaptToDeclared w x a.Span $"argument {i + 1} of '{fname}'"))
                | None -> evalUnderAggregate env fuel (depth + 1) (List.tryItem i funcDef.ParamTypes |> Option.flatten) a
            let evalArg i a =
                evalArg i a |> Result.map (meetAnnotation declEnv (List.tryItem i funcDef.ParamTypes |> Option.flatten))
            let bounded (who: string) (t: TypeExpr option) (v: StaticValue) =
                match boundViolated declEnv fuel (depth + 1) t v with
                | Some side -> Error $"Bound violation in '{who} of {fname}' ({side})"
                | None -> Ok v
            let evalArg i a =
                evalArg i a |> Result.bind (fun v ->
                    match List.tryItem i funcDef.Params with
                    | Some p -> bounded $"parameter {p}" (List.tryItem i funcDef.ParamTypes |> Option.flatten) v
                    | None -> Ok v)
            // An argument only the run has: the body may read its type (formalism
            // 5.4). Its own failure to fold is the reason reported when it cannot
            // be left to the run.
            let argument (i: int) (a: Expr) : Result<Choice<StaticValue, RuntimeFacts>, string> =
                match evalArg i a with
                | Ok v -> Ok (Choice1Of2 v)
                | Error why ->
                    match env.TypeReads |> Option.map (fun reads -> reads.Argument env a) with
                    | Some (Ok facts) -> Ok (Choice2Of2 facts)
                    | _ -> Error why
            // The parameter a pack binds (`a: Poly<T^1>`) holds the arguments left
            // to it by the others; the fold knows their number.
            let pack =
                funcDef.ParamTypes |> List.tryFindIndex (function Some (TyPoly _) -> true | _ -> false)
                |> Option.filter (fun _ -> args.Length >= funcDef.Params.Length)
            let packed = match pack with Some _ -> args.Length - funcDef.Params.Length + 1 | None -> 1
            let argumentsR =
                let slot (i: int) (first: int) =
                    match pack with
                    | Some p when i = p ->
                        List.init packed (fun k -> argument i args[first + k])
                        |> List.fold (fun acc r -> acc |> Result.bind (fun () -> r |> Result.map ignore)) (Ok ())
                        |> Result.map (fun () -> Choice2Of2 { Type = Blade.Types.IRTUnit; Arity = Some packed })
                    | _ -> argument i args[first]
                match pack with
                | None -> args |> List.mapi argument
                | Some p -> funcDef.Params |> List.mapi (fun i _ -> slot i (if i <= p then i else i + packed - 1))
                |> List.fold (fun acc r -> acc |> Result.bind (fun xs -> r |> Result.map (fun x -> xs @ [ x ]))) (Ok [])
            let judged =
                argumentsR |> Result.bind (fun argVals ->
                    match env.TypeReads with
                    | Some reads when argVals |> List.exists _.IsChoice2Of2 -> reads.Call env expr |> Result.map (fun () -> argVals)
                    | _ -> Ok argVals)
            judged |> Result.bind (fun argVals ->
                if argVals.Length <> funcDef.Params.Length then
                    Error ($"Static function '{fname}' expects {funcDef.Params.Length} args, got {argVals.Length}")
                else
                    // A wrap inside the callee is part of the value it answers,
                    // as one inside a `let static` is: `Fuel.Wrapped` speaks of
                    // the expression folded, not of the callee's body.
                    let wrappedBefore = fuel.Wrapped
                    let answered (r: Result<StaticValue, string>) =
                        fuel.Wrapped <- wrappedBefore
                        r
                    // DEFINITION-SITE ENVIRONMENT: the body sees the module's
                    // statics (`Globals`) and its own parameters -- never the
                    // caller's parameters or block-locals, which `env.Values`
                    // also holds at this point. See `StaticEnv.Globals`. For
                    // an imported function that module is the one that
                    // declares it (`Homes`). A parameter carries its own
                    // width, not the one recorded for a static of its name.
                    let home = declEnv
                    let bodyEnv =
                        (funcDef.Params, argVals) ||> List.zip
                        |> List.fold (fun e (p, v) ->
                            match v with
                            | Choice1Of2 v ->
                                let bound = bindLocal p v e
                                (match pack, List.tryFindIndex ((=) p) funcDef.Params with
                                 | None, Some i -> withTypeOf env p v args[i] bound
                                 | _ -> bound)
                            | Choice2Of2 facts -> bindRuntimeLocal p facts e)
                            { home with Values = home.Globals; Locals = Set.empty; RuntimeLocals = Map.empty; LocalTypes = Map.empty; InCallee = true; UnitTarget = None }
                    // A CALLEE'S BODY IS A CHILD FOR DEPTH PURPOSES even
                    // though it is not one syntactically: it is entered from
                    // this frame and returns to it, so the stack grows exactly
                    // as it does for a real subexpression. Charging it is what
                    // makes an unbounded static recursion hit `maxDepth`.
                    // G275: a LITERAL-ONLY result (through transparent blocks:
                    // `= { 0.1 }`) adapts to the declared return width by its
                    // spelling and is folded AT that width -- never first at its
                    // default (an Int32 `65536 * 65536` would wrap); the block's
                    // statements still run, before it. Any other result is a
                    // fixed value (adaptToDeclared).
                    let rec resultExpr (e: Expr) =
                        match e.Kind with
                        | ExprKind.ExprBlock (_, Some fe) -> resultExpr fe
                        | _ -> e
                    let re = resultExpr funcDef.Body
                    let retWidth = declaredOrNatWithUnit declEnv funcDef.RetWidth funcDef.RetType
                    match retWidth with
                    | Some w when isLitOnly re ->
                        let rec statementsOnly (e: Expr) =
                            match e.Kind with
                            | ExprKind.ExprBlock (ss, Some fe) -> { e with Kind = ExprKind.ExprBlock (ss, Some (statementsOnly fe)) }
                            | _ -> { e with Kind = ExprKind.ExprLit (LitInt 0L) }
                        let pre =
                            match funcDef.Body.Kind with
                            | ExprKind.ExprBlock _ -> evalCore bodyEnv fuel (depth + 1) (statementsOnly funcDef.Body) |> Result.map ignore
                            | _ -> Ok ()
                        pre |> Result.bind (fun () ->
                            let fw, iw = litWidthsUnder w re
                            refuseMisfit fw iw re
                            evalLitTree bodyEnv fuel (depth + 1) fw iw re
                            |> Result.map (meetAnnotation declEnv funcDef.RetType)
                            |> Result.bind (bounded "the return value" funcDef.RetType))
                        |> answered
                    | _ ->
                    evalUnderAggregate bodyEnv fuel (depth + 1) funcDef.RetType funcDef.Body
                    |> Result.map (fun v ->
                        (match retWidth with
                         | Some w ->
                             let x, u = quantityParts v
                             withUnit u (adaptToDeclared w x funcDef.Body.Span $"the result of '{fname}'")
                         | None -> v)
                        |> meetAnnotation declEnv funcDef.RetType)
                    |> Result.bind (bounded "the return value" funcDef.RetType)
                    |> answered)
        | None ->
            // Try as a built-in static function
            evalBuiltin env fuel depth fname args

    // `Lib.f(..)` over `import Lib`: the call of the function imported under
    // that name.
    | ExprKind.ExprApp (({ Kind = ExprKind.ExprField ({ Kind = ExprKind.ExprVar alias }, f) } as head), args)
            when Map.containsKey $"{alias}.{f}" env.Functions ->
        evalCore env fuel depth { expr with Kind = ExprKind.ExprApp ({ head with Kind = ExprKind.ExprVar $"{alias}.{f}" }, args) }

    // `m.total_dim(S)` over `import ml as m`.
    | ExprKind.ExprApp ({ Kind = ExprKind.ExprField ({ Kind = ExprKind.ExprVar alias }, op) }, args)
            when not (env.Locals.Contains alias) && (domainStatic env alias op).IsSome ->
        evalBuiltin env fuel depth (domainStatic env alias op).Value args

    // Provider payload fold: `alias.read(root.vars.A)` where root is a
    // provider-backed binding (env.ProviderRoots). The registered reader
    // pulls the data through the provider at compile time -- the same
    // value the runtime read would produce, so folding is unobservable
    // except in cost. Matched by the "read" field name; the operand's root
    // decides the provider, so a non-provider `alias.read(...)` falls out
    // with foldProviderRead's steering error.
    | ExprKind.ExprApp ({ Kind = ExprKind.ExprField ({ Kind = ExprKind.ExprVar _alias }, "read") }, [inner]) ->
        foldProviderRead env inner

    | ExprKind.ExprApp (({ Kind = (ExprKind.ExprApp _ | ExprKind.ExprField _ | ExprKind.ExprArrayLit _ | ExprKind.ExprTupleIndex _) } as head), args) ->
        evalCore env fuel (depth + 1) head |> Result.bind (evalSubscript env fuel depth args)

    | ExprKind.ExprApp _ ->
        // Non-variable function position -- try evaluating
        Error "Static evaluation: unsupported function form in call"

    | ExprKind.ExprIf (cond, thenBr, elseBr) ->
        evalCore env fuel (depth + 1) cond |> Result.bind (fun cv ->
            match cv with
            | SVBool true -> evalCore env fuel (depth + 1) thenBr
            | SVBool false -> evalCore env fuel (depth + 1) elseBr
            | _ -> Error "Static evaluation: if condition must be Bool")

    | ExprKind.ExprTuple es ->
        evalArgs env fuel depth es |> Result.map SVTuple

    | ExprKind.ExprArrayLit es ->
        evalArrayLit env fuel depth None es

    | ExprKind.ExprLet (binding, body) ->
        evalBinding env fuel depth binding |> Result.bind (fun env' ->
            evalCore env' fuel (depth + 1) body)

    | ExprKind.ExprMatch (scrutinee, cases) ->
        evalCore env fuel (depth + 1) scrutinee |> Result.bind (fun sv ->
            evalMatch env fuel depth sv cases)

    | ExprKind.ExprBlock (stmts, finalExpr) ->
        evalBlock env fuel depth stmts finalExpr

    // Module-qualified static access (`M.k`): imported statics are seeded
    // into Values under their qualified name by checkModule's pre-pass --
    // consult that before treating the field access as a structural read.
    | ExprKind.ExprField ({ Kind = ExprKind.ExprVar objName }, field)
            when Map.containsKey $"{objName}.{field}" env.Values || Map.containsKey $"{objName}.{field}" env.Quantities ->
        let name = $"{objName}.{field}"
        Ok (match Map.tryFind name env.Values with
            | Some v -> atRecordedWidth env name v
            | None -> env.Quantities[name])

    | ExprKind.ExprField (obj, field) ->
        evalCore env fuel (depth + 1) obj |> Result.bind (fun ov ->
            match ov with
            | SVStruct (sname, sfields) ->
                match sfields |> List.tryFind (fun (fn, _) -> fn = field) with
                | Some (_, v) -> Ok v
                | None -> Error $"Static evaluation: struct {sname} has no field '{field}'"
            | _ -> Error $"Static evaluation: field access '{field}' not supported on static values")

    | ExprKind.ExprStruct (name, fields, spread) ->
        // Evaluate all field values, stored as an SVStruct (name + named
        // fields) so the folded value keeps nominal identity and splices
        // back as a designated struct literal. A `..base` spread folds the
        // base and inherits its missing fields by name. A CONSTRAINED
        // struct folding here runs its conjuncts with the field values
        // bound by name, failing the fold on violation (let-static
        // assertion semantics) instead of waiting for a runtime guard.
        // R28: a field's value meets the field's DECLARED width as at run time
        // -- a value that does not fit it (an Int64 static into an Int32
        // field, a Float64 into a Float32 one) is refused at the field's
        // expression instead of reaching the back end (BL9002 on master).
        let declaredFieldWidth (fn: string) =
            match Map.tryFind name env.Structs with
            | Some info ->
                info.FieldDecls |> List.tryFind (fun d -> d.Name = fn) |> Option.bind (fun d -> declaredOrNatWithUnit env (declaredWidth env.Aliases (Some d.Type)) (Some d.Type))
            | None -> None
        let checkField (fn: string) (v: StaticValue) (sp: Span) =
            match declaredFieldWidth fn |> Option.bind (fun w -> staticMisfitMessage w (fst (quantityParts v)) $"field '{fn}' of {name}") with
            | Some msg -> raise (StaticValueMisfit (sp, msg))
            | None -> ()
        let providedR =
            fields |> List.map (fun (fn, e) ->
                let declared =
                    Map.tryFind name env.Structs
                    |> Option.bind (fun info -> info.FieldDecls |> List.tryFind (fun d -> d.Name = fn))
                    |> Option.map _.Type
                // A literal takes the width its field declares (`x: Float64` holds the double
                // nearest 0.1); one that does not fit is `checkField`'s to refuse. An unsigned
                // field is read by the struct's clause, which has its own rule (gap G827).
                let fits w =
                    let fw, iw = litWidthsUnder w e
                    isLitOnly e && (literalMisfitLeaf fw iw e).IsNone
                let folded =
                    match declared, declaredWidth env.Aliases declared with
                    | Some t, Some (Blade.Types.ETFloat32 | Blade.Types.ETFloat64 | Blade.Types.ETInt32 | Blade.Types.ETInt64 as w)
                            when fits w ->
                        evalMember env fuel (depth + 1) t e
                    | Some _, None -> evalUnderAggregate env fuel (depth + 1) declared e
                    | _ -> evalCore env fuel (depth + 1) e
                folded |> Result.map (fun v ->
                    checkField fn v e.Span
                    // The field's declared type says its unit.
                    (fn, meetAnnotation env declared v)))
            |> List.fold (fun acc r ->
                acc |> Result.bind (fun xs -> r |> Result.map (fun x -> xs @ [x]))) (Ok [])
        let fieldValsR =
            providedR |> Result.bind (fun provided ->
                match spread with
                | None -> Ok provided
                | Some baseExpr ->
                    match Map.tryFind name env.Structs with
                    | None -> Error $"Static evaluation: cannot fold '..' spread for struct {name} (unknown field layout)"
                    | Some info ->
                        evalCore env fuel (depth + 1) baseExpr |> Result.bind (fun bv ->
                            match bv with
                            | SVStruct (_, bfields) when bfields.Length = info.Fields.Length ->
                                let providedNames = provided |> List.map fst
                                let inherited =
                                    bfields |> List.filter (fun (fn, _) -> not (List.contains fn providedNames))
                                Ok (provided @ inherited)
                            | SVCells bvals when bvals.Length = info.Fields.Length ->
                                let providedNames = provided |> List.map fst
                                let inherited =
                                    List.zip info.Fields bvals
                                    |> List.filter (fun (fn, _) -> not (List.contains fn providedNames))
                                Ok (provided @ inherited)
                            | _ -> Error $"Static evaluation: '..' spread base for struct {name} did not fold to a {info.Fields.Length}-field struct"))
        fieldValsR
        |> Result.bind (fun fieldVals ->
            // Field order follows DECLARATION order when known (the spread
            // path requires it, and splice-back emits C++ designated
            // initializers which demand it); plain literals with an
            // unknown layout keep written order.
            let orderedFields =
                match Map.tryFind name env.Structs with
                | Some info when info.Fields.Length = fieldVals.Length
                              && (info.Fields |> List.forall (fun f -> fieldVals |> List.exists (fun (fn, _) -> fn = f))) ->
                    info.Fields |> List.map (fun f -> fieldVals |> List.find (fun (fn, _) -> fn = f))
                | _ -> fieldVals
            let result = SVStruct (name, orderedFields)
            match Map.tryFind name env.Structs with
            | Some info when not info.Conjuncts.IsEmpty ->
                // (a static struct's fields are coordinates, signed: formalism 2.4)
                let coordinate v = if info.IsStatic then signedValue v else v
                let names = Set.ofList (List.map fst fieldVals)
                let conjuncts = if info.IsStatic then info.Conjuncts |> List.map (signedStatics env true (fun _ _ -> ()) names) else info.Conjuncts
                let pastInt64 =
                    if not info.IsStatic then None else
                    let named = info.Declared |> List.map collectFreeNames |> Set.unionMany
                    fieldVals |> List.tryFind (fun (fn, v) -> named.Contains fn && (unsignedOf (fst (quantityParts (coordinate v)))).IsSome)
                match pastInt64 with
                | Some (fn, v) ->
                    Error $"Constraint violation in {name} (static): field '{fn}' is {(integerOf (fst (quantityParts v))).Value}, and the where clause reads it as a signed Int64, which does not hold it"
                | None ->
                let bodyEnv =
                    fieldVals |> List.fold (fun e (fn, v) -> bindLocal fn (coordinate v) e) { env with UnitTarget = None }
                let total = conjuncts.Length
                let rec checkAll i cs =
                    match cs with
                    | [] -> Ok result
                    | (c: Expr) :: rest ->
                        if isPplLicenseConjunct c then checkAll (i + 1) rest
                        else
                            match evalCore bodyEnv fuel (depth + 1) c with
                            | Ok (SVBool true) -> checkAll (i + 1) rest
                            | Ok (SVBool false) ->
                                if total = 1 then Error $"Constraint violation in {name} (static)"
                                else Error $"Constraint violation in {name} (static, conjunct {i})"
                            | Ok _ -> Error $"constraint of {name} is not a boolean at compile time"
                            | Error why -> Error $"constraint of {name} cannot fold: {why}"
                checkAll 1 conjuncts
            | _ -> Ok result)

    | ExprKind.ExprRead inner ->
        // Legacy AST node (no longer produced by the parser); folds the
        // same way as the qualified-application form above.
        foldProviderRead env inner

    | _ ->
        Error "Static evaluation: unsupported expression form"

/// The cells of an array literal. They share one width per class, as the literal of a run-time
/// array does: a literal-only cell takes the width of the computed ones beside it, or the widest
/// default among them (`[1, 3000000000]` is Int64 throughout).
/// Under a written array type its element says the width and the unit.
and private evalArrayLit (env: StaticEnv) (fuel: Fuel) (depth: int) (element: TypeExpr option) (cells: Expr list) : Result<StaticValue, string> =
    let declared = declaredOrNatWithUnit env (declaredWidth env.Aliases element) element
    let rec leavesOf (e: Expr) =
        match e.Kind with
        | ExprKind.ExprArrayLit es -> es |> List.collect leavesOf
        | _ -> [ e ]
    let literal, computed = cells |> List.collect leavesOf |> List.partition isLitOnly
    let widest (wide: Blade.Types.ElemType) (narrow: Blade.Types.ElemType) ws = if List.contains wide ws then wide else narrow
    computed |> List.map (evalUnder env fuel (depth + 1) element) |> seqResults |> Result.bind (fun known ->
        let fixedWidth pick = known |> List.tryPick (quantityParts >> fst >> pick)
        let defaults = literal |> List.map litDefaultWidths
        let fw =
            (match declared with Some (Blade.Types.ETFloat32 | Blade.Types.ETFloat64) -> declared | _ -> None)
            |> Option.orElseWith (fun () -> fixedWidth (function SVFloat _ -> Some Blade.Types.ETFloat64 | SVFloat32 _ -> Some Blade.Types.ETFloat32 | _ -> None))
            |> Option.defaultWith (fun () -> defaults |> List.map fst |> widest Blade.Types.ETFloat64 Blade.Types.ETFloat32)
        let iw =
            (match declared with Some (Blade.Types.ETInt32 | Blade.Types.ETInt64 | Blade.Types.ETNat32 | Blade.Types.ETNat64) -> declared | _ -> None)
            |> Option.orElseWith (fun () -> fixedWidth (fun v -> match v with SVInt _ -> Some Blade.Types.ETInt64 | SVInt32 _ -> Some Blade.Types.ETInt32 | v -> unsignedOf v))
            |> Option.defaultWith (fun () -> defaults |> List.map snd |> widest Blade.Types.ETInt64 Blade.Types.ETInt32)
        // (the computed cells are known: each is taken back in its place)
        let mutable left = known
        let rec build (e: Expr) =
            match e.Kind with
            | ExprKind.ExprArrayLit es -> es |> List.map build |> seqResults |> Result.map SVArray
            | _ when isLitOnly e ->
                refuseMisfit fw iw e
                evalLitTree env fuel (depth + 1) fw iw e |> Result.map (meetAnnotation env element)
            | _ ->
                let v = left.Head
                left <- left.Tail
                Ok (meetAnnotation env element v)
        cells |> List.map build |> seqResults |> Result.map SVArray)

/// Is `name` an array the fold has? A local hides a function of its name.
and private namesArray (env: StaticEnv) (name: string) : bool =
    match Map.tryFind name env.Values with
    | Some (SVArray _) -> env.Locals.Contains name || not (env.Functions.ContainsKey name)
    | _ -> false

/// `a(i, j)` over a folded array: a cell, or a row where fewer indices are given.
and private evalSubscript (env: StaticEnv) (fuel: Fuel) (depth: int) (indices: Expr list) (value: StaticValue) : Result<StaticValue, string> =
    evalArgs env fuel depth indices |> Result.bind (fun at ->
        let rec go (v: StaticValue) (at: StaticValue list) =
            match v, at with
            | _, [] -> Ok v
            | SVArray cells, i :: rest ->
                (match integerOf (fst (quantityParts i)) with
                 | Some k when k.Sign >= 0 && k < bigint cells.Length -> go cells[int k] rest
                 | Some k -> Error $"Static evaluation: index {k} is outside an axis of length {cells.Length}"
                 | None -> Error "Static evaluation: an array is indexed by an integer")
            | SVTuple _, _ -> Error "Static evaluation: a tuple's component is read with square brackets: write `t[k]`"
            | _ -> Error "Static evaluation: this value takes no index"
        go value at)

/// A read of a type, if the checker is there to answer it.
and private readType (env: StaticEnv) (read: StaticTypeReader -> Result<StaticValue, string>) : Result<StaticValue, string> =
    match env.TypeReads with
    | Some reads -> read reads
    | None -> Error "Static evaluation: this reads a type, which is known once the program is checked"

/// The environment a `let` of the fold leaves. A plain name whose value only the
/// run has keeps the facts of its type.
and private evalBinding env fuel depth (binding: Binding) : Result<StaticEnv, string> =
    match evalUnder env fuel (depth + 1) binding.Type binding.Value, binding.Pattern.Kind, env.TypeReads with
    | Ok v, PatternKind.PatVar name, _ -> Ok (bindPattern env binding.Pattern v |> withTypeOf env name v binding.Value)
    | Ok v, _, _ -> Ok (bindPattern env binding.Pattern v)
    | Error why, PatternKind.PatVar name, Some reads ->
        (match reads.Argument env binding.Value with
         | Ok facts -> Ok (bindRuntimeLocal name facts env)
         | Error _ -> Error why)
    | Error why, _, _ -> Error why

/// The side of a written type's bound a folded number breaks, if any: the check a
/// call at run time makes (formalism 2.4). An endpoint that does not fold checks
/// nothing here.
and private boundViolated env fuel depth (annot: TypeExpr option) (v: StaticValue) : string option =
    let rec resolve n (t: TypeExpr) =
        match t with
        | TyNamed (a, []) when n > 0 && env.Aliases.ContainsKey a -> resolve (n - 1) env.Aliases[a]
        | _ -> t
    match annot |> Option.map (resolve 32) with
    | Some (TyBounded (_, lo, hi)) ->
        let holds (endpoint: Expr option) (inOrder: StaticValue -> StaticValue -> bool) =
            match endpoint with
            | None -> true
            | Some e ->
                match evalCore { env with Locals = Set.empty; Values = env.Globals; UnitTarget = None } fuel depth e with
                | Ok b -> inOrder (normalizeStatic b) (normalizeStatic v)
                | Error _ -> true
        let ordered (a: StaticValue) (b: StaticValue) =
            match a, b with
            | (SVInt _ | SVNat64 _), (SVInt _ | SVNat64 _) -> (integerOf a).Value <= (integerOf b).Value
            | SVFloat x, SVFloat y -> x <= y
            | _ -> true
        if not (holds lo ordered) then Some "min"
        elif not (holds hi (fun b x -> ordered x b)) then Some "max"
        else None
    | _ -> None

/// A value under a written type (`let x: Float64<meter> = ...`): the conversion
/// belongs to each value the expression can end in, as in
/// TypeCheckInfer.checkScaledValue, so an additive one converts its operands
/// straight to the annotation's magnitude.
and private evalUnder env fuel depth (annot: TypeExpr option) (e: Expr) : Result<StaticValue, string> =
    let rec written n (t: TypeExpr) =
        match t with
        | TyNamed (a, []) when n > 0 && env.Aliases.ContainsKey a -> written (n - 1) env.Aliases[a]
        | _ -> t
    match annot |> Option.map (written 32), e.Kind with
    | Some (TyArray (element, _)), ExprKind.ExprArrayLit cells -> evalArrayLit env fuel depth (Some element) cells
    | Some (TyTuple ts), ExprKind.ExprTuple es when ts.Length = es.Length ->
        List.map2 (evalMember env fuel (depth + 1)) ts es |> seqResults |> Result.map SVTuple
    | _ ->
    match annot |> Option.map (writtenUnit env 32) with
    | Some (WuUnit dst) ->
        // TAILCALLS-OFF: grows with the depth of nested branches; guarded by StackGuard.
        StackGuard.check "static evaluation" e.Span
        (match e.Kind with
         | ExprKind.ExprIf (cond, thenBr, elseBr) ->
             evalCore env fuel (depth + 1) cond |> Result.bind (fun cv ->
                 match cv with
                 | SVBool true -> evalUnder env fuel (depth + 1) annot thenBr
                 | SVBool false -> evalUnder env fuel (depth + 1) annot elseBr
                 | _ -> Error "Static evaluation: if condition must be Bool")
         | _ -> evalCore { env with UnitTarget = Some dst } fuel depth e |> Result.map (meetAnnotation env annot))
    | _ -> evalCore env fuel depth e |> Result.map (meetAnnotation env annot)

/// An array or tuple literal under the type a signature writes for it; any other expression as it is.
and private evalUnderAggregate env fuel depth (t: TypeExpr option) (e: Expr) : Result<StaticValue, string> =
    match t, e.Kind with
    | Some _, (ExprKind.ExprArrayLit _ | ExprKind.ExprTuple _) -> evalUnder env fuel depth t e
    | _ -> evalCore env fuel depth e

/// A component under the type written for it: a literal-only one takes its width.
and private evalMember env fuel depth (t: TypeExpr) (e: Expr) : Result<StaticValue, string> =
    match declaredOrNatWithUnit env (declaredWidth env.Aliases (Some t)) (Some t) with
    | Some w when isLitOnly e ->
        let fw, iw = litWidthsUnder w e
        refuseMisfit fw iw e
        evalLitTree env fuel depth fw iw e |> Result.map (meetAnnotation env (Some t))
    | _ -> evalUnder env fuel depth (Some t) e

/// A binary operation on numbers that may carry units (the checker's
/// TypeCheckInferUnits.unitRulesForOp, with the conversions its seams insert);
/// `r` is the right operand as written, for `^`.
and private evalQuantityOp env fuel (op: BinOp) (r: Expr) (lv: StaticValue) (rv: StaticValue) : Result<StaticValue, string> =
    let plain a b =
        if leavesWidth op a b then fuel.Wrapped <- true
        evalBinOp op a b
    let l, lu = quantityParts lv
    let rr, ru = quantityParts rv
    let structural = Option.map (fun (u: Blade.Types.UnitSig) -> { u with Nominal = None })
    match lu, ru with
    | None, None -> plain l rr
    | _ ->
    match op with
    | OpAdd | OpSub | OpMod | OpEq | OpNeq | OpLt | OpLe | OpGt | OpGe ->
        let natural =
            match lu, ru with
            | Some a, Some b -> Some (Blade.Types.unitJoin a b)
            | a, None -> a
            | None, b -> b
        let dst =
            match env.UnitTarget, natural with
            | Some t, Some n when Blade.Types.unitCompatible t n -> Some t
            | _ -> natural
        let toDst u x =
            match u, dst with
            | Some s, Some d -> convertMagnitude s d x |> Option.defaultValue x
            | _ -> x
        plain (toDst lu l) (toDst ru rr) |> Result.map (withUnit dst)
    | OpMul ->
        plain l rr |> Result.map (withUnit (match lu, ru with
                                            | Some a, Some b -> Some (Blade.Types.unitMul a b)
                                            | a, None -> structural a
                                            | None, b -> structural b))
    | OpDiv ->
        plain l rr |> Result.map (withUnit (match lu, ru with
                                            | Some a, Some b -> Some (Blade.Types.unitDiv a b)
                                            | a, None -> structural a
                                            | None, Some b -> Some (Blade.Types.unitDiv Blade.Types.unitDimensionless b)))
    | OpCaret ->
        let e = pureStatic rv
        (match lu, writtenPower r with
         | Some u, Some n -> plain l e |> Result.map (withUnit (Some (Blade.Types.unitPow u n)))
         | _ -> plain (pureStatic lv) e)
    | _ -> plain l rr

/// Unary `-` / `!` on a folded value, at the operand's width (an Int32
/// negation wraps: -MIN is MIN).
and private evalNeg (op: UnaryOp) (v: StaticValue) : Result<StaticValue, string> =
    match op, v with
    | _, SVQuantity (x, u) -> evalNeg op x |> Result.map (withUnit (Some u))
    | OpNeg, SVInt n -> Ok (SVInt (-n))
    | OpNeg, SVFloat f -> Ok (SVFloat (-f))
    | OpNeg, SVInt32 n -> Ok (SVInt32 (0 - n))
    | OpNeg, (SVNat32 _ | SVNat64 _) -> Ok (unsignedValue (unsignedOf v).Value (-(integerOf v).Value))
    | OpNeg, SVFloat32 f -> Ok (SVFloat32 (-f))
    | OpNot, SVBool b -> Ok (SVBool (not b))
    | _ -> Error (sprintf "Static evaluation: cannot apply %s to %s" (Blade.StableKey.text op) (Blade.StableKey.text v))

/// Evaluate a LITERAL-ONLY subtree (isLitOnly) with its float literals at
/// width `fw` and its integer literals at width `iw`. A float literal's value
/// is float32(double(text)) at Float32 -- the double the lexer kept, rounded
/// once -- which is exactly the literal every lane emits.
and private evalLitTree env fuel depth (fw: Blade.Types.ElemType) (iw: Blade.Types.ElemType) (e: Expr) : Result<StaticValue, string> =
    let recur = evalLitTree env fuel (depth + 1) fw iw
    match e.Kind with
    | ExprKind.ExprLit (LitInt n) when Blade.Types.isUnsigned iw || WideIntLiterals.isWide e.Span ->
        if iw = Blade.Types.ETNat32 && not (Blade.IR.fitsNat32 n) then fuel.Wrapped <- true
        Ok (if iw = Blade.Types.ETNat32 then SVNat32 (uint32 n)
            elif iw = Blade.Types.ETInt32 then SVInt32 (int32 n)
            elif iw = Blade.Types.ETInt64 then SVInt n
            else SVNat64 (uint64 n))
    | ExprKind.ExprLit (LitInt n) ->
        if iw = Blade.Types.ETInt32 && int64 (int32 n) <> n then fuel.Wrapped <- true
        Ok (if iw = Blade.Types.ETInt32 then SVInt32 (int32 n) else SVInt n)
    | ExprKind.ExprLit (LitFloat f) ->
        Ok (if fw = Blade.Types.ETFloat32 then SVFloat32 (float32 f) else SVFloat f)
    | ExprKind.ExprUnaryOp (op, x) -> recur x |> Result.bind (evalNeg op)
    | ExprKind.ExprBinOp (_, op, l, r) ->
        recur l |> Result.bind (fun lv -> recur r |> Result.bind (fun rv ->
            if leavesWidth op lv rv then fuel.Wrapped <- true
            evalBinOp op lv rv))
    | ExprKind.ExprApp ({ Kind = ExprKind.ExprVar fname }, args) ->
        args |> List.map recur |> seqResults |> Result.bind (applyBuiltin fname)
    | _ -> evalCore env fuel depth e

/// `depth` here (and in evalMatch/evalBlock/evalBuiltin below) is the depth of
/// the PARENT node; the arguments themselves are its children, hence + 1.
and private evalArgs env fuel depth (args: Expr list) : Result<StaticValue list, string> =
    args |> List.map (evalCore env fuel (depth + 1)) |> seqResults

and private seqResults (results: Result<StaticValue, string> list) : Result<StaticValue list, string> =
    results |> List.fold (fun acc r ->
        match acc, r with
        | Ok xs, Ok x -> Ok (xs @ [x])
        | Error e, _ -> Error e
        | _, Error e -> Error e) (Ok [])

and bindPattern (env: StaticEnv) (pat: Pattern) (value: StaticValue) : StaticEnv =
    match pat.Kind with
    | PatternKind.PatVar name -> bindLocal name value env
    | PatternKind.PatTuple pats ->
        match value with
        | SVCells vs when vs.Length = pats.Length ->
            (pats, vs) ||> List.zip |> List.fold (fun e (p, v) -> bindPattern e p v) env
        // Positional destructure of a folded struct -- the pre-SVStruct
        // behavior (structs folded as bare tuples), kept for compatibility.
        | SVStruct (_, fs) when fs.Length = pats.Length ->
            (pats, fs |> List.map snd) ||> List.zip |> List.fold (fun e (p, v) -> bindPattern e p v) env
        | _ -> env
    | PatternKind.PatStruct (_, fieldPats) ->
        match value with
        | SVStruct (_, fs) ->
            fieldPats |> List.fold (fun e (fn, p) ->
                match fs |> List.tryFind (fun (n, _) -> n = fn) with
                | Some (_, v) -> bindPattern e p v
                | None -> e) env
        | _ -> env
    | PatternKind.PatTyped (p, _) -> bindPattern env p value
    | PatternKind.PatWildcard -> env
    | _ -> env  // other patterns: no binding in static context

and private evalMatch env fuel depth (scrutinee: StaticValue) (cases: MatchCase list) : Result<StaticValue, string> =
    match cases with
    | [] -> Error "Static evaluation: no matching case in match expression"
    | case :: rest ->
        match tryMatchPattern scrutinee case.Pattern with
        | Some bindings ->
            let env' = bindings |> List.fold (fun e (n, v) -> bindLocal n v e) env
            // Check guard if present
            match case.Guard with
            | Some guard ->
                evalCore env' fuel (depth + 1) guard |> Result.bind (fun gv ->
                    match gv with
                    | SVBool true -> evalCore env' fuel (depth + 1) case.Body
                    | SVBool false -> evalMatch env fuel depth scrutinee rest
                    | _ -> Error "Static evaluation: match guard must be Bool")
            | None ->
                evalCore env' fuel (depth + 1) case.Body
        | None ->
            evalMatch env fuel depth scrutinee rest

and tryMatchPattern (value: StaticValue) (pat: Pattern) : (string * StaticValue) list option =
    match pat.Kind with
    | PatternKind.PatWildcard -> Some []
    | PatternKind.PatVar name -> Some [(name, value)]
    | PatternKind.PatLit lit ->
        let matches =
            match lit, fst (quantityParts value) with
            | LitInt n, SVInt m -> n = m
            | LitFloat f, SVFloat g -> f = g
            | LitInt n, SVInt32 m -> n = int64 m
            | LitInt n, SVNat32 m -> n = int64 m
            | LitInt n, SVNat64 m -> uint64 n = m
            | LitFloat f, SVFloat32 g -> float32 f = g
            | LitBool a, SVBool b -> a = b
            | LitString a, SVString b -> a = b
            | _ -> false
        if matches then Some [] else None
    | PatternKind.PatTuple pats ->
        let elems =
            match value with
            | SVCells vs -> Some vs
            // Positional match against a folded struct (pre-SVStruct compat).
            | SVStruct (_, fs) -> Some (fs |> List.map snd)
            | _ -> None
        match elems with
        | Some vs when vs.Length = pats.Length ->
            let results = (pats, vs) ||> List.zip |> List.map (fun (p, v) -> tryMatchPattern v p)
            if results |> List.forall Option.isSome then
                Some (results |> List.choose id |> List.concat)
            else None
        | _ -> None
    | PatternKind.PatStruct (pname, fieldPats) ->
        match value with
        | SVStruct (sname, fs) when pname = sname ->
            let results =
                fieldPats |> List.map (fun (fn, p) ->
                    fs |> List.tryFind (fun (n, _) -> n = fn)
                       |> Option.bind (fun (_, v) -> tryMatchPattern v p))
            if results |> List.forall Option.isSome then
                Some (results |> List.choose id |> List.concat)
            else None
        | _ -> None
    | PatternKind.PatVariant _ ->
        // Simplified: full variant matching would need the static value
        // to carry a tag.
        None
    | _ -> None

and private evalBlock env fuel depth (stmts: Stmt list) (finalExpr: Expr option) : Result<StaticValue, string> =
    // Statements are SIBLINGS, so the depth passed on is the block's own --
    // a long block is wide, not deep, and only the step pool should feel it.
    match stmts with
    | [] ->
        match finalExpr with
        | Some e -> evalCore env fuel (depth + 1) e
        | None -> Ok SVUnit
    | StmtSpanned (inner, _) :: rest ->
        // Span annotations are transparent to static evaluation.
        evalBlock env fuel depth (inner :: rest) finalExpr
    | StmtLet binding :: rest ->
        evalBinding env fuel depth binding |> Result.bind (fun env' ->
            evalBlock env' fuel depth rest finalExpr)
    | StmtExpr e :: rest ->
        evalCore env fuel (depth + 1) e |> Result.bind (fun _ ->
            evalBlock env fuel depth rest finalExpr)
    | StmtAssign _ :: rest ->
        evalBlock env fuel depth rest finalExpr
    | StmtForIn _ :: rest ->
        evalBlock env fuel depth rest finalExpr  // Skip for-in loops in static eval

/// Built-in static functions (abs, min, max, length, etc.)
and private evalBuiltin env fuel depth (name: string) (args: Expr list) : Result<StaticValue, string> =
    evalArgs env fuel depth args |> Result.bind (applyBuiltin name)

/// A built-in over already-folded arguments. Float32 operands follow the
/// arithmetic contract (formalism 2.4): a math intrinsic is the double
/// function rounded ONCE to float (exactly the float operation for sqrt /
/// floor / ceil / abs), fma of three Float32s is fmaf, min / max / abs keep
/// the width. Every other builtin sees normalized (wide) arguments.
and private applyBuiltin (name: string) (argVals0: StaticValue list) : Result<StaticValue, string> =
    let bare = List.map (quantityParts >> fst)
    // Two values of one dimension in the magnitude of the first.
    let joined (a: StaticValue) (b: StaticValue) =
        match quantityParts a, quantityParts b with
        | (x, Some u), (y, Some w) -> x, (convertMagnitude w u y |> Option.defaultValue y), Some (Blade.Types.unitJoin u w)
        | (x, u), (y, w) -> x, y, Option.orElse w u
    match name, argVals0 with
    | _ when not (argVals0 |> List.exists _.IsSVQuantity) -> applyBareBuiltin name argVals0
    | "abs", [ SVQuantity (x, u) ] -> applyBareBuiltin name [ x ] |> Result.map (withUnit (Some u))
    | "sqrt", [ SVQuantity (x, u) ] -> applyBareBuiltin name [ x ] |> Result.map (withUnit (Blade.Types.unitSqrt u))
    | ("min" | "max" | "hypot"), [ a; b ] ->
        let x, y, u = joined a b
        applyBareBuiltin name [ x; y ] |> Result.map (withUnit u)
    | "fma", [ a; b; c ] ->
        let (x, ux), (y, uy) = quantityParts a, quantityParts b
        let product =
            match ux, uy with
            | Some p, Some q -> Some (Blade.Types.unitMul p q)
            | p, None -> p
            | None, q -> q
        let z, u =
            match product, quantityParts c with
            | Some p, (z, Some w) -> (convertMagnitude w p z |> Option.defaultValue z), Some p
            | p, (z, w) -> z, Option.orElse w p
        applyBareBuiltin name [ x; y; z ] |> Result.map (withUnit u)
    // (the ratio of the two is all atan2 reads, and the sign of a quantity has no unit)
    | ("atan2" | "sign"), _ -> applyBareBuiltin name (bare argVals0)
    | _ when litMathNames.Contains name -> applyBareBuiltin name (argVals0 |> List.map pureStatic)
    | _ -> applyBareBuiltin name (bare argVals0)

and private applyBareBuiltin (name: string) (argVals0: StaticValue list) : Result<StaticValue, string> =
    let narrowMath (f: float -> float) (x: float32) = SVFloat32 (float32 (f (float x)))
    match name, argVals0 with
    | _, [ SVFloat32 x ] when Map.containsKey name Blade.RealFns.unary -> Ok (narrowMath Blade.RealFns.unary[name] x)
    | "hypot", [ SVFloat32 a; SVFloat32 b ] -> Ok (SVFloat32 (float32 (Blade.RealFns.hypot (float a) (float b))))
    | _, [ SVFloat32 x ] when litMathNames.Contains name && name <> "abs" && not (Blade.GradCommon.isBinaryMathIntrinsic name) ->
        let fn =
            match name with
            | "exp" -> exp | "log" -> log | "log10" -> log10 | "sqrt" -> sqrt
            | "sin" -> sin | "cos" -> cos | "tan" -> tan
            | "sinh" -> sinh | "cosh" -> cosh | "tanh" -> tanh
            | "asin" -> asin | "acos" -> acos | "atan" -> atan
            | "floor" -> floor | _ -> ceil
        Ok (narrowMath (mathOfBuild name fn) x)
    | "atan2", [ SVFloat32 y; SVFloat32 x ] -> Ok (SVFloat32 (float32 (atan2 (float y) (float x))))
    | "log_base", [ SVFloat32 x; SVFloat32 b ] ->
        // each log rounded to float, then the float quotient (blade_libm's
        // float overloads, the interpreter's log_base arm)
        let log = mathOfBuild "log" log
        Ok (SVFloat32 (float32 (log (float x)) / float32 (log (float b))))
    | "fma", [ SVFloat32 a; SVFloat32 b; SVFloat32 c ] -> Ok (SVFloat32 (System.MathF.FusedMultiplyAdd (a, b, c)))
    | "abs", [ SVFloat32 f ] -> Ok (SVFloat32 (abs f))
    | "abs", [ SVInt32 n ] -> Ok (SVInt32 (if n < 0 then 0 - n else n))
    | "min", [ SVFloat32 a; SVFloat32 b ] -> Ok (SVFloat32 (float32 (Blade.RealFns.minimum (float a) (float b))))
    | "max", [ SVFloat32 a; SVFloat32 b ] -> Ok (SVFloat32 (float32 (Blade.RealFns.maximum (float a) (float b))))
    | "abs", [ SVNat32 _ | SVNat64 _ ] -> Ok argVals0.Head
    | ("min" | "max"), [ a; b ] when (unsignedOf a).IsSome && (unsignedOf b).IsSome ->
        let w = if unsignedOf a = unsignedOf b then (unsignedOf a).Value else Blade.Types.ETNat64
        let pick = if name = "min" then min else max
        Ok (unsignedValue w (pick (integerOf a).Value (integerOf b).Value))
    | "min", [ SVInt32 a; SVInt32 b ] -> Ok (SVInt32 (min a b))
    | "max", [ SVInt32 a; SVInt32 b ] -> Ok (SVInt32 (max a b))
    | _ ->
    let argVals = argVals0 |> List.map normalizeStatic
    (
        // Scalar math intrinsics: same whitelist as TypeCheck.mathIntrinsics
        // (runtime form renders std::<name>); int operands promote to float.
        let asFloat = function SVInt n -> Some (float n) | SVNat64 n -> Some (float n) | SVFloat f -> Some f | _ -> None
        let mathFns : Map<string, float -> float> =
            Map.ofList [
                "exp", exp; "log", log; "log10", log10; "sqrt", sqrt
                "sin", sin; "cos", cos; "tan", tan
                "sinh", sinh; "cosh", cosh; "tanh", tanh
                "asin", asin; "acos", acos; "atan", atan
                "floor", floor; "ceil", ceil
            ]
            |> Map.foldBack Map.add Blade.RealFns.unary
        // Binary math intrinsics (Grad.binaryMathIntrinsics). Same whitelist
        // discipline as the unary table, one arity up; log_base folds through
        // the same log/log quotient CodeGen emits, so a static fold and a
        // runtime evaluation agree.
        let mathFns2 : Map<string, float -> float -> float> =
            Map.ofList [
                "atan2", (fun y x -> atan2 y x)
                "log_base", (let log = mathOfBuild "log" log in fun x b -> log x / log b)
                "hypot", Blade.RealFns.hypot
            ]
        match name, argVals with
        | _, [v] when (Map.containsKey name mathFns) && (asFloat v).IsSome ->
            Ok (SVFloat (mathOfBuild name mathFns[name] (asFloat v).Value))
        | _, [a; b] when (Map.containsKey name mathFns2) && (asFloat a).IsSome && (asFloat b).IsSome ->
            Ok (SVFloat (mathFns2[name] (asFloat a).Value (asFloat b).Value))
        // fma: the same correctly-rounded FusedMultiplyAdd the interpreter
        // evaluates, so a static fold and a runtime evaluation agree.
        | "fma", [a; b; c] when (asFloat a).IsSome && (asFloat b).IsSome && (asFloat c).IsSome ->
            Ok (SVFloat (System.Math.FusedMultiplyAdd ((asFloat a).Value, (asFloat b).Value, (asFloat c).Value)))
        | "abs", [SVInt n] -> Ok (SVInt (abs n))
        | "abs", [SVFloat f] -> Ok (SVFloat (abs f))
        | "min", [SVInt a; SVInt b] -> Ok (SVInt (min a b))
        | "max", [SVInt a; SVInt b] -> Ok (SVInt (max a b))
        | "min", [SVFloat a; SVFloat b] -> Ok (SVFloat (Blade.RealFns.minimum a b))
        | "max", [SVFloat a; SVFloat b] -> Ok (SVFloat (Blade.RealFns.maximum a b))
        | "length", [SVCells xs] -> Ok (SVInt (int64 xs.Length))
        | "prodsum", (SVCells _ :: _) when argVals |> List.forall (function SVCells _ -> true | _ -> false) ->
            // Static mirror of the runtime prodsum intrinsic: sum_t prod_l
            // x_l(t), over equal-length static arrays.
            let tuples = argVals |> List.map (function SVCells xs -> xs | _ -> [])
            let n = tuples.Head.Length
            if tuples |> List.exists (fun t -> t.Length <> n) then
                Error "prodsum: static operands must share one length"
            else
                let asF = function SVInt i -> Ok (float i) | SVFloat f -> Ok f | v -> Error (sprintf "prodsum: non-numeric static element %s" (Blade.StableKey.text v))
                let folded =
                    [0 .. n - 1] |> List.fold (fun acc t ->
                        acc |> Result.bind (fun s ->
                            tuples |> List.fold (fun p tup -> p |> Result.bind (fun pv -> asF (tup[t]) |> Result.map (fun x -> pv * x))) (Ok 1.0)
                            |> Result.map (fun prod -> s + prod))) (Ok 0.0)
                folded |> Result.map SVFloat
        | _ ->
            // External registry (domain layers, e.g. the ML module's sizing
            // builtins). Consulted after the core table misses so core
            // names cannot be overridden.
            match externalBuiltins.TryGetValue name with
            | true, f -> f argVals
            | _ -> Error $"Static evaluation: unknown function '{name}' or wrong arguments")

/// The scalar width a cast name converts to.
and private castTarget (name: string) : Blade.Types.ElemType =
    match name with
    | "Float32" -> Blade.Types.ETFloat32
    | "Int32" -> Blade.Types.ETInt32
    | "Int64" -> Blade.Types.ETInt64
    | "Nat32" -> Blade.Types.ETNat32
    | "Nat" | "Nat64" -> Blade.Types.ETNat64
    | _ -> Blade.Types.ETFloat64

/// Convert a folded scalar to a width, as the runtime cast does: float ->
/// float rounds once (an Int64 straight to float, never through a double),
/// an integer narrowing wraps, a float -> integer truncation outside the
/// target's range refuses the fold (it panics BL8014 at run time).
and convertStatic (target: Blade.Types.ElemType) (v: StaticValue) : Result<StaticValue, string> =
    let f2i (lo: float) (hi: float) (x: float) (mk: float -> StaticValue) =
        if x >= lo && x < hi then Ok (mk x)
        else Error "Static evaluation: float-to-integer conversion of NaN or an out-of-range value"
    // (an unsigned target holds what truncates into it: `-0.5` is 0)
    let f2n (hi: float) (x: float) (mk: float -> StaticValue) =
        if x > -1.0 && x < hi then Ok (mk x)
        else Error "Static evaluation: float-to-integer conversion of NaN or an out-of-range value"
    // A Bool converts to 1 / 0 (formalism 2.4): the Int32 1 / 0, as every
    // lane's cast of a Bool computes it.
    let v = match v with SVBool b -> SVInt32 (if b then 1 else 0) | _ -> v
    match target, v with
    | Blade.Types.ETFloat32, SVFloat32 _ -> Ok v
    | Blade.Types.ETFloat32, SVFloat f -> Ok (SVFloat32 (float32 f))
    | Blade.Types.ETFloat32, SVInt n -> Ok (SVFloat32 (float32 n))
    | Blade.Types.ETFloat32, SVInt32 n -> Ok (SVFloat32 (float32 n))
    | Blade.Types.ETFloat64, SVFloat _ -> Ok v
    | Blade.Types.ETFloat64, SVFloat32 f -> Ok (SVFloat (float f))
    | Blade.Types.ETFloat64, SVInt n -> Ok (SVFloat (float n))
    | Blade.Types.ETFloat64, SVInt32 n -> Ok (SVFloat (float n))
    | Blade.Types.ETInt32, SVInt32 _ -> Ok v
    | Blade.Types.ETInt32, SVInt n -> Ok (SVInt32 (int32 n))
    | Blade.Types.ETInt32, SVFloat f -> f2i -2147483648.0 2147483648.0 f (fun x -> SVInt32 (int32 x))
    | Blade.Types.ETInt32, SVFloat32 f -> f2i -2147483648.0 2147483648.0 (float f) (fun x -> SVInt32 (int32 x))
    | (Blade.Types.ETNat32 | Blade.Types.ETNat64), _ when (integerOf v).IsSome -> Ok (unsignedValue target (integerOf v).Value)
    | Blade.Types.ETNat32, SVFloat f -> f2n 4294967296.0 f (fun x -> SVNat32 (uint32 x))
    | Blade.Types.ETNat32, SVFloat32 f -> f2n 4294967296.0 (float f) (fun x -> SVNat32 (uint32 x))
    | Blade.Types.ETNat64, SVFloat f -> f2n 18446744073709551616.0 f (fun x -> SVNat64 (uint64 x))
    | Blade.Types.ETNat64, SVFloat32 f -> f2n 18446744073709551616.0 (float f) (fun x -> SVNat64 (uint64 x))
    | Blade.Types.ETInt32, SVNat32 n -> Ok (SVInt32 (int32 n))
    | Blade.Types.ETInt32, SVNat64 n -> Ok (SVInt32 (int32 n))
    | Blade.Types.ETInt64, SVNat32 n -> Ok (SVInt (int64 n))
    | Blade.Types.ETInt64, SVNat64 n -> Ok (SVInt (int64 n))
    | Blade.Types.ETFloat32, SVNat32 n -> Ok (SVFloat32 (float32 n))
    | Blade.Types.ETFloat32, SVNat64 n -> Ok (SVFloat32 (float32 n))
    | Blade.Types.ETFloat64, SVNat32 n -> Ok (SVFloat (float n))
    | Blade.Types.ETFloat64, SVNat64 n -> Ok (SVFloat (float n))
    | Blade.Types.ETInt64, SVInt _ -> Ok v
    | Blade.Types.ETInt64, SVInt32 n -> Ok (SVInt (int64 n))
    | Blade.Types.ETInt64, SVFloat f -> f2i -9223372036854775808.0 9223372036854775808.0 f (fun x -> SVInt (int64 x))
    | Blade.Types.ETInt64, SVFloat32 f -> f2i -9223372036854775808.0 9223372036854775808.0 (float f) (fun x -> SVInt (int64 x))
    | _ -> Error (sprintf "Static evaluation: cannot convert %s to %s" (Blade.StableKey.text v) (Blade.StableKey.text target))


/// Evaluate binary operations with type promotion
/// Under the NaN rule (BLADE_NAN_POISON, formalism 2.4) a comparison of a NaN
/// decides nothing: the fold fails with the run time's sentence.
and evalBinOp (op: BinOp) (lv: StaticValue) (rv: StaticValue) : Result<StaticValue, string> =
    match op with
    | OpEq | OpNeq | OpLt | OpLe | OpGt | OpGe when (holdsNan lv || holdsNan rv) && Blade.Knobs.nanPoisonOn () ->
        Error "Static evaluation: a NaN would decide a comparison (the NaN rule, BL8018 at run time)"
    | _ -> evalBinOpOver op lv rv
and private evalBinOpOver (op: BinOp) (lv: StaticValue) (rv: StaticValue) : Result<StaticValue, string> =
    // ROUND 6 WIDTHS. Two Float32s: float32 arithmetic, ROUNDED AFTER EVERY
    // OPERATION (.NET's float32 operators are single-rounded on x64 RyuJIT,
    // SSE scalar single -- what the box runs). Two Int32s: 32-bit WRAPPING
    // arithmetic (unchecked .NET int32), MIN / -1 = MIN, MIN % -1 = 0. An
    // Int32 static beside an Int64 widens (integer widths adapt); a Float32
    // beside a Float64 cannot reach here (the checker refuses the mix) and
    // widens too, defensively.
    match op, lv, rv with
    // UNSIGNED (formalism 2.4): on the unsigned values, modulo the type's range.
    | (OpEq | OpNeq | OpLt | OpLe | OpGt | OpGe), _, _
            when ((unsignedOf lv).IsSome || (unsignedOf rv).IsSome) && (integerOf lv).IsSome && (integerOf rv).IsSome ->
        let c = compare (integerOf lv).Value (integerOf rv).Value
        Ok (SVBool (match op with
                    | OpEq -> c = 0 | OpNeq -> c <> 0 | OpLt -> c < 0 | OpLe -> c <= 0 | OpGt -> c > 0 | _ -> c >= 0))
    | (OpDiv | OpMod), _, _ when (unsignedOf lv).IsSome && (unsignedOf rv).IsSome ->
        let w = if unsignedOf lv = unsignedOf rv then (unsignedOf lv).Value else Blade.Types.ETNat64
        let a, b = (integerOf lv).Value, (integerOf rv).Value
        if b.IsZero then Error (if op = OpDiv then "Static evaluation: division by zero" else "Static evaluation: modulo by zero")
        else Ok (unsignedValue w (if op = OpDiv then bigint.Divide (a, b) else bigint.Remainder (a, b)))
    | OpCaret, (SVNat32 _ | SVNat64 _), _ when (integerOf rv).IsSome ->
        let w, b = (unsignedOf lv).Value, (integerOf rv).Value
        if b.Sign < 0 then Error "Static evaluation: integer power with a negative exponent -- convert to Float64 first for a real power"
        else
            let size = bigint (Blade.Types.LiteralDefaults.unsignedMax w) + bigint.One
            Ok (unsignedValue w (bigint.ModPow ((integerOf lv).Value, b, size)))
    | (OpAdd | OpSub | OpMul), _, _ when (unsignedResult op lv rv).IsSome ->
        let w, n = (unsignedResult op lv rv).Value
        Ok (unsignedValue w n)
    // (a signed base takes the exponent's value; the evaluator has given two integers
    // of different types one type, meetUnsigned)
    | _, _, (SVNat32 _ | SVNat64 _) when normalizeStatic rv <> rv -> evalBinOp op lv (normalizeStatic rv)
    | _, (SVNat32 _ | SVNat64 _), _ when normalizeStatic lv <> lv -> evalBinOp op (normalizeStatic lv) rv
    | OpCaret, SVFloat32 a, SVNat64 e -> Ok (SVFloat32 (float32 (floatPowNat (float a) e)))
    | OpCaret, SVFloat a, SVNat64 e -> Ok (SVFloat (floatPowNat a e))
    | OpCaret, SVFloat32 a, (SVInt _ | SVInt32 _) ->
        // Float32 ^ Int: the double repeated squaring rounded ONCE to float
        // (blade_arith::fpowif).
        let e = match rv with SVInt32 n -> int64 n | SVInt n -> n | _ -> 0L
        Ok (SVFloat32 (float32 (floatPowInt (float a) e)))
    | OpCaret, SVInt32 _, SVInt32 b when b < 0 ->
        Error "Static evaluation: integer power with a negative exponent -- convert to Float64 first for a real power"
    | OpCaret, SVInt32 a, (SVInt32 _ | SVInt _) ->
        let e = match rv with SVInt32 n -> int64 n | SVInt n -> n | _ -> 0L
        if e < 0L then Error "Static evaluation: integer power with a negative exponent -- convert to Float64 first for a real power"
        else
            let rec pow (acc: int32) (bse: int32) (e: int64) =
                if e = 0L then acc
                else pow (if e % 2L = 1L then acc * bse else acc) (bse * bse) (e / 2L)
            Ok (SVInt32 (pow 1 a e))
    | _, SVFloat32 a, SVFloat32 b ->
        (match op with
         | OpAdd -> Ok (SVFloat32 (a + b))
         | OpSub -> Ok (SVFloat32 (a - b))
         | OpMul -> Ok (SVFloat32 (a * b))
         | OpDiv -> Ok (SVFloat32 (a / b))
         | OpMod -> Ok (SVFloat32 (a % b))
         | OpEq -> Ok (SVBool (a = b))
         | OpNeq -> Ok (SVBool (a <> b))
         | OpLt -> Ok (SVBool (a < b))
         | OpLe -> Ok (SVBool (a <= b))
         | OpGt -> Ok (SVBool (a > b))
         | OpGe -> Ok (SVBool (a >= b))
         | OpMath2 name -> applyBuiltin name [ lv; rv ]
         | _ -> Error (sprintf "Static evaluation: cannot apply %s to %s and %s" (Blade.StableKey.text op) (Blade.StableKey.text lv) (Blade.StableKey.text rv)))
    | _, SVInt32 a, SVInt32 b ->
        (match op with
         | OpAdd -> Ok (SVInt32 (a + b))
         | OpSub -> Ok (SVInt32 (a - b))
         | OpMul -> Ok (SVInt32 (a * b))
         | OpDiv when b = 0 -> Error "Static evaluation: division by zero"
         | OpDiv when b = -1 -> Ok (SVInt32 (0 - a))
         | OpDiv -> Ok (SVInt32 (a / b))
         | OpMod when b = 0 -> Error "Static evaluation: modulo by zero"
         | OpMod when b = -1 -> Ok (SVInt32 0)
         | OpMod -> Ok (SVInt32 (a % b))
         | OpEq -> Ok (SVBool (a = b))
         | OpNeq -> Ok (SVBool (a <> b))
         | OpLt -> Ok (SVBool (a < b))
         | OpLe -> Ok (SVBool (a <= b))
         | OpGt -> Ok (SVBool (a > b))
         | OpGe -> Ok (SVBool (a >= b))
         | _ -> Error (sprintf "Static evaluation: cannot apply %s to %s and %s" (Blade.StableKey.text op) (Blade.StableKey.text lv) (Blade.StableKey.text rv)))
    // Mixed widths: widen the narrow side and fold at the wide width.
    | _, (SVFloat32 _ | SVInt32 _), _ | _, _, (SVFloat32 _ | SVInt32 _) ->
        evalBinOp op (normalizeStatic lv) (normalizeStatic rv)
    | _ ->
    match op, lv, rv with
    // Float ^ Int: the exponent is NOT promoted (formalism 2.4) -- repeated
    // squaring, the run-time algorithm, so the fold is the run-time value.
    // (Float ^ Float is libm pow, never folded: it falls to the refusal below.)
    | OpCaret, SVFloat a, SVInt b -> Ok (SVFloat (floatPowInt a b))
    | _ ->
    // Promote int to float if mixed
    let lv', rv' =
        match lv, rv with
        | SVInt a, SVFloat _ -> SVFloat (float a), rv
        | SVFloat _, SVInt b -> lv, SVFloat (float b)
        | _ -> lv, rv
    match op, lv', rv' with
    // Integer arithmetic
    | OpAdd, SVInt a, SVInt b -> Ok (SVInt (a + b))
    | OpSub, SVInt a, SVInt b -> Ok (SVInt (a - b))
    | OpMul, SVInt a, SVInt b -> Ok (SVInt (a * b))
    // The arithmetic contract (docs/formalism.md section 2.4) at compile time:
    // MIN / -1 wraps to MIN and MIN % -1 is 0 (.NET would throw
    // OverflowException out of the compiler); a zero divisor refuses.
    | OpDiv, SVInt _, SVInt 0L -> Error "Static evaluation: division by zero"
    | OpDiv, SVInt a, SVInt -1L -> Ok (SVInt (0L - a))
    | OpDiv, SVInt a, SVInt b -> Ok (SVInt (a / b))
    | OpMod, SVInt _, SVInt 0L -> Error "Static evaluation: modulo by zero"
    | OpMod, SVInt _, SVInt -1L -> Ok (SVInt 0L)
    | OpMod, SVInt a, SVInt b -> Ok (SVInt (a % b))
    // Integer power: exact and WRAPPING like `*` (square-and-multiply modulo
    // 2^64, `0 ^ 0 = 1`), the runtime contract (formalism 2.4); a negative
    // exponent, which panics BL8013 at run time, refuses the fold.
    | OpCaret, SVInt _, SVInt b when b < 0L ->
        Error "Static evaluation: integer power with a negative exponent -- convert to Float64 first for a real power"
    | OpCaret, SVInt a, SVInt b ->
        let rec pow (acc: int64) (bse: int64) (e: int64) =
            if e = 0L then acc
            else pow (if e % 2L = 1L then acc * bse else acc) (bse * bse) (e / 2L)
        Ok (SVInt (pow 1L a b))
    // Float arithmetic
    | OpAdd, SVFloat a, SVFloat b -> Ok (SVFloat (a + b))
    | OpSub, SVFloat a, SVFloat b -> Ok (SVFloat (a - b))
    | OpMul, SVFloat a, SVFloat b -> Ok (SVFloat (a * b))
    | OpDiv, SVFloat a, SVFloat b -> Ok (SVFloat (a / b))
    | OpMod, SVFloat a, SVFloat b -> Ok (SVFloat (a % b))   // C's fmod: exact, NaN for a zero divisor
    // Integer comparisons
    | OpEq,  SVInt a, SVInt b -> Ok (SVBool (a = b))
    | OpNeq, SVInt a, SVInt b -> Ok (SVBool (a <> b))
    | OpLt,  SVInt a, SVInt b -> Ok (SVBool (a < b))
    | OpLe,  SVInt a, SVInt b -> Ok (SVBool (a <= b))
    | OpGt,  SVInt a, SVInt b -> Ok (SVBool (a > b))
    | OpGe,  SVInt a, SVInt b -> Ok (SVBool (a >= b))
    // Float comparisons
    | OpEq,  SVFloat a, SVFloat b -> Ok (SVBool (a = b))
    | OpNeq, SVFloat a, SVFloat b -> Ok (SVBool (a <> b))
    | OpLt,  SVFloat a, SVFloat b -> Ok (SVBool (a < b))
    | OpLe,  SVFloat a, SVFloat b -> Ok (SVBool (a <= b))
    | OpGt,  SVFloat a, SVFloat b -> Ok (SVBool (a > b))
    | OpGe,  SVFloat a, SVFloat b -> Ok (SVBool (a >= b))
    // Boolean
    | OpAnd, SVBool a, SVBool b -> Ok (SVBool (a && b))
    | OpOr,  SVBool a, SVBool b -> Ok (SVBool (a || b))
    // String equality
    | OpEq,  SVString a, SVString b -> Ok (SVBool (a = b))
    | OpNeq, SVString a, SVString b -> Ok (SVBool (a <> b))
    | _ -> Error (sprintf "Static evaluation: cannot apply %s to %s and %s" (Blade.StableKey.text op) (Blade.StableKey.text lv) (Blade.StableKey.text rv))

/// Fold an expression under an explicit budget. Each call starts a FRESH
/// pool at depth zero -- the budget bounds one top-level fold, not the compiler.
let evalExprWith (env: StaticEnv) (budget: Budget) (expr: Expr) : Result<StaticValue, string> =
    (try evalCore env { Left = budget.Steps; MaxDepth = budget.Depth; Wrapped = false } 0 expr
     with
     | LiteralMisfit (_, et, text) -> Error (Blade.Types.LiteralDefaults.misfitMessage et text)
     | StaticValueMisfit (_, msg) -> Error msg)
    |> Result.map normalizeStatic

/// The fold WITHOUT normalization: a Float32 / Int32 result stays SVFloat32 /
/// SVInt32 (resolveStatics records the width of the static it binds).
/// Unfold also needs these tags when it reifies a folded value as source.
let internal evalExprNarrow (env: StaticEnv) (fuel: int) (expr: Expr) : Result<StaticValue, string> =
    try evalCore env { Left = fuel; MaxDepth = defaultBudget.Depth; Wrapped = false } 0 expr
    with
    | LiteralMisfit (_, et, text) -> Error (Blade.Types.LiteralDefaults.misfitMessage et text)
    | StaticValueMisfit (_, msg) -> Error msg

/// resolveStatics' fold: a literal misfit escapes as LiteralMisfit, reported at the literal.
let private evalNarrowRaw (env: StaticEnv) (fuel: Fuel) (expr: Expr) : Result<StaticValue, string> =
    evalCore env fuel 0 expr

/// Fold an expression under a STEP budget of `fuel`, at the default depth
/// ceiling. The historical signature; every existing call site passes
/// `maxSteps`. Reach for `evalExprWith` when the caller's cost model
/// differs from `let static` folding's (the counting layer's per-cell
/// budget is the one such caller today).
let evalExpr (env: StaticEnv) (fuel: int) (expr: Expr) : Result<StaticValue, string> =
    evalExprWith env { defaultBudget with Steps = fuel } expr

/// What an index extent, or a bound of a static range, folds to.
type ExtentFold =
    | ExtentIs of int64
    /// Its value lies past the width the expression has, or its arithmetic left
    /// a width on the way: the length would be a wrapped one (G619).
    | ExtentPastWidth of Blade.Types.ElemType
    /// It does not fold at compile time, or is no integer.
    | ExtentUnread

/// The ONE fold of an extent (TypeLower.lowerExtentExpr, the BL3039 walk, the
/// bounds of `lo..hi`). A literal-only extent is Int64, as an index position is.
/// Any other is computed with each static read at its wide value and must fit
/// the width the same expression has as a value: over Int32 statics `n * n / 2`
/// is read in Int64, and is an extent while the RESULT fits Int32; over an
/// Int64 static it is one while it fits Int64. A caller whose `env` records no
/// widths (`Widths` empty) holds every such extent to Int64.
let foldExtent (env: StaticEnv) (expr: Expr) : ExtentFold =
    let run (env: StaticEnv) =
        let fuel = { Left = maxSteps; MaxDepth = maxDepth; Wrapped = false }
        let folded =
            try
                if isLitOnly expr then evalLitTree env fuel 0 Blade.Types.ETFloat64 Blade.Types.ETInt64 expr
                else evalCore env fuel 0 expr
            with
            | LiteralMisfit (_, et, text) -> Error (Blade.Types.LiteralDefaults.misfitMessage et text)
            | StaticValueMisfit (_, msg) -> Error msg
        folded, fuel.Wrapped
    // (a static with a unit is recorded with its width too)
    let wideQuantities =
        env.Quantities |> Map.map (fun _ q ->
            match quantityParts q with
            | x, Some u -> withUnit (Some u) (normalizeStatic x)
            | _ -> q)
    match run { env with Widths = Map.empty; Quantities = wideQuantities } with
    | Ok v, wrapped ->
        // The number itself: an extent has no unit, and a `Nat` one is an integer.
        (match integerOf (fst (quantityParts v)) with
         | None -> ExtentUnread
         | Some n ->
             let width =
                 match run env with
                 | Ok own, _ ->
                     (match fst (quantityParts own) with
                      | SVInt32 _ -> Blade.Types.ETInt32
                      | SVNat32 _ -> Blade.Types.ETNat32
                      | SVNat64 _ -> Blade.Types.ETNat64
                      | _ -> Blade.Types.ETInt64)
                 | _ -> Blade.Types.ETInt64
             if n > bigint System.Int64.MaxValue || n < bigint System.Int64.MinValue then ExtentPastWidth Blade.Types.ETInt64
             elif wrapped || not (Blade.Types.LiteralDefaults.intFits width (int64 n)) then ExtentPastWidth width
             else ExtentIs (int64 n))
    | _ -> ExtentUnread

/// The refusal of `what` (an extent, a range bound) past the width `w`.
let pastWidthMessage (what: string) (w: Blade.Types.ElemType) : string =
    match w with
    | Blade.Types.ETInt32 ->
        $"{what} does not fit Int32, the width its arithmetic is computed at (at most 2147483647): it would wrap around to another value. "
        + "An extent may be as long as Int64 holds, so compute it there: declare the `let static` it is computed from Int64 "
        + "(`let static n: Int64 = 65536`), and give a power an Int64 base in a `let static` of its own (`let static m = Int64(2)^k`)."
    | Blade.Types.ETNat32 | Blade.Types.ETNat64 ->
        $"{what} does not fit {Blade.Types.castNameOf w}, the unsigned width its arithmetic is computed at (0 to {Blade.Types.LiteralDefaults.unsignedMax w}): it would wrap around to another value."
    | _ ->
        $"{what} does not fit Int64 (at most 9223372036854775807), and no extent is longer: its arithmetic would wrap around to another value."

// Static Resolution -- Main Entry Point

/// A `let static` declaration whose right-hand side did not evaluate at
/// compile time. `let static` is an assertion -- fold or fail loudly -- so
/// the type-checker turns these into compile errors. A bare `let` remains
/// free to stage its work at runtime; only the annotated form demands
/// folding.
type StaticFailure = {
    /// Names bound by the declaration's pattern (one for `let static x`,
    /// several for tuple destructuring).
    Names: string list
    /// The evaluator's reason for the failure.
    Reason: string
    /// The declaration's source span.
    Span: Span
    /// R19 / R28: a literal or a static value that does not fit the width
    /// folding gave it -- the span to report and the whole message (BL3020).
    Misfit: (Span * string) option
}

/// One `let static` declaration collected in Phase 1, carrying what Phase 3
/// needs to evaluate it once and report a failure against source.
type private PendingStatic = {
    Id: int
    Pattern: Pattern
    Names: string list
    Expr: Expr
    Span: Span
    /// The declared type (`let static x: Float32 = ...`): a numeric WIDTH
    /// annotation fixes the width a literal-only value adapts to (round 6
    /// rule 5) and the width the folded value is converted to.
    Annot: TypeExpr option
}

/// A lambda-valued `let static` declares a function (the marker means
/// immutability there), not a foldable value -- the fold assertion skips it.
let rec private isLambdaExpr (expr: Expr) : bool =
    match expr.Kind with
    | ExprKind.ExprLambda _ -> true
    | ExprKind.ExprTyped (e, _) -> isLambdaExpr e
    | _ -> false

/// Resolve all static declarations in a module.
/// Returns the environment of folded values (tuple-destructured statics
/// bind their leaf names) plus one StaticFailure per `let static` whose
/// right-hand side did not evaluate. The Error case is reserved for a
/// circular dependency among static values.
/// The static segment tables of a module's `type A = Chunked<I, K>`
/// declarations: I a `type I = Idx<n>` alias with a literal n (or a literal
/// `Idx<n>` inline), K a literal edge. Offsets `[0; K; 2K; ..; n]`.
let segmentTables (decls: Located<Decl> list) : Map<string, int64 list> =
    let idxExtents =
        decls |> List.choose (fun d ->
            match d.Value with
            | DeclType (TyDeclAlias (name, _, TyIdx { Kind = ExprKind.ExprLit (LitInt n) })) -> Some (name, n)
            | _ -> None)
        |> Map.ofList
    decls |> List.choose (fun d ->
        match d.Value with
        | DeclType (TyDeclAlias (name, _, TyChunked (inner, { Kind = ExprKind.ExprLit (LitInt k) }))) when k >= 1L ->
            let extent =
                match inner with
                | TyNamed (i, []) -> Map.tryFind i idxExtents
                | TyIdx { Kind = ExprKind.ExprLit (LitInt n) } -> Some n
                | _ -> None
            extent |> Option.map (fun n ->
                let cuts = [ for b in 0L .. k .. n - 1L -> b ] @ [ n ]
                (name, cuts))
        | _ -> None)
    |> Map.ofList

// `segments(A)` in a static position evaluates to the tuple of GROUP SIZES
// (what `extents(gk)` answers at run time), so `length(segments(A))` is the
// segment count and its sum the axis extent. Registered as a syntactic
// builtin: the argument names a type, not a value.
do registerSyntacticStaticBuiltin "segments" (fun env _ args ->
    match args with
    | [ { Kind = ExprKind.ExprVar alias } ] ->
        (match Map.tryFind alias env.Segments with
         | Some offsets ->
             let sizes = offsets |> List.pairwise |> List.map (fun (lo, hi) -> SVInt (hi - lo))
             Ok (SVArray sizes)
         | None -> Error $"Static evaluation: segments({alias}): '{alias}' is not a `Chunked<Idx<n>, k>` alias with literal extent and edge")
    | _ -> Error "Static evaluation: segments takes one argument, the name of a `Chunked<..>` alias")

/// The compiler and the earlier static counting pass must see the same
/// factor boxes. Preserve explicit field bounds and non-index Nat units.
let inheritDomainBounds (extentOf: string -> Expr option) (fields: FieldDecl list) =
    fields |> List.map (fun f ->
        match f.Type, f.Bound with
        | TyNamed (("Nat" | "Nat32" | "Nat64"), [TyNamed (name, [])]), None ->
            match extentOf name with
            | Some hi ->
                let lo = mkExpr noSpan (ExprLit (LitInt 0L))
                { f with Bound = Some { Lo = Some lo; Hi = Some hi; HiInclusive = false } }
            | None -> f
        | _ -> f)

/// Fold ONE `let static` under the statics folded before it: the environment with
/// its names bound and whether its own arithmetic wrapped (the value is the wrapped
/// one), or why it did not fold.
let private foldDeclared (env: StaticEnv) (pd: PendingStatic) : Result<StaticEnv * bool, StaticFailure> =
    // A width annotation: a literal-only value adapts to it
    // as a whole (`let static x: Float32 = 0.1 * 3.0` is two
    // float32 literals and a float32 product), any other value
    // is folded at its own width and converted once.
    let mutable misfit = None
    let fuel = { Left = maxSteps; MaxDepth = maxDepth; Wrapped = false }
    let folded =
      try
        match declaredOrNatWithUnit env (declaredWidth env.Aliases pd.Annot) pd.Annot with
        | Some w when isLitOnly pd.Expr ->
            // R19: the annotation adapts the literals; one that
            // does not fit it is refused (the synthesized cast
            // below is not the user's).
            (match w with
             | Blade.Types.ETFloat32 -> refuseMisfit w Blade.Types.ETInt64 pd.Expr
             | Blade.Types.ETInt32 | Blade.Types.ETNat32 | Blade.Types.ETNat64 -> refuseMisfit Blade.Types.ETFloat64 w pd.Expr
             | _ -> ())
            let lit =
                match w with
                | Blade.Types.ETFloat32 | Blade.Types.ETFloat64 ->
                    { pd.Expr with Kind = ExprKind.ExprApp ({ pd.Expr with Kind = ExprKind.ExprVar (Blade.Types.castNameOf w) }, [ pd.Expr ]) }
                | _ ->
                    { pd.Expr with Kind = ExprKind.ExprApp ({ pd.Expr with Kind = ExprKind.ExprVar (Blade.Types.castNameOf w) }, [ pd.Expr ]) }
            evalNarrowRaw env fuel lit
        | Some w ->
            evalUnder env fuel 0 pd.Annot pd.Expr
            |> Result.bind (fun q ->
                let v, u = quantityParts q
                match v with
                | SVFloat _ | SVFloat32 _ | SVInt _ | SVInt32 _ | SVNat32 _ | SVNat64 _ ->
                    // R28: the value meets the declared width as a
                    // run-time value would (adaptToDeclared), then
                    // folds to it.
                    convertStatic w (adaptToDeclared w v pd.Expr.Span "this `let static` initializer")
                    |> Result.map (withUnit u)
                | _ -> Ok q)
        | None -> evalUnder env fuel 0 pd.Annot pd.Expr
      with
      | LiteralMisfit (sp, et, text) ->
        let msg = Blade.Types.LiteralDefaults.misfitMessage et text
        misfit <- Some (sp, msg)
        Error msg
      | StaticValueMisfit (sp, msg) ->
        misfit <- Some (sp, msg)
        Error msg
    match folded with
    // the NaN rule (formalism 2.4): a static is a stored value
    | Ok value when holdsNan value && Blade.Knobs.nanPoisonOn () ->
        Error { Names = pd.Names; Reason = $"""a NaN would be stored in '{String.concat "', '" pd.Names}' (the NaN rule, BL8018 at run time)"""; Span = pd.Span; Misfit = misfit }
    | Ok value ->
        let value = meetAnnotation env pd.Annot value
        // Top level: every folded static is a module global,
        // so `Globals` tracks `Values` exactly here. Values
        // hold the normalized spelling; a Float32 / Int32
        // static's width goes to `Widths` (read back at width).
        let bound = bindPattern env pd.Pattern (normalizeStatic value)
        let whole = (bindPattern { env with Values = Map.empty } pd.Pattern value).Values
        let without table = pd.Names |> List.fold (fun m n -> Map.remove n m) table
        let widths =
            whole |> Map.fold (fun m n v -> match narrowWidthOf v with Some w -> Map.add n w m | None -> m) (without env.Widths)
        let quantities =
            whole |> Map.fold (fun m n v -> if losesParts v then Map.add n v m else m) (without env.Quantities)
        Ok ({ bound with Globals = bound.Values; Widths = widths; Quantities = quantities; Locals = Set.empty }, fuel.Wrapped)
    | Error reason ->
        Error { Names = pd.Names; Reason = reason; Span = pd.Span; Misfit = misfit }

/// resolveStatics' body. `imported` holds what the module's imports bring in,
/// under the names it is read by (`k` or `Lib.k`): `Values` with their `Widths` and,
/// where one carries a unit, `Quantities`; `Functions` with their `Homes`; `Units`
/// and type `Aliases`. Its other fields are not read. `exact`
/// leaves a static unfolded when its value would be read from a provider's
/// store. The set returned names the statics whose own arithmetic wrapped.
let private resolveStaticsCore (exact: bool) (imported: StaticEnv)
                               (decls: Located<Decl> list) : Result<StaticEnv * StaticFailure list * Set<string>, string> =
    // Phase 1: Collect static function definitions and static value decls
    let mutable staticFuncs : Map<string, StaticFuncDef> = Map.empty
    let mutable pendingRev : PendingStatic list = []

    let mutable structInfos : Map<string, StructStaticInfo> = Map.empty
    let units =
        decls |> List.choose (fun d -> match d.Value with DeclUnit u -> Some u.Name | _ -> None) |> Set.ofList
    // The module's units, each over the ones before it, as the checker declares
    // them; one it refuses is left out.
    let declaredUnits =
        decls |> List.fold (fun acc d ->
            match d.Value with
            | DeclUnit u ->
                (match Blade.Types.unitSigOfDecl acc u with
                 | Ok s -> Map.add u.Name s acc
                 | Error _ -> acc)
            | _ -> acc) imported.Units
    let axes =
        decls |> List.choose (fun d ->
            match d.Value with
            | DeclType (TyDeclAlias (name, [], t)) -> Some (name,t)
            | _ -> None) |> List.fold (fun m (n, t) -> Map.add n t m) imported.Aliases
    let rec extentOf seen axis =
        if Set.contains axis seen || Set.contains axis units then None else
        match Map.tryFind axis axes with
        | Some (TyIdx n) | Some (TyChunked (TyIdx n,_)) -> Some n
        | Some (TyNamed (a,[])) | Some (TyChunked (TyNamed (a,[]),_)) -> extentOf (Set.add axis seen) a
        | _ -> None

    for locDecl in decls do
        match locDecl.Value with
        | DeclFunction fd when fd.IsStatic ->
            staticFuncs <- Map.add fd.Name (staticFuncDefOf axes fd) staticFuncs
        | DeclType (TyDeclStruct (sname, _, sfields, sconstraints, sIsStatic)) ->
            let rec resolveAlias fuel t =
                match t with
                | TyNamed (n, []) when fuel > 0 && axes.ContainsKey n -> resolveAlias (fuel - 1) axes[n]
                | _ -> t
            let sfields = inheritAliasBounds (resolveAlias 8) sfields
            // Full pre-scan (struct/static decl order is irrelevant): the
            // fold-time conjunct list mirrors the checker's via the shared
            // Ast.structConjuncts helper.
            structInfos <- Map.add sname {
                Fields = sfields |> List.map (_.Name)
                Conjuncts = structConjuncts sfields sconstraints
                FieldDecls = if sIsStatic then inheritDomainBounds (extentOf Set.empty) sfields else sfields
                Declared = sconstraints
                IsStatic = sIsStatic
            } structInfos
        | DeclStatic binding ->
            // Any pattern that binds at least one name participates; a
            // pure-wildcard static asserts nothing observable.
            let names = collectPatternBindings binding.Pattern |> Set.toList
            if not names.IsEmpty then
                pendingRev <- { Id = List.length pendingRev
                                Pattern = binding.Pattern
                                Names = names
                                Expr = binding.Value
                                Span = locDecl.Span
                                Annot = binding.Type } :: pendingRev
        | _ -> ()

    let pending = List.rev pendingRev
    let staticNames = pending |> List.collect (_.Names) |> Set.ofList

    // Provider-backed roots: `import netcdf as nc` provider-module aliases
    // plus the bindings that load through them (`let sample =
    // nc.load("file")`), giving the provider-read fold its name -> (provider,
    // path) map. Both plain and static load bindings are recognized.
    let providerAliases =
        decls |> List.fold (fun acc d ->
            match d.Value with
            | DeclImport ([pname], ImportQualified aliasOpt) when isProviderModuleName pname ->
                let alias = aliasOpt |> Option.defaultValue pname
                Map.add alias pname acc
            | _ -> acc) Map.empty
    let providerRoots =
        if exact then Map.empty else
        decls |> List.fold (fun acc d ->
            match d.Value with
            | DeclLet { Pattern = { Kind = PatternKind.PatVar root }; Value = { Kind = ExprKind.ExprApp ({ Kind = ExprKind.ExprField ({ Kind = ExprKind.ExprVar alias }, "load") }, [{ Kind = ExprKind.ExprLit (LitString path) }]) } }
            | DeclStatic { Pattern = { Kind = PatternKind.PatVar root }; Value = { Kind = ExprKind.ExprApp ({ Kind = ExprKind.ExprField ({ Kind = ExprKind.ExprVar alias }, "load") }, [{ Kind = ExprKind.ExprLit (LitString path) }]) } }
                when Map.containsKey alias providerAliases ->
                Map.add root (providerAliases[alias], path) acc
            | _ -> acc) Map.empty

    let domainAliases =
        decls |> List.choose (fun d ->
            match d.Value with
            | DeclImport ([ name ], ImportQualified alias) -> Some (defaultArg alias name, name)
            | _ -> None) |> Map.ofList

    // Phase 2: Dependency graph over bound names -- a destructured decl's
    // names share the decl's dependencies -- and topological sort.
    // A static CALLEE'S body is part of the initializer's dependency set: `let
    // static a = f()` with `static function f() = z` needs `z` folded before
    // `a`, and nothing about the call text names `z`. Walked transitively
    // (f may call g may read z) with a visited set, so a self- or mutually-
    // recursive static function terminates rather than looping; the callee's
    // own parameters are its locals and are subtracted, never dependencies.
    let rec namesThroughStaticCallees (visited: Set<string>) (names: Set<string>) : Set<string> =
        let callees =
            names |> Set.filter (fun n -> Map.containsKey n staticFuncs && not (Set.contains n visited))
        if Set.isEmpty callees then names
        else
            let visited' = Set.union visited callees
            let fromBodies =
                callees
                |> Set.toList
                |> List.map (fun f ->
                    let fd = staticFuncs[f]
                    Set.difference (collectFreeNames fd.Body) (Set.ofList fd.Params))
                |> Set.unionMany
            namesThroughStaticCallees visited' (Set.union names fromBodies)
    let deps =
        pending
        |> List.collect (fun pd ->
            let direct = namesThroughStaticCallees Set.empty (collectFreeNames pd.Expr)
            // NAMING A STRUCT PULLS IN THE STRUCT'S OWN STATICS: a static
            // expression that mentions a struct TYPE by name (`idx_card(R)`)
            // is going to fold that struct's field bounds and conjuncts,
            // which may name statics the mentioning expression never does
            // (`static struct R { m: Int<min=-L, max=L> }` with
            // `let static L = 1` gives `idx_card(R)` a real dependency on L
            // no walk of the CALL can see). Without this edge the
            // topological sort could fold the call first and fail with
            // "undefined variable 'L'" against a perfectly good program.
            // Field names themselves are excluded: bound per cell, not
            // statics. Struct names reach this fold two ways, neither
            // covering the other: MENTIONED as a value (an ExprVar, already
            // in `direct`), or CONSTRUCTED as a literal (an ExprStruct,
            // whose name is not an ExprVar) -- seeded into the lookup only,
            // never into `refs`, so a static sharing a struct's name cannot
            // gain a spurious self-edge.
            let mentioned = Set.union direct (collectStructLitNames pd.Expr)
            let structRefs =
                mentioned |> Set.fold (fun acc n ->
                    match Map.tryFind n structInfos with
                    | None -> acc
                    | Some info ->
                        let fieldNames = Set.ofList info.Fields
                        let bounds =
                            info.FieldDecls
                            |> List.collect (fun f ->
                                match f.Bound with
                                | Some b -> [ b.Lo; b.Hi ] |> List.choose id
                                | None -> [])
                        let named =
                            (bounds @ info.Conjuncts)
                            |> List.fold (fun s e -> Set.union s (collectFreeNames e)) Set.empty
                        Set.union acc (Set.difference named fieldNames)) Set.empty
            let refs = Set.union direct structRefs
            // Only dependencies on OTHER static values (not functions, not
            // names bound by this same declaration)
            let declDeps = Set.difference (Set.intersect refs staticNames) (Set.ofList pd.Names)
            pd.Names |> List.map (fun n -> (n, declDeps)))
        |> Map.ofList

    match topoSort deps with
    | Error cycle ->
        Error ($"""Static evaluation: circular dependency among: {(cycle |> String.concat ", ")}""")
    | Ok evalOrder ->
        // Phase 3: Evaluate each declaration once, in dependency order.
        // Duplicate names across decls: Map.ofList keeps the last decl,
        // matching the pre-assertion shadowing behavior.
        let nameToDecl =
            pending
            |> List.collect (fun pd -> pd.Names |> List.map (fun n -> (n, pd)))
            |> Map.ofList
        let calledRef = ref Set.empty
        // (a static function of this module is the one its name means here)
        let functions = staticFuncs |> Map.fold (fun fs n def -> Map.add n def fs) imported.Functions
        let homes = imported.Homes |> Map.filter (fun n _ -> not (Map.containsKey n staticFuncs))
        let mutable env = { Values = imported.Values; Globals = imported.Values; Functions = functions; Homes = homes; CalledFunctions = calledRef; ProviderRoots = providerRoots; DomainAliases = domainAliases; Structs = structInfos; Segments = segmentTables decls; Widths = imported.Widths
                            Quantities = imported.Quantities; Locals = Set.empty; Units = declaredUnits; Aliases = axes; UnitTarget = None
                            RuntimeLocals = Map.empty; LocalTypes = Map.empty; InCallee = false; TypeReads = None; Unsettled = Set.empty }
        let mutable failures : StaticFailure list = []
        let mutable wrapped : Set<string> = Set.empty
        let mutable evaluated = Set.empty

        for name in evalOrder do
            match Map.tryFind name nameToDecl with
            | Some pd when not (Set.contains pd.Id evaluated) ->
                evaluated <- Set.add pd.Id evaluated
                if isLambdaExpr pd.Expr then
                    ()  // function definition, lowered as an ordinary closure
                else
                    match foldDeclared env pd with
                    | Ok (folded, itWrapped) ->
                        env <- folded
                        if itWrapped then wrapped <- Set.union wrapped (Set.ofList pd.Names)
                    | Error failure -> failures <- failures @ [ failure ]
            | _ -> ()

        Ok (env, failures, wrapped)

let resolveStatics (decls: Located<Decl> list) : Result<StaticEnv * StaticFailure list, string> =
    resolveStaticsCore false (emptyStaticEnv ()) decls |> Result.map (fun (env, failures, _) -> (env, failures))

/// resolveStatics for a module whose imports are known: `imported` as
/// resolveStaticsCore reads it (its functions: TypeCheckValidate.importedStaticFunctions).
let resolveStaticsWith (imported: StaticEnv) (decls: Located<Decl> list) : Result<StaticEnv * StaticFailure list, string> =
    resolveStaticsCore false imported decls |> Result.map (fun (env, failures, _) -> (env, failures))

/// `resolveStatics` for a caller that knows only the units and the type aliases the
/// module imports, and the statics whose value carries a unit, by the name the
/// module reads them.
let resolveStaticsWithUnits (importedUnits: Map<string, Blade.Types.UnitSig>) (importedAliases: Map<string, TypeExpr>)
                            (importedQuantities: Map<string, StaticValue>)
                            (decls: Located<Decl> list) : Result<StaticEnv * StaticFailure list, string> =
    resolveStaticsWith { emptyStaticEnv () with Units = importedUnits; Aliases = importedAliases; Quantities = importedQuantities } decls

/// Settle a `let static` that reads a type, at its declaration: `env` is what the
/// module's statics have come to, with the checker's reader in it.
let settleStatic (env: StaticEnv) (binding: Binding) (span: Span) : Result<StaticEnv, StaticFailure> =
    foldDeclared env { Id = 0; Pattern = binding.Pattern; Names = collectPatternBindings binding.Pattern |> Set.toList
                       Expr = binding.Value; Span = span; Annot = binding.Type }
    |> Result.map fst

/// A module's plain type aliases, for its importers' folds.
let typeAliasesOf (decls: Located<Decl> list) : Map<string, TypeExpr> =
    decls |> List.choose (fun d ->
        match d.Value with
        | DeclType (TyDeclAlias (name, [], t)) -> Some (name, t)
        | _ -> None) |> Map.ofList

/// What the imports of a module bring of a table each imported module exports,
/// under the names the module reads: `alias.name` for a qualified import -- also
/// the bare name where `bare` (a type has both) -- and the name itself for a
/// selective one. `tableOf` is None for a module that is not known.
let importedEntries (bare: bool) (tableOf: string -> Map<string, 'a> option) (decls: Located<Decl> list) : Map<string, 'a> =
    decls |> List.fold (fun acc d ->
        match d.Value with
        | DeclImport (qname, style) ->
            (match tableOf (String.concat "." qname), style with
             | None, _ -> acc
             | Some table, ImportQualified aliasOpt ->
                 let alias = aliasOpt |> Option.defaultWith (fun () -> List.last qname)
                 table |> Map.fold (fun m n x ->
                     let m = Map.add $"{alias}.{n}" x m
                     // (a synthetic import, `Lib'`, stands for a type a kernel names: it
                     // brings no bare name)
                     if bare && not (alias.EndsWith "'") then Map.add n x m else m) acc
             | Some table, ImportSelective names ->
                 names |> List.fold (fun m n -> match Map.tryFind n table with Some x -> Map.add n x m | None -> m) acc)
        | _ -> acc) Map.empty

/// The statics of a module for a reader that REFUSES on what they say
/// (TypeCheck.emptyDimensionErrors): the values `resolveStatics` folds, seeded
/// with the module's imports, less each one read from a provider's store and
/// what depends on it; with the names of the statics whose own
/// arithmetic wrapped (their value is the wrapped one, here as everywhere).
/// None on a circular dependency. It opens no file, so it may run before every
/// elaboration.
let resolveExactStatics (imported: StaticEnv) (decls: Located<Decl> list) : (StaticEnv * Set<string>) option =
    match resolveStaticsCore true imported decls with
    | Ok (env, _, wrapped) -> Some (env, wrapped)
    | Error _ -> None

/// The static a config argument of an elaborated operation names, `n` or an
/// imported `Lib.n`: the name it is looked up under in `StaticEnv.Values`.
[<return: Struct>]
let (|StaticName|_|) (e: ExprKind) : string voption =
    match e with
    | ExprKind.ExprVar n -> ValueSome n
    | ExprKind.ExprField ({ Kind = ExprKind.ExprVar alias }, n) -> ValueSome $"{alias}.{n}"
    | _ -> ValueNone

/// A module's folded statics, with the names of those whose own arithmetic
/// wrapped; None when they do not resolve.
type FoldedStatics = Lazy<(StaticEnv * Set<string>) option>

/// What the declarations `decls` of one module import, as the seed
/// `resolveStaticsWith` reads (`k`, or `Lib.k`), with the imported names whose
/// value wrapped. `known` answers the folded statics of a module by its dotted
/// name. An imported name is the value its own module gave it, and an imported
/// static function reads that module's statics (`Homes`). A name two imports
/// bring, or an import and this module, is not followed.
let importedStatics (known: string -> FoldedStatics option) (decls: Located<Decl> list) : StaticEnv * Set<string> =
    let imports =
        decls |> List.choose (fun d ->
            match d.Value with
            | DeclImport (qname, style) -> known (String.concat "." qname) |> Option.map (fun from -> (qname, style, from))
            | _ -> None)
    let nothing = emptyStaticEnv ()
    if imports.IsEmpty then nothing, Set.empty else
    let rec binders (p: Pattern) =
        match p.Kind with
        | PatternKind.PatCons (h, t) -> Set.union (binders h) (binders t)
        | PatternKind.PatTuple ps -> ps |> List.map binders |> Set.unionMany
        | _ -> collectPatternBindings p
    let own =
        decls |> List.map (fun d ->
            match d.Value with
            | DeclLet b | DeclStatic b -> binders b.Pattern
            | DeclFunction f -> Set.singleton f.Name
            | _ -> Set.empty) |> Set.unionMany
    let aliasOf (qname: QualifiedName) (alias: Ident option) = alias |> Option.defaultWith (fun () -> List.last qname)
    let brought =
        decls |> List.collect (fun d ->
            match d.Value with
            | DeclImport (qname, ImportQualified alias) -> [ aliasOf qname alias ]
            | DeclImport (_, ImportSelective names) -> names
            | _ -> []) |> List.countBy id |> Map.ofList
    let single (n: string) = not (own.Contains n) && Map.tryFind n brought = Some 1
    let entries =
        imports |> List.collect (fun (qname, style, from) ->
            match from.Value with
            | None -> []
            | Some (lib, libWrapped) ->
                match style with
                | ImportSelective names -> names |> List.filter single |> List.map (fun n -> (n, n, lib, libWrapped))
                | ImportQualified alias when single (aliasOf qname alias) ->
                    let prefix = aliasOf qname alias
                    Seq.append (Map.keys lib.Values) (Map.keys lib.Functions) |> Seq.filter (fun k -> not (k.Contains "."))
                    |> Seq.map (fun k -> ($"{prefix}.{k}", k, lib, libWrapped)) |> Seq.toList
                | ImportQualified _ -> [])
    let table (read: string -> StaticEnv -> 'v option) =
        entries |> List.choose (fun (key, n, lib, _) -> read n lib |> Option.map (fun v -> (key, v))) |> Map.ofList
    let unitsOrAliases (read: StaticEnv -> Map<string, 'v>) (name: string) =
        known name |> Option.bind (fun from -> from.Value) |> Option.map (fst >> read)
    { nothing with
        Values = table (fun n lib -> Map.tryFind n lib.Values)
        Widths = table (fun n lib -> Map.tryFind n lib.Widths)
        // (what it measures, and the units and type names a written type may use: G770)
        Quantities = table (fun n lib -> Map.tryFind n lib.Quantities)
        Units = importedEntries true (unitsOrAliases _.Units) decls
        Aliases = importedEntries true (unitsOrAliases _.Aliases) decls
        Functions = table (fun n lib -> Map.tryFind n lib.Functions)
        // (a function `lib` itself imported keeps its own home)
        Homes = table (fun n lib ->
                    if Map.containsKey n lib.Functions then Some (Map.tryFind n lib.Homes |> Option.defaultValue lib)
                    else None) },
    entries |> List.choose (fun (key, n, _, wrapped) -> if wrapped.Contains n then Some key else None) |> Set.ofList

/// resolveStatics for one module of a program that is being elaborated: the
/// statics its own declarations fold to, seeded with what it imports from the
/// program's `modules` (G737). Each imported module is folded at the first
/// import that needs it, as it stands at this stage of the elaboration.
/// `settle` gives a value to those of a module's statics that read a type, where this
/// stage can answer such a read (ElabShapes.elaborationStatics).
let resolveModuleStaticsWith (settle: Located<Decl> list -> StaticEnv * StaticFailure list -> StaticEnv * StaticFailure list)
                             (modules: ModuleDecl list) (decls: Located<Decl> list) : Result<StaticEnv * StaticFailure list, string> =
    let resolve imported decls = resolveStaticsWith imported decls |> Result.map (settle decls)
    let folded = System.Collections.Generic.Dictionary<string, FoldedStatics>()
    let known (name: string) =
        match folded.TryGetValue name with
        | true, f -> Some f
        | _ -> None
    // In program order, so a module sees those before it and no cycle can arise.
    for m in modules do
        let before = Map.ofSeq (folded |> Seq.map (fun kv -> (kv.Key, kv.Value)))
        folded[String.concat "." m.Name] <-
            lazy (match resolve (importedStatics (fun n -> Map.tryFind n before) m.Decls |> fst) m.Decls with
                  | Ok (env, _) -> Some (env, Set.empty)
                  | Error _ -> None)
    resolve (importedStatics known decls |> fst) decls

/// A folded value as source, each number cast to the width it has (a bare literal would take
/// its default again).
let rec staticValueToExpr (sp: Span) (v: StaticValue) : Expr =
    let cast (name: string) (lit: Literal) = mkExpr sp (ExprApp (mkExpr sp (ExprVar name), [ mkExpr sp (ExprLit lit) ]))
    match v with
    | SVInt i -> cast "Int64" (LitInt i)
    | SVInt32 i -> cast "Int32" (LitInt (int64 i))
    | SVNat32 i -> cast "Nat32" (LitInt (int64 i))
    | SVNat64 i -> cast "Nat64" (LitInt (int64 i))
    | SVFloat f -> cast "Float64" (LitFloat f)
    | SVFloat32 f -> cast "Float32" (LitFloat (float f))
    | SVQuantity (x, _) -> staticValueToExpr sp x
    | SVBool b -> mkExpr sp (ExprLit (LitBool b))
    | SVString s -> mkExpr sp (ExprLit (LitString s))
    | SVUnit -> mkExpr sp (ExprLit LitUnit)
    | SVTuple vs -> mkExpr sp (ExprTuple (vs |> List.map (staticValueToExpr sp)))
    | SVArray vs -> mkExpr sp (ExprArrayLit (vs |> List.map (staticValueToExpr sp)))
    | SVStruct (n, fs) -> mkExpr sp (ExprStruct (n, fs |> List.map (fun (fn, v) -> (fn, staticValueToExpr sp v)), None))

/// Convert a StaticValue to a printable string (for debugging)
let rec ppStaticValue (v: StaticValue) : string =
    match v with
    | SVInt n -> string n
    | SVFloat f -> sprintf "%g" f
    | SVInt32 n -> string n
    | SVNat32 n -> string n
    | SVNat64 n -> string n
    | SVFloat32 f -> sprintf "%g" f
    | SVQuantity (x, u) -> $"{ppStaticValue x} {Blade.Types.ppUnitSig u}"
    | SVBool b -> if b then "true" else "false"
    | SVString s -> $"\"{s}\""
    | SVUnit -> "()"
    | SVTuple vs -> $"""({(vs |> List.map ppStaticValue |> String.concat ", ")})"""
    | SVArray vs -> $"""[{(vs |> List.map ppStaticValue |> String.concat ", ")}]"""
    | SVStruct (n, fs) ->
        $"""{n} {{ {(fs |> List.map (fun (fn, v) -> $"{fn} = {ppStaticValue v}") |> String.concat ", ")} }}"""

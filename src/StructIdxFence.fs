/// The constrained-record INDEX FENCE: the semantic half of the
/// constrained-index-types feature. This module answers three questions
/// and nothing else: (1) is this struct STATIC -- are all its fields
/// StaticValue-representable; (2) is this struct INDEX-ELIGIBLE --
/// additionally, is every field an Int with statically-foldable bounds,
/// so its solutions can be found by enumerating a rectangular box; (3) at
/// one cell of that box, do the struct's conjuncts hold.
///
/// It does NOT enumerate, order, count, or cap. That is the counting
/// layer's job (StructIdxSpec), deliberately: the certificate discipline
/// wants two independent enumeration routes over ONE shared cell
/// predicate, and a shared enumerator here would make them agree for the
/// wrong reason.
///
/// THE TWO READINGS, the semantic law of this feature: one conjunct list,
/// two readings. At CONSTRUCTION a false conjunct is an ERROR
/// (assert-not-solve, unchanged in both worlds -- the runtime guard in
/// TypeCheck.synthesizeStructChecks and the fold-time check in
/// StaticEval's ExprStruct arm); at ENUMERATION a false conjunct is
/// EXCLUSION (membership). `evalConjunctsAtCell` below implements the
/// SECOND reading only, returning `Ok false` rather than an error for a
/// violated conjunct. Construction must never be routed through it.
module Blade.StructIdxFence

open Blade.Ast
open Blade.StaticEval

// The box

/// One field's box range. INCLUSIVE ON BOTH ENDS -- the fence normalizes
/// `in lo .. hi` (half-open) and `<min=a, max=b>` (inclusive) alike.
type FieldBox = {
    Field: string
    Lo: int64
    Hi: int64
}

/// A struct that passed the index fence: the box, plus the conjuncts to
/// filter it by.
type StructBoxSpec = {
    Name: string
    /// DECLARATION order = lex nesting order, first field outermost.
    Fields: FieldBox list
    /// The DECLARED where-conjuncts only: desugared field-bound conjuncts
    /// are absent since the box already enforces them exactly. Numbering
    /// agrees with the construction reading's (both count 1-based over
    /// `Ast.structConjuncts`' order, declared conjuncts FIRST).
    Conjuncts: Expr list
}

/// Number of values a field's box admits. Zero when the range is inverted:
/// an EMPTY box is a legitimate (warned-about) outcome, not an error.
let extent (b: FieldBox) : int64 =
    if b.Hi < b.Lo then 0L
    else
        let n = bigint b.Hi - bigint b.Lo + bigint.One
        if n > bigint System.Int64.MaxValue then System.Int64.MaxValue else int64 n

// Type classification

/// Short human-readable label for a field's declared type, for
/// diagnostics. Deliberately lossy: names a REJECTION REASON, not source.
let rec typeExprLabel (ty: TypeExpr) : string =
    match ty with
    | TyInt32 -> "Int32"
    | TyInt64 -> "Int64"
    | TyFloat32 -> "Float32"
    | TyFloat64 -> "Float64"
    | TyComplex64 -> "Complex64"
    | TyComplex128 -> "Complex128"
    | TyBool -> "Bool"
    | TyString -> "String"
    | TyChar -> "Char"
    | TyUnit -> "Unit"
    | TyNamed (n, []) -> n
    | TyNamed (n, _) -> n + "<...>"
    | TyBounded (b, _, _) -> typeExprLabel b
    | TyConstrained (inner, _) -> typeExprLabel inner
    | TyArray _ -> "an array type"
    | TyAbstractArray _ -> "an abstract array type"
    | TyFunc _ -> "a function type"
    | TyTuple ts -> $"a {List.length ts}-tuple type"
    | TyVar (v, _) -> $"type variable {v}"
    | _ -> "a non-enumerable type"

/// Is this field type an Int? Unit/tag arguments are transparent -- a
/// tagged `Int<angular_momentum>` enumerates like a bare `Int`. `Nat` is
/// deliberately EXCLUDED: motivating boxes are shifted and carry negative
/// values (m in [-l, l]), and a non-negative type whose box straddles
/// zero would be a contradiction the fence cannot see.
[<TailCall>]
let rec private isIntFieldType (ty: TypeExpr) : bool =
    match ty with
    | TyInt32 | TyInt64 -> true
    // `Nat` (Nat32, Nat64) is an integer field whose box must not go negative (the fence
    // checks the folded lower bound); the enumeration reading is the same.
    | TyNamed (("Int" | "Int32" | "Int64" | "Nat" | "Nat32" | "Nat64"), _) -> true
    | TyBounded (b, _, _) -> isIntFieldType b
    | TyConstrained (inner, _) -> isIntFieldType inner
    | _ -> false

// THE WEAK FENCE (`static struct` eligibility) is implemented once, at its
// only call site, in TypeCheck's TyDeclStruct registration arm; the INDEX
// fence below consumes that decision through `StructStaticInfo.IsStatic`.

// The strong (index) fence

let private seqResult (rs: Result<'a, string> list) : Result<'a list, string> =
    rs |> List.fold (fun acc r ->
        acc |> Result.bind (fun xs -> r |> Result.map (fun x -> xs @ [x]))) (Ok [])

/// Fold a bound expression to an int64 in the static environment. Bounds
/// may name statics and call static functions (TypeCheck's
/// `StructBoundScope`); a bound naming an EARLIER FIELD fails here with
/// "undefined variable" -- same-record dependent bounds are out of the
/// BOX grammar.
let private foldBound (env: StaticEnv) (sname: string) (fname: string) (side: string) (e: Expr) : Result<int64, string> =
    match evalExpr env maxSteps e with
    | Ok (SVInt n) -> Ok n
    | Ok (SVNat64 n) -> Error $"struct {sname}, field '{fname}': the {side} bound is {n}, and a domain's coordinates are signed Int64, whose largest value is {System.Int64.MaxValue}"
    | Ok v -> Error $"struct {sname}, field '{fname}': {side} bound is not static -- it folded to {ppStaticValue v}, not an integer"
    | Error why -> Error $"struct {sname}, field '{fname}': {side} bound is not static -- {why}"

/// One field's normalized inclusive box.
let private fieldBox (env: StaticEnv) (sname: string) (f: FieldDecl) : Result<FieldBox, string> =
    if not (isIntFieldType f.Type) then
        Error ($"struct {sname}, field '{f.Name}': non-enumerable field type {(typeExprLabel f.Type)} -- an index-eligible struct needs every field Int with static bounds")
    else
        // The inclusive box, whichever spelling was written: `max=b` is `b`, the
        // end of `in lo .. hi` is `hi - 1`. (`b + 1`, as `Ast.fieldBoxBounds` writes it, wraps
        // at the largest value of the type.)
        let isNat = (match f.Type with TyNamed (("Nat" | "Nat32" | "Nat64"), _) -> true | _ -> false)
        match f.Bound with
        | Some { Lo = Some loE; Hi = Some hiE; HiInclusive = inclusive } ->
            foldBound env sname f.Name "min" loE |> Result.bind (fun lo ->
            foldBound env sname f.Name "max" hiE |> Result.bind (fun hi ->
                if isNat && lo < 0L then
                    Error $"struct {sname}, field '{f.Name}': the box of an unsigned field cannot start below 0 (min folded to {lo})"
                else Ok { Field = f.Name; Lo = lo; Hi = (if inclusive then hi else hi - 1L) }))
        | _ ->
            Error ($"struct {sname}, field '{f.Name}': unbounded field -- an index-eligible struct needs a static min and max")

/// STRONG FENCE, over an explicit declaration. `isStatic` is the DECLARED
/// `static struct` marker: index-eligibility is an OPT-IN, not a property
/// a struct can acquire by accident.
let structStaticFenceOf
        (env: StaticEnv)
        (name: string)
        (isStatic: bool)
        (fields: FieldDecl list)
        (declared: Expr list)
        : Result<StructBoxSpec, string> =
    if not isStatic then
        Error $"struct {name} is not declared static -- write `static struct {name}` to make it index-eligible"
    elif List.isEmpty fields then
        Error $"struct {name} has no fields -- an index-eligible struct needs at least one"
    else
        fields
        |> List.map (fieldBox env name)
        |> seqResult
        |> Result.map (fun boxes ->
            // (an unsigned static of the clause is read signed, as the fields are: formalism 2.4)
            let names = fields |> List.map _.Name |> Set.ofList
            { Name = name; Fields = boxes; Conjuncts = declared |> List.map (signedStatics env true (fun _ _ -> ()) names) })

/// STRONG FENCE, by name, resolved against the static evaluator's struct
/// registry (declaration order is irrelevant).
let structStaticFence (env: StaticEnv) (name: string) : Result<StructBoxSpec, string> =
    match Map.tryFind name env.Structs with
    | None -> Error $"'{name}' is not a declared struct"
    | Some info -> structStaticFenceOf env name info.IsStatic info.FieldDecls info.Declared

// The enumeration reading

/// Fold the struct's conjuncts at ONE cell of the box. `Ok true`: the cell
/// satisfies every conjunct, a MEMBER of the solution set. `Ok false`:
/// some conjunct is false, EXCLUDED -- the enumeration reading, NOT an
/// error (construction-false is an error and lives elsewhere). `Error _`:
/// a conjunct did not fold to a boolean within its budget; the reason is
/// raw, since the caller owns the witness-cell suffix.
///
/// The budget is `StaticEval.cellBudget`, spent afresh PER CELL and far
/// smaller than the `let static` folding budget, keeping the worst case
/// at the box cap from being 100,000 steps x 100,000 cells.
/// `StructIdxSpec.routeFlat` stops at the FIRST erroring cell, so a
/// conjunct that cannot fold is paid once, not once per cell.
let evalConjunctsAtCell
        (env: StaticEnv)
        (spec: StructBoxSpec)
        (cell: (string * int64) list)
        : Result<bool, string> =
    // A cell must bind every field: a partial cell would silently read a
    // same-named static from the ambient environment instead of failing.
    let cellNames = cell |> List.map fst
    let fieldNames = spec.Fields |> List.map (_.Field)
    if List.length cellNames <> List.length fieldNames
       || not (fieldNames |> List.forall (fun f -> List.contains f cellNames)) then
        Error ($"""struct {spec.Name}: cell binds {{{(String.concat ", " cellNames)}}} but the box has fields {{{(String.concat ", " fieldNames)}}}""")
    else
        let cellEnv =
            { env with
                Values = cell |> List.fold (fun m (n, v) -> Map.add n (SVInt v) m) env.Values
                Locals = Set.union env.Locals (Set.ofList cellNames) }
        let rec go i (cs: Expr list) =
            match cs with
            | [] -> Ok true
            | c :: rest ->
                // Skipped in BOTH readings via the one shared predicate.
                if isPplLicenseConjunct c then go (i + 1) rest
                else
                    match evalExprWith cellEnv cellBudget c with
                    | Ok (SVBool true) -> go (i + 1) rest
                    | Ok (SVBool false) -> Ok false
                    | Ok _ -> Error $"conjunct {i} of {spec.Name} is not a boolean at compile time"
                    | Error why -> Error $"conjunct {i} of {spec.Name} did not fold: {why}"
        go 1 spec.Conjuncts

// ---------------------------------------------------------------------------
// The enumeration recogniser (docs/plans/structural/06, 3.1): from the
// struct's DECLARED conjuncts to a DomainPlan, or the reason it is not
// closed-form (class B).
//
// Each conjunct normalizes to `Σ a_i x_i + c ⋈ 0` over the fields; `<`
// tightens to `<= -1`, `>=`/`>` swap sides, `==` becomes two inequalities,
// `abs(e) <= c` becomes `e <= c, -e <= c`, a `static` name or a
// field-free subexpression folds to a constant. A conjunct bounds its
// HIGHEST-INDEXED field, with signed floor or ceiling division. Difference
// constraints (at most two fields, unit coefficients) are projected
// (Fourier-Motzkin, innermost first) so every level's interval is exactly the
// set with a completion; a bound with several earlier fields is attached
// unprojected (an empty interval at a dead prefix costs one empty loop).
// ---------------------------------------------------------------------------

open Blade.Types

type private LinForm = { Vars: Map<int, int64>; K: int64 }

let private linAdd (a: LinForm) (b: LinForm) =
    let coefs = b.Vars |> Map.fold (fun m k v -> Map.add k ((Map.tryFind k m |> Option.defaultValue 0L) + v) m) a.Vars
    { Vars = coefs |> Map.filter (fun _ v -> v <> 0L); K = a.K + b.K }
let private linScale (s: int64) (a: LinForm) =
    { Vars = a.Vars |> Map.map (fun _ v -> v * s) |> Map.filter (fun _ v -> v <> 0L); K = a.K * s }
let private linNeg = linScale -1L

/// `e` as a linear form over the fields (by index), constants folded in the
/// static environment. Error names the first non-linear shape met.
let rec private linOf (env: StaticEnv) (fieldIx: Map<string, int>) (e: Expr) : Result<LinForm, string> =
    let constOf (x: Expr) =
        match evalExpr env maxSteps x with
        | Ok (SVInt n) -> Ok { Vars = Map.empty; K = n }
        | Ok v -> Error $"`{ppStaticValue v}` is not an integer"
        | Error why -> Error why
    match e.Kind with
    | ExprVar f when Map.containsKey f fieldIx -> Ok { Vars = Map.ofList [ (fieldIx[f], 1L) ]; K = 0L }
    | ExprLit (LitInt n) -> Ok { Vars = Map.empty; K = n }
    | ExprVar _ -> constOf e
    | ExprUnaryOp (OpNeg, inner) -> linOf env fieldIx inner |> Result.map linNeg
    | ExprBinOp (_, OpAdd, a, b) ->
        linOf env fieldIx a |> Result.bind (fun la -> linOf env fieldIx b |> Result.map (linAdd la))
    | ExprBinOp (_, OpSub, a, b) ->
        linOf env fieldIx a |> Result.bind (fun la -> linOf env fieldIx b |> Result.map (fun lb -> linAdd la (linNeg lb)))
    | ExprBinOp (_, OpMul, a, b) ->
        (match linOf env fieldIx a, linOf env fieldIx b with
         | Ok la, Ok lb when la.Vars.IsEmpty -> Ok (linScale la.K lb)
         | Ok la, Ok lb when lb.Vars.IsEmpty -> Ok (linScale lb.K la)
         | Ok _, Ok _ -> Error "a product of two field terms is not linear"
         | Error w, _ | _, Error w -> Error w)
    | ExprTyped (inner, _) -> linOf env fieldIx inner
    | _ ->
        let names = fieldIx |> Map.toList |> List.map fst |> String.concat ", "
        constOf e |> Result.mapError (fun why -> $"not a linear expression in the fields {names} ({why}; node {e.Kind.GetType().Name})")

/// `Σ a_i x_i + c <= 0` constraints from one conjunct.
let rec private constraintsOf (env: StaticEnv) (fieldIx: Map<string, int>) (c: Expr) : Result<LinForm list, string> =
    let le (l: Expr) (r: Expr) =   // l <= r  ->  l - r <= 0
        linOf env fieldIx l |> Result.bind (fun ll -> linOf env fieldIx r |> Result.map (fun lr -> [ linAdd ll (linNeg lr) ]))
    match c.Kind with
    | ExprBinOp (_, OpLe, { Kind = ExprApp ({ Kind = ExprVar "abs" }, [ inner ]) }, r) ->
        // abs(e) <= r  ->  e <= r, -e <= r
        le inner r |> Result.bind (fun a -> le (inheritSpan inner (ExprUnaryOp (OpNeg, inner))) r |> Result.map (fun b -> a @ b))
    | ExprBinOp (_, OpGe, r, { Kind = ExprApp ({ Kind = ExprVar "abs" }, [ inner ]) }) ->
        le inner r |> Result.bind (fun a -> le (inheritSpan inner (ExprUnaryOp (OpNeg, inner))) r |> Result.map (fun b -> a @ b))
    | ExprBinOp (_, OpLe, l, r) -> le l r
    | ExprBinOp (_, OpGe, l, r) -> le r l
    | ExprBinOp (_, OpLt, l, r) -> le l r |> Result.map (List.map (fun f -> { f with K = f.K + 1L }))
    | ExprBinOp (_, OpGt, l, r) -> le r l |> Result.map (List.map (fun f -> { f with K = f.K + 1L }))
    | ExprBinOp (_, OpEq, l, r) -> le l r |> Result.bind (fun a -> le r l |> Result.map (fun b -> a @ b))
    | ExprBinOp (_, OpAnd, a, b) ->
        constraintsOf env fieldIx a |> Result.bind (fun ca -> constraintsOf env fieldIx b |> Result.map (fun cb -> ca @ cb))
    | ExprApp ({ Kind = ExprVar "abs" }, [ _ ]) ->
        Error "a bare `abs(...)` is not a boolean conjunct"
    | ExprBinOp (_, (OpNeq | OpOr), _, _) -> Error "`!=` and `||` are not closed-form (the solution set is not an interval per prefix)"
    | ExprBinOp (_, OpMod, _, _) -> Error "a congruence is not closed-form in v1"
    | _ -> Error "not a linear inequality (`<=`, `<`, `>=`, `>`, `==`, `abs(..) <= ..`) on the fields"

/// Shared projection of a box cut by linear half-spaces. Reindexing a
/// domain changes the walk only. Its cardinality is already known.
let private projectForms (spec: StructBoxSpec) (card: int64 option) (forms: LinForm list) =
    let fields = Array.ofList spec.Fields
    let r = fields.Length
    let emptyPlan () =
        { Name = spec.Name
          Levels = [ for k in 0 .. r - 1 -> { Axis = None; Field = fields[k].Field; Lo = [ { Divisor = 1L; Const = 1L; Coefs = [] } ]; Hi = [ { Divisor = 1L; Const = 0L; Coefs = [] } ] } ]
          Card = 0L }
    // Difference constraints `x_a - x_b <= c` (a or b = -1 for none),
    // keyed by (a, b) with the tightest c: projected below. Every other
    // constraint bounds its highest field by an affine form over the
    // earlier ones and is attached to that level as it stands.
    let diff = System.Collections.Generic.Dictionary<int * int, int64>()
    let tighten (a: int) (b: int) (c: int64) =
        match diff.TryGetValue((a, b)) with
        | true, c0 when c0 <= c -> ()
        | _ -> diff[(a, b)] <- c
    let generalLo = Array.init r (fun _ -> ResizeArray<DomainAffine>())
    let generalHi = Array.init r (fun _ -> ResizeArray<DomainAffine>())
    for k in 0 .. r - 1 do
        tighten k -1 fields[k].Hi       // x_k <= Hi
        tighten -1 k (-fields[k].Lo)    // -x_k <= -Lo
    let mutable bad : string option = None
    let mutable infeasible = false
    for f in forms do
        if bad.IsNone then
            match f.Vars |> Map.toList with
            | [] -> if f.K > 0L then infeasible <- true
            | [ (k, a) ] when a = 1L || a = -1L ->
                // a = +1:  x_k + K <= 0  ->   x_k <= -K, key (k, -1)
                // a = -1: -x_k + K <= 0  ->  -x_k <= -K, key (-1, k)
                // Both store -K: key (-1, k) with c means -x_k <= c.
                // (Storing +K here dropped every single-field lower
                // bound -- `where i > 5` enumerated the whole box.)
                if a = 1L then tighten k -1 (-f.K) else tighten -1 k (-f.K)
            | [ (i, ai); (j, aj) ] when (ai = 1L || ai = -1L) && ai = -aj ->
                if ai = 1L then tighten i j (-f.K) else tighten j i (-f.K)
            | coefs ->
                let k = coefs |> List.map fst |> List.max
                let ak = coefs |> List.find (fun (v, _) -> v = k) |> snd
                if ak = System.Int64.MinValue then
                    bad <- Some $"in {spec.Name}, the coefficient of '{fields[k].Field}' exceeds the divisor range"
                else
                    let others = coefs |> List.filter (fun (v, _) -> v <> k)
                    // a*x + rest <= 0: floor(-rest/a) above, ceil(rest/|a|) below.
                    let add (dest: ResizeArray<DomainAffine>) (b: DomainAffine) =
                        if b.Coefs.IsEmpty then
                            dest.Add { b with Const = domainQuotient b.Divisor b.Const; Divisor = 1L }
                        else dest.Add b
                    if ak > 0L then
                        add generalHi[k] { Divisor = ak; Const = -f.K; Coefs = others |> List.map (fun (j, a) -> (j, -a)) }
                    else
                        add generalLo[k] { Divisor = (if ak = -1L then 1L else ak); Const = f.K; Coefs = others }
    match bad with
    | Some why -> Error why
    | None ->
    if infeasible then Ok (emptyPlan ())
    else
    // Fourier-Motzkin over the difference constraints, innermost first:
    // level v's ends are the constraints on x_v over smaller fields;
    // eliminating v combines each lower/upper pair into a constraint
    // among the smaller fields (so no prefix is dead for these).
    let levels = Array.zeroCreate<DomainLevel> r
    let mutable empty = false
    for v in r - 1 .. -1 .. 0 do
        let uppers = diff |> Seq.filter (fun kv -> fst kv.Key = v && snd kv.Key < v) |> Seq.map (fun kv -> snd kv.Key, kv.Value) |> List.ofSeq   // x_v <= x_b + c
        let lowers = diff |> Seq.filter (fun kv -> snd kv.Key = v && fst kv.Key < v) |> Seq.map (fun kv -> fst kv.Key, kv.Value) |> List.ofSeq   // x_a - x_v <= c  ->  x_v >= x_a - c
        let hiForms =
            (uppers |> List.map (fun (b, c) -> if b < 0 then { Divisor = 1L; Const = c; Coefs = [] } else { Divisor = 1L; Const = c; Coefs = [ (b, 1L) ] }))
            @ List.ofSeq generalHi[v]
        let loForms =
            (lowers |> List.map (fun (a, c) -> if a < 0 then { Divisor = 1L; Const = -c; Coefs = [] } else { Divisor = 1L; Const = -c; Coefs = [ (a, 1L) ] }))
            @ List.ofSeq generalLo[v]
        levels[v] <- { Axis = None; Field = fields[v].Field; Lo = loForms; Hi = hiForms }
        for (a, c') in lowers do
            for (b, c) in uppers do
                if a = b then (if c + c' < 0L then empty <- true)
                else tighten a b (c + c')
    if empty then Ok (emptyPlan ())
    else
        let levelList = List.ofArray levels
        Ok { Name = spec.Name; Levels = levelList; Card = card |> Option.defaultWith (fun () -> domainCardOf levelList) }

/// The declared conjuncts as linear forms over the fields; Error names the first that is none.
let private linearForms (env: StaticEnv) (spec: StructBoxSpec) : Result<LinForm list, string> =
    let fields = Array.ofList spec.Fields
    let fieldIx = fields |> Array.mapi (fun i f -> f.Field, i) |> Map.ofArray
    let numbered = spec.Conjuncts |> List.mapi (fun i c -> (i + 1, c))
    numbered
    |> List.fold (fun acc (n, c) ->
        acc |> Result.bind (fun cs ->
            match constraintsOf env fieldIx c with
            | Ok more -> Ok (cs @ more)
            | Error why -> Error $"conjunct {n} of {spec.Name}: {why}")) (Ok [])

/// The recogniser. `spec.Conjuncts` are the DECLARED conjuncts; the box is
/// `spec.Fields`.
let domainPlanOf (env: StaticEnv) (spec: StructBoxSpec) : Result<DomainPlan, string> =
    linearForms env spec |> Result.bind (projectForms spec None)

/// Has a linear domain no cell (BL3040)? Its cost does not grow with the box (gap G1341):
/// the fields are eliminated last to first (Fourier-Motzkin, each combination tightened to
/// integers), which either contradicts itself -- no cell -- or bounds every field by the ones
/// before it. A cell is then looked for inside those bounds; where one field of a pair has a unit
/// coefficient, any choice extends, and the first try finds it. `None`: not decided within the
/// budget, for coefficients that leave gaps between the integers. Error: not linear.
let linearDomainIsEmpty (env: StaticEnv) (spec: StructBoxSpec) : Result<bool option, string> =
    linearForms env spec |> Result.map (fun forms ->
    let r = spec.Fields.Length
    let floorDiv (a: bigint) (b: bigint) = let q = bigint.Divide (a, b) in (if (a.Sign * b.Sign) < 0 && q * b <> a then q - bigint.One else q)
    // A constraint `sum a_i x_i <= c`, divided by the greatest common divisor of its coefficients.
    let tighten (coefs: Map<int, bigint>) (c: bigint) =
        let coefs = coefs |> Map.filter (fun _ a -> not a.IsZero)
        let g = coefs |> Map.fold (fun g _ a -> bigint.GreatestCommonDivisor (g, a)) bigint.Zero
        if g.IsZero then (coefs, c) else (coefs |> Map.map (fun _ a -> a / g), floorDiv c g)
    let box =
        spec.Fields |> List.mapi (fun i f ->
            [ (Map.ofList [ (i, bigint.One) ], bigint f.Hi); (Map.ofList [ (i, bigint.MinusOne) ], -(bigint f.Lo)) ]) |> List.concat
    let start = (forms |> List.map (fun f -> tighten (f.Vars |> Map.map (fun _ a -> bigint a)) (-(bigint f.K)))) @ box
    let tightest cs = cs |> List.groupBy fst |> List.map (fun (coefs, same) -> (coefs, same |> List.map snd |> List.min))
    // The constraints over the fields 0 .. v, for each v, from the last field down.
    let maxConstraints = 2000
    let rec eliminate v (cs: (Map<int, bigint> * bigint) list) (levels: (Map<int, bigint> * bigint) list list) =
        let cs = tightest cs
        if cs.Length > maxConstraints then None
        elif v < 0 then Some (cs, levels)
        else
            let mine, others = cs |> List.partition (fun (a, _) -> a.ContainsKey v)
            let uppers, lowers = mine |> List.partition (fun (a, _) -> a[v].Sign > 0)
            let combined =
                [ for (ua, uc) in uppers do
                    for (la, lc) in lowers do
                        let p, q = ua[v], -la[v]
                        let sum = Map.fold (fun m k a -> Map.add k ((Map.tryFind k m |> Option.defaultValue bigint.Zero) + p * a) m) (ua |> Map.map (fun _ a -> q * a)) la
                        yield tighten sum (q * uc + p * lc) ]
            eliminate (v - 1) (others @ combined) (mine :: levels)
    match eliminate (r - 1) start [] with
    | None -> None
    | Some (rest, _) when rest |> List.exists (fun (_, c) -> c.Sign < 0) -> Some true
    | Some (_, levels) ->
        let levels = Array.ofList levels
        let mutable budget = 10_000
        // Some true: a cell; Some false: none under this prefix; None: out of budget.
        let rec find v (prefix: Map<int, bigint>) : bool option =
            if v = r then Some true
            else
                let ends sign =
                    levels[v] |> List.filter (fun (a, _) -> a[v].Sign = sign) |> List.map (fun (a, c) ->
                        let rest = a |> Map.fold (fun acc k x -> if k = v then acc else acc - x * prefix[k]) c
                        if sign > 0 then floorDiv rest a[v] else -(floorDiv rest (-a[v])))
                let lo, hi = List.max (ends (-1)), List.min (ends 1)
                let rec tries (x: bigint) =
                    if x > hi then Some false
                    elif budget <= 0 then None
                    else
                        budget <- budget - 1
                        match find (v + 1) (Map.add v x prefix) with
                        | Some false -> tries (x + bigint.One)
                        | found -> found
                tries lo
        find 0 Map.empty |> Option.map not)

/// Bounds of the containing product, including tightened difference bounds.
let domainBox (p: DomainPlan) =
    let endpoint combine bs =
        bs |> List.choose (fun b -> if b.Coefs.IsEmpty then Some b.Const else None) |> combine
    p.Levels |> List.map (fun l ->
        { Field = l.Field; Lo = endpoint List.max l.Lo; Hi = endpoint List.min l.Hi })

/// The coordinate a front does not walk: it follows from the front's number and the others, so its weight is one. The
/// last one where it can be; else the first, whose front is then the row itself (weights 1, 0, .., 0).
let frontSolvedAxis (tau: int64 list) : int =
    if List.last tau = 1L then tau.Length - 1 else List.findIndex ((=) 1L) tau

/// Change coordinates to (s, x0, ..., x[r-2]), eliminating the unit last
/// coefficient of s = tau.x. Undo rounded bounds to exact inequalities
/// before substitution. No key enumeration, key sorting or scan of the box.
let frontPlan (p: DomainPlan) (tau: int64 list) =
    let box = domainBox p
    let solved = frontSolvedAxis tau
    let kept = List.removeAt solved box
    let bound pick = (tau, box) ||> List.map2 (fun a b -> a * pick b) |> List.sum
    let time = { Field = "__front"; Lo = bound _.Lo; Hi = bound _.Hi }
    let unit i = { K = 0L; Vars = Map.ofList [(i, 1L)] }
    let last =
        tau |> List.removeAt solved |> List.mapi (fun i a -> linScale -a (unit (i+1)))
        |> List.fold linAdd (unit 0)
    let coord i = if i = solved then last elif i < solved then unit (i+1) else unit i
    let constrain i lower (b: DomainAffine) =
        let rhs = b.Coefs |> List.fold (fun acc (j, a) -> linAdd acc (linScale a (coord j))) { K = b.Const; Vars = Map.empty }
        let diff = linAdd (linScale (abs b.Divisor) (coord i)) (linNeg rhs)
        if lower then linNeg diff else diff
    let forms =
        p.Levels |> List.mapi (fun i l ->
            List.map (constrain i true) l.Lo @ List.map (constrain i false) l.Hi)
        |> List.concat
    projectForms { Name = p.Name; Fields = time :: kept; Conjuncts = [] } (Some p.Card) forms

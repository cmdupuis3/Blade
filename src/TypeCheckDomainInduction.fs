/// Induction over the canonical enumeration of one leading index type.
/// Tuple binders expose the key, never the packed offset or the current schedule.
module Blade.TypeCheckDomainInduction

open Blade.Ast
open Blade.Unify
open Blade.Types
open Blade.IR
open Blade.TypedAst
open Blade.TypeEnv
open Blade.TypeCheckSupport
open Blade.TypeCheckInferEntries
open Blade.OptimizeGates

/// A non-source iterator spelling transports the proof through the
/// ordinary checked for-in node. Lowering keys the plan by its fresh IR id.
let private tileMarker = "__tile$"
let tileWork (name: string) =
    if not (name.StartsWith tileMarker) then None else
    match System.Int64.TryParse(name.Substring tileMarker.Length) with
    | true, w when w > 0L -> Some w
    | _ -> None

/// Recover the boundary between the leading index and its slice before
/// unrestricted products erase to ordinary, row-major dense axes.
let private shape env (at: IRArrayType) head =
    let resolved =
        match head with
        | TyNamed (n, []) ->
            match lookupTypeDef n env with
            | Some (TDIIndexType (_, _, body)) -> body
            | _ -> head
        | _ -> head
    match resolved, at.IndexTypes with
    | _, { Extent = IRSparseKeys (SkDomain p) } :: tail -> Ok (p, true, tail)
    | TyProduct factors, axes ->
        let factors = Blade.TypeLower.productFactors env factors
        if factors.Length > axes.Length then Error "missing product factors in the lowered array" else
        let leading, tail = List.splitAt factors.Length axes
        let constant c = [{ Const = c; Coefs = []; Divisor = 1L }]
        let rec levels i acc card = function
            | [] ->
                Ok ({ Name = "product"; Levels = List.rev acc; Card = card }, false, tail)
            | { Extent = IRLit (IRLitInt n); IxKind = IxKPlain; Rank = 1; Symmetry = SymNone; Tag = tag } :: rest
                when n > 0L && card <= System.Int64.MaxValue / n ->
                let l = { Field = $"x{i}"; Axis = tag; Lo = constant 0L; Hi = constant (n-1L) }
                levels (i+1) (l :: acc) (card*n) rest
            | _ -> Error "product induction needs positive static plain factors and a representable cardinality"
        levels 0 [] 1L leading
    | _ -> Error "a tuple step destructures one leading product index (<X, Y> or a linear static struct)"

/// A stationarity proof is only needed for the alternative traversal. Each
/// unproved read retains its full membership and strict prefix tests.
let private schedule (p: DomainPlan) (lags: int64 list option list) =
    let box = Blade.StructIdxFence.domainBox p
    let small (n: int64) = n >= -2147483647L && n <= 2147483647L
    let safe (f: DomainAffine) =
        small f.Const && small f.Divisor && (f.Coefs |> List.forall (fun (_, a) -> a >= -1000000L && a <= 1000000L))
    let rec candidates n = seq {
        if n = 1 then yield [1L]
        else
            for tail in candidates (n-1) do
                for a in 0L..2L do yield a :: tail }
    let dot a b = List.map2 (*) a b |> List.sum
    admission {
        do! require (recFrontEnabled ()) "disabled by BLADE_REC_FRONT"
        do! require (box.Length >= 2 && box.Length <= 6) "front search supports two to six coordinates"
        do! require (box |> List.forall (fun b -> small b.Lo && small b.Hi)) "coordinate outside the safe projection range"
        do! require (p.Levels |> List.forall (fun l -> List.forall safe (l.Lo @ l.Hi))) "bound outside the safe projection range"
        do! require (not lags.IsEmpty && List.forall Option.isSome lags) "no uniform dependence proof"
        let deps = List.choose id lags
        do! require (deps |> List.forall (List.forall small)) "large shift"
        let widths = box |> List.map (fun b -> b.Hi - b.Lo)
        let best =
            candidates box.Length
            |> Seq.filter (fun t -> deps |> List.forall (fun d -> dot t d > 0L))
            |> Seq.map (fun t -> 1L + dot t widths, t)
            |> Seq.sort |> Seq.tryHead
        let! len, tau = best |> function Some x -> Ok x | None -> Error "no separating affine front with a unit last coordinate"
        do! require (len > 0L && p.Card / len >= 8L) "short fronts (mean width below eight cells)"
        let! walk = Blade.StructIdxFence.frontPlan p tau
        return tau, walk
    }

/// Retain a point or a complete column. Linear constraints make the
/// intersection with a fixed column an interval, so checking both endpoints
/// proves membership for every row of the requested axis.
let private fixedResult env (def: RecArrayDef) keyed arity (domain: DomainPlan) (tailShape: int64 list) (expr: Expr) =
    let ordinal (x: Expr) =
        match x.Kind with
        | ExprLit (LitInt n) -> Some n
        | _ -> None
    let valid (values: int64 array) =
        domain.Levels |> List.mapi (fun i l ->
            values[i] >= domainLower l.Lo values && values[i] <= domainUpper l.Hi values) |> List.forall id
    let read edge (e: Expr) =
        match e.Kind with
        | ExprApp ({ Kind = ExprVar n }, args) when n = def.Name ->
            let key, rest =
                match args with
                | { Kind = ExprTuple xs } :: rs when keyed -> xs, rs
                | _ when not keyed && args.Length >= arity -> List.splitAt arity args
                | _ -> [], []
            let parts = List.choose ordinal rest
            if key.Length <> arity || rest.Length <> tailShape.Length || parts.Length <> rest.Length ||
               not (List.forall2 (fun x lim -> x >= 0L && x < lim) parts tailShape) then None else
            match edge, key with
            | None, _ ->
                let values = key |> List.choose ordinal |> Array.ofList
                if values.Length = arity && valid values then Some (None, key, rest) else None
            | Some (axis, param, size), [{ Kind = ExprVar v }; col] when v = param ->
                // A checked ascription to the column's own factor is redundant
                // after the endpoint proof. Keep all other conversions intact.
                let col =
                    match col.Kind with
                    | ExprTyped (e, TyNamed (tag, [])) when Some tag = domain.Levels[1].Axis -> e
                    | _ -> col
                let column =
                    match col.Kind with
                    | ExprBinOp (_, OpSub, { Kind = ExprVar k }, { Kind = ExprLit (LitInt _) })
                        when k <> param && k <> n && env.StaticValues.ContainsKey k ->
                        Blade.TypeLower.evalStaticInt64Expr env col
                    | _ -> ordinal col
                match column with
                | Some j when valid [|0L;j|] && valid [|size-1L;j|] ->
                    Some (Some axis, [mkExpr col.Span (ExprLit (LitInt j))], rest)
                | _ -> None
            | _ -> None
        | _ -> None
    match expr.Kind with
    | ExprCompute { Kind = ExprBinOp (Elementwise, OpApply,
                       { Kind = ExprMethodFor [{ Kind = ExprRange [(TyNamed (alias, []) as axis)] }] },
                       { Kind = ExprLambda ([p], None, body) }) }
        when arity = 2 && p.Type.IsNone && p.Default.IsNone && p.Name <> def.Name ->
        match lookupTypeDef alias env with
        | Some (TDIIndexType (id, { Extent = IRLit (IRLitInt n) }, TyIdx _))
            when Some id = domain.Levels.Head.Axis && n > 0L -> read (Some (axis,p.Name,n)) body
        | _ -> None
    | _ -> read None expr

let lower window (ie: InferEntries) (env: TypeEnv) annot (annotTy: IRType) (at: IRArrayType) (def: RecArrayDef) span =
    let error reason = Error (RecArrayFormErr $"recursive array '{def.Name}': {reason}")
    match annot with
    | TyArray (elem, head :: slices) ->
      match shape env at head with
      | Error why -> error why
      | Ok (domain, keyed, tail) ->
        let vars = def.StepVar :: def.StepRest
        let arity = vars.Length
        let extent (ix: IRIndexType) =
            match ix.IxKind, ix.Symmetry, ix.Rank, ix.Extent with
            | IxKPlain, SymNone, 1, IRLit (IRLitInt n) when n > 0L -> Some n
            | _ -> None
        let tailShape = List.choose extent tail
        if domain.Levels.Length <> arity then error $"the leading index has {domain.Levels.Length} components, the pattern has {arity}"
        elif def.Guard.IsSome || def.SeedArm.IsSome then error "use a cell condition for product boundaries; seed and while arms require a scalar step"
        elif domain.Card < 1L then error "the induction domain must be nonempty"
        elif Blade.StructIdxFence.domainBox domain |> List.exists (fun b -> b.Hi = System.Int64.MaxValue) then
            error "the exclusive upper endpoint of each induction axis must fit Int64"
        elif tailShape.Length <> tail.Length || tail.Length <> slices.Length || (keyed && tail.Length > 1) then
            error "product steps require static plain slice axes (at most one after a constrained key)"
        else
        let syn k = mkExpr span k
        let lit n = syn (ExprLit (LitInt n))
        let var x = syn (ExprVar x)
        let bin op a b = syn (ExprBinOp (Elementwise, op, a, b))
        let choose a b c = syn (ExprIf (a,b,c))
        let integer e = syn (ExprUnaryOp (OpCast "Int64", e))
        let scalar n = integer (lit n)
        let add = bin OpAdd
        let coeff a x = if a = 1L then x else bin OpMul (scalar a) x
        let bind n ty v =
            StmtLet { Mutability = BindLet; Pattern = mkPat span (PatVar n); Type = ty; Value = v }
        let rawZero =
            match env.Shared.Subst.Resolve at.ElemType with
            | IRTScalar (ETInt32 | ETInt64) -> Some (lit 0L)
            | IRTScalar (ETFloat32 | ETFloat64) -> Some (syn (ExprLit (LitFloat 0.0)))
            | IRTScalar (ETComplex64 | ETComplex128) ->
                let z = syn (ExprLit (LitFloat 0.0))
                Some (syn (ExprApp (var "complex", [z; z])))
            | _ -> None
        match rawZero with
        | None -> error "induction requires a numeric element with a zero history"
        | Some z ->
        let zero = syn (ExprTyped (z, elem))
        let fresh label = $"__domain_{label}_{env.Shared.Builder.FreshId()}"
        let bufId = env.Shared.Builder.FreshId()
        // The membership guard owns the key; Zonk still judges slice reads.
        let buf = Blade.Zonk.recDomainBufferName (if keyed then 1 else arity) $"{bufId}"
        let step = fresh "value"
        let prefix = fresh "history"
        let names = vars |> List.map (fun _ -> fresh "key")
        let here = List.map var names
        let replacements = (def.PrefixVar :: vars, var prefix :: here) ||> List.zip |> Map.ofList
        let body = Blade.Unfold.substFree replacements def.SliceExpr
        let address xs trailing =
            let key = if keyed && arity > 1 then [syn (ExprTuple xs)] else xs
            syn (ExprApp (var buf, key @ trailing))
        let bound lower (xs: Expr list) (forms: DomainBound) =
            let render (f: DomainAffine) =
                let x = f.Coefs |> List.fold (fun a (j,k) -> add a (coeff k (integer xs[j]))) (scalar f.Const)
                if f.Divisor = 1L then x else
                let m = scalar (abs f.Divisor)
                let q = bin OpDiv x m
                let r = bin OpMod x m
                let cmp, delta = if f.Divisor > 0L then OpLt, -1L else OpGt, 1L
                choose (bin cmp r (scalar 0L)) (add q (scalar delta)) q
            forms |> List.distinct |> List.map render
            |> List.reduce (fun x y -> choose (bin (if lower then OpGt else OpLt) x y) x y)
        let inside (xs: Expr list) =
            domain.Levels |> List.mapi (fun j l ->
                let x = integer xs[j]
                bin OpAnd (bin OpGe x (bound true xs l.Lo)) (bin OpLe x (bound false xs l.Hi)))
            |> List.reduceBack (bin OpAnd)
        let rec earlier xs ys =
            match xs, ys with
            | [x], [y] -> bin OpLt (integer x) (integer y)
            | x :: rest, y :: tail ->
                bin OpOr (bin OpLt (integer x) (integer y))
                    (bin OpAnd (bin OpEq (integer x) (integer y)) (earlier rest tail))
            | _ -> Blade.Failure.unreachable "product induction" "coordinate count changed"
        let shift name (x: Expr) =
            match x.Kind with
            | ExprVar n when n = name -> Some 0L
            | ExprBinOp (_, ((OpSub | OpAdd) as op), { Kind = ExprVar n }, { Kind = ExprLit (LitInt c) })
                when n = name && c >= 0L -> Some (if op = OpSub then c else -c)
            | _ -> None
        let lags = ResizeArray<int64 list option>()
        let mutable problem = None
        let rec rewrite (e: Expr) =
            Blade.Unfold.mapExprPre (fun x ->
                match x.Kind with
                | ExprApp ({ Kind = ExprVar n }, args) when n = prefix ->
                    let coords, trail =
                        match args with
                        | { Kind = ExprTuple key } :: rest -> key, rest
                        | _ when not keyed && args.Length >= arity -> List.splitAt arity args
                        | _ when arity = 1 && not args.IsEmpty -> [args.Head], args.Tail
                        | _ -> [], []
                    if coords.Length <> arity || trail.Length <> tail.Length then
                        problem <- Some "a history read needs a complete leading key and all slice subscripts"
                        Some zero
                    else
                    let offsets = List.map2 shift names coords
                    let lag = if List.forall Option.isSome offsets then Some (List.choose id offsets) else None
                    lags.Add lag
                    let lets, xs =
                        match lag with
                        | Some _ -> [], coords
                        | None ->
                            let ks = coords |> List.map (fun _ -> fresh "read")
                            List.map2 (fun k v -> bind k None (rewrite v)) ks coords, List.map var ks
                    let ok = bin OpAnd (inside xs) (earlier xs here)
                    let access = { address xs (List.map rewrite trail) with Span = x.Span }
                    let read = choose ok access zero
                    Some (if lets.IsEmpty then read else syn (ExprBlock (lets, Some read)))
                | ExprVar n when n = prefix ->
                    problem <- Some "the history must be read at a key"
                    Some zero
                | _ -> None) e
        let value = rewrite body
        match problem with
        | Some why -> error why
        | None ->
        let outcome = schedule domain (List.ofSeq lags)
        // Componentwise backward dependencies stay backward when each
        // coordinate is divided by its tile edge. Different tiles on the
        // same tile diagonal are therefore disjoint and independent.
        let tiles =
            let axisEdge = function
                | TyNamed (alias, []) ->
                    match Map.tryFind alias env.Segmentations with
                    | Some { Levels = [SegRegular k] } -> Some k
                    | _ -> None
                | _ -> None
            let factors =
                match head with
                | TyProduct factors -> factors
                | TyNamed (alias, []) ->
                    match lookupTypeDef alias env with
                    | Some (TDIIndexType (_,_,TyProduct factors)) -> factors
                    | _ ->
                        match env.StructStatics.TryFind alias with
                        | Some info -> info.FieldDecls |> List.map (fun f ->
                            match f.Type with TyNamed ("Nat",[t]) -> t | _ -> f.Type)
                        | None -> []
                | _ -> []
            match outcome, List.map axisEdge factors with
            | Ok _, [h;w] when (def.FrontOmp || h.IsSome || w.IsSome) &&
                                (lags |> Seq.choose id |> Seq.forall (List.forall (fun d -> d >= 0L))) ->
                Some (defaultArg h 64L, defaultArg w 64L)
            | _ -> None
        let windowSpec =
            match window, outcome with
            | Some (request, snapshot), Ok (tau, _) when recWindowEnabled () && tiles.IsNone ->
                let box = Blade.StructIdxFence.domainBox domain
                let kept = List.take (arity-1) box
                let depth = 1L + (lags |> Seq.choose id |> Seq.map (fun d -> List.map2 (*) tau d |> List.sum) |> Seq.max)
                let widths = kept |> List.map (fun b -> b.Hi - b.Lo + 1L)
                let size = widths |> List.fold (fun (n: bigint) w -> n * bigint w) (bigint depth)
                if size >= bigint domain.Card || (box |> List.exists (fun b -> b.Lo < 0L)) then None else
                fixedResult env def keyed arity domain tailShape request
                |> Option.filter (fun _ ->
                    // The original consumer must also type-check before it disappears.
                    let caller = bindVarSimple def.Name (env.Shared.Builder.FreshId()) annotTy env
                    ie.InferExpr caller request |> Result.isOk)
                |> Option.map (fun point -> snapshot, point, tau, depth, widths, kept)
            | _ -> None
        // The front order pays for itself through the ring it allows. Over the
        // whole stored array it only strides across the rows (measured: edit
        // distance 8000 x 8100, 0.45 s against 0.16 s), so that walk stays canonical.
        let plan = match outcome, windowSpec with Ok (_, walk), Some _ -> walk | _ -> domain
        let ivs = vars |> List.map (fun _ -> fresh "iv")
        let indices = List.map var ivs
        let coords =
            match outcome, windowSpec with
            | Error _, _ | _, None -> indices
            | Ok (tau, _), Some _ ->
                let kept = indices.Tail
                let last =
                    (indices.Head, List.zip (List.take kept.Length tau) kept)
                    ||> List.fold (fun a (w,x) -> bin OpSub a (coeff w x))
                kept @ [last]
        let coordBindings =
            List.map3 (fun name (l: DomainLevel) coord ->
                let tagged =
                    match l.Axis with
                    | None -> coord
                    | Some axis -> syn (ExprTyped (coord, TyNamed (axis, [])))
                bind name None tagged) names domain.Levels coords
        let sliceType = if slices.IsEmpty then elem else TyArray (elem, slices)
        let inner = tail |> List.map (fun _ -> fresh "slice")
        let offsets = List.map var inner
        let rhs = if offsets.IsEmpty then var step else syn (ExprApp (var step, offsets))
        let store = StmtExpr (syn (ExprAssign (address here offsets, rhs)))
        let loop iv lo hi body = [StmtForIn (iv, syn (ExprDotDot (lo, hi)), body)]
        let copy =
            (List.zip inner tailShape, [store]) ||> List.foldBack (fun (v,n) rest -> loop v (lit 0L) (lit n) rest)
        let cell = coordBindings @ (bind step (Some sliceType) value :: copy)
        let sweep body =
            (List.zip ivs plan.Levels, body)
            ||> List.foldBack (fun (v,l) rest ->
                loop v (bound true indices l.Lo) (add (bound false indices l.Hi) (scalar 1L)) rest)
        let nest =
            match tiles, Blade.StructIdxFence.domainBox domain with
            | Some (h,w), [a;b] ->
                let rows, cols = 1L + (a.Hi-a.Lo)/h, 1L + (b.Hi-b.Lo)/w
                let s = fresh "tilefront"
                let t = if def.FrontOmp then tileMarker + string (h*w) else fresh "tile"
                let maximum x y = choose (bin OpGt x y) x y
                let minimum x y = choose (bin OpLt x y) x y
                let within i offset edge body =
                    let l = domain.Levels[i]
                    let lo = maximum offset (bound true indices l.Lo)
                    let hi = minimum (add offset (scalar edge)) (add (bound false indices l.Hi) (scalar 1L))
                    loop ivs[i] lo hi body
                let row = add (scalar a.Lo) (coeff h (var t))
                let col = add (scalar b.Lo) (coeff w (bin OpSub (var s) (var t)))
                let start = maximum (scalar 0L) (add (var s) (scalar (1L-cols)))
                let stop = minimum (scalar rows) (add (var s) (scalar 1L))
                cell |> within 1 col w |> within 0 row h |> loop t start stop
                     |> loop s (lit 0L) (lit (rows+cols-1L))
            | _ -> sweep cell
        // Build an uninitialized array of the declared shape. No zero former
        // or key table is needed to type the step. The full-key guard above
        // dominates every read, independently of the physical traversal.
        let innerEnv = bindVarFull buf bufId annotTy None MutPassable None env
        let block = syn (ExprBlock (nest, Some (var buf)))
        if window.IsSome && windowSpec.IsNone then error "no smaller front ring for this consumer" else
        ie.CheckExpr innerEnv annotTy block |> Result.bind (fun tv ->
            let rec findStep stmts =
                stmts |> List.tryPick (function
                    | TStmtForIn (_,_,_,_,ss) -> findStep ss
                    | TStmtLet b when b.Name = step -> Some b.Value
                    | _ -> None)
            match tv.Kind with
            | TExprBlock (stmts, fin) ->
                match findStep stmts with
                | None -> Error (InternalErr "product induction lost its step")
                | Some checkedCell ->
                    let effects = effectsOfBody innerEnv None checkedCell
                    if not (Blade.Effects.isRepeatable effects) then
                        error ("a product step must be repeatable: " + Blade.Effects.describe effects)
                    else
                    let decision, evidence =
                        match outcome, tiles with
                        | Ok _, Some (h,w) ->
                            let threads = if def.FrontOmp then "omp licensed" else "serial"
                            Blade.Effects.Applied, [$"tile diagonals, {h} by {w}, {threads}, canonical storage"]
                        | Ok (tau, _), None ->
                            let t = tau |> List.map string |> String.concat ", "
                            match windowSpec with
                            | Some (_, (edge,_,_), _, depth, _, _) ->
                                let target = if edge.IsSome then "column" else "point"
                                Blade.Effects.Applied, [$"tau = ({t}); projected integer bounds; ring of {depth} fronts with a {target} snapshot"]
                            | None ->
                                Blade.Effects.Declined "the array is stored whole, where fronts only stride across its rows",
                                [$"tau = ({t}) is legal; canonical enumeration"]
                        | Error why, _ -> Blade.Effects.Declined why, ["canonical enumeration"]
                    Blade.Effects.Decisions.record
                        { Blade.Effects.Rule = "rec-front"; Version = 1; Span = span
                          Subject = def.Name; Outcome = decision; Evidence = evidence }
                    // A licence the schedule cannot use is reported, never dropped in silence.
                    if def.FrontOmp && tiles.IsNone then
                        let why =
                            match outcome with
                            | Error reason -> reason
                            | Ok _ when arity <> 2 -> $"tile teams are formed over two factors, this key has {arity}"
                            | Ok _ -> "a history read moves forward on one factor, so rectangular tiles are not independent"
                        Blade.Effects.Decisions.record
                            { Blade.Effects.Rule = "omp"; Version = 1; Span = span; Subject = def.Name
                              Outcome = Blade.Effects.Declined why
                              Evidence = ["[omp] requested but emitted serial"] }
                    match windowSpec with
                    | Some (snapshot, (edge,key,rest), tau, depth, widths, kept) ->
                        // Future reads cannot observe a recycled slot: the logical
                        // membership and earlier-key guard encloses this rewrite.
                        let ring = Blade.Zonk.recDomainBufferName arity (fresh "ring")
                        let redirect (e: Expr) =
                            match e.Kind with
                            | ExprApp ({ Kind = ExprVar v }, args) when v = buf ->
                                let xs, parts =
                                    match args with
                                    | { Kind = ExprTuple xs } :: parts -> xs, parts
                                    | _ -> List.splitAt arity args
                                let s = List.map2 (fun a x -> coeff a (integer x)) tau xs |> List.reduce add
                                let slot = bin OpMod s (scalar depth)
                                let cols = List.map2 (fun x (b: Blade.StructIdxFence.FieldBox) -> bin OpSub (integer x) (scalar b.Lo))
                                                     (List.take (arity-1) xs) kept
                                Some (syn (ExprApp (var ring, slot :: (cols @ parts))))
                            | _ -> None
                        let axes = List.map (lit >> TyIdx) (depth :: widths) @ slices
                        let fill dims =
                            let ps : LambdaParam list =
                                dims |> List.map (fun _ -> { Name = fresh "fill"; Type = None; Default = None; NameSpan = noSpan })
                            let range = syn (ExprMethodFor [syn (ExprRange dims)])
                            syn (ExprCompute (syn (ExprBinOp (Elementwise, OpApply, range, syn (ExprLambda (ps,None,zero))))))
                        let mutableLet n t v =
                            StmtLet { Mutability = BindMut; Pattern = mkPat span (PatVar n); Type = Some t; Value = v }
                        let init, target, tested =
                            match edge with
                            | None -> mutableLet snapshot elem zero, var snapshot, here
                            | Some axis ->
                                mutableLet snapshot (TyArray (elem,[axis])) (fill [axis]),
                                syn (ExprApp (var snapshot,[here.Head])), here.Tail
                        let hit = List.map2 (fun x y -> bin OpEq (integer x) (integer y)) tested key |> List.reduce (bin OpAnd)
                        // A slice component is read back from the slot it was just stored in,
                        // so a literal slice needs no array of its own (rule literal-row).
                        let captured = if rest.IsEmpty then var step else address here rest
                        let save = StmtExpr (syn (ExprAssign (target, choose hit captured target)))
                        let ringCell = cell @ [save] |> List.map (Blade.Unfold.mapStmtPre redirect)
                        Ok (RecWindowStmts (mutableLet ring (TyArray (elem,axes)) (fill axes) :: init :: sweep ringCell))
                    | None ->
                    let init =
                        TStmtLet { Name = buf; VarId = bufId; Type = annotTy; Identity = None
                                   IsMutable = true; IsLetMut = true
                                   Value = mkTypedSpan TExprZero annotTy span
                                   SubBindings = []; Destructure = DSPositional; PostChecks = []; ErasedType = None }
                    Ok (RecFullTyped { tv with Kind = TExprBlock (init :: stmts, fin); Type = annotTy })
            | _ -> Error (InternalErr "product induction expected a checked block"))
    | _ -> error "use an explicit Array annotation for product induction"

/// Only fuse the literal, returned inner recurrence. The outer prefix has
/// NO current row. A full-key use of that prefix may therefore cross into
/// the product only with a proved positive row lag and the current column.
/// Other outer reads keep the two independent history boundaries.
let tryNested (ie: InferEntries) env annot ty (outer: RecArrayDef) span =
    let named = function TyNamed (n,[]) -> Some n | _ -> None
    let strip = function StmtSpanned (s,_) -> s | s -> s
    match annot, ty, outer.SliceExpr.Kind with
    | TyArray (elem, [a;b]), ArrayElem ({ IndexTypes = [i;j] } as at),
      ExprBlock ([stmt], Some { Kind = ExprVar result })
        when outer.SeedArm.IsNone && outer.Guard.IsNone && outer.StepRest.IsEmpty &&
             recFrontEnabled () && i.IxKind = IxKPlain && j.IxKind = IxKPlain &&
             i.Rank = 1 && j.Rank = 1 && i.Symmetry = SymNone && j.Symmetry = SymNone ->
        match strip stmt with
        | StmtLet { Type = Some (TyArray (_, [axis])); Value = { Kind = ExprRecArray row } }
            when row.Name = result && row.StepRest.IsEmpty && row.Guard.IsNone &&
                 (named b).IsSome && named b = named axis ->
            let names = [outer.StepVar; outer.PrefixVar; row.StepVar; row.PrefixVar; row.Name; outer.Name]
            let fresh = $"__history_{env.Shared.Builder.FreshId()}"
            let read x y = mkExpr span (ExprApp (mkExpr span (ExprVar fresh), [x;y]))
            let mutable ok = List.distinct names = names && Set.isEmpty (Set.intersect (set names) (recBindersOf row.SliceExpr))
            let mutable sawInner, sawOuter = false, false
            let cell = row.SliceExpr |> Blade.Unfold.mapExprPre (fun e ->
                match e.Kind with
                | ExprApp ({ Kind = ExprVar p }, [({ Kind = ExprBinOp (_, OpSub, { Kind = ExprVar v }, { Kind = ExprLit (LitInt d) }) } as x);
                                                   ({ Kind = ExprVar col } as y)])
                    when p = outer.PrefixVar && v = outer.StepVar && d > 0L && col = row.StepVar ->
                    sawOuter <- true
                    Some (read x y)
                | ExprApp ({ Kind = ExprVar p }, [({ Kind = ExprBinOp (_, OpSub, { Kind = ExprVar v }, { Kind = ExprLit (LitInt d) }) } as y)])
                    when p = row.PrefixVar && v = row.StepVar && d > 0L ->
                    sawInner <- true
                    Some (read (mkExpr span (ExprVar outer.StepVar)) y)
                | ExprVar v when v = row.PrefixVar || v = outer.PrefixVar || v = row.Name || v = outer.Name ->
                    ok <- false
                    None
                | _ -> None)
            let cell =
                match row.SeedArm with
                | None -> cell
                | Some (_, ({ Kind = ExprLit _ } as seed)) ->
                    let zero = mkExpr span (ExprLit (LitInt 0L))
                    let atStart = mkExpr span (ExprBinOp (Elementwise, OpEq, mkExpr span (ExprVar row.StepVar), zero))
                    mkExpr span (ExprIf (atStart, seed, cell))
                | _ -> ok <- false; cell
            if not (ok && sawInner && sawOuter) then None else
            let product = { outer with PrefixVar = fresh; StepRest = [row.StepVar]; SliceExpr = cell }
            match lower None ie env (TyArray (elem, [TyProduct [a;b]])) ty at product span with
            | Ok (RecFullTyped value) -> Some value
            | _ -> None
        | _ -> None
    | _ -> None

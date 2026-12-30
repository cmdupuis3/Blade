/// Unfold -- the staged-former elaboration pass.
///
/// `static method_for(...)` / `static object_for(...)` / `static for (...)`
/// mark a loop-object former whose ARGUMENT LIST elaborates at compile
/// time. This pass runs FIRST in the expansion pipeline (before
/// ML/PPL/math/grad elaboration and typechecking) and ELIMINATES every
/// ExprStatic node:
///   * Ground subexpressions fold through StaticEval (the existing
///     `let static` / static-function evaluator: recursion, fuel, builtins).
///   * Staged values -- array refs, lambdas, loop objects, any runtime
///     expression StaticEval's ground domain can't hold -- are carried as
///     opaque expression leaves (UOpaque). Tuples may mix both.
///   * A static FUNCTION applied to staged arguments is INLINED: binders in
///     the body are alpha-renamed with fresh `__unf_<fn>_<n>_` names per
///     unfold instance (capture safety), parameters substitute as
///     expressions, and unfolding recurses fuel-bounded.
///   * In static-former argument position, and ONLY there, tuple results
///     flatten recursively into the positional argument list (the
///     uncurrying rule: ((A,B),C) = (A,(B,C)) = (A,B,C)). Everywhere else
///     the pack convention stands (f((A,B)) = one tuple argument).
///   * `qs[k]` on a staged tuple with a compile-time k selects the element
///     (kernel selection); an index is always required.
///
/// `let static` ownership is shared with StaticEval.resolveStatics: a
/// DeclStatic whose RHS folds fully ground is LEFT ALONE; in a module that
/// USES static formers, one whose RHS unfolds to a STAGED value (a tuple
/// with opaque leaves, or a bare loop-object former) is consumed here --
/// its uses inside static formers substitute, the decl is DELETED before
/// resolveStatics could report it as a fold failure, and any surviving
/// reference outside a static former is an error. Modules with no static
/// former are untouched. Single-lambda statics keep their existing
/// function-declaration exemption. Staged statics resolve in DECLARATION
/// ORDER (no forward references among staged statics). What a module imports
/// is read under the name it is imported by (`n`, `Lib.n`, `rep`, `Lib.rep`):
/// a ground static is its value, and a static function unfolds over the
/// statics of the module that declares it (G737). An imported STAGED static is
/// out of scope.
///
/// Poly interplay: none. Unfolding completes before typechecking, so
/// computePolyArity and the partial-application eta-expansion see ordinary
/// arity-n formers.
module Blade.Unfold

open Blade.Ast
open Blade.StaticEval

exception private UnfoldError of string

/// Fuel for one unfolding chain (static-function inlining depth x nodes).
let private unfoldFuel = 10_000

// Generic expression walk

/// Pre-order transform: `f` sees each node first; `Some r` replaces the
/// node (no further descent, the callback recurses itself if it needs to);
/// `None` rebuilds the node with transformed children. Exhaustive over
/// Expr so FS0025 audits future AST growth.
let rec mapExprPre (f: Expr -> Expr option) (e: Expr) : Expr =
    // TAILCALLS-OFF: grows with the depth of the AST, including a left-associative chain the parser built
    // by a loop (`a |> f |> f ...`: no parser recursion bounded it); guarded by StackGuard.
    StackGuard.check "type checking" e.Span
    match f e with
    | Some r -> r
    | None ->
        let g = mapExprPre f
        let re k = inheritSpan e k
        match e.Kind with
        | ExprKind.ExprLit _ | ExprKind.ExprWildcard | ExprKind.ExprVar _ | ExprKind.ExprQualified _ -> e
        | ExprKind.ExprBinOp (m, op, l, r) -> re (ExprBinOp (m, op, g l, g r))
        | ExprKind.ExprUnaryOp (op, x) -> re (ExprUnaryOp (op, g x))
        | ExprKind.ExprApp (fn, args) -> re (ExprApp (g fn, List.map g args))
        | ExprKind.ExprTupleIndex (t, i) -> re (ExprTupleIndex (g t, g i))
        | ExprKind.ExprField (x, id) -> re (ExprField (g x, id))
        | ExprKind.ExprLambda (ps, wc, body) -> re (ExprLambda (ps, wc, g body))
        | ExprKind.ExprLet (b, body) -> re (ExprLet ({ b with Value = g b.Value }, g body))
        | ExprKind.ExprMatch (scrut, cases) ->
            re (ExprMatch (g scrut, cases |> List.map (fun c ->
                { c with Guard = Option.map g c.Guard; Body = g c.Body })))
        | ExprKind.ExprIf (c, t, el) -> re (ExprIf (g c, g t, g el))
        | ExprKind.ExprTuple es -> re (ExprTuple (List.map g es))
        | ExprKind.ExprArrayLit es -> re (ExprArrayLit (List.map g es))
        | ExprKind.ExprBlock (stmts, fin) -> re (ExprBlock (stmts |> List.map (mapStmtPre f), Option.map g fin))
        | ExprKind.ExprMethodFor arrays -> re (ExprMethodFor (List.map g arrays))
        | ExprKind.ExprObjectFor k -> re (ExprObjectFor (g k))
        | ExprKind.ExprRange _ | ExprKind.ExprReverse _ | ExprKind.ExprHalo _ -> e
        | ExprKind.ExprDotDot (lo, hi) -> re (ExprDotDot (g lo, g hi))
        | ExprKind.ExprZip es -> re (ExprZip (List.map g es))
        | ExprKind.ExprAlign (es, spec) -> re (ExprAlign (List.map g es, spec))
        | ExprKind.ExprStack es -> re (ExprStack (List.map g es))
        | ExprKind.ExprJoin (es, d) -> re (ExprJoin (List.map g es, d))
        | ExprKind.ExprSubset (a, d, rng) -> re (ExprSubset (g a, d, g rng))
        | ExprKind.ExprPure x -> re (ExprPure (g x))
        | ExprKind.ExprCompute x -> re (ExprCompute (g x))
        | ExprKind.ExprRead x -> re (ExprRead (g x))
        | ExprKind.ExprGuard (c, b) -> re (ExprGuard (g c, g b))
        | ExprKind.ExprSequence es -> re (ExprSequence (List.map g es))
        | ExprKind.ExprReplicate (c, b) -> re (ExprReplicate (g c, g b))
        | ExprKind.ExprReynolds (k, anti) -> re (ExprReynolds (g k, anti))
        | ExprKind.ExprTyped (x, ty) -> re (ExprTyped (g x, ty))
        | ExprKind.ExprArity _ | ExprKind.ExprNth | ExprKind.ExprZero -> e
        | ExprKind.ExprRank x -> re (ExprRank (g x))
        | ExprKind.ExprMask (a, p) -> re (ExprMask (g a, g p))
        | ExprKind.ExprCompound (d, m) -> re (ExprCompound (g d, g m))
        | ExprKind.ExprSparse (v, k) -> re (ExprSparse (g v, g k))
        | ExprKind.ExprIntersect (a, b) -> re (ExprIntersect (g a, g b))
        | ExprKind.ExprUnion (a, b) -> re (ExprUnion (g a, g b))
        | ExprKind.ExprUnique a -> re (ExprUnique (g a))
        | ExprKind.ExprContains (a, v) -> re (ExprContains (g a, g v))
        | ExprKind.ExprGroupBy (v, gk) -> re (ExprGroupBy (g v, g gk))
        | ExprKind.ExprGroupKeys ks -> re (ExprGroupKeys (List.map g ks))
        | ExprKind.ExprGroupBucket gk -> re (ExprGroupBucket (g gk))
        | ExprKind.ExprSort (a, k) -> re (ExprSort (g a, g k))
        | ExprKind.ExprReduce (a, k, init, ax) -> re (ExprReduce (g a, g k, Option.map g init, ax))
        | ExprKind.ExprTranspose (a, d1, d2) -> re (ExprTranspose (g a, d1, d2))
        | ExprKind.ExprDecompact (a, d) -> re (ExprDecompact (g a, d))
        | ExprKind.ExprGram (l, r) -> re (ExprGram (g l, g r))
        | ExprKind.ExprGramApply (l, r, x) -> re (ExprGramApply (g l, g r, g x))
        | ExprKind.ExprExtents a -> re (ExprExtents (g a))
        | ExprKind.ExprStruct (id, fields, spread) -> re (ExprStruct (id, fields |> List.map (fun (n, x) -> (n, g x)), spread |> Option.map g))
        | ExprKind.ExprSection _ -> e
        | ExprKind.ExprPartialApp (op, x, left) -> re (ExprPartialApp (op, g x, left))
        | ExprKind.ExprAssign (l, r) -> re (ExprAssign (g l, g r))
        | ExprKind.ExprFor (src, wcs, kern) ->
            let src' =
                match src with
                | ForArrays (arrays, inOpt) -> ForArrays (List.map g arrays, Option.map g inOpt)
                | ForKernel k -> ForKernel (g k)
            re (ExprFor (src', wcs, Option.map g kern))
        | ExprKind.ExprStatic x -> re (ExprStatic (g x))
        | ExprKind.ExprRecArray def ->
            re (ExprRecArray { def with
                                SeedArm = def.SeedArm |> Option.map (fun (v, s) -> (v, g s))
                                SliceExpr = g def.SliceExpr
                                Guard = def.Guard |> Option.map g })

and mapStmtPre (f: Expr -> Expr option) (s: Stmt) : Stmt =
    let g = mapExprPre f
    match s with
    | StmtLet b -> StmtLet { b with Value = g b.Value }
    | StmtAssign (l, op, r) -> StmtAssign (g l, op, g r)
    | StmtExpr x -> StmtExpr (g x)
    | StmtForIn (v, range, body) -> StmtForIn (v, g range, body |> List.map (mapStmtPre f))
    | StmtSpanned (inner, sp) -> StmtSpanned (mapStmtPre f inner, sp)

/// Every ExprVar name in the tree (FULL coverage, unlike the conservative
/// StaticEval.collectFreeNames -- shadowing is ignored, which for the
/// staged-escape check only risks a false positive on a shadowed name).
let internal collectAllVars (e: Expr) : Set<string> =
    let mutable seen = Set.empty
    mapExprPre (fun x ->
        (match x.Kind with ExprKind.ExprVar n -> seen <- Set.add n seen | _ -> ())
        None) e |> ignore
    seen

/// `collectAllVars` with the qualified reads: `L.f` beside `L`.
let private collectAllNames (e: Expr) : Set<string> =
    let mutable seen = Set.empty
    mapExprPre (fun x ->
        (match x.Kind with
         | ExprKind.ExprVar n -> seen <- Set.add n seen
         | ExprKind.ExprField ({ Kind = ExprKind.ExprVar q }, n) -> seen <- Set.add $"{q}.{n}" seen
         | _ -> ())
        None) e |> ignore
    seen

/// Does the tree contain any ExprStatic node?
let private containsStatic (e: Expr) : bool =
    let mutable found = false
    mapExprPre (fun x ->
        (match x.Kind with ExprKind.ExprStatic _ -> found <- true | _ -> ())
        None) e |> ignore
    found

// Capture-avoiding substitution and per-instance binder freshening
//
// ONE scoped traversal serves both jobs. It knows every binder form of the
// surface AST -- lambda parameters (and the where-clause / default
// expressions that name them), let and block-let patterns (sequential
// scope), match-case patterns (guard + body), `for ... in` statement
// variables, and a recursive array's prefix / step / seed-step names -- and
// every pattern kind (PatCons and PatStruct bind too; a guarded pattern's
// guard sits in its own pattern's scope). At each binder it either
//   * renames EVERY bound name (freshening an inlined static-function body:
//     one fresh `__unf_<fn>_<inst>_` name per binder per unfold instance), or
//   * renames only the bound names that would CAPTURE a free variable of a
//     substituted expression (capture-avoiding substitution).
// A rename is itself a substitution (old -> ExprVar new) applied inside the
// binder's scope, simultaneously with the caller's map. The two used to be
// separate walkers that each knew only lambdas and `ExprLet`, so a block
// `let m = k` or a match binder `| m -> ...` in a static function captured
// the caller's `m` at the inlining site (`first(m, B)` with body
// `{ let m = k; x }` became `{ let m = B; m }` -- B, not m).

/// Every name a pattern binds -- ALL pattern kinds (StaticEval's
/// collectPatternBindings omits PatCons, which is a real binder here).
let rec internal patternBinders (pat: Pattern) : Set<string> =
    match pat.Kind with
    | PatternKind.PatWildcard | PatternKind.PatLit _ -> Set.empty
    | PatternKind.PatVar n -> Set.singleton n
    | PatternKind.PatTuple ps -> ps |> List.map patternBinders |> Set.unionMany
    | PatternKind.PatCons (h, t) -> Set.union (patternBinders h) (patternBinders t)
    | PatternKind.PatStruct (_, fields) -> fields |> List.map (snd >> patternBinders) |> Set.unionMany
    | PatternKind.PatVariant (_, Some p) -> patternBinders p
    | PatternKind.PatVariant (_, None) -> Set.empty
    | PatternKind.PatGuarded (p, _) -> patternBinders p
    | PatternKind.PatTyped (p, _) -> patternBinders p

/// The guard expressions nested in a pattern (`p if g`): they see the
/// pattern's binders, so they belong to its scope.
let rec private patternGuards (pat: Pattern) : Expr list =
    match pat.Kind with
    | PatternKind.PatWildcard | PatternKind.PatLit _ | PatternKind.PatVar _ -> []
    | PatternKind.PatTuple ps -> ps |> List.collect patternGuards
    | PatternKind.PatCons (h, t) -> patternGuards h @ patternGuards t
    | PatternKind.PatStruct (_, fields) -> fields |> List.collect (snd >> patternGuards)
    | PatternKind.PatVariant (_, p) -> p |> Option.map patternGuards |> Option.defaultValue []
    | PatternKind.PatGuarded (p, g) -> g :: patternGuards p
    | PatternKind.PatTyped (p, _) -> patternGuards p

/// Rename a pattern's binders by `ren`; `inScope` rewrites a guarded
/// pattern's guard (which sees the pattern's own binders).
let rec private renamePattern (ren: Map<string, string>) (inScope: Expr -> Expr) (pat: Pattern) : Pattern =
    let go = renamePattern ren inScope
    match pat.Kind with
    | PatternKind.PatWildcard | PatternKind.PatLit _ -> pat
    | PatternKind.PatVar n ->
        (match Map.tryFind n ren with
         | Some nn -> inheritPatSpan pat (PatVar nn)
         | None -> pat)
    | PatternKind.PatTuple ps -> inheritPatSpan pat (PatTuple (List.map go ps))
    | PatternKind.PatCons (h, t) -> inheritPatSpan pat (PatCons (go h, go t))
    | PatternKind.PatStruct (n, fields) -> inheritPatSpan pat (PatStruct (n, fields |> List.map (fun (f, p) -> (f, go p))))
    | PatternKind.PatVariant (n, p) -> inheritPatSpan pat (PatVariant (n, Option.map go p))
    | PatternKind.PatGuarded (p, g) -> inheritPatSpan pat (PatGuarded (go p, inScope g))
    | PatternKind.PatTyped (p, ty) -> inheritPatSpan pat (PatTyped (go p, ty))

/// Rename parameter names inside a where clause (comm / anticomm groups,
/// omp dimension counts and custom conjuncts all name parameters).
let private renameWhere (ren: Map<string, string>) (wc: WhereClause) : WhereClause =
    if Map.isEmpty ren then wc else
    let r (n: string) = Map.tryFind n ren |> Option.defaultValue n
    { wc with
        Commutativity = wc.Commutativity |> List.map (List.map r)
        Antisymmetry = wc.Antisymmetry |> List.map (List.map r)
        Parallel =
            wc.Parallel |> List.map (fun p ->
                match p with
                | Omp o -> Omp { o with Vars = o.Vars |> List.map (fun (v, k) -> (r v, k)) }
                | Cuda _ | Mpi -> p)
        Custom = wc.Custom |> List.map (fun (n, args) -> (n, List.map r args)) }

/// Enter a scope binding `bound` over the expressions `scope`: drop the
/// shadowed entries of `m`, then pick renames -- every bound name when
/// freshening; otherwise exactly the bound names that are free in a
/// substituted value the scope actually uses (they would capture it). A
/// capture rename is `<name>__<k>` with the least k clashing with nothing in
/// sight, so it is deterministic.
let private enterScope (fresh: (string -> string) option) (m: Map<string, Expr>)
                       (bound: Set<string>) (scope: Expr list) : Map<string, Expr> * Map<string, string> =
    let m1 = bound |> Set.fold (fun acc n -> Map.remove n acc) m
    let renames =
        match fresh with
        | Some f -> bound |> Set.toList |> List.map (fun n -> (n, f n)) |> Map.ofList
        | None when Map.isEmpty m1 || Set.isEmpty bound -> Map.empty
        | None ->
            let scopeVars = scope |> List.map collectAllVars |> Set.unionMany
            let live = m1 |> Map.filter (fun k _ -> Set.contains k scopeVars)
            let rangeFv = live |> Map.toList |> List.map (snd >> collectAllVars) |> Set.unionMany
            let clash = Set.intersect bound rangeFv
            if Set.isEmpty clash then Map.empty
            else
                let avoid = Set.unionMany [ rangeFv; scopeVars; bound; (m |> Map.keys |> Set.ofSeq) ]
                clash |> Set.toList |> List.map (fun n ->
                    let rec pick k =
                        let cand = $"{n}__{k}"
                        if Set.contains cand avoid then pick (k + 1) else cand
                    (n, pick 1)) |> Map.ofList
    let m2 = renames |> Map.fold (fun acc o nn -> Map.add o (mkExpr noSpan (ExprVar nn)) acc) m1
    (m2, renames)

/// The scoped traversal. `fresh = Some f` renames every binder to `f name`
/// (freshening); None renames only capturing binders (substitution).
let rec private substScoped (fresh: (string -> string) option) (m: Map<string, Expr>) (e: Expr) : Expr =
    if Map.isEmpty m && Option.isNone fresh then e else
    let enter = enterScope fresh
    let recur mm x = substScoped fresh mm x
    // A let whose value is a recursive-array definition names its own binder
    // (`let rec q = match q with ...`): keep the def's Name in step.
    let renameRecName (ren: Map<string, string>) (v: Expr) =
        match v.Kind with
        | ExprKind.ExprRecArray def when Map.containsKey def.Name ren ->
            inheritSpan v (ExprRecArray { def with Name = ren[def.Name] })
        | _ -> v
    let rec stmtExprs (s: Stmt) : Expr list =
        match s with
        | StmtSpanned (inner, _) -> stmtExprs inner
        | StmtLet b -> [b.Value]
        | StmtAssign (l, _, r) -> [l; r]
        | StmtExpr x -> [x]
        | StmtForIn (_, range, body) -> range :: List.collect stmtExprs body
    // Statements bind sequentially: a binder's scope is the REST of its
    // block, so the map (shrunk and renamed) threads forward.
    let rec goStmts (mm: Map<string, Expr>) (ss: Stmt list) (finOpt: Expr option) : Stmt list * Expr option =
        match ss with
        | [] -> ([], Option.map (recur mm) finOpt)
        | s :: rest ->
            let restScope = (rest |> List.collect stmtExprs) @ Option.toList finOpt
            let rec goOne (s: Stmt) : Stmt * Map<string, Expr> =
                match s with
                | StmtSpanned (inner, sp) ->
                    let (s', mm') = goOne inner
                    (StmtSpanned (s', sp), mm')
                | StmtLet b ->
                    let (mm', ren) = enter mm (patternBinders b.Pattern) (restScope @ patternGuards b.Pattern)
                    let b' = { b with Pattern = renamePattern ren (recur mm') b.Pattern
                                      Value = recur mm b.Value |> renameRecName ren }
                    (StmtLet b', mm')
                | StmtAssign (l, op, r) -> (StmtAssign (recur mm l, op, recur mm r), mm)
                | StmtExpr x -> (StmtExpr (recur mm x), mm)
                | StmtForIn (v, range, body) ->
                    let (mmBody, ren) = enter mm (Set.singleton v) (List.collect stmtExprs body)
                    let (body', _) = goStmts mmBody body None
                    (StmtForIn (Map.tryFind v ren |> Option.defaultValue v, recur mm range, body'), mm)
            let (s', mm') = goOne s
            let (rest', fin') = goStmts mm' rest finOpt
            (s' :: rest', fin')
    mapExprPre (fun x ->
        match x.Kind with
        // (a value without a place of its own stands where the name stood)
        | ExprKind.ExprVar n -> Map.tryFind n m |> Option.map (fun v -> if v.Span.StartLine = 0 then { v with Span = x.Span } else v)
        | ExprKind.ExprLambda (ps, wc, body) ->
            let bound = ps |> List.map (_.Name) |> Set.ofList
            let (m', ren) = enter m bound (body :: (ps |> List.choose (_.Default)))
            let ps' =
                ps |> List.map (fun p ->
                    { p with Name = Map.tryFind p.Name ren |> Option.defaultValue p.Name
                             Default = p.Default |> Option.map (recur m') })
            Some (inheritSpan x (ExprLambda (ps', wc |> Option.map (renameWhere ren), recur m' body)))
        | ExprKind.ExprLet (b, body) ->
            let (m', ren) = enter m (patternBinders b.Pattern) (body :: patternGuards b.Pattern)
            let b' = { b with Pattern = renamePattern ren (recur m') b.Pattern
                              Value = recur m b.Value |> renameRecName ren }
            Some (inheritSpan x (ExprLet (b', recur m' body)))
        | ExprKind.ExprMatch (scrut, cases) ->
            Some (inheritSpan x (ExprMatch (recur m scrut, cases |> List.map (fun c ->
                let (m', ren) = enter m (patternBinders c.Pattern) (c.Body :: Option.toList c.Guard @ patternGuards c.Pattern)
                { c with Pattern = renamePattern ren (recur m') c.Pattern
                         Guard = Option.map (recur m') c.Guard
                         Body = recur m' c.Body }))))
        | ExprKind.ExprBlock (stmts, fin) ->
            let (stmts', fin') = goStmts m stmts fin
            Some (inheritSpan x (ExprBlock (stmts', fin')))
        | ExprKind.ExprRecArray def ->
            // `| zero :: s -> zero :: SEED` binds s in SEED; `| prefix :: n
            // [while G] -> prefix :: SLICE` binds prefix and n in SLICE and G.
            let seed' =
                def.SeedArm |> Option.map (fun (v, sd) ->
                    let (ms, ren) = enter m (Set.singleton v) [sd]
                    (Map.tryFind v ren |> Option.defaultValue v, recur ms sd))
            let (mi, ren) = enter m (set (def.PrefixVar :: def.StepVar :: def.StepRest)) (def.SliceExpr :: Option.toList def.Guard)
            let r n = Map.tryFind n ren |> Option.defaultValue n
            Some (inheritSpan x (ExprRecArray { def with
                                                  SeedArm = seed'
                                                  PrefixVar = r def.PrefixVar
                                                  StepVar = r def.StepVar
                                                  StepRest = List.map r def.StepRest
                                                  SliceExpr = recur mi def.SliceExpr
                                                  Guard = def.Guard |> Option.map (recur mi) }))
        | _ -> None) e

/// Substitute free variables by expressions -- capture-avoiding: a binder
/// that would capture a free variable of a substituted value is renamed in
/// its scope; shadowing binders stop the substitution.
// (public: also reused by TypeCheck.inferRecArray to substitute the prefix /
// step-ordinal names into the slice expression during the recursive-array
// desugar.)
let substFree (m: Map<string, Expr>) (e: Expr) : Expr = substScoped None m e

/// `pi` is a name for the literal 3.141592653589793, in every expression where the program does not bind the name itself:
/// so it takes the width of what stands beside it, and is a Float32 where nothing fixes one, as the written digits are
/// (formalism 2.4). Replaced in the program as parsed, ahead of every stage, by the checker's entry and by lowering's, so
/// that no stage has a rule for it. A module that declares or imports a `pi` keeps its own throughout.
let nameConstants (program: Program) : Program =
    let constants : Map<string, Expr> = Map.ofList [ ("pi", mkExpr noSpan (ExprKind.ExprLit (LitFloat System.Math.PI))) ]
    let named (e: Expr) = if (collectAllVars e).Contains "pi" then substFree constants e else e
    let ownsPi (m: ModuleDecl) =
        m.Decls |> List.exists (fun d ->
            match d.Value with
            | DeclLet b | DeclStatic b -> (patternBinders b.Pattern).Contains "pi"
            | DeclFunction fd -> fd.Name = "pi"
            | DeclImport (_, ImportSelective names) -> List.contains "pi" names
            | DeclImport (path, ImportQualified alias) -> defaultArg alias (List.last path) = "pi"
            | _ -> false)
    let ofFunction (fd: FunctionDecl) =
        if fd.Params |> List.exists (fun p -> p.Name = "pi") then fd
        else { fd with Body = named fd.Body; Params = fd.Params |> List.map (fun p -> { p with Default = Option.map named p.Default }) }
    { program with
        Modules =
            program.Modules |> List.map (fun m ->
                if ownsPi m then m else
                { m with
                    Decls =
                        m.Decls |> List.map (fun d ->
                            match d.Value with
                            | DeclLet b -> { d with Value = DeclLet { b with Value = named b.Value } }
                            | DeclStatic b -> { d with Value = DeclStatic { b with Value = named b.Value } }
                            | DeclFunction fd -> { d with Value = DeclFunction (ofFunction fd) }
                            | DeclImpl impl -> { d with Value = DeclImpl { impl with Methods = List.map ofFunction impl.Methods } }
                            | _ -> d) }) }

/// Alpha-rename every binder introduced inside an inlined static-function
/// body ("fresh names per unfold instance") so opaque argument expressions
/// cannot be captured, and so a staged `let` inside the body cannot shadow a
/// caller name in ueval's staged environment. Parameters are free in the
/// body and are untouched.
let private freshenBinders (prefix: string) (counter: int ref) (e: Expr) : Expr =
    let fresh (orig: string) =
        let n = counter.Value
        counter.Value <- n + 1
        $"{prefix}{orig}_{n}"
    substScoped (Some fresh) Map.empty e

// The staged value domain

/// A value during unfolding: ground (StaticEval's domain), an opaque runtime
/// expression leaf, or a staged tuple that may mix both.
type private UValue =
    | UGround of StaticValue
    | UOpaque of Expr
    | UTuple of UValue list

// StaticValue/UValue carry no span; folded ground literals spliced back into
// the AST take the ambient `synthSpan` (stamped to the enclosing decl's span
// in unfoldModule). Opaque leaves keep their own original spans.
/// G275: a folded FLOAT static is a constant of its own width (formalism 2.4,
/// R28), so its cast is a FIXED value, marked as a cast the user wrote is
/// (Ast.UserCasts) -- on a fresh span object, never the shared ambient one
/// (every other node synthesized in the declaration carries that). An
/// integer static adapts its width like the literal it folds to: unmarked.
let private fixedFloatCast (head: string) (arg: Expr) : Expr =
    let s = synthSpan ()
    let own = { s with StartLine = s.StartLine }
    UserCasts.recordIfCast head 1 own
    { Kind = ExprApp (syn (ExprVar head), [arg]); Span = own }

let rec private staticValueToExpr (sv: StaticValue) : Expr =
    match sv with
    // A folded value already has a width. Re-emitting a bare literal would
    // default it again (Float64(2.0) became Float32 after static unfolding).
    | SVInt n -> syn (ExprApp (syn (ExprVar "Int64"), [syn (ExprLit (LitInt n))]))
    | SVInt32 n -> syn (ExprApp (syn (ExprVar "Int32"), [syn (ExprLit (LitInt (int64 n)))]))
    | SVNat32 n -> syn (ExprApp (syn (ExprVar "Nat32"), [syn (ExprLit (LitInt (int64 n)))]))
    | SVNat64 n -> syn (ExprApp (syn (ExprVar "Nat64"), [syn (ExprLit (LitInt (int64 n)))]))
    | SVFloat f -> fixedFloatCast "Float64" (syn (ExprLit (LitFloat f)))
    | SVFloat32 f -> fixedFloatCast "Float32" (syn (ExprLit (LitFloat (float f))))
    | SVQuantity (x, _) -> staticValueToExpr x
    | SVBool b -> syn (ExprLit (LitBool b))
    | SVString s -> syn (ExprLit (LitString s))
    | SVUnit -> syn (ExprLit LitUnit)
    | SVTuple vs -> syn (ExprTuple (vs |> List.map staticValueToExpr))
    | SVArray vs -> syn (ExprArrayLit (vs |> List.map staticValueToExpr))
    | SVStruct (n, fs) -> syn (ExprStruct (n, fs |> List.map (fun (fn, v) -> (fn, staticValueToExpr v)), None))

let rec private uvalueToExpr (v: UValue) : Expr =
    match v with
    | UGround sv -> staticValueToExpr sv
    | UOpaque e -> e
    | UTuple vs -> syn (ExprTuple (vs |> List.map uvalueToExpr))

/// Recursive tuple flatten -- the uncurrying rule, applied ONLY in
/// static-former argument position.
let rec private flattenU (v: UValue) : Expr list =
    match v with
    | UTuple vs -> vs |> List.collect flattenU
    | UGround (SVTuple vs) -> vs |> List.collect (fun sv -> flattenU (UGround sv))
    | other -> [uvalueToExpr other]

/// Is this U-value STAGED -- i.e. must it be consumed at compile time
/// (a tuple with opaque leaves, or a bare loop-object former)?
let rec private isStagedValue (v: UValue) : bool =
    match v with
    | UTuple vs ->
        vs |> List.exists (fun x ->
            match x with
            | UOpaque _ -> true
            | UTuple _ -> isStagedValue x
            | UGround _ -> false)
    | UOpaque { Kind = ExprKind.ExprMethodFor _ } | UOpaque { Kind = ExprKind.ExprObjectFor _ } | UOpaque { Kind = ExprKind.ExprFor _ } -> true
    | _ -> false

/// A lambda-valued `let static` declares a function -- same exemption as
/// StaticEval's fold assertion (its helper is private there).
[<TailCall>]
let rec private isLambdaValued (e: Expr) : bool =
    match e.Kind with
    | ExprKind.ExprLambda _ -> true
    | ExprKind.ExprTyped (inner, _) -> isLambdaValued inner
    | _ -> false

// U-evaluation

/// Shared context for one module's unfolding: the ground static environment,
/// the fresh-name counter, and the set of static functions this pass
/// actually inlined (candidates for deletion -- a staged-only body like
/// rep's tuple recursion cannot lower as a runtime function).
type private UCtx = {
    Env: StaticEnv
    Counter: int ref
    Inlined: System.Collections.Generic.HashSet<string>
    /// The program's modules, where an imported static function is found.
    Modules: ModuleDecl list
    /// The (module, name) of each imported static function inlined here.
    InlinedImports: System.Collections.Generic.HashSet<QualifiedName * string>
}

/// The module that declares the static function `def`.
let private homeModuleOf (ctx: UCtx) (def: StaticFuncDef) : ModuleDecl option =
    ctx.Modules |> List.tryFind (fun m ->
        m.Decls |> List.exists (fun d ->
            match d.Value with
            | DeclFunction fd -> obj.ReferenceEquals (fd.Body, def.Body)
            | _ -> false))

/// Every name a module binds at its top level, its selective imports included.
let private topLevelNames (m: ModuleDecl) : Set<string> =
    m.Decls |> List.map (fun d ->
        match d.Value with
        | DeclLet b | DeclStatic b -> patternBinders b.Pattern
        | DeclFunction f -> Set.singleton f.Name
        | DeclImport (qname, ImportQualified alias) -> Set.singleton (alias |> Option.defaultWith (fun () -> List.last qname))
        | DeclImport (_, ImportSelective names) -> Set.ofList names
        | _ -> Set.empty) |> Set.unionMany

/// `e`, a runtime expression that module `home` wrote, as an importer may hold it: the
/// ground statics of that module go with it as their values. A run-time value of that
/// module has no name in the importer. `what` is the imported name.
let private takenFrom (home: ModuleDecl) (homeEnv: StaticEnv) (what: string) : Expr -> Expr =
    let homeNames = topLevelNames home
    // (a static with a unit has no spelling here)
    let literals =
        homeNames |> Seq.choose (fun n ->
            match Map.tryFind n homeEnv.Values with
            | Some v when not (Map.tryFind n homeEnv.Quantities |> Option.exists carriesUnit) ->
                Some (n, staticValueToExpr (atRecordedWidth homeEnv n v))
            | _ -> None) |> Map.ofSeq
    fun e ->
        let e = substFree literals e
        match Set.intersect (collectAllVars e) homeNames |> Set.toList with
        | n :: _ ->
            let homeName = String.concat "." home.Name
            raise (UnfoldError $"static unfolding: '{what}' is imported, and what it builds reads '{n}' of its own module '{homeName}' at run time, and a run-time value of its own module has no name here; pass that value as an argument, or build it in '{homeName}'")
        | [] -> e

/// Rewrite every runtime expression a staged value holds.
let rec private mapOpaque (f: Expr -> Expr) (v: UValue) : UValue =
    match v with
    | UGround _ -> v
    | UOpaque e -> UOpaque (f e)
    | UTuple vs -> UTuple (vs |> List.map (mapOpaque f))

/// Evaluate an expression in the staged domain. `inInline` is true inside an
/// inlined static-function body, where control flow MUST fold (a residual
/// runtime `if` there means the unfolding cannot complete); at argument
/// depth a non-foldable expression is simply an opaque runtime leaf.
let rec private ueval (ctx: UCtx) (staged: Map<string, UValue>)
                      (inInline: bool) (fuel: int) (expr: Expr) : UValue =
    if fuel <= 0 then
        raise (UnfoldError "static unfolding: step limit exceeded (possible unbounded staged recursion)")
    match evalExprNarrow ctx.Env maxSteps expr with
    | Ok sv -> UGround sv
    | Error _ ->
        let recur = ueval ctx staged inInline (fuel - 1)
        match expr.Kind with
        | ExprKind.ExprApp (({ Kind = ExprKind.ExprField ({ Kind = ExprKind.ExprVar alias }, f) } as head), args)
                when Map.containsKey $"{alias}.{f}" ctx.Env.Functions ->
            ueval ctx staged inInline fuel (inheritSpan expr (ExprApp (inheritSpan head (ExprVar $"{alias}.{f}"), args)))
        | ExprKind.ExprVar n when Map.containsKey n staged -> staged[n]
        | ExprKind.ExprField ({ Kind = ExprKind.ExprVar alias }, n) when Map.containsKey $"{alias}.{n}" staged -> staged[$"{alias}.{n}"]
        | ExprKind.ExprTuple es -> UTuple (es |> List.map recur)
        | ExprKind.ExprTupleIndex (head, idxE) ->
            (match recur head with
             | UTuple vs ->
                 (match evalExpr ctx.Env maxSteps idxE with
                  | Ok (SVInt i) when int i >= 0 && int i < vs.Length -> vs[int i]
                  | Ok (SVInt i) ->
                      raise (UnfoldError $"static unfolding: staged tuple index {i} out of bounds (0..{vs.Length - 1})")
                  | _ ->
                      raise (UnfoldError "static unfolding: an index into a staged tuple must be a compile-time integer"))
             | _ -> UOpaque expr)  // Poly-tuple indexing on a runtime value -- not ours
        | ExprKind.ExprApp ({ Kind = ExprKind.ExprVar fname }, args) when Map.containsKey fname ctx.Env.Functions ->
            // A static function whose ground evaluation failed: at least one
            // argument (or an intermediate) is staged -- inline the body.
            let fd = ctx.Env.Functions[fname]
            if args.Length <> fd.Params.Length then
                raise (UnfoldError $"static unfolding: '{fname}' expects {fd.Params.Length} argument(s), got {args.Length}")
            let argVals = args |> List.map recur
            match Map.tryFind fname ctx.Env.Homes, homeModuleOf ctx fd with
            // IMPORTED: the body reads its own module's statics, never the ones
            // of this module, so it unfolds in that module's environment. The
            // caller's runtime expressions cross as names no source can spell,
            // and are put back in what comes out.
            | Some homeEnv, Some home ->
                let passed = System.Collections.Generic.Dictionary<string, Expr>()
                let hide (e: Expr) =
                    let n = $"__unf'{ctx.Counter.Value}"
                    ctx.Counter.Value <- ctx.Counter.Value + 1
                    passed[n] <- e
                    inheritSpan e (ExprVar n)
                let hidden = argVals |> List.map (mapOpaque hide >> uvalueToExpr)
                let homeCtx = { ctx with Env = homeEnv; Inlined = System.Collections.Generic.HashSet<string>() }
                let call = inheritSpan expr (ExprApp (inheritSpan expr (ExprVar fd.Name), hidden))
                let built = ueval homeCtx Map.empty true (fuel - 1) call
                for n in homeCtx.Inlined do ctx.InlinedImports.Add ((home.Name, n)) |> ignore
                let taken = takenFrom home homeEnv fname
                let arguments = passed |> Seq.map (fun kv -> (kv.Key, kv.Value)) |> Map.ofSeq
                mapOpaque (taken >> substFree arguments) built
            | _ ->
            ctx.Inlined.Add fname |> ignore
            let inst = ctx.Counter.Value
            ctx.Counter.Value <- inst + 1
            let body = freshenBinders $"__unf_{fname}_{inst}_" ctx.Counter fd.Body
            let substMap = (fd.Params, argVals |> List.map uvalueToExpr) ||> List.zip |> Map.ofList
            ueval ctx staged true (fuel - 1) (substFree substMap body)
        | ExprKind.ExprIf (c, t, el) when inInline ->
            (match evalExpr ctx.Env maxSteps c with
             | Ok (SVBool true) -> recur t
             | Ok (SVBool false) -> recur el
             | Ok _ -> raise (UnfoldError "static unfolding: an `if` condition inside a static function must be a compile-time Bool")
             | Error why ->
                 raise (UnfoldError $"static unfolding: an `if` condition inside a static function does not evaluate at compile time ({why})"))
        | ExprKind.ExprLet (({ Pattern = { Kind = PatternKind.PatVar n } } as b), body) when inInline ->
            // let inside an inlined body: bind (possibly staged), continue
            let v = recur b.Value
            ueval ctx (Map.add n v staged) true (fuel - 1) body
        | _ -> UOpaque expr

// Static-former unfolding

let private unfoldFormer (ctx: UCtx) (staged: Map<string, UValue>) (inner: Expr) : Expr =
    let uevalArg = ueval ctx staged false unfoldFuel
    let single (what: string) (e: Expr) =
        match flattenU (uevalArg e) with
        | [k] -> k
        | many -> raise (UnfoldError $"static {what}: the kernel elaborated to {many.Length} expressions -- exactly one is required (select from a staged tuple with an index: qs[k])")
    match inner.Kind with
    | ExprKind.ExprMethodFor args ->
        inheritSpan inner (ExprMethodFor (args |> List.collect (uevalArg >> flattenU)))
    | ExprKind.ExprObjectFor kernel ->
        inheritSpan inner (ExprObjectFor (single "object_for" kernel))
    | ExprKind.ExprFor (ForArrays (arrays, inOpt), wcs, kern) ->
        inheritSpan inner (ExprFor (ForArrays (arrays |> List.collect (uevalArg >> flattenU), inOpt), wcs, kern))
    | ExprKind.ExprFor (ForKernel k, wcs, kern) ->
        inheritSpan inner (ExprFor (ForKernel (single "for" k), wcs, kern))
    | _ ->
        raise (UnfoldError "internal: `static` wraps a non-former expression (parser invariant violated)")

// Module pass

/// Does a declaration of `decls` other than `fname` itself name `fname`?
let internal referencedIn (decls: Located<Decl> list) (fname: string) : bool =
    decls |> List.exists (fun d ->
        match d.Value with
        | DeclFunction fd when fd.Name = fname -> false  // self-recursion doesn't count
        | DeclFunction fd -> Set.contains fname (collectAllVars fd.Body)
        | DeclLet b | DeclStatic b -> Set.contains fname (collectAllVars b.Value)
        | DeclType (TyDeclStruct (_, _, fields, constraints, _)) ->
            // Where-conjuncts, field-bound exprs, and field defaults are
            // real references: the checker synthesizes runtime guards
            // that CALL these functions at every assignment site.
            let fieldExprs =
                fields |> List.collect (fun f ->
                    (match f.Bound with
                     | Some fb -> [fb.Lo; fb.Hi] |> List.choose id
                     | None -> [])
                    @ Option.toList f.Default)
            constraints @ fieldExprs
            |> List.exists (fun e -> Set.contains fname (collectAllVars e))
        | DeclType (TyDeclMutualGroup (_, constraints)) ->
            constraints |> List.exists (fun e -> Set.contains fname (collectAllVars e))
        | _ -> false)

/// The refusal of a run-time use of a function that only unfolds.
let internal onlyUnfolds (f: string) : string =
    $"static function '{f}' only unfolds: each step of it returns a wider value than the last, so it has no run-time type and cannot be called at run time. Use it where it unfolds at compile time -- in a `let static` whose value is known there, or inside a static former (`static method_for({f}(...))`)"

/// THE STATIC FUNCTIONS THAT ONLY UNFOLD, of every module (G921). `rep(x, k) = if
/// k <= 1 then x else (x, rep(x, k - 1))` returns a wider tuple at each step, so
/// its result type would contain itself: no run-time type, no run-time form. It
/// lives by evaluation (`let static`) and by unfolding inside a static former.
/// Found by shape: a cycle of result-position calls, one of them inside a tuple,
/// an array literal or a lambda; and with it every static function whose body
/// names such a one, which could run no better. (A result that grows through
/// another function's hands is not seen here: the checker finds it by its
/// infinite type, TypeCheck.settleUnfoldingOnly.)
let private unfoldOnlyFunctions (modules: ModuleDecl list) : Map<QualifiedName, Set<string>> =
    // The static functions a body returns the value of, and whether inside an aggregate.
    let returned (statics: Set<string>) (fd: FunctionDecl) : (string * bool) list =
        let rec go (locals: Map<string, (string * bool) list>) (wrapped: bool) (e: Expr) : (string * bool) list =
            StackGuard.check "static unfolding" e.Span
            let all es = es |> List.collect (go locals true)
            match e.Kind with
            | ExprKind.ExprApp ({ Kind = ExprKind.ExprVar f }, _) when not (locals.ContainsKey f) && statics.Contains f -> [ (f, wrapped) ]
            | ExprKind.ExprVar n ->
                Map.tryFind n locals |> Option.defaultValue [] |> List.map (fun (f, w) -> f, w || wrapped)
            | ExprKind.ExprTuple es | ExprKind.ExprArrayLit es -> all es
            | ExprKind.ExprLambda (ps, _, body) -> go (ps |> List.fold (fun m p -> Map.add p.Name [] m) locals) true body
            | ExprKind.ExprIf (_, t, el) -> go locals wrapped t @ go locals wrapped el
            | ExprKind.ExprMatch (_, cases) ->
                cases |> List.collect (fun c -> go (patternBinders c.Pattern |> Set.fold (fun m n -> Map.add n [] m) locals) wrapped c.Body)
            | ExprKind.ExprTyped (x, _) -> go locals wrapped x
            | ExprKind.ExprLet (b, body) -> go (bind locals b) wrapped body
            | ExprKind.ExprBlock (stmts, Some final) ->
                let inner =
                    stmts |> List.fold (fun m s -> match unwrapStmt s with StmtLet b -> bind m b | _ -> m) locals
                go inner wrapped final
            | _ -> []
        and bind (locals: Map<string, (string * bool) list>) (b: Binding) =
            match b.Pattern.Kind with
            | PatternKind.PatVar n -> Map.add n (go locals false b.Value) locals
            | _ -> patternBinders b.Pattern |> Set.fold (fun m n -> Map.add n [] m) locals
        go (fd.Params |> List.fold (fun m p -> Map.add p.Name [] m) Map.empty) false fd.Body
    ((Map.empty : Map<QualifiedName, Set<string>>), modules)
    ||> List.fold (fun known m ->
        let own =
            m.Decls |> List.choose (fun d -> match d.Value with DeclFunction fd when fd.IsStatic -> Some fd | _ -> None)
        if own.IsEmpty then known else
        let names = own |> List.map (_.Name) |> Set.ofList
        let edges = own |> List.map (fun fd -> fd.Name, returned names fd) |> Map.ofList
        // Does f reach itself through an aggregate?
        let grows (f: string) =
            let seen = System.Collections.Generic.HashSet<string * bool>()
            let rec visit (work: (string * bool) list) =
                match work with
                | [] -> false
                | (n, w) :: _ when n = f && w -> true
                | (n, w) :: rest when seen.Add ((n, w)) -> visit ((edges[n] |> List.map (fun (g, v) -> g, v || w)) @ rest)
                | _ :: rest -> visit rest
            visit edges[f]
        let imported =
            m.Decls |> List.collect (fun d ->
                match d.Value with
                | DeclImport (q, ImportSelective ns) ->
                    (match Map.tryFind q known with
                     | Some only -> ns |> List.filter only.Contains
                     | None -> [])
                | _ -> [])
            |> Set.ofList
        let rec close (only: Set<string>) =
            let more =
                own |> List.filter (fun fd -> not (only.Contains fd.Name) && not (Set.isEmpty (Set.intersect only (collectAllVars fd.Body))))
                    |> List.map (_.Name) |> Set.ofList
            if more.IsEmpty then only else close (Set.union only more)
        let grown = names |> Set.filter grows
        let only = Set.intersect names (close (Set.union grown (Set.difference imported names)))
        if only.IsEmpty then known else Map.add m.Name only known)

/// The functions of `only` the code of `m` can name, as it spells them (`rep`,
/// `L.rep`), each with its own name.
let private unfoldOnlyVisibleIn (only: Map<QualifiedName, Set<string>>) (m: ModuleDecl) : Map<string, string> =
    if only.IsEmpty then Map.empty else
    let ofModule q = Map.tryFind q only |> Option.defaultValue Set.empty
    let bare names = names |> Set.toList |> List.map (fun n -> n, n)
    m.Decls |> List.collect (fun d ->
        match d.Value with
        | DeclImport (q, ImportSelective names) -> bare (Set.intersect (ofModule q) (Set.ofList names))
        | DeclImport (q, ImportQualified alias) ->
            let through = alias |> Option.defaultWith (fun () -> List.last q)
            ofModule q |> Set.toList |> List.map (fun n -> $"{through}.{n}", n)
        | _ -> [])
    |> List.append (bare (ofModule m.Name))
    |> Map.ofList

/// The staged statics of one module: `let static qs = (lambda..., ...)`, a tuple with
/// opaque leaves, or a bare loop-object former. `known` are those it imports. Ground
/// statics and single lambdas are not among them.
let private stagedStatics (ctx: UCtx) (known: Map<string, UValue>) (decls: Located<Decl> list) : Map<string, UValue> =
    decls |> List.fold (fun staged d ->
        // Ground literals folded during staged-static classification take this
        // decl's span (staticValueToExpr / uvalueToExpr read the ambient).
        Blade.Ast.setSynthSpan (d.Span)
        match d.Value with
        | DeclStatic (({ Pattern = { Kind = PatternKind.PatVar name } } as b))
            when not (Map.containsKey name ctx.Env.Values) && not (isLambdaValued b.Value) ->
            let v =
                try Some (ueval ctx staged false unfoldFuel b.Value)
                with UnfoldError _ -> None
            (match v with
             | Some uv when isStagedValue uv -> Map.add name uv staged
             | _ -> staged)  // not staged: leave for checkModule's fold-or-fail
        | _ -> staged) known

/// What an elaborator folds a module's statics with: `StaticEval.resolveModuleStaticsWith`,
/// or that with an answer for the reads of a type (ElabShapes.elaborationStatics).
type StaticsOf = ModuleDecl list -> Located<Decl> list -> Result<StaticEnv * StaticFailure list, string>

/// The staged statics each module imports, by the name it uses for them (`qs`, `Lib.qs`);
/// only those it names. A staged static is made of the code its module wrote, so what an
/// importer reads is that code with the module's own statics put in.
let private stagedImports (staticsOf: StaticsOf) (modules: ModuleDecl list) : ModuleDecl -> Map<string, UValue> =
    let made = System.Collections.Generic.Dictionary<QualifiedName, (StaticEnv * Map<string, UValue>) option>()
    let rec stagedOf (home: ModuleDecl) =
        match made.TryGetValue home.Name with
        | true, known -> known
        | _ ->
            // (a module that imports itself through others has none)
            made[home.Name] <- None
            let answer =
                match staticsOf modules home.Decls with
                | Ok (senv, _) ->
                    let ctx = { Env = senv; Counter = ref 0; Inlined = System.Collections.Generic.HashSet<string>()
                                Modules = modules; InlinedImports = System.Collections.Generic.HashSet<QualifiedName * string>() }
                    Some (senv, stagedStatics ctx (importsOf home) home.Decls)
                | Error _ -> None
            made[home.Name] <- answer
            answer
    and importsOf (m: ModuleDecl) =
        let mentioned =
            lazy (m.Decls |> List.map (fun d ->
                    match d.Value with
                    | DeclLet b | DeclStatic b -> collectAllNames b.Value
                    | DeclFunction fd -> collectAllNames fd.Body
                    | _ -> Set.empty) |> Set.unionMany)
        let own = lazy (topLevelNames { m with Decls = m.Decls |> List.filter (fun d -> not d.Value.IsDeclImport) })
        m.Decls |> List.collect (fun d ->
            match d.Value with
            | DeclImport (q, style) ->
                (match modules |> List.tryFind (fun h -> h.Name = q && h.Name <> m.Name) with
                 // (only a tuple or a loop former can be staged)
                 | Some home when home.Decls |> List.exists (fun d -> d.Value.IsDeclStatic) ->
                    let wanted =
                        match style with
                        | ImportSelective names -> names |> List.filter (own.Value.Contains >> not) |> List.map (fun n -> n, n)
                        | ImportQualified alias ->
                            let through = alias |> Option.defaultWith (fun () -> List.last q)
                            home.Decls |> List.collect (fun d -> match d.Value with DeclStatic b -> patternBinders b.Pattern |> Set.toList | _ -> [])
                            |> List.map (fun n -> $"{through}.{n}", n)
                    (match wanted |> List.filter (fst >> mentioned.Value.Contains) with
                     | [] -> []
                     | wanted ->
                        match stagedOf home with
                        | None -> []
                        | Some (senv, staged) ->
                            wanted |> List.choose (fun (key, n) ->
                                Map.tryFind n staged |> Option.map (fun v -> key, mapOpaque (takenFrom home senv n) v)))
                 | _ -> [])
            | _ -> [])
        |> Map.ofList
    importsOf

let private unfoldModule (staticsOf: StaticsOf) (modules: ModuleDecl list) (inlinedImports: System.Collections.Generic.HashSet<QualifiedName * string>)
                         (unfoldOnly: Set<string>) (importedStaged: Map<string, UValue>) (m: ModuleDecl) : ModuleDecl =
    // Phase 1: ground statics + static functions via the existing resolver.
    // Fold failures are NOT reported here -- checkModule owns the fold-or-fail
    // assertion; we only need the ground environment.
    let senv, failures =
        match staticsOf modules m.Decls with
        | Ok result -> result
        | Error cycleMsg -> raise (UnfoldError cycleMsg)
    let ctx = { Env = senv; Counter = ref 0; Inlined = System.Collections.Generic.HashSet<string>()
                Modules = modules; InlinedImports = inlinedImports }

    // Phase 2: classify staged statics in declaration order. A `let static
    // qs = (lambda..., ...)` (tuple with opaque leaves, or a bare
    // loop-object former) is consumed here; ground and single-lambda
    // statics keep their existing paths untouched.
    let staged = stagedStatics ctx importedStaged m.Decls

    // Phase 3: rewrite every static former, innermost-first (a static
    // former's arguments may themselves contain static formers). Errors
    // carry the enclosing declaration's line.
    let rec rewriteExpr (e: Expr) : Expr =
        mapExprPre (fun x ->
            match x.Kind with
            // Kernel selection `qs[k]` on a staged tuple resolves ANYWHERE in
            // the module (the kernel slot of `static method_for(A) <@> qs[1]`
            // sits outside the former's argument list) -- k must be a
            // compile-time integer; the selected element splices in place.
            | ExprKind.ExprTupleIndex ({ Kind = ExprKind.ExprVar n }, _) when Map.containsKey n staged ->
                Some (uvalueToExpr (ueval ctx staged false unfoldFuel x))
            | ExprKind.ExprTupleIndex ({ Kind = ExprKind.ExprField ({ Kind = ExprKind.ExprVar alias }, n) }, _)
                    when Map.containsKey $"{alias}.{n}" staged ->
                Some (uvalueToExpr (ueval ctx staged false unfoldFuel x))
            | ExprKind.ExprStatic inner ->
                let inner' =
                    match inner.Kind with
                    | ExprKind.ExprMethodFor args -> inheritSpan inner (ExprMethodFor (List.map rewriteExpr args))
                    | ExprKind.ExprObjectFor k -> inheritSpan inner (ExprObjectFor (rewriteExpr k))
                    | ExprKind.ExprFor (ForArrays (arrays, inOpt), wcs, kern) ->
                        inheritSpan inner (ExprFor (ForArrays (List.map rewriteExpr arrays, Option.map rewriteExpr inOpt), wcs, Option.map rewriteExpr kern))
                    | ExprKind.ExprFor (ForKernel k, wcs, kern) ->
                        inheritSpan inner (ExprFor (ForKernel (rewriteExpr k), wcs, Option.map rewriteExpr kern))
                    | _ -> rewriteExpr inner
                Some (unfoldFormer ctx staged inner')
            | _ -> None) e
    let rewriteIn (spanLine: int) (e: Expr) : Expr =
        try rewriteExpr e
        with UnfoldError msg -> raise (UnfoldError $"{msg} (line {spanLine})")
    let rewritten =
        m.Decls |> List.map (fun d ->
            // Spliced ground literals in this decl take its span (ambient).
            Blade.Ast.setSynthSpan (d.Span)
            let line = d.Span.StartLine
            let value' =
                match d.Value with
                | DeclLet b -> DeclLet { b with Value = rewriteIn line b.Value }
                // A static value computed by a function with no run-time form
                // (unfoldOnlyFunctions) is the value: nothing is left to call.
                | DeclStatic ({ Pattern = { Kind = PatternKind.PatVar n } } as b)
                        when not (Map.containsKey n staged)
                             && not (Set.isEmpty (Set.intersect unfoldOnly (collectAllNames b.Value))) ->
                    (match Map.tryFind n senv.Values, failures |> List.tryFind (fun f -> List.contains n f.Names) with
                     | Some v, _ -> DeclStatic { b with Value = staticValueToExpr (atRecordedWidth senv n v) }
                     | None, Some f -> raise (UnfoldError $"`let static {n}` does not evaluate at compile time: {f.Reason}")
                     | None, None -> DeclStatic { b with Value = rewriteIn line b.Value })
                | DeclStatic b -> DeclStatic { b with Value = rewriteIn line b.Value }
                | DeclFunction fd -> DeclFunction { fd with Body = rewriteIn line fd.Body }
                | other -> other
            { d with Value = value' })

    // Phase 4: staged statics must not escape -- after substitution inside
    // static formers, no reference to a consumed name may survive.
    if not (Map.isEmpty staged) then
        for d in rewritten do
            let isStagedDecl =
                match d.Value with
                | DeclStatic { Pattern = { Kind = PatternKind.PatVar n } } -> Map.containsKey n staged
                | _ -> false
            if not isStagedDecl then
                let vars =
                    match d.Value with
                    | DeclLet b | DeclStatic b -> collectAllNames b.Value
                    | DeclFunction fd -> collectAllNames fd.Body
                    | _ -> Set.empty
                for KeyValue (n, _) in staged do
                    if Set.contains n vars then
                        raise (UnfoldError $"staged static '{n}' holds compile-time-only values (lambdas/arrays/loop objects) and is only usable inside a static former (line {d.Span.StartLine})")

    // Phase 5: delete consumed staged decls, then delete static FUNCTIONS
    // this pass inlined that have no surviving reference (a staged-only body
    // like rep's tuple recursion cannot lower as a runtime C++ function;
    // ones still referenced -- e.g. from a ground `let static` RHS -- stay).
    let declsAfterStaged =
        rewritten |> List.filter (fun d ->
            match d.Value with
            | DeclStatic { Pattern = { Kind = PatternKind.PatVar n } } -> not (Map.containsKey n staged)
            | _ -> true)
    // (repeated: one may be named only by another that goes)
    let rec dropInlined (decls: Located<Decl> list) =
        let kept =
            decls |> List.filter (fun d ->
                match d.Value with
                | DeclFunction fd when fd.IsStatic && ctx.Inlined.Contains fd.Name && not (referencedIn decls fd.Name) -> false
                | _ -> true)
        if kept.Length = decls.Length then kept else dropInlined kept
    let decls' = dropInlined declsAfterStaged
    Blade.Ast.setSynthSpan (noSpan)
    { m with Decls = decls' }

/// Every expression a declaration evaluates: a binding's value, a function's
/// (or method's) body and parameter defaults, a type's constraints.
let private scopesOf (d: Decl) : Expr list =
    let fnScopes (f: FunctionDecl) = f.Body :: (f.Params |> List.choose (_.Default))
    match d with
    | DeclLet b | DeclStatic b -> [ b.Value ]
    | DeclFunction f -> fnScopes f
    | DeclImpl impl -> impl.Methods |> List.collect fnScopes
    | DeclType (TyDeclStruct (_, _, _, cs, _)) | DeclType (TyDeclMutualGroup (_, cs)) -> cs
    | DeclType _ | DeclInterface _ | DeclUnit _ | DeclImport _ -> []

/// What this pass leaves of the functions that only unfold: nothing. One that
/// nothing names is deleted, with the import of its name: a library of them costs
/// a program that uses few. One that is still named is a run-time use, or a
/// `let static` that does not evaluate, and is refused where it is named: its
/// declaration has no fault to report.
let private dropUnfoldOnly (modules: ModuleDecl list) : ModuleDecl list =
    let only = unfoldOnlyFunctions modules
    if only.IsEmpty then modules else
    let onlyOf q = Map.tryFind q only |> Option.defaultValue Set.empty
    let isGone (home: QualifiedName) (d: Located<Decl>) =
        match d.Value with
        | DeclFunction fd -> (onlyOf home).Contains fd.Name
        | _ -> false
    let kept = modules |> List.map (fun m -> { m with Decls = m.Decls |> List.filter (isGone m.Name >> not) })
    for m in kept do
        let visible = unfoldOnlyVisibleIn only m
        if not visible.IsEmpty then
            for d in m.Decls do
                // (a parameter or a local of the same name is another value)
                let scopes =
                    let ofFunction (f: FunctionDecl) =
                        (f.Params |> List.map (_.Name) |> Set.ofList, f.Body) :: (f.Params |> List.choose (_.Default) |> List.map (fun e -> Set.empty, e))
                    match d.Value with
                    | DeclFunction f -> ofFunction f
                    | DeclImpl impl -> impl.Methods |> List.collect ofFunction
                    | other -> scopesOf other |> List.map (fun e -> Set.empty, e)
                for (parameters, e) in scopes do
                    let isFree (n: string) =
                        not (parameters.Contains n) &&
                        let marker = $"__free'{n}"
                        collectAllVars (substFree (Map.ofList [ (n, inheritSpan e (ExprVar marker)) ]) e) |> Set.contains marker
                    let bareFree = lazy (visible |> Map.filter (fun n _ -> not (n.Contains ".") && isFree n))
                    let named (x: Expr) =
                        match x.Kind with
                        | ExprKind.ExprVar n when visible.ContainsKey n -> Map.tryFind n (bareFree.Force ())
                        | ExprKind.ExprField ({ Kind = ExprKind.ExprVar q }, n) -> Map.tryFind $"{q}.{n}" visible
                        | _ -> None
                    mapExprPre (fun x ->
                        match named x with
                        | Some f ->
                            Blade.Ast.setSynthSpan (if x.Span.StartLine > 0 then x.Span else d.Span)
                            raise (UnfoldError (onlyUnfolds f))
                        | None -> None) e |> ignore
    kept |> List.map (fun m ->
        { m with
            Decls =
                m.Decls |> List.choose (fun d ->
                    match d.Value with
                    | DeclImport (q, ImportSelective names) when names |> List.exists (onlyOf q).Contains ->
                        (match names |> List.filter ((onlyOf q).Contains >> not) with
                         | [] when not names.IsEmpty -> None
                         | left -> Some { d with Value = DeclImport (q, ImportSelective left) })
                    | _ -> Some d) })

/// The pass entry point -- same shape as the other elaborators. Modules
/// with neither a static former nor a function that only unfolds pass through untouched (so existing `let
/// static` semantics, including fold-or-fail rejects, are byte-identical).
let private expandStr (staticsOf: StaticsOf) (program: Program) : Result<Program, string> =
    try
        let usesStaticFormers (m: ModuleDecl) =
            m.Decls |> List.exists (fun d ->
                match d.Value with
                | DeclLet b | DeclStatic b -> containsStatic b.Value
                | DeclFunction fd -> containsStatic fd.Body
                | _ -> false)
        let unfoldOnly = unfoldOnlyFunctions program.Modules
        let inlinedImports = System.Collections.Generic.HashSet<QualifiedName * string>()
        // The staged statics that cross a module boundary, and the modules they come from:
        // there too they are consumed, though that module may use no static former.
        let importedStaged =
            if program.Modules.Length < 2 || not (program.Modules |> List.exists usesStaticFormers) then fun _ -> Map.empty
            else
                let importsOf = stagedImports staticsOf program.Modules
                let byModule = program.Modules |> List.map (fun m -> m.Name, importsOf m) |> Map.ofList
                fun (m: ModuleDecl) -> byModule[m.Name]
        let importedNamesOf (m: ModuleDecl) =
            let staged = importedStaged m
            m.Decls |> List.collect (fun d ->
                match d.Value with
                | DeclImport (q, ImportSelective names) -> names |> List.filter staged.ContainsKey |> List.map (fun n -> q, n)
                | DeclImport (q, ImportQualified alias) ->
                    let through = alias |> Option.defaultWith (fun () -> List.last q)
                    staged |> Map.toList |> List.choose (fun (key, _) -> if key.StartsWith (through + ".") then Some (q, key.Substring (through.Length + 1)) else None)
                | _ -> [])
        let givesStaged = program.Modules |> List.collect importedNamesOf |> List.map fst |> Set.ofList
        let modules' =
            program.Modules |> List.map (fun m ->
                let only = unfoldOnlyVisibleIn unfoldOnly m |> Map.toList |> List.map fst |> Set.ofList
                let staged = importedStaged m
                if usesStaticFormers m || not only.IsEmpty || not staged.IsEmpty || givesStaged.Contains m.Name then
                    let m = unfoldModule staticsOf program.Modules inlinedImports only staged m
                    if staged.IsEmpty then m else
                    // (the declaration is consumed, so the import of its name goes)
                    { m with
                        Decls =
                            m.Decls |> List.choose (fun d ->
                                match d.Value with
                                | DeclImport (q, ImportSelective names) when names |> List.exists staged.ContainsKey ->
                                    (match names |> List.filter (staged.ContainsKey >> not) with
                                     | [] -> None
                                     | left -> Some { d with Value = DeclImport (q, ImportSelective left) })
                                | _ -> Some d) }
                else m)
        // A static function that lived only to be unfolded in an importer goes
        // the way of a local one: deleted when nothing names it any more, and
        // with it the import of its name.
        let unreferenced (modules: ModuleDecl list) (home: QualifiedName, f: string) =
            modules |> List.forall (fun m ->
                let importsIt (d: Located<Decl>) =
                    match d.Value with
                    | DeclImport (q, ImportSelective names) -> q = home && List.contains f names
                    | _ -> false
                let qualified (e: Expr) =
                    let mutable found = false
                    mapExprPre (fun x ->
                        (match x.Kind with ExprKind.ExprField (_, field) when field = f -> found <- true | _ -> ())
                        None) e |> ignore
                    found
                let names = m.Name = home || List.exists importsIt m.Decls
                not (names && referencedIn m.Decls f)
                && not (m.Decls |> List.exists (fun d ->
                            match d.Value with
                            | DeclLet b | DeclStatic b -> qualified b.Value
                            | DeclFunction fd -> qualified fd.Body
                            // a re-export is not followed
                            | DeclImport (q, ImportSelective names) -> q <> home && List.contains f names
                            | _ -> false)))
        // (repeated: one may be named only by another that goes)
        let rec dropImported (left: Set<QualifiedName * string>) (modules: ModuleDecl list) =
            let gone = left |> Set.filter (unreferenced modules)
            if Set.isEmpty gone then modules else
            modules |> List.map (fun m ->
                { m with
                    Decls =
                        m.Decls |> List.choose (fun d ->
                            match d.Value with
                            | DeclFunction fd when Set.contains (m.Name, fd.Name) gone -> None
                            | DeclImport (q, ImportSelective names) when names |> List.exists (fun n -> Set.contains (q, n) gone) ->
                                Some { d with Value = DeclImport (q, ImportSelective (names |> List.filter (fun n -> not (Set.contains (q, n) gone)))) }
                            | _ -> Some d) })
            |> dropImported (Set.difference left gone)
        Ok { program with Modules = dropUnfoldOnly (dropImported (Set.ofSeq inlinedImports) modules') }
    with UnfoldError msg -> Error msg

/// Boundary: string-errored internals -> coded diagnostics. The span is the
/// ambient synthSpan -- stamped per-decl by expandStr, so a mid-elaboration
/// failure points at the offending declaration.
let expand (staticsOf: StaticsOf) (program: Program) : Result<Program, Blade.Diagnostics.Diagnostic list> =
    Blade.Ast.setSynthSpan (Blade.Ast.noSpan)
    expandStr staticsOf program
    |> Result.mapError (fun msg ->
        [ Blade.Diagnostics.mkError "BL4002" (Blade.Diagnostics.Codes.phaseOfCode "BL4002") (Blade.Ast.synthSpan ()) msg ])

/// The statics an elaborator may read inside `body`: those of the module less
/// every name the body, or `ps`, the parameters around it, binds. The static
/// arguments of an operation are looked up by NAME, so a parameter `k` beside a
/// `let static k` was read as the static.
let hideLocalStatics (statics: StaticEnv) (ps: ParamDecl list) (body: Expr) : StaticEnv =
    let mutable bound = ps |> List.map _.Name |> Set.ofList
    let bind (names: Set<string>) = bound <- Set.union names bound
    let rec stmt (s: Stmt) =
        match s with
        | StmtSpanned (i, _) -> stmt i
        | StmtLet b -> bind (patternBinders b.Pattern)
        | StmtForIn (v, _, b) -> bind (Set.singleton v); List.iter stmt b
        | _ -> ()
    mapExprPre (fun x ->
        (match x.Kind with
         | ExprKind.ExprLambda (ls, _, _) -> bind (ls |> List.map _.Name |> Set.ofList)
         | ExprKind.ExprLet (b, _) -> bind (patternBinders b.Pattern)
         | ExprKind.ExprMatch (_, cases) -> cases |> List.iter (fun c -> bind (patternBinders c.Pattern))
         | ExprKind.ExprBlock (ss, _) -> ss |> List.iter stmt
         | ExprKind.ExprRecArray d -> bind (Set.ofList (d.Name :: d.PrefixVar :: d.StepVar :: d.StepRest @ (d.SeedArm |> Option.map fst |> Option.toList)))
         | _ -> ())
        None) body |> ignore
    // (an alias `Lib` hides `Lib.n` as well)
    let visible (n: string) = not (bound.Contains (n.Split('.')[0]))
    if bound.IsEmpty then statics
    else { statics with Values = statics.Values |> Map.filter (fun n _ -> visible n) }

/// THE `__` NAMES THE AUTHOR WROTE (G409): every such variable the program
/// USES, in any module, read off the program AS PARSED -- before a pass that
/// mints names of its own has run. `__` is the prefix of every name the
/// compiler mints, but the author may write it too, so provenance is recorded
/// here, once, and asked of IRBuilder.IsCompilerName. A variable's use is
/// what is collected: a binding nothing names is subscripted, written and
/// called nowhere. The parser mints one variable itself, the parameter of an
/// operand section (`(+ s)`); its uses carry the whole section's span, where
/// a written name's span is the name's own characters.
let reservedNamesWritten (program: Program) : System.Collections.Generic.HashSet<string> =
    let acc = System.Collections.Generic.HashSet<string>()
    let isSectionParameter (n: string) (sp: Span) =
        n = Blade.Ast.sectionParameterName
        && not (sp.StartLine = sp.EndLine && sp.EndCol - sp.StartCol = n.Length)
    let rec scan (e: Expr) =
        mapExprPre (fun x ->
            (match x.Kind with
             | ExprKind.ExprVar n when n.StartsWith "__" && not (isSectionParameter n x.Span) -> acc.Add n |> ignore
             // (mapExprPre does not descend into parameter defaults)
             | ExprKind.ExprLambda (ps, _, _) -> ps |> List.choose (_.Default) |> List.iter scan
             | _ -> ())
            None) e |> ignore
    for m in program.Modules do
        for d in m.Decls do scopesOf d.Value |> List.iter scan
    acc

/// EVERY NAME A PROGRAM ASSIGNS (`x = ..`, `A(i) = ..`, `p.f = ..`, in any
/// module, declaration, block or lambda): the one test of "this binding is
/// never reassigned" that every body table a prover reads (the type checker's
/// FuncWitnessBodies / FuncPackBodies, Lowering's FoldBodies) applies before
/// it holds a binding's body (ledger G448). By name, so a superset: a name
/// assigned anywhere has no body for any prover or evaluator.
let assignedNamesOf (decls: Located<Decl> list) : System.Collections.Generic.HashSet<string> =
    let acc = System.Collections.Generic.HashSet<string>()
    let rootName (e: Expr) =
        let rec go (e: Expr) =
            match e.Kind with
            | ExprKind.ExprVar n -> Some n
            | ExprKind.ExprApp (f, _) -> go f
            | ExprKind.ExprField (x, _) | ExprKind.ExprTupleIndex (x, _) | ExprKind.ExprTyped (x, _) -> go x
            | _ -> None
        go e
    let rec stmts (ss: Stmt list) =
        for s in ss do
            match unwrapStmt s with
            | StmtAssign (l, _, _) -> rootName l |> Option.iter (acc.Add >> ignore)
            | StmtForIn (_, _, body) -> stmts body
            | _ -> ()
    for d in decls do
        for e in scopesOf d.Value do
            mapExprPre (fun x ->
                (match x.Kind with
                 | ExprKind.ExprAssign (l, _) -> rootName l |> Option.iter (acc.Add >> ignore)
                 | ExprKind.ExprBlock (ss, _) -> stmts ss
                 | _ -> ())
                None) e |> ignore
    acc
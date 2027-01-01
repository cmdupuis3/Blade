/// The surface of `subset` and `split` (formalism 2.6; docs/features/subset-split.md).
///
/// Both words are reserved. The parser reads `subset(A, d, lo..hi)` and `split(A, d, i)` as calls, and this
/// pass, the FIRST after the program is parsed, gives them their meaning.
///   * `subset(A, d, lo..hi)` becomes the node `ExprSubset`.
///   * `let (l, r) = split(A, d, i)` becomes two bindings, `l = subset(A, d, 0..i)` and `r` = the positions
///     from i to the end. A split is nothing else, so no later pass knows the word; and it stands only as the
///     whole value of such a `let`.
/// Everything downstream (derivatives, the checker, the back ends) sees ordinary bindings.
module Blade.SubsetForms

open Blade.Ast

let private words = Set.ofList [ "subset"; "split" ]

let private subsetUsage =
    "subset takes an array, an axis and a range: `subset(A, d, lo..hi)` is the positions lo, lo + 1, ..., hi - 1 of axis d. "

let private splitUsage =
    "split takes an array, an axis and a position: `let (l, r) = split(A, d, i)` binds the positions before i on axis d, and those from i on. "

let private axisRule = "The axis is an integer literal, counted from 0."

/// `d` as an axis: a literal, as `transpose` and `join` take it.
let private axisOf (e: Expr) : int option =
    match e.Kind with
    | ExprKind.ExprLit (LitInt d) when d >= 0L && d <= 1000000L -> Some (int d)
    | _ -> None

/// Rewrite the uses of the two words in one module. `statics` are the module's `let static` values, folded when
/// a bound first names one. `errors` receives (where, message).
let private rewriteModule (freshName: unit -> string) (staticFunctions: Set<string>) (statics: Lazy<Blade.StaticEval.StaticEnv option>) (errors: ResizeArray<Span * string>) (m: ModuleDecl) : ModuleDecl =
    let refuse (at: Span) (msg: string) = errors.Add ((at, msg))
    let hide (names: Set<string>) (bound: Set<string>) = Set.union bound names
    // A bound over numbers and `let static` names becomes its value here, where the scopes are known: the derivative passes
    // run before the checker and size their buffers from it. One over a local name, or that does not fold, is
    // left as written for the checker to judge.
    let bound' (bound: Set<string>) (e: Expr) : Expr =
        let names = Blade.StaticEval.collectFreeNames e
        if e.Kind.IsExprLit || not (Set.isEmpty (Set.intersect names bound)) then e
        else
            match statics.Value |> Option.map (fun env -> Blade.StaticEval.foldExtent env e) with
            | Some (Blade.StaticEval.ExtentIs n) when n >= 0L -> inheritSpan e (ExprKind.ExprLit (LitInt n))
            | _ -> e
    let subsetOf (at: Expr) (a: Expr) (d: int) (lo: Expr) (hi: Expr) : Expr =
        inheritSpan at (ExprKind.ExprSubset (a, d, inheritSpan at (ExprKind.ExprDotDot (lo, hi))))
    let rec rw (bound: Set<string>) (e: Expr) : Expr = Blade.Unfold.mapExprPre (visit bound) e
    and visit (bound: Set<string>) (x: Expr) : Expr option =
        match x.Kind with
        | ExprKind.ExprApp ({ Kind = ExprKind.ExprVar "subset" }, args) ->
            (match args with
             | [ _; _; { Kind = ExprKind.ExprDotDot (lo, hi) } ] when lo.Kind.IsExprWildcard || hi.Kind.IsExprWildcard ->
                 refuse x.Span (subsetUsage + "Both bounds are written.")
                 Some x
             | [ a; d; { Kind = ExprKind.ExprDotDot (lo, hi) } as range ] when (axisOf d).IsSome ->
                 let range = inheritSpan range (ExprKind.ExprDotDot (bound' bound (rw bound lo), bound' bound (rw bound hi)))
                 Some (inheritSpan x (ExprKind.ExprSubset (rw bound a, (axisOf d).Value, range)))
             | [ _; _; { Kind = ExprKind.ExprTuple _ } ] ->
                 refuse x.Span (subsetUsage + "The bounds are written as a range, `lo..hi`, not as a pair.")
                 Some x
             | [ _; d; { Kind = ExprKind.ExprDotDot _ } ] ->
                 refuse d.Span (subsetUsage + axisRule)
                 Some x
             | _ ->
                 refuse x.Span (subsetUsage + axisRule)
                 Some x)
        | ExprKind.ExprApp ({ Kind = ExprKind.ExprVar "split" }, args) ->
            refuse x.Span
                (match args with
                 | [ _; _; _ ] -> "split gives two arrays, so it stands only as the whole value of a `let` that names both: `let (l, r) = split(A, d, i)`. One part alone is `subset(A, d, 0..i)` or `subset(A, d, i..n)`."
                 | _ -> splitUsage + axisRule)
            Some x
        // `v(0..N)`: a subscript's bounds likewise, for the derivative passes
        | ExprKind.ExprApp (head, args) when args |> List.exists _.Kind.IsExprDotDot ->
            let arg (a: Expr) =
                match a.Kind with
                | ExprKind.ExprDotDot (lo, hi) -> inheritSpan a (ExprKind.ExprDotDot (bound' bound (rw bound lo), bound' bound (rw bound hi)))
                | _ -> rw bound a
            Some (inheritSpan x (ExprKind.ExprApp (rw bound head, List.map arg args)))
        | ExprKind.ExprBlock (stmts, fin) ->
            let stmts', bound' = rwStmts bound stmts
            Some (inheritSpan x (ExprKind.ExprBlock (stmts', Option.map (rw bound') fin)))
        | ExprKind.ExprLet (b, body) ->
            let body' = rw (hide (Blade.Unfold.patternBinders b.Pattern) bound) body
            Some (List.foldBack (fun b' inner -> inheritSpan x (ExprKind.ExprLet (b', inner))) (rwBinding bound b) body')
        | ExprKind.ExprLambda (ps, wc, body) ->
            let inner = hide (ps |> List.map _.Name |> Set.ofList) bound
            Some (inheritSpan x (ExprKind.ExprLambda (ps |> List.map (fun p -> { p with Default = Option.map (rw bound) p.Default }), wc, rw inner body)))
        | ExprKind.ExprMatch (scrut, cases) ->
            let case (c: MatchCase) =
                let inner = hide (Blade.Unfold.patternBinders c.Pattern) bound
                { c with Guard = Option.map (rw inner) c.Guard; Body = rw inner c.Body }
            Some (inheritSpan x (ExprKind.ExprMatch (rw bound scrut, List.map case cases)))
        | ExprKind.ExprRecArray def ->
            let inner = hide (Set.ofList (def.Name :: def.PrefixVar :: def.StepVar :: def.StepRest)) bound
            Some (inheritSpan x (ExprKind.ExprRecArray { def with
                                                            SeedArm = def.SeedArm |> Option.map (fun (v, s) -> (v, rw (hide (Set.ofList [ v; def.Name ]) bound) s))
                                                            SliceExpr = rw inner def.SliceExpr
                                                            Guard = Option.map (rw inner) def.Guard }))
        | _ -> None
    /// A `let` holding a split is two or more bindings; any other is itself.
    and rwBinding (bound: Set<string>) (b: Binding) : Binding list =
        let plain () =
            // (a local `function` is a constant lambda that may call itself)
            let own = if b.Mutability = BindConst then hide (Blade.Unfold.patternBinders b.Pattern) bound else bound
            [ { b with Value = rw own b.Value } ]
        let rec call (e: Expr) =
            match e.Kind with
            | ExprKind.ExprCompute inner -> call inner   // `split(..) |> compute`: both parts are stored already
            | ExprKind.ExprApp ({ Kind = ExprKind.ExprVar "split" }, args) -> Some (e, args)
            | _ -> None
        match call b.Value with
        | None -> plain ()
        | Some (at, args) ->
            let parts =
                match b.Pattern.Kind, b.Type with
                | PatternKind.PatTuple [ l; r ], None -> Some ((l, None), (r, None))
                | PatternKind.PatTuple [ l; r ], Some (TyTuple [ tl; tr ]) -> Some ((l, Some tl), (r, Some tr))
                | _ -> None
            match args, parts with
            | [ _; _; _ ], None ->
                refuse at.Span "split gives two arrays: bind it as `let (l, r) = split(A, d, i)`, one name for the positions before i and one for the rest."
                []
            | [ a; d; i ], Some ((l, tl), (r, tr)) when (axisOf d).IsSome ->
                let d = (axisOf d).Value
                let a = rw bound a
                let at0 = bound' bound (rw bound i)
                // (a part thrown away is bound all the same, to a name nothing reads: its bounds are judged, and
                // the derivative passes take named bindings only)
                let bind (p: Pattern) (t: TypeExpr option) (v: Expr) =
                    let p = if p.Kind.IsPatWildcard then inheritPatSpan p (PatternKind.PatVar (freshName ())) else p
                    { b with Pattern = p; Type = t; Value = v }
                let hidden (v: Expr) =
                    let n = freshName ()
                    ({ Mutability = BindLet; Pattern = inheritPatSpan l (PatternKind.PatVar n); Type = None; Value = v }, inheritSpan a (ExprKind.ExprVar n))
                // The position stands in both parts, so a call in it is given a name and runs once. (Not a call of a
                // `static function`, which may fold in the checker: a name would hide that.)
                let mutable runs = false
                Blade.Unfold.mapExprPre (fun x ->
                    (match x.Kind with
                     | ExprKind.ExprApp ({ Kind = ExprKind.ExprVar f }, _) when staticFunctions.Contains f && not (bound.Contains f) -> ()
                     | ExprKind.ExprApp _ | ExprKind.ExprAssign _ -> runs <- true
                     | _ -> ())
                    None) at0 |> ignore
                let posB, i = if runs then (let (b', name) = hidden at0 in [ b' ], name) else [], at0
                let left (src: Expr) = subsetOf at src d (inheritSpan at (ExprKind.ExprLit (LitInt 0L))) i
                let right (src: Expr) = subsetOf at src d i (inheritSpan at ExprKind.ExprWildcard)
                // `let (a, b) = split(a, 0, i)`: the first binding hides a name the second part still reads
                let reads = Set.union (Blade.Unfold.collectAllVars a) (Blade.Unfold.collectAllVars i)
                if not (Set.isEmpty (Set.intersect reads (Blade.Unfold.patternBinders l))) then
                    let (srcB, src) = hidden a
                    let (rightB, rest) = hidden (right src)
                    srcB :: posB @ [ rightB; bind l tl (left src); bind r tr rest ]
                else
                    // the array is evaluated once: anything but a name is given one
                    let pre, src =
                        match a.Kind with
                        | ExprKind.ExprVar _ -> [], a
                        | _ -> let (srcB, src) = hidden a in [ srcB ], src
                    pre @ posB @ [ bind l tl (left src); bind r tr (right src) ]
            | _ ->
                refuse at.Span (splitUsage + axisRule)
                []
    and rwStmts (bound: Set<string>) (stmts: Stmt list) : Stmt list * Set<string> =
        let step (acc: Stmt list list, bound: Set<string>) (s: Stmt) =
            let rec one (s: Stmt) : Stmt list * Set<string> =
                match s with
                | StmtSpanned (inner, sp) ->
                    let ss, bound' = one inner
                    (ss |> List.map (fun s' -> StmtSpanned (s', sp)), bound')
                | StmtLet b -> (rwBinding bound b |> List.map StmtLet, hide (Blade.Unfold.patternBinders b.Pattern) bound)
                | StmtAssign (l, op, r) -> ([ StmtAssign (rw bound l, op, rw bound r) ], bound)
                | StmtExpr e -> ([ StmtExpr (rw bound e) ], bound)
                | StmtForIn (v, range, body) ->
                    ([ StmtForIn (v, rw bound range, fst (rwStmts (hide (Set.singleton v) bound) body)) ], bound)
            let ss, bound' = one s
            (ss :: acc, bound')
        let groups, bound' = List.fold step ([], bound) stmts
        (List.concat (List.rev groups), bound')
    let rwFunction (f: FunctionDecl) =
        let inner = hide (Set.ofList (f.TypeParams @ (f.Params |> List.map _.Name))) Set.empty
        { f with Body = rw inner f.Body
                 Params = f.Params |> List.map (fun p -> { p with Default = Option.map (rw Set.empty) p.Default }) }
    let decls =
        m.Decls |> List.collect (fun d ->
            let same v = [ { d with Value = v } ]
            match d.Value with
            | DeclLet b -> rwBinding Set.empty b |> List.map (fun b' -> { d with Value = DeclLet b' })
            | DeclStatic b -> rwBinding Set.empty b |> List.map (fun b' -> { d with Value = DeclStatic b' })
            | DeclFunction f -> same (DeclFunction (rwFunction f))
            | DeclImpl impl -> same (DeclImpl { impl with Methods = impl.Methods |> List.map rwFunction })
            | _ -> [ d ])
    { m with Decls = decls }

/// The program with both forms rewritten, or the places where one is misspelled. A module that names neither
/// word and imports no derivatives is returned as it is.
let expand (written: System.Collections.Generic.HashSet<string>) (program: Program) : Result<Program, (Span * string) list> =
    let names (m: ModuleDecl) =
        words |> Set.exists (Blade.Unfold.referencedIn m.Decls)
        || m.Decls |> List.exists (fun d -> match d.Value with DeclImport ([ "ad" ], _) -> true | _ -> false)
    if not (program.Modules |> List.exists names) then Ok program
    else
        let errors = ResizeArray<Span * string>()
        let mutable next = 0
        let rec freshName () =
            next <- next + 1
            let n = $"__split_part{next}"
            if written.Contains n then freshName () else n
        // Each module's statics as emptyDimensionErrors folds them: an imported one in the module that defines it.
        let staticsOf = System.Collections.Generic.Dictionary<string, Blade.StaticEval.FoldedStatics>()
        let foldStatics (m: ModuleDecl) : Blade.StaticEval.FoldedStatics =
            let before = staticsOf |> Seq.map (fun kv -> (kv.Key, kv.Value)) |> Map.ofSeq
            lazy (
                let imported, _ = Blade.StaticEval.importedStatics (fun n -> Map.tryFind n before) m.Decls
                Blade.StaticEval.resolveExactStatics imported m.Decls)
        let staticFunctionsOf (m: ModuleDecl) =
            m.Decls |> List.choose (fun d -> match d.Value with DeclFunction f when f.IsStatic -> Some f.Name | _ -> None) |> Set.ofList
        let modules =
            program.Modules |> List.map (fun m ->
                let folded = foldStatics m
                staticsOf[String.concat "." m.Name] <- folded
                if names m then rewriteModule freshName (staticFunctionsOf m) (lazy (folded.Value |> Option.map fst)) errors m else m)
        if errors.Count = 0 then Ok { program with Modules = modules } else Error (List.ofSeq errors)

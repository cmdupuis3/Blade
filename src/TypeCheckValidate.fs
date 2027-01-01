// Post-zonk structural validators: inline mixed-EnumIdx pre-validation,
// cross-module static-import rewriting, and the whole-module sweeps for
// application rank errors, misplaced provider writes, and group_keys
// escapes.
module Blade.TypeCheckValidate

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
open Blade.TypeCheckIde
open Blade.TypeLower
open Blade.TypeCheckSupport
open Blade.TypeCheckInfer
open Blade.TypeCheckInferUnits

// After type checking, some IRTInfer nodes may remain in the typed AST.
// These are either (a) solved but unresolved (the substitution knows the answer
// but nobody called Resolve on that particular node), or (b) genuinely ambiguous
// (no constraints were generated). Zonking walks the entire typed AST, resolves
// every type through the substitution, and defaults any remaining unknowns to
// Float64. After zonking, no IRTInfer should remain in the program.

// 11c. Type expression pre-validation
// Walks every TypeExpr in a module looking for inline `EnumIdx<[...]>` with
// mixed value kinds (ints and strings in the same list). The aliased case
// `type X = EnumIdx<[1, "two"]>` is caught by registerTypeDecl's per-decl
// validation; this pre-pass covers the inline cases that the aliased check
// can't see, e.g. `let x: Array<EnumIdx<[1, "two"]> like ...> = ...`.

let rec internal walkTypeExprForMixedEnumIdx (ty: TypeExpr) : Expr list =
    let here =
        match ty with
        | TyEnumIdx v when (enumValuesProblem v).IsSome -> [v]
        | _ -> []
    let children =
        match ty with
        | TyArray (elem, idxs) ->
            walkTypeExprForMixedEnumIdx elem @ (idxs |> List.collect walkTypeExprForMixedEnumIdx)
        | TyAbstractArray (elem, _, _) -> walkTypeExprForMixedEnumIdx elem
        | TyFunc (args, ret) ->
            (args |> List.collect walkTypeExprForMixedEnumIdx) @ walkTypeExprForMixedEnumIdx ret
        | TyTuple ts -> ts |> List.collect walkTypeExprForMixedEnumIdx
        | TyDepIdx (outer, _, body) ->
            walkTypeExprForMixedEnumIdx outer @ walkTypeExprForMixedEnumIdx body
        | TyConstrained (inner, _) -> walkTypeExprForMixedEnumIdx inner
        | TyBounded (inner, _, _) -> walkTypeExprForMixedEnumIdx inner
        | TyPoly inner -> walkTypeExprForMixedEnumIdx inner
        | TyNamed (_, args) -> args |> List.collect walkTypeExprForMixedEnumIdx
        | TyEquivIdx (_, g, r) ->
            walkTypeExprForMixedEnumIdx g @ walkTypeExprForMixedEnumIdx r
        | _ -> []
    here @ children

/// Find all mixed-value TyEnumIdx inside a single declaration. Returns the
/// list of offending valuesExpr nodes (one per occurrence). The caller
/// converts each into a TypeError with the decl's span.
let collectMixedEnumIdxInDecl (decl: Decl) : Expr list =
    let walkOpt = function Some t -> walkTypeExprForMixedEnumIdx t | None -> []
    match decl with
    | DeclLet binding | DeclStatic binding ->
        walkOpt binding.Type
    | DeclFunction f ->
        (f.Params |> List.collect (fun p -> walkOpt p.Type))
        @ walkOpt f.ReturnType
    | DeclType (TyDeclAlias (_, _, body)) ->
        // The TyDeclAlias body when itself a TyEnumIdx is caught by
        // registerTypeDecl. We still walk deeper into the body for nested
        // inline forms (e.g., `type X = Array<EnumIdx<[1, "x"]> like ...>`).
        match body with
        | TyEnumIdx _ -> []  // already handled at the alias site
        | _ -> walkTypeExprForMixedEnumIdx body
    | DeclType (TyDeclStruct (_, _, fields, _, _)) ->
        fields |> List.collect (fun f -> walkTypeExprForMixedEnumIdx f.Type)
    | DeclType (TyDeclSum (_, _, variants)) ->
        variants |> List.collect (fun v -> walkOpt v.Data)
    | DeclType (TyDeclMutualGroup (members, _)) ->
        members |> List.collect (fun (_, mty) -> walkTypeExprForMixedEnumIdx mty)
    | DeclImpl impl ->
        impl.Methods |> List.collect (fun m ->
            (m.Params |> List.collect (fun p -> walkOpt p.Type))
            @ walkOpt m.ReturnType)
    | DeclInterface _ | DeclImport _ | DeclUnit _ -> []

/// What `unknownTypeNames` found in one declaration: the type names nothing
/// answers (BL2012; a unit slot's name, BL3015), each at the expression or
/// parameter that writes it, and whether the declaration names a type whose own
/// declaration was refused.
type internal TypeNameFindings = { Unknown: (Span * TypeError) list; NamesFailed: bool }

/// EVERY TYPE NAME A DECLARATION WRITES must be a built-in type, a declared or
/// imported one, a unit, an interface or a type variable in scope. A type
/// variable is a single capital, or one with a number (formalism 2.4), bound by a signature: a
/// function's, a lambda's, an interface method's, or a generic type's
/// parameters; with a caret or a unit (`T^1`, `T<day>`) it is one anywhere. Lowering (TypeLower.lowerTypeExpr) has no error channel and reads
/// an unknown name as a nominal type of that name, or an axis of its own, so a
/// misspelling passed the check and was g++'s to refuse, or nobody's.
/// `env` is the scope the declaration is checked in; `declaredLater` the types
/// this module declares after it, by line (a type is declared before it is
/// used); `failed` the names of refused type declarations and bindings.
let internal unknownTypeNames (env: TypeEnv) (declaredLater: Map<string, int>) (failed: Set<string>) (span: Span) (decl: Decl) : TypeNameFindings =
    let found = ResizeArray<Span * TypeError>()
    let mutable namesFailed = false
    // `T`, `T1`; and `T'`, the `T` of an imported lambda spliced here (TypeCheck
    // respells the signature another module wrote).
    let isVariableName (n: string) =
        n <> "" && System.Char.IsUpper n[0]
        && (n.Substring 1).TrimEnd '\'' |> Seq.forall System.Char.IsDigit
    // The type this declaration itself introduces.
    let own =
        match decl with
        | DeclType (TyDeclAlias (n, _, _) | TyDeclStruct (n, _, _, _, _) | TyDeclSum (n, _, _)) -> Set.singleton n
        | _ -> Set.empty
    let members = match decl with DeclType (TyDeclMutualGroup (ms, _)) -> ms |> List.map fst |> Set.ofList | _ -> Set.empty
    let report (at: Span) (err: TypeError) =
        found.Add ((if at.StartLine > 0 then at else span), err)
    let unknown (at: Span) (name: string) (isGeneric: bool) =
        let isPath = name.Contains "."
        // A store's axis (`store.index.y`) has its own message, which lists the store's.
        if name.Contains ".index." then report at (UnknownAxisPathErr (unknownAxisPathMessage name))
        else
        let why =
            if own.Contains name then TypeContainsItself
            else
            match Map.tryFind name declaredLater with
            | Some line -> TypeDeclaredLater line
            | None when isVariableName name && not isGeneric -> VariableOutsideSignature
            | None ->
                let builtins = builtinScalarNames |> List.filter (fun n -> n <> "Void" && n <> "Poly")
                let known =
                    builtins
                    @ (Map.toList env.TypeDefs |> List.map fst |> List.filter (fun n -> n.Contains "." = isPath && not (n.StartsWith "__")))
                    @ (declaredLater |> Map.toList |> List.map fst)
                // `Int`, `float`: a built-in name without its width.
                let widths =
                    if name.Length < 3 then [] else
                    builtins |> List.filter (fun n -> n.Length = name.Length + 2 && n.StartsWith (name, System.StringComparison.OrdinalIgnoreCase))
                NoSuchType (isGeneric, List.distinct (widths @ spellingCandidates known name))
        report at (UnknownTypeName (name, why))
    let resolves (bound: Set<string>) (name: string) =
        // (`store.index.y`: the axis of a store that did not load)
        if failed.Contains name || failed.Contains (name.Split '.' |> Array.head) then namesFailed <- true; true
        else
        bound.Contains name || members.Contains name
        || (not (own.Contains name)
            && (isConcreteTypeBaseName name || (lookupTypeDef name env).IsSome
                || env.AmbiguousTypes.ContainsKey name || env.Units.ContainsKey name || env.Interfaces.ContainsKey name))
        || name.StartsWith "__"
    // `signature`: a single capital here is a type variable, not a name to find.
    let rec walkTy (at: Span) (signature: bool) (bound: Set<string>) (ty: TypeExpr) : unit =
        let go = walkTy at signature bound
        let name (n: string) (isGeneric: bool) =
            if not (resolves bound n || (signature && isVariableName n)) then unknown at n isGeneric
        // An axis may also be named by a value: `like n`, an extent.
        let axis (t: TypeExpr) =
            match t with
            | TyNamed (n, []) when (lookupVar n env).IsSome || env.StaticValues.ContainsKey n -> ()
            | t -> go t
        match ty with
        // A unit slot (`Float64<secnd>`, `T<secnd>`): the unit judgment's own
        // refusal. The unit marks `T` as a variable wherever it is written, as a
        // caret does (`T^1`).
        | TyNamed (n, ((_ :: _) as args))
                when unitSlotBases.Contains n || isUnitCarryingTypeVarHead env n args
                     || (isVariableName n && (lookupTypeDef n env).IsNone && (unitAnnoError env ty).IsSome) ->
            unitAnnoError env ty |> Option.iter (report at)
        | TyNamed (n, args) ->
            name n (not args.IsEmpty)
            args |> List.iter (fun a -> match a with TyWildcard | TyUnitExpr _ -> () | TyNamed (u, []) | TyVar (u, _) when env.Units.ContainsKey u -> () | a -> go a)
        | TyVar (n, _) -> if not (isVariableName n) then name n false
        | TyArray (el, ixs) -> go el; ixs |> List.iter axis
        | TyDist (_, el, axes) -> go el; axes |> List.iter axis
        | TyProduct ts -> ts |> List.iter axis
        | TyTuple ts -> ts |> List.iter go
        | TySymIdx (_, b) | TyAntisymIdx (_, b) | TyOrbIdx (_, b) ->
            (match b with
             | SymBaseExtent _ -> ()
             | SymBaseIndex t -> axis t
             | SymBaseProduct ts -> ts |> List.iter axis)
        | TyFunc (args, ret) -> args |> List.iter go; go ret
        | TyAbstractArray (t, _, _) | TyConstrained (t, _) | TyPoly t | TyBounded (t, _, _) -> go t
        | TyChunked (t, _) | TyHalo (t, _) -> axis t
        // The inner index type is a function of the outer position: `body`'s
        // head may be a static function (`DepIdx<I, row_of>`).
        | TyDepIdx (o, p, body) ->
            axis o
            (match body with
             | TyNamed (f, _) when (lookupVar f env).IsSome || env.StaticFunctions.ContainsKey f -> ()
             | body -> walkTy at signature (Set.add p bound) body)
        | _ -> ()
    // The type variables a signature binds, in scope in the body under it.
    let variablesOf (types: TypeExpr option list) =
        types |> List.choose id |> List.collect (typeVarNamesIn env) |> List.filter isVariableName |> Set.ofList
    let rec walk (bound: Set<string>) (e: Expr) : unit =
        Blade.Unfold.mapExprPre (fun x ->
            match x.Kind with
            | ExprKind.ExprTyped (_, ty) -> walkTy x.Span false bound ty; None
            | ExprKind.ExprRange tys ->
                walkTy x.Span false bound (TyProduct tys); None
            | ExprKind.ExprReverse ty | ExprKind.ExprHalo (ty, _) -> walkTy x.Span false bound (TyProduct [ ty ]); None
            | ExprKind.ExprLambda (ps, _, body) -> walk (walkLambdaParams bound ps) body; Some x
            | ExprKind.ExprLet (b, body) -> walkBinding bound b; walk bound body; Some x
            | ExprKind.ExprBlock (stmts, final) ->
                stmts |> List.iter (walkStmt bound)
                final |> Option.iter (walk bound)
                Some x
            | ExprKind.ExprMatch (_, cases) ->
                for c in cases do walkPattern bound c.Pattern
                None
            | _ -> None) e |> ignore
    and walkStmt (bound: Set<string>) (s: Stmt) : unit =
        match s with
        | StmtLet b -> walkBinding bound b
        | StmtAssign (l, _, r) -> walk bound l; walk bound r
        | StmtExpr x -> walk bound x
        | StmtForIn (_, range, body) -> walk bound range; body |> List.iter (walkStmt bound)
        | StmtSpanned (inner, _) -> walkStmt bound inner
    and walkLambdaParams (bound: Set<string>) (ps: LambdaParam list) : Set<string> =
        for p in ps do
            p.Default |> Option.iter (walk bound)
            p.Type |> Option.iter (walkTy p.NameSpan true bound)
        Set.union bound (variablesOf (ps |> List.map (_.Type)))
    // A local `function` is a binding of a lambda whose annotation is its return type.
    and walkBinding (bound: Set<string>) (b: Binding) : unit =
        let signature, inner =
            match b.Value.Kind with
            | ExprKind.ExprLambda (ps, _, _) -> true, Set.union bound (variablesOf (b.Type :: (ps |> List.map (_.Type))))
            | _ -> false, bound
        b.Type |> Option.iter (walkTy b.Pattern.Span signature bound)
        walkPattern bound b.Pattern
        walk inner b.Value
    and walkPattern (bound: Set<string>) (p: Pattern) : unit =
        match p.Kind with
        | PatternKind.PatTyped (q, ty) -> walkTy p.Span false bound ty; walkPattern bound q
        | PatternKind.PatTuple ps -> ps |> List.iter (walkPattern bound)
        | PatternKind.PatCons (h, t) -> walkPattern bound h; walkPattern bound t
        | PatternKind.PatStruct (_, fs) -> fs |> List.iter (snd >> walkPattern bound)
        | PatternKind.PatVariant (_, q) -> q |> Option.iter (walkPattern bound)
        | PatternKind.PatGuarded (q, g) -> walkPattern bound q; walk bound g
        | _ -> ()
    let walkSignature (bound: Set<string>) (ps: ParamDecl list) (ret: (Span * TypeExpr) option) : Set<string> =
        for p in ps do
            p.Default |> Option.iter (walk bound)
            p.Type |> Option.iter (walkTy p.NameSpan true bound)
        ret |> Option.iter (fun (at, t) -> walkTy at true bound t)
        Set.union bound (variablesOf ((ret |> Option.map snd) :: (ps |> List.map (_.Type))))
    let walkFn (f: FunctionDecl) =
        let bound = Set.ofList f.TypeParams
        walk (walkSignature bound f.Params (f.ReturnType |> Option.map (fun t -> f.NameSpan, t))) f.Body
    match decl with
    | DeclFunction f -> walkFn f
    | DeclLet b | DeclStatic b -> walkBinding Set.empty b
    | DeclImpl impl ->
        walkTy span false Set.empty impl.ForType
        impl.Methods |> List.iter walkFn
    | DeclInterface i ->
        for m in i.Methods do walkSignature (Set.ofList i.TypeParams) m.Params (Some (span, m.ReturnType)) |> ignore
    | DeclType (TyDeclAlias (_, tps, body)) -> walkTy span false (Set.ofList tps) body
    | DeclType (TyDeclStruct (_, tps, fields, constraints, _)) ->
        for f in fields do
            walkTy span false (Set.ofList tps) f.Type
            f.Default |> Option.iter (walk Set.empty)
        constraints |> List.iter (walk Set.empty)
    | DeclType (TyDeclSum (_, tps, variants)) ->
        for v in variants do v.Data |> Option.iter (walkTy span false (Set.ofList tps))
    | DeclType (TyDeclMutualGroup (ms, constraints)) ->
        for (_, t) in ms do walkTy span false Set.empty t
        constraints |> List.iter (walk Set.empty)
    | DeclImport _ | DeclUnit _ -> ()
    // One name, however often written, is one mistake.
    { Unknown = found |> Seq.distinctBy (snd >> formatTypeError) |> List.ofSeq; NamesFailed = namesFailed }

// Cross-module static value visibility (checkModule's import-seeding
// pre-pass). KNOWN GAP being closed: `let static k = 5` in module M wasn't
// visible to module Main's own static resolution -- `let static x = M.k +
// 1` failed the fold assertion even though M.k is compile-time-known.
// Root cause: StaticEval.resolveStatics is a pure function of a module's
// OWN decls with no seed parameter, so it can't learn what a DIFFERENT
// module folded its statics to -- and even a seed wouldn't help, since
// `M.k` parses as ExprField(ExprVar "M", "k") and StaticEval.evalExpr's
// ExprField arm unconditionally errors on qualified access.
//
// The fix: substitute resolved cross-module static references with their
// literal values in a COPY of the decls handed to resolveStatics, before
// it runs. `M.k` and a bare `k` (selective import) both become e.g.
// `ExprLit (LitInt 3L)`. Only that copy is rewritten; the decls used for
// ordinary type-checking are untouched, so `let v = M.k` still goes
// through the ordinary qualified-value-access path.

/// Substitute references to cross-module static values (keyed in `seed` as
/// "alias.name" for a qualified import, "name" for a selective one) with
/// their literal form. Shadow-aware for local binding forms (let/match/
/// lambda) that could plausibly appear inside a `let static` RHS or a
/// static function body, so a same-named local doesn't get clobbered.
/// Structured after StaticEval.collectFreeNames's case coverage (the set of
/// expression forms StaticEval.evalExpr actually supports; substitution
/// beyond that set is moot since resolveStatics would reject the form
/// regardless).
let rec internal rewriteImportedStaticRefs (seed: Map<string, StaticEval.StaticValue>) (expr: Expr) : Expr =
    if Map.isEmpty seed then expr else
    let go = rewriteImportedStaticRefs seed
    let goWithout (boundNames: string list) (e: Expr) =
        let seed' = boundNames |> List.fold (fun (s: Map<string, StaticEval.StaticValue>) n -> Map.remove n s) seed
        rewriteImportedStaticRefs seed' e
    match expr.Kind with
    | ExprKind.ExprVar name ->
        match Map.tryFind name seed with
        | Some sv -> StaticEval.staticValueToExpr expr.Span sv
        | None -> expr
    | ExprKind.ExprField ({ Kind = ExprKind.ExprVar alias }, field) ->
        match Map.tryFind $"{alias}.{field}" seed with
        | Some sv -> StaticEval.staticValueToExpr expr.Span sv
        | None -> expr
    | ExprKind.ExprField (obj, field) -> inheritSpan expr (ExprField (go obj, field))
    | ExprKind.ExprBinOp (mode, op, l, r) -> inheritSpan expr (ExprBinOp (mode, op, go l, go r))
    | ExprKind.ExprUnaryOp (op, e) -> inheritSpan expr (ExprUnaryOp (op, go e))
    | ExprKind.ExprApp (f, args) -> inheritSpan expr (ExprApp (go f, args |> List.map go))
    | ExprKind.ExprIf (c, t, e) -> inheritSpan expr (ExprIf (go c, go t, go e))
    | ExprKind.ExprTuple es -> inheritSpan expr (ExprTuple (es |> List.map go))
    | ExprKind.ExprArrayLit es -> inheritSpan expr (ExprArrayLit (es |> List.map go))
    | ExprKind.ExprLet (binding, body) ->
        let bound = StaticEval.collectPatternBindings binding.Pattern |> Set.toList
        inheritSpan expr (ExprLet ({ binding with Value = go binding.Value }, goWithout bound body))
    | ExprKind.ExprMatch (scrut, cases) ->
        inheritSpan expr (ExprMatch (go scrut, cases |> List.map (fun c ->
            let bound = StaticEval.collectPatternBindings c.Pattern |> Set.toList
            { c with Guard = c.Guard |> Option.map (goWithout bound); Body = goWithout bound c.Body })))
    | ExprKind.ExprBlock (stmts, finalExpr) ->
        inheritSpan expr (ExprBlock (stmts |> List.map (rewriteImportedStaticRefsStmt seed), finalExpr |> Option.map go))
    | ExprKind.ExprStruct (name, fields, spread) -> inheritSpan expr (ExprStruct (name, fields |> List.map (fun (n, e) -> (n, go e)), spread |> Option.map go))
    | ExprKind.ExprTyped (e, t) -> inheritSpan expr (ExprTyped (go e, t))
    | ExprKind.ExprLambda (parms, whereClause, body) ->
        let bound = parms |> List.map (_.Name)
        inheritSpan expr (ExprLambda (parms, whereClause, goWithout bound body))
    | _ -> expr
and internal rewriteImportedStaticRefsStmt (seed: Map<string, StaticEval.StaticValue>) (stmt: Stmt) : Stmt =
    match stmt with
    | StmtSpanned (inner, span) -> StmtSpanned (rewriteImportedStaticRefsStmt seed inner, span)
    | StmtLet binding -> StmtLet { binding with Value = rewriteImportedStaticRefs seed binding.Value }
    | StmtAssign (lhs, op, rhs) -> StmtAssign (rewriteImportedStaticRefs seed lhs, op, rewriteImportedStaticRefs seed rhs)
    | StmtExpr e -> StmtExpr (rewriteImportedStaticRefs seed e)
    | StmtForIn (n, range, body) ->
        StmtForIn (n, rewriteImportedStaticRefs seed range, body |> List.map (rewriteImportedStaticRefsStmt seed))

/// Rewrite only the two decl shapes StaticEval.resolveStatics actually
/// consults (its Phase 1: `DeclStatic` and `DeclFunction ... IsStatic`) --
/// everything else (including plain `let`s and the DeclImport decls
/// themselves) passes through unchanged. A static function's own parameters
/// are excluded from the substitution seed (they're local, not the
/// cross-module reference).
let internal seedImportedStaticsIntoDecls (seed: Map<string, StaticEval.StaticValue>) (decls: Located<Decl> list) : Located<Decl> list =
    if Map.isEmpty seed then decls else
    decls |> List.map (fun locDecl ->
        match locDecl.Value with
        | DeclStatic binding ->
            { locDecl with Value = DeclStatic { binding with Value = rewriteImportedStaticRefs seed binding.Value } }
        | DeclFunction fd when fd.IsStatic ->
            let paramNames = fd.Params |> List.map (_.Name)
            let seed' = paramNames |> List.fold (fun (s: Map<string, StaticEval.StaticValue>) n -> Map.remove n s) seed
            { locDecl with Value = DeclFunction { fd with Body = rewriteImportedStaticRefs seed' fd.Body } }
        | _ -> locDecl)

/// Collect the StaticValues exported by this module's imports, keyed the
/// same way references to them actually parse: "alias.name" for a
/// qualified/aliased import (`M.k` parses as ExprField(ExprVar "M", "k")),
/// "name" for a selective import (`from M import k` brings in a bare
/// ExprVar "k"). Only modules already present in env.ModuleExports
/// (checked earlier in program order) contribute -- providers and
/// not-yet-checked modules are silently skipped, same as the existing
/// DeclImport handling in checkDecl.
let internal importedStaticSeed (env: TypeEnv) (decls: Located<Decl> list) : Map<string, StaticEval.StaticValue> =
    // Exported static values are normalized for structural consumers. Their
    // checked variable types retain the numeric widths; restore those widths
    // solely for reifying the expressions fed to the next module's evaluator.
    // (and its unit, which is on the type alone)
    let rec atType ty value =
        let bare = atBareType ty value
        match IR.getUnits (env.Shared.Subst.Resolve ty) with
        | Some u -> StaticEval.SVQuantity (bare, u)
        | None -> bare
    and atBareType ty value =
        match IR.stripUnits (env.Shared.Subst.Resolve ty), value with
        | IRTScalar ETInt32, StaticEval.SVInt n -> StaticEval.SVInt32 (int32 n)
        | IRTScalar ETNat32, StaticEval.SVInt n -> StaticEval.SVNat32 (uint32 n)
        | IRTScalar ETNat64, StaticEval.SVInt n -> StaticEval.SVNat64 (uint64 n)
        | IRTScalar ETFloat32, StaticEval.SVFloat f -> StaticEval.SVFloat32 (float32 f)
        | IRTTuple ts, StaticEval.SVTuple vs when ts.Length = vs.Length ->
            StaticEval.SVTuple (List.map2 atType ts vs)
        | ArrayElem at, StaticEval.SVArray vs ->
            let rec cells v =
                match v with
                | StaticEval.SVArray vs -> StaticEval.SVArray (List.map cells vs)
                | v -> atType at.ElemType v
            StaticEval.SVArray (List.map cells vs)
        | _ -> value
    let exportValue (exports: TypeModuleExport) name value =
        match Map.tryFind name exports.Variables with
        | Some v -> atType v.Type value
        | None -> value
    decls
    |> List.fold (fun acc locDecl ->
        match locDecl.Value with
        | DeclImport (qname, style) ->
            let fullName = String.concat "." qname
            match Map.tryFind fullName env.ModuleExports with
            | Some exports ->
                match style with
                | ImportQualified aliasOpt ->
                    let alias = aliasOpt |> Option.defaultValue (List.last qname)
                    exports.StaticValues
                    |> Map.fold (fun acc2 k v -> Map.add $"{alias}.{k}" (exportValue exports k v) acc2) acc
                | ImportSelective names ->
                    names |> List.fold (fun acc2 n ->
                        match Map.tryFind n exports.StaticValues with
                        | Some v -> Map.add n (exportValue exports n v) acc2
                        | None -> acc2) acc
            | None -> acc
        | _ -> acc) Map.empty

/// The static FUNCTIONS this module's imports bring in, under the names their
/// calls parse to (`f`, or `alias.f`), as the seed StaticEval.resolveStaticsWith
/// reads: each with the folded statics of the module that declares it, which are
/// what its body reads (G617) -- never a same-named static of this module. The
/// imports are read in order and the later one binds the name, as in
/// checkImportDecl; a name this module declares itself is its own.
let internal importedStaticFunctions (env: TypeEnv) (decls: Located<Decl> list) : StaticEval.StaticEnv =
    let own =
        decls |> List.map (fun d ->
            match d.Value with
            | DeclLet b | DeclStatic b -> StaticEval.collectPatternBindings b.Pattern
            | DeclFunction f -> Set.singleton f.Name
            | _ -> Set.empty)
        |> Set.unionMany
    let bring (name: string) (found: FunctionDecl option) (seed: StaticEval.StaticEnv) : StaticEval.StaticEnv =
        let def =
            found |> Option.bind (fun fd ->
                match env.Shared.StaticHomes.TryGetValue fd with
                | true, home -> Map.tryFind fd.Name home.Functions |> Option.map (fun def -> (def, home))
                | _ -> None)
        match def with
        | Some (def, home) when not (own.Contains name) ->
            { seed with Functions = Map.add name def seed.Functions; Homes = Map.add name home seed.Homes }
        | _ -> { seed with Functions = Map.remove name seed.Functions; Homes = Map.remove name seed.Homes }
    decls |> List.fold (fun seed d ->
        match d.Value with
        | DeclImport (qname, style) ->
            match Map.tryFind (String.concat "." qname) env.ModuleExports, style with
            | Some exports, ImportQualified aliasOpt ->
                let alias = aliasOpt |> Option.defaultValue (List.last qname)
                exports.StaticFunctions |> Map.fold (fun seed n fd -> bring $"{alias}.{n}" (Some fd) seed) seed
            | Some exports, ImportSelective names ->
                names |> List.fold (fun seed n -> bring n (Map.tryFind n exports.StaticFunctions) seed) seed
            | None, _ -> seed
        | _ -> seed) (StaticEval.emptyStaticEnv ())

/// Post-unification sweep for direct-application RANK disagreements -- the
/// late half of the check whose eager half lives in `dispatchAppOrIndex`'s
/// FuncElem arm (both call `firstArgRankClash`, so the rule exists once).
/// The eager half only compares CLOSED types; an unannotated parameter is
/// not closed at its call site (Blade arithmetic is rank-polymorphic, so
/// `x * s` leaves `x` open and zonking defaults it to a SCALAR). That is how
///
///     function f(x, s: Float) -> Array<Float like IrrepsIdx<S>> = x * s
///     let r = f(xv, 2.0)          // xv : Array<Float64 like Idx<4>>
///
/// passed `blade check` and was refused by g++, which saw `double
/// f(double, double)` handed an `Array<double,1>` -- filling an array return
/// from a scalar body is a real, separately-tested feature, so the CALL
/// SITE is what is wrong. Running on the ZONKED module makes this total:
/// every parameter/argument carries the exact type codegen will emit.
let rec internal collectAppRankErrors (subst: Subst) (expr: TypedExpr) : CompileError list =
    let here =
        match expr.Kind with
        | TExprApp (tFunc, tArgs) ->
            match subst.Resolve tFunc.Type with
            | FuncElem (paramTys, _) ->
                match firstArgRankClash subst paramTys (tArgs |> List.map (_.Type)) with
                | Some (i, pr, ar, pTy, aTy) ->
                    let arg = List.item i tArgs
                    [ { Error = ArgRankMismatch (i + 1, pr, ar,
                                                 ppIRType (subst.Resolve pTy),
                                                 ppIRType (subst.Resolve aTy))
                        Span = arg.Span
                        Context = []
                        Code = None } ]
                | None ->
                // The ABSTRACT-PARAMETER twin, and the reason this sweep has
                // to carry it: a `T^k` parameter is STILL an open variable
                // after zonking -- polymorphic ids are deliberately preserved
                // for IR-phase monomorphization -- so the rank clash above
                // cannot see these, and neither could the eager seam when the
                // arguments were not yet determined there. What IS determined
                // by now is every ARGUMENT type, which is all this predicate
                // reads. See firstAbstractVarConflict.
                match firstAbstractVarConflict subst paramTys (tArgs |> List.map (_.Type)) with
                | Some (firstPos, conflictPos, firstTy, conflictTy) ->
                    let arg = List.item conflictPos tArgs
                    let calleeDesc =
                        match tFunc.Kind with
                        | TExprVar (name, _, _) -> $"'{name}'"
                        | _ -> "this function"
                    [ { Error = GenericVarErr (abstractVarConflictMessage subst calleeDesc
                                                                  firstPos conflictPos firstTy conflictTy)
                        Span = arg.Span
                        Context = []
                        Code = None } ]
                | None -> []
            | _ -> []
        | _ -> []
    here @ (typedExprChildren expr |> List.collect (collectAppRankErrors subst))

/// The safety half of P5's open function-signature door, and it is NOT
/// speculative: both refusals below were MEASURED to pass silently before this
/// sweep existed.
///
/// Two mistakes, one site, because both are the same seam -- direct application
/// does NOT unify plain-call arguments, so nothing on the eager path ever
/// compares an argument's index record against its parameter's.
///
///  1. LAUNDERING. A tree-slotted argument reaching a parameter that declares no
///     tree slot -- an abstract `T^r`, or a plain `Array<T like I>` of matching
///     rank. The callee would read the pool as an ordinary rank-1 array, which
///     is true of the STORAGE and false of the TYPE: it could then return it,
///     alias it, or hand it to a loop former, and the tree identity is gone in
///     one step. Measured: `function h(x: T^1)` applied to a tree binding
///     compiled and ran.
///
///  2. SILENT MISADDRESSING. Both sides tree-slotted, different shapes. This is
///     the one the phase plan flagged as its top risk and it landed exactly
///     there: `f(A)` with a `[5,0,0,0,0,0]` argument and a `[2,2,0,0,3,0,0,0]`
///     parameter compiled, ran, and returned a value -- the callee folded the
///     path (1,2) against the PARAMETER's degree sequence and read offset 4 of
///     an array that has no such path. Equal cardinality is what let it through,
///     which is precisely the coincidence tree identity exists to reject.
///     `Unify`'s TreeTag arm already decides this correctly; it simply is never
///     asked on this path.
///
/// Runs on the ZONKED module for `collectAppRankErrors`' reason: an abstract
/// parameter is not closed at its call site, so the eager half in
/// `dispatchAppOrIndex`'s FuncElem arm cannot see it (`firstArgTypeClash`'s
/// `concreteClassOf` declines on arrays by design). A MATCHING concrete tree
/// parameter is fine and is the whole point of opening the door.
let rec internal collectAppTreeErrors (subst: Subst) (expr: TypedExpr) : CompileError list =
    // The tree slot of a type, as (rendered class, degree sequence). Both are
    // needed: the rendering names the class in the message, the sequence is the
    // identity.
    let treeOf (t: IRType) : (string * string option * int list) option =
        match subst.Resolve t with
        | ArrayElem at ->
            at.IndexTypes
            |> List.tryPick (fun ix ->
                if ix.IxKind <> IxKTree then None
                else
                    match ix, ix.Tag with
                    | TreeIdxLike rendered, Some (TreeTag (nameOpt, degrees)) -> Some (rendered, nameOpt, degrees)
                    | TreeIdxLike rendered, _ -> Some (rendered, None, [])
                    | _ -> None)
        | _ -> None
    // EXACTLY `Unify.indexPairIncompatible`'s TreeTag predicate, restated here
    // rather than approximated: identity is the degree SEQUENCE plus the
    // optional nominative alias, so two NAMED aliases of the same shape differ
    // while anon-vs-named stays compatible. Keeping the two rules in step is the
    // point of this sweep -- it exists only because direct application never
    // asks unify, not because it wants a different answer.
    let treeIdentityDiffers (n1, d1) (n2, d2) =
        d1 <> d2 || (match n1, n2 with
                     | Some a, Some b -> a <> b
                     | _ -> false)
    let here =
        match expr.Kind with
        | TExprApp (tFunc, tArgs) ->
            (match subst.Resolve tFunc.Type with
             | FuncElem (paramTys, _) ->
                 let n = min paramTys.Length tArgs.Length
                 List.zip (paramTys |> List.truncate n) (tArgs |> List.truncate n)
                 |> List.indexed
                 |> List.choose (fun (i, (pTy, arg)) ->
                     let mk detail =
                         Some { Error = TreeIdxUnsupported (detail |> fst, detail |> snd)
                                Span = arg.Span; Context = []; Code = None }
                     match treeOf arg.Type, treeOf pTy with
                     | Some (rendered, _, _), None ->
                         mk (rendered,
                             $"argument {i + 1}, whose parameter declares no tree slot -- an abstract or \
plain-array parameter would read the pool as an ordinary dense array and could then return, alias or \
iterate it with the tree identity gone. Declare the parameter over the same tree type, or pass \
leaves(T) and declare the parameter over LeafIdx")
                     | Some (aRend, aName, aDeg), Some (pRend, pName, pDeg)
                            when treeIdentityDiffers (aName, aDeg) (pName, pDeg) ->
                         mk (aRend,
                             $"argument {i + 1}, whose parameter declares the DIFFERENT tree type {pRend} -- \
a tree's identity is its degree sequence plus its nominative alias, and neither an equal leaf count nor \
an equal shape under another name makes two tree spaces interchangeable. The callee would fold its paths \
against its OWN type and read cells this argument does not have at those offsets")
                     | _ -> None)
             | _ -> [])
        | _ -> []
    here @ (typedExprChildren expr |> List.collect (collectAppTreeErrors subst))

/// Post-check sweep for MISPLACED provider writes.
///
/// `alias.write("path", A)` is a module-level DECLARATION form, not an
/// expression: `Lowering`'s decl loop intercepts the whole `let _ = c.write(..)`
/// binding into `IRModule.ProviderWrites` (a spec keyed by the binding's IRId)
/// and `genProviderWriteBinding` emits the flatten + the provider's writer for
/// it. Nothing intercepts a write written anywhere ELSE -- inside a block,
/// a function or lambda body, a loop body, an if/match branch -- so it used to
/// lower as an ordinary method call on the alias value and reach g++ as
/// `c.write(std::string("out.csv"), __v5)`, which fails with `'c' was not
/// declared in this scope`. Refuse it here instead, where the write's own span
/// is still in hand.
///
/// `nested` is false only for the top node of a module-level `let` RHS -- the
/// one position the decl loop actually intercepts. Every descent sets it, so
/// the rule needs no per-construct bookkeeping: anything that is not literally
/// that node is refused, `let static` included (the intercept arm matches
/// `TDeclLet` alone).
let rec internal collectMisplacedProviderWrites (subst: Subst) (nested: bool) (expr: TypedExpr) : CompileError list =
    let here =
        match expr.Kind with
        | TExprApp ({ Kind = TExprField (recv, "write", _) }, _) when nested ->
            (match recv.Kind, subst.Resolve recv.Type with
             | TExprVar (alias, _, _), IRTNamed pn when (Blade.ProviderRegistry.tryFind pn).IsSome ->
                 [ { Error = ProviderWriteModuleScope alias
                     Span = expr.Span
                     Context = []
                     Code = None } ]
             | _ -> [])
        | _ -> []
    here @ (typedExprChildren expr |> List.collect (collectMisplacedProviderWrites subst true))

/// Declaration entry points for the sweep above, tagged with whether the
/// expression sits in the one blessed position (a plain `let`'s RHS).
let internal declWriteRoots (decl: TypedDecl) : (bool * TypedExpr) list =
    let ofFunc (f: TypedFunctionDecl) = [(true, f.Body)]
    match decl with
    | TDeclLet b -> [(false, b.Value)]
    | TDeclStatic b -> [(true, b.Value)]
    | TDeclFunction f -> ofFunc f
    | TDeclImpl impl -> impl.Methods |> List.collect ofFunc
    | TDeclType _ | TDeclInterface _ | TDeclUnit _ | TDeclImport _ -> []

/// Post-check sweep for GROUP-KEYS ESCAPES (BL3017).
///
/// A `group_keys` result is NAME-KEYED, not a value. `genGroupKeysBinding`
/// (CodeGen.fs) puts the entire CSR structure into C++ locals suffixed off the
/// BINDING name -- `<name>__ngroups`, `<name>__offsets`, `<name>__perm` -- and
/// gives the binding itself a `void*` sentinel; `genGroupByBinding` recovers
/// the state by re-deriving those suffixed symbols from whatever cpp name the
/// grouping EXPRESSION resolves to. So the two ops are joined by a NAME, and
/// every indirection breaks the joint silently: `let gk2 = gk` emitted
/// `gk2__offsets`, a tuple round-trip emitted the same, and an untyped
/// function parameter zonked to a scalar and emitted `double g` alongside
/// `g__offsets`. All three died in g++, not in Blade.
///
/// The invariant is already ASSUMED elsewhere -- `sameGroupKeysBinding` in
/// inferMethodFor decides grouped co-iteration by comparing gk operands'
/// binding NAMES, which is only meaningful if a gk always IS its binding name.
/// This sweep is what makes it enforced.
///
/// `pos` is `None` in the two blessed positions (the direct RHS of a `let`
/// binding the call, and `group_by`'s grouping slot when it holds a plain
/// variable) and `Some phrase` everywhere else, where `phrase` completes
/// "... cannot be used <phrase>". Running on the ZONKED module makes this
/// total: IRTGroupKeys is minted only by `inferGroupKeys` and survives
/// zonking intact, so a resolved IRTGroupKeys anywhere else IS the escape.
/// A node that fires does not descend -- a gk-typed block or function body is
/// one mistake, not one per enclosing layer.
///
/// THE blessing for a `let` RHS, shared by the block walk and the declaration
/// roots so module-level and function-local `let`s cannot drift apart. Blessed
/// only when the RHS IS the call and the pattern is a bare name: `let gk2 = gk`
/// is an alias, and the alias is exactly the bug.
let internal groupKeysLetRhs (b: TypedBinding) : string option * TypedExpr =
    match b.Value.Kind with
    // `segments(A)` is a grouping on the same name-keyed terms as group_keys
    // (docs/plans/structural/07 §3.2): its locals are suffixed off the binding.
    | TExprGroupKeys _ | TExprSegments _ | TExprSegmentsGrid _ when List.isEmpty b.SubBindings -> (None, b.Value)
    | _ -> (Some "as another binding's value", b.Value)

let rec internal collectGroupKeysEscapes (subst: Subst) (pos: string option) (expr: TypedExpr) : CompileError list =
    let isGk (e: TypedExpr) = (subst.Resolve e.Type).IsIRTGroupKeys
    let describe (e: TypedExpr) =
        match e.Kind with
        | TExprGroupKeys _ -> "a `group_keys(...)` call"
        | TExprSegments (_, _, Some _) -> "a `files(...)` call"
        | TExprSegments _ | TExprSegmentsGrid _ -> "a `segments(...)` call"
        | TExprVar (n, _, _) -> $"the group_keys binding '{n}'"
        | _ -> "a group_keys result"
    // A block is TRANSPARENT here: its type is its final expression's, and its
    // span covers the whole body, so firing on the block would point the
    // caret at the innocent first statement. Descend and let the final
    // expression carry the enclosing position instead.
    let isBlock = expr.Kind.IsTExprBlock
    match pos with
    | Some phrase when isGk expr && not isBlock ->
        [ { Error = GroupKeysEscapes (describe expr, phrase); Span = expr.Span; Context = []; Code = None } ]
    | _ ->
    let elsewhere = "in this position"
    let kids : (string option * TypedExpr) list =
        match expr.Kind with
        | TExprGroupBy (values, gk) ->
            // The grouping slot takes the BINDING NAME only -- an inline
            // `group_by(v, group_keys(k))` has no locals to suffix off.
            let gkPos =
                match gk.Kind with
                | TExprVar _ -> None
                | _ -> Some "inline as `group_by`'s grouping argument"
            [ (Some elsewhere, values); (gkPos, gk) ]
        // The grouping ACCESSORS are blessed slots too, on the same terms as
        // group_by's: they read the CSR tables through the binding name, so a
        // bare name is fine and anything else has no locals to suffix off.
        // Without these arms the default below would fire BL3017 on the very
        // spellings these accessors exist to provide.
        | TExprGroupBucket gk ->
            let gkPos =
                match gk.Kind with
                | TExprVar _ -> None
                | _ -> Some "inline as `group_bucket`'s argument"
            [ (gkPos, gk) ]
        // `extents` is only a grouping accessor when its operand IS a grouping;
        // over an array it is the ordinary extent query, which must keep
        // descending normally.
        | TExprExtents a when isGk a ->
            let gkPos =
                match a.Kind with
                | TExprVar _ -> None
                | _ -> Some "inline as `extents`' argument"
            [ (gkPos, a) ]
        | TExprTuple es -> es |> List.map (fun e -> (Some "as a tuple element", e))
        | TExprArrayLit (elems, _) -> elems |> List.map (fun e -> (Some "as an array element", e))
        | TExprStruct (_, fields) -> fields |> List.map (fun (_, e) -> (Some "as a struct field", e))
        | TExprApp (f, args) ->
            (Some elsewhere, f) :: (args |> List.map (fun a -> (Some "as a function argument", a)))
        | TExprBlock (stmts, final) ->
            let rec ofStmt (s: TypedStmt) : (string option * TypedExpr) list =
                match s with
                | TStmtLet b -> [groupKeysLetRhs b]
                | TStmtAssign (l, r) -> [(Some elsewhere, l); (Some elsewhere, r)]
                | TStmtExpr e -> [(Some elsewhere, e)]
                | TStmtForIn (_, _, lo, hi, body) ->
                    (Some elsewhere, lo) :: (Some elsewhere, hi) :: (body |> List.collect ofStmt)
            // The final expression inherits the block's own position, so a
            // gk returned out of a function body reads "as a function's
            // return value" rather than the generic block phrasing.
            let finalPos = pos |> Option.defaultValue "as a block's result value"
            (stmts |> List.collect ofStmt)
            @ (final |> Option.toList |> List.map (fun e -> (Some finalPos, e)))
        | _ -> typedExprChildren expr |> List.map (fun e -> (Some elsewhere, e))
    kids |> List.collect (fun (p, e) -> collectGroupKeysEscapes subst p e)

/// Declaration entry points for the sweep above. Same blessing as the block
/// case: a module-level `let` may hold the call itself and nothing else, and a
/// function body is a returning position (BL7001's "no rule for IRGroupKeys in
/// expression position" was the old, misleadingly backend-flavoured verdict).
let internal declGroupKeysRoots (decl: TypedDecl) : (string option * TypedExpr) list =
    let ofFunc (f: TypedFunctionDecl) = [(Some "as a function's return value", f.Body)]
    match decl with
    | TDeclLet b | TDeclStatic b -> [groupKeysLetRhs b]
    | TDeclFunction f -> ofFunc f
    | TDeclImpl impl -> impl.Methods |> List.collect ofFunc
    | TDeclType _ | TDeclInterface _ | TDeclUnit _ | TDeclImport _ -> []

/// Post-check sweep for a `group_by` whose second argument is NOT a grouping
/// (gap G573): `group_by(xs, ks)` over the key ARRAY typed like the grouped
/// form and died in g++ on `ks__offsets` (the interpreter: "grouping operand is
/// not a group_keys value"). Judged on the zonked tree, where a parameter's
/// type is as decided as it will ever be: a callable's own parameter is never a
/// grouping (one cannot be passed, BL3017), so an open type is refused as well.
let rec internal collectNonGroupings (subst: Subst) (expr: TypedExpr) : CompileError list =
    let here =
        match expr.Kind with
        | TExprGroupBy (_, gk) when not (subst.Resolve gk.Type).IsIRTGroupKeys ->
            let name = match gk.Kind with TExprVar (n, _, _) -> Some n | _ -> None
            [ { Error = GroupByNotGrouping name; Span = gk.Span; Context = []; Code = None } ]
        | _ -> []
    here @ (typedExprChildren expr |> List.collect (collectNonGroupings subst))

/// Does `ty` carry a GROUPED shape (deep review R7)? A group_by result -- and
/// a per-group map of one -- is an array whose slots hold the group axis
/// (IxKGroupOuter) and the ragged member axis (IxKGroupMember); one of its
/// rows holds the member axis alone. `rowsToo` = a member axis alone counts.
/// A per-group FOLD (`reduce(g, (+))`) keeps only the group axis: an
/// ordinary array, never matched. Through tuples and nested element types.
let internal carriesGroupedShape (subst: Subst) (rowsToo: bool) (ty: IRType) : bool =
    let rec go (fuel: int) (t: IRType) =
        fuel > 0 &&
        match subst.Resolve t with
        | Tagged inner | IRTComputation inner -> go (fuel - 1) inner
        | ArrayElem at ->
            let has k = at.IndexTypes |> List.exists (fun ix -> ix.IxKind = k)
            (has IxKGroupMember && (rowsToo || has IxKGroupOuter)) || go (fuel - 1) at.ElemType
        | IRTTuple ts -> ts |> List.exists (go (fuel - 1))
        | _ -> false
    go 64 ty

/// POST-ZONK SWEEP FOR GROUPED VALUES LEAVING THEIR GROUPED TYPE (BL3017, R7).
///
/// A grouped value's row lengths live in its grouping's side state -- the
/// `<gk>__ngroups` / `__offsets` / `__perm` locals of the scope that bound
/// the `group_keys` (or `segments`) -- and its C++ form is a table of row
/// pointers into that pool, so it exists only under its grouped type. Every
/// position that converts it to another type passed `check` and broke in
/// C++:
///   * a FUNCTION's return value -- whole, a per-group map of one, one of
///     its rows, or a tuple / branch holding either (BL9002 `Array<double*,1>`
///     -> `Array<double,2>`), whichever scope bound the grouping;
///   * a LAMBDA's return value, unless the lambda is a per-group ROW KERNEL:
///     one whose parameter is itself a member row (`method_for(g) <@>
///     lambda(r) -> r - mean(r)` returns a row by design, G90). A lambda of
///     anything else returning a row (`lambda(i) -> g(i)`, called or
///     returned) or a whole grouped array died the same way;
///   * an ASSIGNMENT to a plainly typed binding (and a binding ANNOTATED with
///     a plain array type, `let h: Float64^2 = g`, refused at the ascription
///     seam in TypeCheckInfer): the grouped slots were erased, so every later
///     use read the row-pointer table as a dense array (a wrong BL8003, or
///     BL9002);
///   * a STRUCT FIELD (`Box { data = g }`): a field's declared type is never
///     grouped, and the aggregate initialization left the extents null.
/// Passing a grouped value INTO a function is the back end's existing BL7004.
/// The error points at the value that leaves its type.
let internal collectGroupedReturnEscapes (subst: Subst) (decl: TypedDecl) : CompileError list =
    let errs = ResizeArray<CompileError>()
    let grouped (t: IRType) = carriesGroupedShape subst true t
    let rec resultExpr (e: TypedExpr) =
        match e.Kind with
        | TExprBlock (_, Some final) -> resultExpr final
        | _ -> e
    let refuse (what: string) (body: TypedExpr) =
        let at = resultExpr body
        errs.Add { Error = GroupedValueEscapes what; Span = at.Span; Context = []; Code = None }
    // (A plainly ANNOTATED binding is refused at the ascription seam itself,
    // TypeCheckInfer's annotated-let check: the annotation replaces the value's
    // type there, so no zonked type here still shows the grouped slots.)
    let assignment (l: TypedExpr) (r: TypedExpr) =
        if grouped r.Type && not (grouped l.Type) then refuse "the assigned value" r
    let rec walk (e: TypedExpr) =
        match e.Kind with
        | TExprLambda li when grouped li.Body.Type && not (li.Params |> List.exists (fun p -> grouped p.Type)) ->
            refuse "the return value of a lambda that is not a per-group row kernel" li.Body
        | TExprStruct (_, fields) ->
            for (fname, fe) in fields do
                if grouped fe.Type then refuse $"the struct field '{fname}'" fe
        | TExprAssign (l, r) -> assignment l r
        | TExprBlock (stmts, _) ->
            let rec ofStmt (s: TypedStmt) =
                match s with
                | TStmtAssign (l, r) -> assignment l r
                | TStmtForIn (_, _, _, _, body) -> List.iter ofStmt body
                | _ -> ()
            List.iter ofStmt stmts
        | _ -> ()
        for c in typedExprChildren e do walk c
    let ofFunc (f: TypedFunctionDecl) =
        if grouped f.Body.Type then
            refuse $"the return value of function '{f.SourceName}'" f.Body
        walk f.Body
    match decl with
    | TDeclLet b | TDeclStatic b -> walk b.Value
    | TDeclFunction f -> ofFunc f
    | TDeclImpl impl -> impl.Methods |> List.iter ofFunc
    | TDeclType _ | TDeclInterface _ | TDeclUnit _ | TDeclImport _ -> ()
    errs |> Seq.distinctBy (_.Span) |> List.ofSeq

/// POST-ZONK SWEEP FOR ESCAPING SHARED-STATE CLOSURES (BL4005).
///
/// A closure VALUE copies what it captures (CodeGenExprSupport, "CLOSURE
/// VALUES CAPTURE BY VALUE"), which is what lets `function mk(i) = lambda(j)
/// -> i * 10 + j` outlive `mk`. The one capture it cannot copy is a binding
/// that is REASSIGNED (`n = n + k`, by the closure or by its scope): the
/// closure and the scope share that one variable -- the interpreter's shared
/// cell, the compiled lane's `[&]` -- and a copy would silently split it in
/// two. So such a closure lives exactly as long as the scope defining the
/// variable, and this sweep refuses every use that could let it outlive that
/// scope: returned (from a function or a block), placed in a tuple, array or
/// struct, passed to a function whose result could carry it back, assigned,
/// or captured in turn by a closure that escapes.
///
/// What stays legal is everything that runs the closure where it is defined:
/// calling it, using it as a kernel (a combinator's result is an array or a
/// scalar, which cannot carry a function), and naming it with a `let` that is
/// itself only used that way. Positions are judged by TYPE: a node whose type
/// cannot carry a function value (a scalar, an array of scalars, a tuple of
/// those) cannot carry the closure out, so everything beneath it is blessed;
/// any other node passes its position down.
///
/// "Reassigned" is the same predicate codegen keys `[&]` on
/// (computeReboundVarIds): an assignment whose target bottoms out in the
/// binding, except a store into an ARRAY element (a copied wrapper shares the
/// cells, so it is still copyable). Only bindings LOCAL to the root are judged:
/// a module-level binding lives as long as the program.
let internal collectMutCaptureEscapes (subst: Subst) (rootPos: string option) (root: TypedExpr) : CompileError list =
    // A type that may hold a function value somewhere inside it. Unknown and
    // nominal shapes (structs, loop objects, computations) answer yes.
    let rec carriesFn (t: IRType) =
        match IR.stripUnits (subst.Resolve t) with
        | IRTScalar _ | IRTUnit | IRTIdxTagged _ -> false
        | ArrayElem at ->
            // (an array whose element is an open type variable, a `T^1` row: a closure's own type is a function type,
            // which would have bound the variable had one been put there)
            (match subst.Resolve at.ElemType with
             | IRTInfer _ -> false
             | elem -> carriesFn elem)
        | IRTTuple ts -> ts |> List.exists carriesFn
        | _ -> true
    // Every expression and statement-carried expression, depth first.
    let rec allExprs (e: TypedExpr) : TypedExpr seq =
        seq { yield e
              for c in typedExprChildren e do yield! allExprs c }
    let all = allExprs root |> Seq.toList
    let blockStmts =
        all |> List.collect (fun e ->
            match e.Kind with
            | TExprBlock (stmts, _) ->
                let rec flat (s: TypedStmt) =
                    match s with
                    | TStmtForIn (_, _, _, _, body) -> s :: (body |> List.collect flat)
                    | _ -> [s]
                stmts |> List.collect flat
            | _ -> [])
    // Bindings introduced inside the root.
    let locals =
        let fromExprs =
            all |> List.collect (fun e ->
                match e.Kind with
                | TExprLet (_, id, _, _) -> [id]
                | TExprLambda li -> li.Params |> List.map (_.VarId)
                | TExprMatch (_, cases) ->
                    cases |> List.collect (fun c -> c.Pattern.Bindings |> List.map (fun (_, id, _) -> id))
                | _ -> [])
        let fromStmts =
            blockStmts |> List.collect (fun s ->
                match s with
                | TStmtLet b -> b.VarId :: (b.SubBindings |> List.map (fun (_, id, _) -> id))
                | TStmtForIn (_, id, _, _, _) -> [id]
                | _ -> [])
        Set.ofList (fromExprs @ fromStmts)
    // Bindings some assignment inside the root REBINDS.
    let rec storeRoot (e: TypedExpr) : IRId option =
        match e.Kind with
        | TExprVar (_, id, _) -> Some id
        | TExprField (b, _, _) | TExprTupleIndex (b, _) -> storeRoot b
        | TExprIndex (b, _, _) | TExprApp (b, _) ->
            (match subst.Resolve b.Type with
             | ArrayElem _ -> None
             | _ -> storeRoot b)
        | _ -> None
    let assignTargets =
        (all |> List.choose (fun e -> match e.Kind with TExprAssign (l, _) -> Some l | _ -> None))
        @ (blockStmts |> List.choose (fun s -> match s with TStmtAssign (l, _) -> Some l | _ -> None))
    let shared =
        assignTargets |> List.choose storeRoot |> Set.ofList |> Set.intersect locals
    if Set.isEmpty shared then [] else
    // Closures that share one of those bindings: a lambda capturing one, or
    // capturing a let-bound closure that does (fixpoint over the let chain).
    // Maps the closure's binding id to the shared variable's name.
    let lets =
        (all |> List.choose (fun e -> match e.Kind with TExprLet (_, id, v, _) -> Some (id, v) | _ -> None))
        @ (blockStmts |> List.choose (fun s ->
               match s with
               | TStmtLet b when List.isEmpty b.SubBindings -> Some (b.VarId, b.Value)
               | _ -> None))
    let sharedNameOf (li: TypedLambdaInfo) (closures: Map<IRId, string>) : string option =
        li.Captures |> List.tryPick (fun c ->
            if Set.contains c.VarId shared then Some c.Name
            else Map.tryFind c.VarId closures)
    let rec viaValue (closures: Map<IRId, string>) (v: TypedExpr) : string option =
        match v.Kind with
        | TExprLambda li -> sharedNameOf li closures
        | TExprVar (_, id, _) -> Map.tryFind id closures
        // `f >> g` is a closure over its operands: it shares whatever they
        // share, and it reads a reassigned function-typed operand by
        // reference too (CodeGenExpr's IRCompose arm).
        | TExprCompose (_, l, r) ->
            [l; r] |> List.tryPick (fun op ->
                match op.Kind with
                | TExprVar (n, id, _) when Set.contains id shared -> Some n
                | _ -> viaValue closures op)
        // A loop object carries its kernel.
        | TExprObjectFor info -> viaValue closures info.Kernel
        | _ -> None
    let rec fix (closures: Map<IRId, string>) =
        let next =
            lets |> List.fold (fun m (id, v) ->
                if Map.containsKey id m then m
                else match viaValue m v with Some n -> Map.add id n m | None -> m) closures
        if next.Count = closures.Count then closures else fix next
    let closures = fix Map.empty
    let describe (e: TypedExpr) =
        match e.Kind with
        | TExprVar (n, _, _) -> $"the closure '{n}'"
        | _ -> "this closure"
    let rec walk (pos: string option) (e: TypedExpr) : CompileError list =
        match pos, viaValue closures e with
        | Some phrase, Some captured ->
            [ { Error = MutCaptureEscapes (describe e, captured, phrase); Span = e.Span; Context = []; Code = None } ]
        | _ ->
        // Below a node that cannot carry a function, nothing can escape.
        let down (phrase: string) (t: IRType) = if carriesFn t then Some phrase else None
        // A `let` may NAME a closure (the closure map tracks the name from
        // then on); any other function-carrying value is judged as escaping
        // into the binding, since the map cannot follow it through a block,
        // a branch or a call.
        let letPos (v: TypedExpr) =
            match v.Kind with
            | TExprLambda _ | TExprVar _ | TExprCompose _ | TExprObjectFor _ -> None
            | _ -> down "as another binding's value" v.Type
        let kids : (string option * TypedExpr) list =
            match e.Kind with
            | TExprApp (f, args) ->
                (None, f) :: (args |> List.map (fun a -> (down "as a function argument" e.Type, a)))
            | TExprLambda li ->
                [ (down "as a closure's result value" li.Body.Type, li.Body) ]
            // Closure-carrying values the map tracks as a whole (viaValue):
            // their operands are judged through the value itself.
            | TExprCompose (_, l, r) -> [ (None, l); (None, r) ]
            | TExprObjectFor info -> [ (None, info.Kernel) ]
            | TExprLet (_, _, v, b) -> [ (letPos v, v); (pos, b) ]
            | TExprIf (c, t, f) -> [ (None, c); (pos, t); (pos, f) ]
            | TExprMatch (s, cases) ->
                (None, s) :: (cases |> List.collect (fun c ->
                    (pos, c.Body) :: (c.Guard |> Option.toList |> List.map (fun g -> (None, g)))))
            | TExprAssign (l, r) -> [ (None, l); (Some "as an assigned value", r) ]
            | TExprTuple es -> es |> List.map (fun x -> (Some "as a tuple element", x))
            | TExprArrayLit (es, _) -> es |> List.map (fun x -> (Some "as an array element", x))
            | TExprStruct (_, fields) -> fields |> List.map (fun (_, x) -> (Some "as a struct field", x))
            | TExprBlock (stmts, final) ->
                let rec ofStmt (s: TypedStmt) : (string option * TypedExpr) list =
                    match s with
                    | TStmtLet b when List.isEmpty b.SubBindings -> [ (letPos b.Value, b.Value) ]
                    | TStmtLet b -> [ (down "as another binding's value" b.Value.Type, b.Value) ]
                    | TStmtAssign (l, r) -> [ (None, l); (Some "as an assigned value", r) ]
                    | TStmtExpr x -> [ (None, x) ]
                    | TStmtForIn (_, _, lo, hi, body) ->
                        (None, lo) :: (None, hi) :: (body |> List.collect ofStmt)
                (stmts |> List.collect ofStmt) @ (final |> Option.toList |> List.map (fun x -> (pos, x)))
            | _ -> typedExprChildren e |> List.map (fun x -> (down "in this position" e.Type, x))
        kids |> List.collect (fun (p, x) -> walk p x)
    walk rootPos root

/// Declaration entry points for the sweep above: a function body (or method)
/// is a returning position. A module-level `let`'s value is NOT: its block is
/// flattened into main()'s own scope (genLetChainBinding), which lives as long
/// as the program, so `let c = { let mut n = 0; lambda(k) -> ... }` shares a
/// variable that never dies. Positions INSIDE it are still judged (a closure
/// in a tuple, an argument, a nested function body).
let internal declMutCaptureRoots (decl: TypedDecl) : (string option * TypedExpr) list =
    let ofFunc (f: TypedFunctionDecl) = [(Some "as a function's return value", f.Body)]
    match decl with
    | TDeclLet b | TDeclStatic b -> [(None, b.Value)]
    | TDeclFunction f -> ofFunc f
    | TDeclImpl impl -> impl.Methods |> List.collect ofFunc
    | TDeclType _ | TDeclInterface _ | TDeclUnit _ | TDeclImport _ -> []

/// POST-ZONK SUBSCRIPT SWEEP -- the late half of the subscript judgment
/// (formalism 3.10), whose eager half is `checkArrayIndexTags`. The eager
/// half sees a kernel parameter or an unannotated function parameter while it
/// is still an open variable; by now every subscript carries the type codegen
/// will emit, so the CLASS rule (no Float / Bool / Complex / String position)
/// and the NOMINAL rule (a tagged slot refuses a differently tagged index)
/// are total here. Its call-site twin: a direct call whose argument was open
/// when the call judgment ran (the eta wrapper `lambda(__k) -> g(__k)` that
/// a named-function kernel over `range<Lon>` becomes) is judged again for
/// the two index rules the judgment would have applied -- a different tag,
/// or a non-integer value, meeting an index parameter.
let rec internal collectSubscriptErrors (env: TypeEnv) (expr: TypedExpr) : CompileError list =
    let subst = env.Shared.Subst
    let mkErr (span: Span) (e: TypeError) : CompileError =
        { Error = e; Span = span; Context = []; Code = None }
    let judgeSubscripts (arr: TypedExpr) (arrTy: IRArrayType) (args: TypedExpr list) =
        let synthetic = isSynthesizedBuffer env arr
        subscriptSlotPairs env arrTy args
        |> List.tryPick (fun (a, ix) ->
            match subscriptClassOrRangeError env synthetic ix a with
            | Some e -> Some (mkErr a.Span e)
            | None ->
                match ix.Tag, IR.stripUnits (subst.Resolve a.Type) with
                | Some tag, IRTIdxTagged (_, IRefNamed argTag)
                    when not (tag.StartsWith "__") && argTag <> tag && not (slotIsEnumIdx env ix) ->
                    Some (mkErr a.Span (IndexTagMismatchNamed (tag, argTag)))
                | _ -> None)
        |> Option.toList
    let here =
        match expr.Kind with
        // The index cast's late half: an operand that was OPEN when
        // `(e : I)` was typed got the checked conversion without being
        // judged (TypeCheckInfer.inferIndexCast); judged now on its final
        // type, by the eager judgment's rules -- an index of a different
        // named type is refused (a position is an integer), and so is a
        // non-integer.
        | TExprBlock ([ TStmtLet tb; TStmtExpr { Kind = TExprConstraintCheck (_, "BL8006", _) } ], Some _)
            when tb.Name.StartsWith indexCastBindingPrefix && env.Shared.Builder.IsCompilerName tb.Name ->
            (match IR.stripUnits (subst.Resolve expr.Type), IR.stripUnits (subst.Resolve tb.Value.Type) with
             | IRTIdxTagged (_, IRefNamed tag), IRTIdxTagged (IRTScalar (ETInt32 | ETInt64), IRefNamed src)
                 when src <> tag && not (src.StartsWith "__") && not (isIndexPositionExpr tb.Value) ->
                 [ mkErr tb.Value.Span (IndexCastForeignTag (tag, src)) ]
             | target, (IRTScalar (ETFloat32 | ETFloat64 | ETBool | ETComplex64 | ETComplex128 | ETString) as actual) ->
                 [ mkErr tb.Value.Span (TypeMismatch (target, actual)) ]
             | _ -> [])
        | TExprIndex (arr, args, _) ->
            (match subst.Resolve arr.Type with
             | ArrayElem at -> judgeSubscripts arr at args
             | _ -> [])
        // A verb of a file provider keeps the form of an application whose head has the type of the array it reads
        // (`nc.stream(view)`, `load_compound`, `read_window`, a masked read's raw half): its arguments are operands,
        // not subscripts. Known by the type of the object, a provider's module, so a new verb needs no entry here.
        | TExprApp ({ Kind = TExprField (provider, _, _) }, _)
            when (match subst.Resolve provider.Type with
                  | IRTNamed name -> (Blade.ProviderRegistry.tryFind name).IsSome
                  | _ -> false) -> []
        | TExprApp (f, args) ->
            (match subst.Resolve f.Type with
             | ArrayElem at -> judgeSubscripts f at args
             | FuncElem (ps, _) ->
                 let fname = match f.Kind with TExprVar (nm, _, _) -> nm | _ -> "this function"
                 let n = min ps.Length args.Length
                 List.zip (List.truncate n ps) (List.truncate n args)
                 |> List.indexed
                 |> List.tryPick (fun (i, (p, a)) ->
                     let pr = IR.stripUnits (subst.Resolve p)
                     let ar = IR.stripUnits (subst.Resolve a.Type)
                     let clash =
                         match pr, ar with
                         | IRTIdxTagged (_, IRefNamed t1), IRTIdxTagged (_, IRefNamed t2) -> t1 <> t2
                         | IRTIdxTagged (IRTScalar (ETInt32 | ETInt64), _),
                           IRTScalar (ETFloat32 | ETFloat64 | ETBool | ETComplex64 | ETComplex128) -> true
                         | _ -> false
                     if clash then
                         Some (mkErr a.Span (ArgTypeMismatch (i + 1, fname, ppIRType pr, ppIRType ar)))
                     else None)
                 |> Option.orElse (
                     // The callee's GENERIC OBLIGATIONS (TypeEnv.GenericObligation),
                     // for a call whose arguments were still open when the call
                     // judgment ran -- the eta wrapper `lambda(__k) -> mean(__k)`
                     // a named-function kernel becomes. The instance is read off
                     // the (now concrete) arguments against the declared
                     // parameters, the way IR monomorphization will read it.
                     match calleeDeclId env f with
                     | Some fid ->
                         (match env.Shared.FuncGenericObligations.TryGetValue fid with
                          | true, obs ->
                              let rec learn (p: IRType) (a: IRType) (acc: Map<int, IRType>) =
                                  match IR.stripUnits (subst.Resolve p), IR.stripUnits (subst.Resolve a) with
                                  | IRTInfer r, at -> if acc.ContainsKey r then acc else Map.add r at acc
                                  | ArrayElem pa, ArrayElem aa -> learn pa.ElemType aa.ElemType acc
                                  | IRTTuple pts, IRTTuple ats when pts.Length = ats.Length ->
                                      List.fold2 (fun m pt at -> learn pt at m) acc pts ats
                                  | IRTIdxTagged (pi, _), IRTIdxTagged (ai, _) -> learn pi ai acc
                                  | _ -> acc
                              let n = min ps.Length args.Length
                              let inst =
                                  List.fold2 (fun m p (a: TypedExpr) -> learn p a.Type m) Map.empty
                                      (List.truncate n ps) (List.truncate n args)
                              judgeGenericObligations env fname obs (fun r ->
                                  Map.tryFind r inst |> Option.bind (concreteElemOf subst))
                              |> Option.map (fun e -> mkErr expr.Span e)
                          | _ -> None)
                     | None -> None)
                 |> Option.toList
             | _ -> [])
        | _ -> []
    here @ (typedExprChildren expr |> List.collect (collectSubscriptErrors env))

/// The first argument of an application whose callee parameter is still an
/// open MONOMORPHIC variable while the argument is a concrete non-numeric value
/// (see collectNumericMixErrors' backstop arm).
let internal defaultedParamArgument (env: TypeEnv) (f: TypedExpr) (args: TypedExpr list) : (TypedExpr * string) option =
    match IR.stripUnits (env.Shared.Subst.Resolve f.Type) with
    | ArrayElem _ -> None
    | FuncElem (ps, _) ->
        let openParam (p: IRType) =
            match IR.stripUnits (env.Shared.Subst.Resolve p) with
            | IRTInfer v -> not (env.Shared.Subst.IsPolymorphicId v) && (env.Shared.Subst.GetLiteralDefault v).IsNone
            | _ -> false
        let what (a: TypedExpr) =
            match IR.stripUnits (env.Shared.Subst.Resolve a.Type) with
            | IRTScalar ETBool -> Some "a Bool"
            | IRTScalar ETString -> Some "a String"
            | IRTIdxTagged _ -> Some "an index value"
            | IRTTuple _ -> Some "a tuple"
            | IRTNamed n ->
                (match lookupTypeDef n env with
                 | Some (TDIStruct _) | Some (TDIVariant _) -> Some $"a {Blade.Types.TypeOrigins.sourceName n} value"
                 | _ -> None)
            | ArrayElem _ -> None
            | FuncElem _ -> Some "a function value"
            | _ -> None
        List.zip (List.truncate args.Length ps) (List.truncate ps.Length args)
        |> List.tryPick (fun (p, a) -> if openParam p then what a |> Option.map (fun w -> (a, w)) else None)
    | _ -> None

/// Does this expression name a function that takes a parameter pack (`xs: Poly<T>`)?
let private namesPackFunction (env: TypeEnv) (e: TypedExpr) : bool =
    match e.Kind, env.Shared.Subst.Resolve e.Type with
    | TExprVar _, FuncElem (ps, _) -> ps |> List.exists (fun p -> (env.Shared.Subst.Resolve p).IsIRTPoly)
    | _ -> false

/// `let g = pk`, never assigned again: another name for the function (IRMono.eliminateAliasesOf).
let internal isPackAlias (env: TypeEnv) (b: TypedBinding) : bool =
    namesPackFunction env b.Value && not b.IsLetMut && not (env.Shared.AssignedNames.Contains b.Name)

/// A FUNCTION WITH A PARAMETER PACK IS NOT A VALUE (gap G947): its arity is each call's to give, and a value of
/// function type has one type (formalism 4.3). Its name is a call's head, or has another name bound to it; in a
/// tuple, an argument, a branch, a `let mut` it named a function no instance of which exists (BL6001).
let rec internal collectPackValueErrors (env: TypeEnv) (expr: TypedExpr) : CompileError list =
    let children = typedExprChildren expr
    let inner =
        match expr.Kind with
        | TExprApp (f, args) when namesPackFunction env f -> args
        | TExprLet (name, _, value, body) when namesPackFunction env value && not (env.Shared.AssignedNames.Contains name) -> [ body ]
        | TExprBlock (stmts, _) ->
            let aliases =
                stmts |> List.choose (function TStmtLet b when isPackAlias env b -> Some b.Value | _ -> None)
            children |> List.filter (fun c -> not (aliases |> List.exists (fun a -> obj.ReferenceEquals (a, c))))
        | _ -> children
    match expr.Kind with
    | TExprVar (name, _, _) when namesPackFunction env expr ->
        [ { Error = NotYetSupportedErr ($"'{name}' takes a parameter pack, so each call gives its number of arguments, and it cannot be held as a value, "
                                        + $"which has one type. Write a lambda that calls it with the arguments wanted (`lambda(x) -> {name}(x)`), or call '{name}' by name.")
            Span = expr.Span; Context = []; Code = None } ]
    | _ -> inner |> List.collect (collectPackValueErrors env)

/// `abs`, `real` or `imag` of a complex value (or array) used at a width that is not its component's: the message.
let private projectionWidthClash (env: TypeEnv) (op: UnaryOp) (operand: TypedExpr) (result: IRType) : string option =
    let elem (t: IRType) =
        let scalar (u: IRType) = match IR.stripUnits (env.Shared.Subst.Resolve u) with IRTScalar et -> Some et | _ -> None
        match IR.stripUnits (env.Shared.Subst.Resolve t) with
        | ArrayElem a -> scalar a.ElemType
        | u -> scalar u
    match projectionKind op, elem operand.Type, elem result with
    | Some ((RealCounterpart | ComplexPart) as kind), Some ((ETComplex64 | ETComplex128) as src), Some used
            when derivedElem kind src <> used ->
        let name = match op with OpMath n -> n | OpImag -> "imag" | _ -> "real"
        let srcS, partS, usedS = ppIRType (IRTScalar src), ppIRType (IRTScalar (derivedElem kind src)), ppIRType (IRTScalar used)
        Some ($"implicit numeric conversion: {name}() of a {srcS} is a {partS}, and it is used here as a {usedS}: Blade converts "
              + $"nothing implicitly. Write {usedS}({name}(z)), or give what it meets the width {partS}.")
    | _ -> None

/// THE MIXING RULE's post-zonk half (formalism 2.4): every arithmetic
/// operator and comparison whose operands' elements are now known is judged
/// by `numericMixOffender` -- the operators whose operand was an open
/// variable when inferBinOp met them (a lambda kernel's parameter outside
/// the apply seam, a let-bound lambda) included. One error per expression
/// tree: the innermost offender is the root cause.
///
/// A parameter that a call THROUGH a value gave a number and nothing decided (`let t = (lambda(x) -> x / 2, 1)`,
/// `t[0](3.0)`; SharedTables.NumericMetOpenParams) is compiled at its default, Float64: a literal of the other class
/// beside it is that conversion too (gap G925).
let rec internal collectNumericMixErrors (env: TypeEnv) (expr: TypedExpr) : CompileError list =
    let atDefault (o: TypedExpr) =
        match IR.stripUnits (env.Shared.Subst.Resolve o.Type) with
        | IRTInfer v when env.Shared.NumericMetOpenParams.Count > 0
                          && not (env.Shared.Subst.IsPolymorphicId v) && (env.Shared.Subst.GetLiteralDefault v).IsNone
                          && env.Shared.NumericMetOpenParams.Keys |> Seq.exists (fun k ->
                              match IR.stripUnits (env.Shared.Subst.Resolve (IRTInfer k)) with
                              | IRTInfer r -> r = v
                              | _ -> false) ->
            { o with Type = IRTScalar ETFloat64 }
        | _ -> o
    let here =
        let at (o: TypedExpr) = if o.Span.StartLine > 0 then o.Span else expr.Span
        // A float literal that took an open value's type (joinLiteralToOpen).
        let joined =
            match expr.Kind with
            | TExprIf (_, a, b) -> [ a; b ]
            | TExprMatch (_, cases) -> cases |> List.map _.Body
            | TExprArrayLit (cells, _) -> cells
            // (the identity the compiler seeds an unseeded fold with is no literal of the program)
            | TExprReduce (_, _, Some seed) when not (isUnseededSeed seed) -> [ seed ]
            | _ -> []
            |> List.tryPick (fun p ->
                let p = match p.Kind with TExprBlock (_, Some final) -> final | _ -> p
                joinedLiteralClash env p |> Option.map (fun e -> { Error = e; Span = at p; Context = []; Code = None }))
        if joined.IsSome then Option.toList joined else
        match expr.Kind with
        // The numbers-only rule's post-zonk half (formalism 2.4): an operand
        // that was open when the operator was typed (a kernel parameter, a
        // let-bound lambda's) is judged now.
        | TExprBinOp ((Elementwise | Outer), op, l, r) when (judgeNonNumericOperand env op l r).IsSome ->
            let (leftOff, msg) = (judgeNonNumericOperand env op l r).Value
            [ { Error = TypeMismatchErr msg; Span = at (if leftOff then l else r); Context = []; Code = None } ]
        // An operator SECTION applied to values (`(+)(true, false)`, or a
        // `let add = (+)` applied): judged on the ARGUMENTS, as the operator
        // written between them would be.
        | TExprApp (f, [ a; b ]) when
                (match (resolveTypedExprDeep env f).Kind with
                 | TExprSection op -> (judgeNonNumericOperand env op a b).IsSome
                 | _ -> false) ->
            (match (resolveTypedExprDeep env f).Kind with
             | TExprSection op ->
                 let (leftOff, msg) = (judgeNonNumericOperand env op a b).Value
                 [ { Error = TypeMismatchErr msg; Span = at (if leftOff then a else b); Context = []; Code = None } ]
             | _ -> [])
        // A numeric cast whose operand was open when it was typed (a kernel
        // parameter) and is a text label: BL3019 at the operand. IRValidate's
        // cast sweep, behind it, knows no location.
        | TExprUnaryOp (OpCast name, x) when (textLabelCastRefusal env name x.Type).IsSome ->
            [ { Error = (textLabelCastRefusal env name x.Type).Value; Span = at x; Context = []; Code = None } ]
        // A math intrinsic whose operand was open when it was typed (a kernel
        // parameter): BL3007, as `sin(true)` is.
        | TExprUnaryOp (OpMath name, x) when (nonNumericOperandOf env x.Type).IsSome ->
            [ { Error = IntrinsicNeedsNumeric name; Span = at x; Context = []; Code = None } ]
        | TExprBinOp (_, OpMath2 name, l, r)
                when (nonNumericOperandOf env l.Type).IsSome || (nonNumericOperandOf env r.Type).IsSome ->
            [ { Error = IntrinsicNeedsNumeric name
                Span = at (if (nonNumericOperandOf env l.Type).IsSome then l else r); Context = []; Code = None } ]
        // prodsum over a row whose element was open when it was typed.
        | TExprProdSum args when args |> List.exists (fun a -> (nonNumericOperandOf env a.Type).IsSome) ->
            let a = args |> List.find (fun a -> (nonNumericOperandOf env a.Type).IsSome)
            let n = (nonNumericOperandOf env a.Type).Value
            [ { Error = TypeMismatchErr ($"arithmetic is defined on numbers only: prodsum() multiplies and adds the cells "
                                         + $"of its operands, and this operand is an array of {n.NWhat.Substring(n.NWhat.IndexOf ' ' + 1)} cells, "
                                         + "which are not numbers -- Blade converts nothing implicitly.")
                Span = at a; Context = []; Code = None } ]
        // THE BACKSTOP for an argument the call judgment could not bind because
        // it was still open there (a kernel parameter typed after its body, R10):
        // a callee parameter STILL open here falls to zonk's default numeric
        // type, so a non-numeric argument -- a Bool, a String, an index value, a
        // struct, a tuple, a function -- would be converted (or reach g++).
        // Refused at the argument, naming the fix. Judged on the UNZONKED types:
        // the parameter is still a variable, never mistaken for a numeric demand.
        | TExprApp (f, args) when (defaultedParamArgument env f args).IsSome ->
            let (a, what) = (defaultedParamArgument env f args).Value
            [ { Error = TypeMismatchErr (
                          $"this argument is {what}, and the called function's parameter is left open by its body: it "
                          + "would be compiled at a default numeric type and the argument converted, and Blade converts "
                          + "nothing implicitly. Annotate the parameter with the argument's type -- or, for a Bool meant as "
                          + "a number, convert it explicitly with a numeric cast (`Int64(b)`).")
                Span = at a; Context = []; Code = None } ]
        // A projection of a complex value that was open when it was typed: the body fixed its width (`real(c) * w`
        // beside a Float64 `w`) and the operand turned out to have the other one.
        | TExprUnaryOp (op, x) when (projectionWidthClash env op x expr.Type).IsSome ->
            [ { Error = ImplicitNumericMix (projectionWidthClash env op x expr.Type).Value; Span = at expr; Context = []; Code = None } ]
        | TExprUnaryOp (OpNot, x) when (judgeNonBoolNot env x).IsSome ->
            [ { Error = TypeMismatchErr (judgeNonBoolNot env x).Value; Span = at x; Context = []; Code = None } ]
        // `!` was typed ONE Bool over an operand that was still open (a lambda's
        // undeclared parameter), and the operand turned out an array: the
        // elementwise form (inferUnaryOp) was not chosen, so it is refused here
        // rather than answered with one value (gap G768).
        | TExprUnaryOp (OpNot, x) when
                (match IR.stripUnits (env.Shared.Subst.Resolve expr.Type), IR.stripUnits (env.Shared.Subst.Resolve x.Type) with
                 | IRTScalar ETBool, ArrayElem _ -> true
                 | _ -> false) ->
            [ { Error = TypeMismatchErr ("`!` meets an array here, and its operand was read as one Bool because the parameter it comes "
                                         + "from has no declared type -- declare the parameter an array (`m: Array<Bool like I>`), and `!` "
                                         + "negates each cell.")
                Span = at x; Context = []; Code = None } ]
        | TExprUnaryOp (OpNeg, x) | TExprArrayNegate x when (judgeNonNumericNegation env x).IsSome ->
            [ { Error = TypeMismatchErr (judgeNonNumericNegation env x).Value; Span = at x; Context = []; Code = None } ]
        | TExprBinOp ((Elementwise | Outer), op, l, r) ->
            (match judgeNumericMix env op (atDefault l) (atDefault r) with
             | Some (leftOff, msg) ->
                 let o = if leftOff then l else r
                 [ { Error = ImplicitNumericMix msg
                     Span = (if o.Span.StartLine > 0 then o.Span else expr.Span)
                     Context = []; Code = None } ]
             | None -> [])
        | _ -> []
    match typedExprChildren expr |> List.collect (collectNumericMixErrors env) with
    | [] -> here
    | inner -> List.truncate 1 inner

/// G290 (floor round): a field read `r.n` or a literal tuple projection `r[k]`
/// whose OBJECT is still a value of a GENERIC variable when its declaration is
/// checked -- `function getn(r) = r.n`, a `let getn = lambda(r) -> r.n` that IS
/// that declaration (formalism 4.3; in a block as at top level, G542, the owner's
/// ruling of 2026-12-20), a kernel over a generic array's
/// cells -- was typed as a variable nothing links to the parameter, so every
/// instance computed the field at the zonk default and CONVERTED it
/// (`getn(rs(0))` over an Int64 field 9007199254740993 printed
/// 9.00719925474099e+15). Refused at the read, BL3024, naming the remedy: the
/// type system has no field obligation on a type variable (no row typing), so
/// the declaration must say which type it reads. Judged on the UNZONKED tree,
/// where a generic variable is still open; a read whose object a kernel slot or
/// a call already decided (F2's settleOpenProjections) never reaches here.
///
/// The read of a value whose type was open when the read was typed and turned
/// out to have no fields is refused here too, BL3018, when no kernel seam met it
/// first.
let rec internal collectGenericProjectionErrors (env: TypeEnv) (expr: TypedExpr) : CompileError list =
    // A component of a width-only `Tuple<N>` parameter is known in every
    // instance that reads it (SharedTables.TupleWidthSlotVars): each call
    // handing the parameter a tuple is the call of the instance at its type.
    let genericObj (t: TypedExpr) =
        match IR.stripUnits (env.Shared.Subst.Resolve t.Type) with
        | IRTInfer v -> env.Shared.Subst.IsPolymorphicId v && not (env.Shared.TupleWidthSlotVars.Contains v)
        | _ -> false
    // `store.write(..)`: the provider verbs' own spelling, no field of a value.
    let isProviderAlias (t: TypedExpr) =
        match t.Kind with
        | TExprVar (n, _, _) -> (providerAliasName env n).IsSome
        | _ -> false
    let here =
        let at = expr.Span
        match expr.Kind with
        | TExprField (obj, field, _) when genericObj obj ->
            [ { Error = GenericVarErr ($"this declaration reads the field `{field}` of a value whose type is one of its GENERIC parameters' -- "
                                       + "no instance would know the field's type, so each one would compute it at a default numeric type and convert the field "
                                       + "(Blade converts nothing implicitly, formalism 2.4). Annotate the parameter with the struct it reads (`r: Rec`)")
                Span = at; Context = []; Code = None } ]
        | TExprField (obj, field, _) when not (isProviderAlias obj) ->
            fieldlessReceiverError env obj.Type field
            |> Option.map (fun err -> ({ Error = err; Span = at; Context = []; Code = None } : CompileError))
            |> Option.toList
        | TExprTupleIndex (t, { Kind = TExprLit (LitInt k) }) when genericObj t ->
            [ { Error = GenericVarErr ($"this declaration reads component {k} (`[{k}]`) of a value whose type is one of its GENERIC parameters' -- "
                                       + "no instance would know the component's type, so each one would compute it at a default numeric type and convert it "
                                       + "(Blade converts nothing implicitly, formalism 2.4). Annotate the parameter with the tuple type it reads")
                Span = at; Context = []; Code = None } ]
        | _ -> []
    match typedExprChildren expr |> List.collect (collectGenericProjectionErrors env) with
    | [] -> here
    | inner -> List.truncate 1 inner

/// A `zero` the checker has typed at a SUM TYPE (or a struct, tuple or array
/// with a sum-type part) has no value (formalism 10.4: no rule picks a
/// canonical zero variant). Both back ends refuse it in EXPRESSION position
/// (IR.zeroHasNoValueMessage), but a binding (`let v: Shape = zero`) reached
/// C++ emission's binding arms, which have no rule for it (BL7001, "a gap in
/// the back end"). Refused here, with the back ends' own sentence, wherever
/// the type is already known; a generic `zero` that only an instance makes a
/// sum type keeps the back ends' refusal.
let rec internal collectValuelessZeros (env: TypeEnv) (expr: TypedExpr) : CompileError list =
    let rec sumPart (fuel: int) (t: IRType) : bool =
        fuel > 0
        && (match IR.stripUnits (env.Shared.Subst.Resolve t) with
            | IRTNamed n ->
                (match lookupTypeDef n env with
                 | Some (TDIVariant _) -> true
                 | Some (TDIStruct (_, _, fields, _)) -> fields |> List.exists (fun (_, ft) -> sumPart (fuel - 1) ft)
                 | _ -> false)
            | IRTTuple ts -> ts |> List.exists (sumPart (fuel - 1))
            | ArrayElem a -> sumPart (fuel - 1) a.ElemType
            | _ -> false)
    let here =
        match expr.Kind with
        | TExprZero ->
            let t = env.Shared.Subst.Resolve expr.Type
            if sumPart 32 t then
                match IR.zeroHasNoValueMessage (IR.stripUnits t) with
                | Some msg -> [ { Error = BuiltinArgErr msg; Span = expr.Span; Context = []; Code = None } ]
                | None -> []
            else []
        | _ -> []
    here @ (typedExprChildren expr |> List.collect (collectValuelessZeros env))

/// An integer literal typed as an INTEGER EnumIdx `R` is a key; one that is
/// none of R's keys has no position to be represented as (Zonk.intEnumEdges
/// leaves it unfolded) -- refused here, BL4003 like an unknown subscript key.
/// Run on the UNZONKED tree (types through the substitution): zonk folds the
/// known keys to positions, which would read as keys again.
let rec internal collectUnknownEnumKeys (env: TypeEnv) (expr: TypedExpr) : CompileError list =
    let here =
        let lit =
            match expr.Kind with
            | TExprLit (LitInt v) -> Some v
            | TNegIntLit v -> Some (-v)
            | _ -> None
        match lit, IR.stripUnits (env.Shared.Subst.Resolve expr.Type) with
        | Some v, IntTaggedIndex tag ->
            (match intEnumKeysOfTag env tag with
             | Some keys when not (List.contains v keys) ->
                 [ { Error = EnumIdxUnknownKey (tag, v, keys |> List.map string); Span = expr.Span; Context = []; Code = None } ]
             | _ -> [])
        | _ -> []
    // R3: a literal PATTERN matched against a value of an integer EnumIdx
    // names one of its keys too (Zonk.foldEnumKeyPattern folds a known one).
    let patterns =
        match expr.Kind with
        | TExprMatch (scr, cases) ->
            let keysOf (t: IRType) =
                match IR.stripUnits (env.Shared.Subst.Resolve t) with
                | IntTaggedIndex tag ->
                    intEnumKeysOfTag env tag |> Option.map (fun ks -> (tag, ks))
                | _ -> None
            let rec walk (expected: IRType) (p: TypedPattern) : CompileError list =
                let own = if (keysOf p.Type).IsSome then p.Type else expected
                match p.Kind with
                | TPatLit (LitInt v) ->
                    (match keysOf own with
                     | Some (tag, keys) when not (List.contains v keys) ->
                         [ { Error = EnumIdxUnknownKey (tag, v, keys |> List.map string); Span = expr.Span; Context = []; Code = None } ]
                     | _ -> [])
                | TPatTuple ps -> ps |> List.collect (fun q -> walk q.Type q)
                | TPatCons (h, t) -> walk h.Type h @ walk t.Type t
                | TPatVariant (_, Some q, _) -> walk q.Type q
                | TPatStruct (_, flds) -> flds |> List.collect (fun (_, q) -> walk q.Type q)
                | TPatGuarded (q, _) -> walk own q
                | _ -> []
            cases |> List.collect (fun c -> walk scr.Type c.Pattern)
        | _ -> []
    match expr.Kind with
    | TNegIntLit _ -> here
    | _ -> here @ patterns @ (typedExprChildren expr |> List.collect (collectUnknownEnumKeys env))

/// Every expression a zonked declaration carries, for the sweep above.
let internal declExprs (decl: TypedDecl) : TypedExpr list =
    let ofFunc (f: TypedFunctionDecl) = [f.Body]
    match decl with
    | TDeclLet b | TDeclStatic b -> [b.Value]
    | TDeclFunction f -> ofFunc f
    | TDeclImpl impl -> impl.Methods |> List.collect ofFunc
    | TDeclType _ | TDeclInterface _ | TDeclUnit _ | TDeclImport _ -> []


// The type-checking driver and public surface: checkModule/checkProgram,
// the IdePartial side-channel, and typeCheck -- the pipeline entry point
// that runs the elaborators (Unfold, ML, Sgs, Ppl, Math, Rand, Spectra,
// Display, Grad, IndexTypeValidator) and then the checker. Keeps the
// module name Blade.TypeCheck so external callers are untouched; the two
// helpers below re-export the remaining cross-module surface.
module Blade.TypeCheck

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
open Blade.TypeCheckInferDecl
open Blade.TypeCheckValidate

// 12. Module and Program

/// The type names one `type` declaration introduces (a mutual group names
/// every member).
let private typeDeclNames (td: TypeDecl) : string list =
    match td with
    | TyDeclAlias (n, _, _) | TyDeclStruct (n, _, _, _, _) | TyDeclSum (n, _, _) -> [ n ]
    | TyDeclMutualGroup (members, _) -> members |> List.map fst

/// BL2009 for a variant constructor two sum types of ONE module declare.
///
/// Type identity is module-qualified (D11, Types.TypeOrigins): module A's
/// `struct P` is `A.P`, B's is `B.P`, main's is `P`, so two modules may each
/// declare a type or constructor of one name, and an unqualified use that two
/// imports both answer is refused at the USE (BL2010). Within one module a
/// constructor still names one sum type: its tag table and its C++ name
/// (enum member, constructor function) are keyed by the module's identity.
let private crossModuleDeclErrors (env: TypeEnv) (program: Program) : CompileError list =
    let errors = ResizeArray<CompileError>()
    let seenCtors = System.Collections.Generic.Dictionary<string, string * Span>()
    // ...and a name that is NOT module-qualified in two modules: a
    // `__`-prefixed (synthetic) name keeps its spelling in every module
    // (TypeOrigins.identityOf), and the main module's names are bare, so two
    // such declarations would be one identity -- still refused.
    let seenUnqualified = System.Collections.Generic.Dictionary<string, string * Span>()
    let moduleCount = program.Modules.Length
    // The error-location side channel still holds the LAST expression the
    // checker visited (in whichever module ran last); cleared per refusal so
    // each one points at its own declaration.
    let refuse (span: Span) (err: TypeError) =
        resetCurrentStmtSpan ()
        errors.Add (locateError span env err)
    let siteOf (first: Span) (here: Span) =
        let where = $"line {first.StartLine}, column {first.StartCol}"
        match first.File, here.File with
        | Some f1, Some f2 when f1 <> f2 -> $"{f1}, {where}"
        | _ -> where
    for (mi, m) in List.indexed program.Modules do
        let modName = m.Name |> String.concat "."
        let isMain = Blade.Types.TypeOrigins.isMainModule mi moduleCount || modName = ""
        let unqualified (kind: string) (n: string) (span: Span) =
            if isMain || n.StartsWith "__" then
                match seenUnqualified.TryGetValue (kind + "\u0000" + n) with
                | true, (firstMod, firstSpan) when firstMod <> modName ->
                    refuse span (DuplicateDecl (kind, n, siteOf firstSpan span, Some firstMod))
                | true, _ -> ()
                | _ -> seenUnqualified[kind + "\u0000" + n] <- (modName, span)
        for d in m.Decls do
            match d.Value with
            | DeclType td ->
                for n in typeDeclNames td do unqualified "type" n d.Span
                match td with
                | TyDeclSum (_, _, variants) -> for v in variants do unqualified "constructor" v.Name d.Span
                | _ -> ()
                match td with
                | TyDeclSum (_, _, variants) ->
                    for v in variants do
                        let key = modName + "\u0000" + v.Name
                        match seenCtors.TryGetValue key with
                        | true, (_, firstSpan) ->
                            refuse d.Span (DuplicateDecl ("constructor", v.Name, siteOf firstSpan d.Span, None))
                        | _ -> seenCtors[key] <- (modName, d.Span)
                | _ -> ()
            | _ -> ()
    List.ofSeq errors

/// The lambda parameters a RANGE feeds, over a whole typed module (the one
/// place Zonk's subscript guard may trust a lambda parameter's index type --
/// SubscriptGuardCtx.RangeFedParams). A plain apply whose operand k is
/// `range<I>` / `0..n` feeds kernel parameter k; a single multi-slot
/// `range<Y, X>` feeds all of them. Collected BEFORE zonk because a kernel
/// lambda can be zonked (at its own `let`) before the apply that feeds it.
let rec rangeFedLambdaParams (modul: TypedModule) : System.Collections.Generic.HashSet<IRId> =
    fst (rangeFedLambdaParamsWithBounds modul)

/// The same walk, also answering each range-fed parameter's STATIC value
/// bounds `[lo, hi)` when the range has them (`range<I>` over a static extent
/// n: [0, n); `lo..hi` over two integer literals: [lo, hi)) -- what the guard
/// of an ANONYMOUS slot accepts as proof (G192 (1): an anonymous slot carries
/// no nominal tag, so the only proven positions are literals and the values
/// of a range whose bounds lie inside the slot's static extent).
and rangeFedLambdaParamsWithBounds (modul: TypedModule)
        : System.Collections.Generic.HashSet<IRId> * System.Collections.Generic.Dictionary<IRId, int64 * int64> =
    let fed = System.Collections.Generic.HashSet<IRId>()
    let bounds = System.Collections.Generic.Dictionary<IRId, int64 * int64>()
    let isRange (a: TypedExpr) =
        match a.Kind with
        | TExprRange _ | TExprDotDot _ -> true
        | _ -> false
    let litInt (e: TypedExpr) =
        match e.Kind with
        | TExprLit (Blade.Ast.LitInt v) -> Some v
        | TNegIntLit v -> Some (-v)
        | _ -> None
    let staticBounds (a: TypedExpr) (slot: int) =
        match a.Kind with
        | TExprRange ixs when slot < ixs.Length ->
            let ix = ixs[slot]
            match ix.Tag |> Option.bind haloAccessOfTag with
            // A dense HALO window parameter: the positions its in-reach reads
            // `w(o)` produce, [0, M + Shrink) over a shrunk extent M -- the
            // window's own demand, tied to THIS parameter (Codex diff review
            // round 2 of G192 (1): two anonymous halos may share a tag).
            | Some h when not h.IsCompound ->
                tryEvalIntIR ix.Extent |> Option.map (fun m -> haloDemand h (0L, m))
            | Some _ -> None
            | None ->
            if isDenseAxisKind ix.IxKind && ix.Symmetry = SymNone && ix.Rank <= 1 then
                tryEvalIntIR ix.Extent |> Option.map (fun n -> (0L, n))
            else None
        | TExprDotDot (lo, hi) ->
            (match litInt lo, litInt hi with
             | Some l, Some h -> Some (l, h)
             | _ -> None)
        | _ -> None
    // A bound proves a parameter only when EVERY occurrence of its lambda is a
    // kernel some range with static bounds feeds (Codex diff review of G192
    // (1): a let-bound lambda applied over `0..3` and also called `k(5)`, or
    // fed by data, must not inherit the range's proof). Per lambda (keyed by
    // its first parameter): every occurrence, the kernel occurrences, and per
    // parameter the union of its feeds (None once one feed has no bounds).
    let lambdaOcc = System.Collections.Generic.Dictionary<IRId, int>()
    let kernelOcc = System.Collections.Generic.Dictionary<IRId, int>()
    let lambdaOf = System.Collections.Generic.Dictionary<IRId, IRId>()
    let feeds = System.Collections.Generic.Dictionary<IRId, (int64 * int64) option>()
    let bump (d: System.Collections.Generic.Dictionary<IRId, int>) k =
        d[k] <- (match d.TryGetValue k with | true, n -> n + 1 | _ -> 1)
    let noteFeed (pid: IRId) (b: (int64 * int64) option) =
        feeds[pid] <-
            match feeds.TryGetValue pid, b with
            | (true, None), _ | _, None -> None
            | (true, Some (l0, h0)), Some (l, h) -> Some (min l0 l, max h0 h)
            | _, Some lh -> Some lh
    let kernelUse (li: TypedLambdaInfo) =
        match li.Params with
        | p0 :: _ ->
            bump kernelOcc p0.VarId
            for p in li.Params do lambdaOf[p.VarId] <- p0.VarId
        | [] -> ()
    let feed (p: TypedParam) (a: TypedExpr) (slot: int) =
        fed.Add p.VarId |> ignore
        noteFeed p.VarId (staticBounds a slot)
    let rec walk (e: TypedExpr) =
        (match e.Kind with
         | TExprApply info when not info.IsComposeApply ->
             let operands =
                 info.Arrays |> List.collect (fun a ->
                     match a.Kind with
                     | TExprZip es -> es
                     | _ -> [ a ])
             let ps =
                 match info.Kernel.Kind with
                 | TExprLambda li | TExprReynolds ({ Kind = TExprLambda li }, _) -> kernelUse li; li.Params
                 | _ -> []
             // A REYNOLDS kernel is applied to every permutation of its
             // operands, so each parameter may receive ANY operand: its bounds
             // are the union over all of them (Codex diff review round 3 of
             // G192 (1): `reynolds(lambda(i, j) -> v(i))` over `0..3, 0..5`).
             let permuted = match info.Kernel.Kind with TExprReynolds _ -> true | _ -> false
             match operands with
             | [ { Kind = TExprRange ixs } as r ] when ixs.Length > 1 && ixs.Length = ps.Length ->
                 if permuted then
                     for p in ps do ixs |> List.iteri (fun k _ -> feed p r k)
                 else ps |> List.iteri (fun k p -> feed p r k)
             // A compound's coordinates lie in the mask's axes, all of them.
             | [ { Kind = TExprRange [ ix ] } as r ] when ix.IxKind = IxKCompound && ix.Rank > 1 && ix.Rank = ps.Length && not permuted ->
                 for p in ps do feed p r 0
             // A runtime key list's are its cells, data (noteDataKernelParams).
             | [ { Kind = TExprRange [ ix ] } ] when isRuntimeKeyRecord ix ->
                 for p in ps do noteFeed p.VarId None
             | _ when operands.Length = ps.Length ->
                 if permuted then
                     for p in ps do
                         for a in operands do
                             if isRange a then feed p a 0 else noteFeed p.VarId None
                 else
                     List.iter2 (fun (p: TypedParam) a -> if isRange a then feed p a 0 else noteFeed p.VarId None) ps operands
             | _ -> for p in ps do noteFeed p.VarId None
         // `sort(range<I>, lambda(i) -> ..)` / `sort(lo..hi, ..)` (round 4
         // wave 4 D1): the key sees the range's own positions, exactly as a
         // map kernel over that range does -- a single-slot range only (a
         // `lo..hi` from a literal 0: an offset range's values are not
         // positions of its own axis).
         | TExprSort (({ Kind = TExprRange [ _ ] } as r), { Kind = TExprLambda li })
         | TExprSort (({ Kind = TExprDotDot ({ Kind = TExprLit (Blade.Ast.LitInt 0L) }, _) } as r), { Kind = TExprLambda li }) ->
             kernelUse li
             for p in li.Params do feed p r 0
         | TExprLambda li ->
             (match li.Params with
              | p0 :: _ -> bump lambdaOcc p0.VarId
              | [] -> ())
         | _ -> ())
        for c in typedExprChildren e do walk c
    for d in modul.Decls do
        for e in declExprs d do walk e
    for KeyValue (pid, b) in feeds do
        match b, lambdaOf.TryGetValue pid with
        | Some lh, (true, l0) ->
            let all = match lambdaOcc.TryGetValue l0 with | true, n -> n | _ -> 0
            let asKernel = match kernelOcc.TryGetValue l0 with | true, n -> n | _ -> 0
            if all = asKernel then bounds[pid] <- lh
        | _ -> ()
    (fed, bounds)

/// The kernel parameters that hold a label's ORDINAL (Zonk, LABEL ORDINALS): of a
/// string EnumIdx type, and filled by a range at every occurrence of their lambda.
/// A lambda that is also a value, or is also applied to a column of labels, takes
/// labels (its range operand is then the array of them); so does a parameter some
/// statement assigns. Collected BEFORE zonk, as the range feeds are.
and labelOrdinalParams (isLabelType: string -> bool) (assigned: System.Collections.Generic.HashSet<IRId>)
                       (modul: TypedModule) : System.Collections.Generic.HashSet<IRId> =
    let occurrences = System.Collections.Generic.Dictionary<IRId, int>()
    let filled = System.Collections.Generic.Dictionary<IRId, int>()
    let bump (d: System.Collections.Generic.Dictionary<IRId, int>) k =
        d[k] <- (match d.TryGetValue k with | true, n -> n + 1 | _ -> 1)
    let isLabel (tag: string option) = tag |> Option.exists isLabelType
    let rec walk (e: TypedExpr) =
        match e.Kind with
        | TExprApply info ->
            (match operandFeeds info with
             | Some feeds ->
                 // A REYNOLDS kernel meets its operands in every order: each
                 // parameter is an ordinal of one type only when all of them are.
                 let permuted = match info.Kernel.Kind with TExprReynolds _ -> true | _ -> false
                 let allLabels =
                     feeds |> List.forall (fun (_, _, tags) -> tags |> Option.exists (List.forall isLabel))
                     && (feeds |> List.collect (fun (_, _, tags) -> Option.defaultValue [] tags) |> List.distinct).Length = 1
                 for (_, ps, tags) in feeds do
                     match tags with
                     | Some tags when not permuted || allLabels ->
                         List.iter2 (fun (p: TypedParam) tag -> if isLabel tag then bump filled p.VarId) ps tags
                     | _ -> ()
             | None -> ())
            // An object_for's kernel written in the application is the apply's own
            // Kernel, held twice: one occurrence.
            (match info.Loop.Kind with
             | TExprObjectFor _ when not info.IsComposeApply -> ()
             | _ -> walk info.Loop)
            walk info.Kernel
            info.Arrays |> List.iter walk
        | TExprLambda li ->
            for p in li.Params do bump occurrences p.VarId
            walk li.Body
        | _ -> for c in typedExprChildren e do walk c
    for d in modul.Decls do
        for e in declExprs d do walk e
    let ordinals = System.Collections.Generic.HashSet<IRId>()
    for KeyValue (pid, n) in filled do
        if occurrences.TryGetValue pid = (true, n) && not (assigned.Contains pid) then ordinals.Add pid |> ignore
    ordinals

/// The user variables some statement of the module ASSIGNS (`j = e`, `j += e`,
/// a tuple target's leaves), collected BEFORE zonk for the same reason as the
/// range feeds: Zonk's subscript guard never trusts one as a proven index
/// (G474). `let j = i` of a proven `i` was proof at every use of `j`, so
/// `j = j + 100; u(j)` read past u unguarded -- and a closure formed before
/// the assignment reads the new value too, so the whole binding is unproven,
/// not only the uses after it. Compiler-synthesized `__` names keep their own
/// stand-down.
and assignedUserVariables (builder: IRBuilder) (modul: TypedModule) : System.Collections.Generic.HashSet<IRId> =
    let acc = System.Collections.Generic.HashSet<IRId>()
    let rec target (l: TypedExpr) =
        match l.Kind with
        | TExprVar (name, vid, _) when not (builder.IsCompilerName name) -> acc.Add vid |> ignore
        | TExprTuple es -> es |> List.iter target
        | _ -> ()
    let rec stmt (s: TypedStmt) =
        match s with
        | TStmtAssign (l, _) -> target l
        | TStmtForIn (_, _, _, _, body) -> body |> List.iter stmt
        | TStmtLet _ | TStmtExpr _ -> ()
    // A binding's struct-constraint checks (PostChecks) are bodies of their
    // own that zonk visits and the generic children do not (Codex review).
    let rec walk (e: TypedExpr) =
        (match e.Kind with
         | TExprAssign (l, _) -> target l
         | TExprBlock (stmts, _) ->
             stmts |> List.iter stmt
             for s in stmts do
                 match s with
                 | TStmtLet b -> for (_, pc) in b.PostChecks do walk pc
                 | _ -> ()
         | _ -> ())
        for c in typedExprChildren e do walk c
    for d in modul.Decls do
        for e in declExprs d do walk e
        match d with
        | TDeclLet b | TDeclStatic b -> for (_, pc) in b.PostChecks do walk pc
        | _ -> ()
    acc

/// A TOP-LEVEL LAMBDA BOUND TO A NAME IS A DECLARATION (design-finding note 3,
/// the owner's ruling of 2026-12-19: "Lambdas should behave like functions do,
/// aside from the anonymity"; formalism 4.3).
///
/// `let NAME = lambda(params) -> body` is checked as `function NAME(params) =
/// body` -- the same parameters, annotations, defaults and `where` clause --
/// so it is typed, generalized and instantiated as that declaration is: each
/// call, alias, kernel slot or argument takes its own instance, and IR
/// monomorphization emits one body per type. What keeps a binding one value is
/// the value restriction, as for any value of function type:
///   * `let mut`, or a type ascription on the binding, or NAME assigned
///     anywhere (a reassigned binding holds several values of one type);
///   * every parameter annotated (one type in either reading);
///   * a self-reference (a `let` does not see its own name, so it is another
///     program than the recursive `function`);
///   * for now, a body that applies an unannotated parameter (an arrow) used
///     anywhere but in a direct call (note 3's gap rows).
/// A captured binding needs no condition: a lambda shares a reassigned capture
/// with its scope (formalism 5.2), exactly as a declaration reads it.
/// The let-bound lambdas `instantiateLetLambdaKernels` spliced at a kernel use
/// (gap G205), by their binding PATTERN object: each spliced use is already its
/// own instance, typed at the use (where a unit-generic body such as `log(x /
/// scale)` over metres cancels -- numeric-defaults/104), so such a binding
/// becomes the declaration only for the uses left; with none left it stays
/// the lambda it was and its body is never checked alone.
let private splicedLambdaBindings = System.Runtime.CompilerServices.ConditionalWeakTable<Pattern, objnull>()

/// The names a top-level declaration INTRODUCES (a later one shadows an
/// earlier binding or import of the same name).
let private introducedNames (d: Decl) : string list =
    match d with
    | DeclLet b | DeclStatic b -> patternNames b.Pattern
    | DeclFunction f -> [ f.Name ]
    | DeclImpl impl -> impl.Methods |> List.map (_.Name)
    | DeclInterface i -> [ i.Name ]
    | DeclUnit u -> [ u.Name ]
    | DeclType (TyDeclAlias (n, _, _)) -> [ n ]
    | DeclType (TyDeclSum (n, _, vs)) -> n :: (vs |> List.map (_.Name))
    | DeclType (TyDeclStruct (n, _, _, _, _)) -> [ n ]
    | DeclType (TyDeclMutualGroup (ms, _)) -> ms |> List.map fst
    | DeclImport (qn, ImportSelective ids) -> ids @ [ String.concat "." qn ]
    | DeclImport (qn, ImportQualified alias) ->
        (match alias with Some a -> [ a ] | None -> []) @ [ String.concat "." qn; List.last qn ]

/// ONE PROGRAM HAS ONE MEANING HOWEVER IT IS SPLIT INTO MODULES (G302). What a
/// named lambda is -- the declaration it abbreviates, a kernel spliced at each
/// use, or one value -- is decided by how its name is used AFTER it, so the
/// uses other modules make of it count exactly as later uses in its own module
/// do. `usesElsewhere program modul name` lists them: per import that reaches
/// the binding, the name it goes by there and the importer's declarations
/// after that import, in program order. A qualified reference (`Lib.op`, `L.op`
/// under `import Lib as L`) parses as a field read of the alias and is
/// presented as one variable spelled `Lib.op` -- a spelling no binder can
/// introduce, which is how the checker resolves it too (the qualified name
/// first, whatever the alias itself names). A selective import re-exports what
/// it names, so an importer of the importer is followed as well; the name's
/// reintroduction by the importer ends its reach.
let private usesElsewhere (program: Program) : ModuleDecl -> string -> (string * Located<Decl> list) list =
    if program.Modules.Length <= 1 then (fun _ _ -> [])
    else
    let flattened =
        program.Modules |> List.map (fun m ->
            let aliases =
                m.Decls |> List.choose (fun d ->
                    match d.Value with
                    | DeclImport (qn, ImportQualified alias) -> Some (alias |> Option.defaultValue (List.last qn))
                    | _ -> None)
                |> Set.ofList
            let rec flat (e: Expr) : Expr =
                if aliases.IsEmpty then e
                else
                    Blade.Unfold.mapExprPre (fun x ->
                        match x.Kind with
                        | ExprKind.ExprField ({ Kind = ExprKind.ExprVar a }, n) when aliases.Contains a ->
                            Some (inheritSpan x (ExprKind.ExprVar $"{a}.{n}"))
                        | _ -> None) e
            let flatFn (f: FunctionDecl) =
                { f with Body = flat f.Body; Params = f.Params |> List.map (fun p -> { p with Default = Option.map flat p.Default }) }
            m.Name,
            lazy (m.Decls |> List.map (fun d ->
                { d with
                    Value =
                        match d.Value with
                        | DeclLet b -> DeclLet { b with Value = flat b.Value }
                        | DeclStatic b -> DeclStatic { b with Value = flat b.Value }
                        | DeclFunction f -> DeclFunction (flatFn f)
                        | DeclImpl impl -> DeclImpl { impl with Methods = impl.Methods |> List.map flatFn }
                        | other -> other })))
    let rec reach (fuel: int) (owner: QualifiedName) (name: string) : (string * Located<Decl> list) list =
        if fuel <= 0 then []
        else
            flattened |> List.collect (fun (importer, decls) ->
                if importer = owner then []
                else
                    decls.Value |> List.indexed |> List.collect (fun (i, d) ->
                        match d.Value with
                        | DeclImport (qn, ImportQualified alias) when qn = owner ->
                            [ ($"{alias |> Option.defaultValue (List.last qn)}.{name}", List.skip (i + 1) decls.Value) ]
                        | DeclImport (qn, ImportSelective ids) when qn = owner && List.contains name ids ->
                            let after = List.skip (i + 1) decls.Value
                            let seen = after |> List.takeWhile (fun d -> not (List.contains name (introducedNames d.Value)))
                            (name, seen) :: (if seen.Length = after.Length then reach (fuel - 1) importer name else [])
                        | _ -> []))
    fun modul name -> reach program.Modules.Length modul.Name name

/// (`elsewhere`: the uses other modules make of a name of this one, usesElsewhere.)
/// `declaredTypes`: the type names the program declares, so that an annotation
/// naming none of them (`v: T`, `v: T^1`) is a type variable, open as an
/// unannotated parameter is.
let private generalizeArrowLetLambdas (elsewhere: string -> (string * Located<Decl> list) list)
                                      (declaredTypes: Set<string>)
                                      (decls: Located<Decl> list) : Located<Decl> list =
    let mapPre = Blade.Unfold.mapExprPre
    let rec openAnnotation (t: TypeExpr) : bool =
        let isVar n = not (isConcreteTypeBaseName n) && not (declaredTypes.Contains n)
        match t with
        | TyVar (n, _) | TyAbstractArray (TyVar (n, _), _, _) | TyNamed (n, []) -> isVar n
        | TyTuple ts -> ts |> List.exists openAnnotation
        | TyFunc (args, ret) -> List.exists openAnnotation (ret :: args)
        // A parameter pack (`xs: Poly<Float64>`): each call gives its arity.
        | TyPoly _ -> true
        | _ -> false
    // Every expression a declaration holds, with the names its own binders
    // bind around it (a function's parameters shadow a module name).
    let declScopes (d: Decl) : (Set<string> * Expr) list =
        let fnScopes (f: FunctionDecl) =
            let ps = f.Params |> List.map (_.Name) |> Set.ofList
            (ps, f.Body) :: (f.Params |> List.choose (_.Default) |> List.map (fun e -> (ps, e)))
        match d with
        | DeclLet b | DeclStatic b -> [ (Set.empty, b.Value) ]
        | DeclFunction f -> fnScopes f
        | DeclImpl impl -> impl.Methods |> List.collect fnScopes
        | DeclType (TyDeclStruct (_, _, _, cs, _)) | DeclType (TyDeclMutualGroup (_, cs)) ->
            cs |> List.map (fun e -> (Set.empty, e))
        | DeclType _ | DeclInterface _ | DeclUnit _ | DeclImport _ -> []
    // Names written anywhere in the module: `x = ..`, `A(i) = ..`, `p.f = ..`.
    let assigned =
        let acc = System.Collections.Generic.HashSet<string>()
        let rec root (e: Expr) =
            match e.Kind with
            | ExprKind.ExprVar n -> Some n
            | ExprKind.ExprApp (f, _) -> root f
            | ExprKind.ExprField (x, _) | ExprKind.ExprTupleIndex (x, _) | ExprKind.ExprTyped (x, _) -> root x
            | _ -> None
        let rec stmts (ss: Stmt list) =
            for s in ss do
                match unwrapStmt s with
                | StmtAssign (l, _, _) -> root l |> Option.iter (acc.Add >> ignore)
                | StmtForIn (_, _, body) -> stmts body
                | _ -> ()
        for d in decls do
            for (_, e) in declScopes d.Value do
                mapPre (fun x ->
                    (match x.Kind with
                     | ExprKind.ExprAssign (l, _) -> root l |> Option.iter (acc.Add >> ignore)
                     | ExprKind.ExprBlock (ss, _) -> stmts ss
                     | _ -> ())
                    None) e |> ignore
        acc
    // Does NAME occur free at all (a call, a kernel, an alias, an argument)?
    let usedAt (name: string) (bound: Set<string>) (e: Expr) =
        Set.contains name (collectFreeVars bound e)
    // Does NAME occur free in `e` other than as the head of an application?
    let usedAsValue (name: string) (bound: Set<string>) (e: Expr) =
        let rec dropCalls (x: Expr) : Expr option =
            match x.Kind with
            | ExprKind.ExprApp ({ Kind = ExprKind.ExprVar n }, args)
                    when n = name && not args.IsEmpty
                         && args |> List.forall (fun a -> match a.Kind with ExprKind.ExprWildcard -> false | _ -> true) ->
                Some (inheritSpan x (ExprKind.ExprTuple (args |> List.map (mapPre dropCalls))))
            | _ -> None
        Set.contains name (collectFreeVars bound (mapPre dropCalls e))
    let arr = List.toArray decls
    arr |> Array.mapi (fun i ld ->
        match ld.Value with
        | DeclLet b when b.Mutability = BindLet && b.Type.IsNone ->
            match b.Pattern.Kind, b.Value.Kind with
            | PatternKind.PatVar name, ExprKind.ExprLambda (parms, whereClause, body)
                    when not parms.IsEmpty
                         && parms |> List.exists (_.Type >> Option.forall openAnnotation) ->
                let captured = collectFreeVars (parms |> List.map (_.Name) |> Set.ofList) body
                // Every later use: this module's, then -- under the name it
                // goes by there -- each importer's (G302).
                let imports = elsewhere name
                let later = (name, arr |> Array.skip (i + 1) |> List.ofArray) :: imports
                let laterHas (test: string -> Set<string> -> Expr -> bool) =
                    later |> List.exists (fun (n, ds) ->
                        ds |> List.exists (fun d -> declScopes d.Value |> List.exists (fun (bound, e) -> test n bound e)))
                let assignedByImporter =
                    imports |> List.exists (fun (n, ds) -> (Blade.Unfold.assignedNamesOf ds).Contains n)
                let usedLater = laterHas usedAt
                // A binding whose kernel uses were spliced (instantiateLetLambdaKernels)
                // is typed at each of those uses already; it is the declaration
                // only for the uses left (direct calls), so one with none left
                // stays the lambda it was (its own body is never checked alone:
                // numeric-defaults/104).
                let spliced = (let mutable o = null in splicedLambdaBindings.TryGetValue(b.Pattern, &o))
                // A lambda whose body reads a field or component of an unannotated
                // parameter (TypeCheckSupport.namedLambdaDeclarationGap) and that is
                // used as a VALUE (an argument, an alias, a kernel left unspliced)
                // stays the one value it was.
                // (A `where` clause too: kernel metadata riding the lambda VALUE
                // into a loop; only a spliced kernel use carries it.)
                let oneValue =
                    (namedLambdaDeclarationGap parms body || whereClause.IsSome)
                    && laterHas usedAsValue
                let ok =
                    not (captured.Contains name)
                    && not (assigned.Contains name)
                    && not assignedByImporter
                    && (usedLater || not spliced)
                    && not oneValue
                if not ok then ld
                else
                    let fd : FunctionDecl =
                        { Name = name
                          TypeParams = []
                          Params =
                              parms |> List.map (fun p ->
                                  { Name = p.Name; Type = p.Type; Mutability = Immutable
                                    Default = p.Default; NameSpan = p.NameSpan } : ParamDecl)
                          WhereClause = whereClause
                          ReturnType = None
                          Body = body
                          IsStatic = false
                          NameSpan = b.Pattern.Span }
                    { ld with Value = DeclFunction fd }
            | _ -> ld
        | _ -> ld)
    |> List.ofArray

/// A module's `let g = reynolds(k)` binds a lambda (gap G1056): written out here for
/// a k whose parameters the source shows (a lambda, a function of this module), so
/// that it is spliced and instantiated per use as a written lambda is. Any other k
/// is read by the checker (inferLetBindingValue).
let private reynoldsLetsAsLambdas (program: Program) : Program =
    let shapeIn (decls: Located<Decl> list) (kernel: Expr) =
        match kernel.Kind with
        | ExprKind.ExprVar name ->
            decls |> List.tryPick (fun d ->
                match d.Value with
                | DeclFunction f when f.Name = name
                                      && not (f.Params |> List.exists (fun p -> match p.Type with Some (TyPoly _) | Some (TyNamed ("Poly", _)) -> true | _ -> false)) ->
                    let at (group: string list) = group |> List.choose (fun n -> f.Params |> List.tryFindIndex (fun p -> p.Name = n))
                    let groups read = f.WhereClause |> Option.map (read >> List.map at) |> Option.defaultValue []
                    Some { Arity = f.Params.Length; Comm = groups _.Commutativity; Anticomm = groups _.Antisymmetry }
                | _ -> None)
        | _ -> None
    { program with
        Modules =
            program.Modules |> List.map (fun m ->
                { m with
                    Decls =
                        m.Decls |> List.map (fun d ->
                            match d.Value with
                            | DeclLet ({ Value = { Kind = ExprKind.ExprReynolds (kernel, _) } } as b) ->
                                (match reynoldsLambda (shapeIn m.Decls kernel) b.Value with
                                 | Ok value -> { d with Value = DeclLet { b with Value = value } }
                                 | Error _ -> d)
                            | _ -> d) }) }

/// Every expression a declaration holds, each with the names its parameters bind around it.
let private neverWrittenScopes (d: Decl) : (Set<string> * Expr) list =
    let fnScopes (f: FunctionDecl) =
        let ps = f.Params |> List.map (_.Name) |> Set.ofList
        (ps, f.Body) :: (f.Params |> List.choose (_.Default) |> List.map (fun e -> (ps, e)))
    match d with
    | DeclLet b | DeclStatic b -> [ (Set.empty, b.Value) ]
    | DeclFunction f -> fnScopes f
    | DeclImpl impl -> impl.Methods |> List.collect fnScopes
    | DeclType (TyDeclStruct (_, _, _, cs, _)) | DeclType (TyDeclMutualGroup (_, cs)) ->
        cs |> List.map (fun e -> (Set.empty, e))
    | DeclType _ | DeclInterface _ | DeclUnit _ | DeclImport _ -> []

/// A kernel slot that names a function the program assigns again (`g = other`) is
/// written as a lambda that calls it, `lambda(x) -> g(x)`: the slot reads a named
/// lambda's body off its binding, which is the one the name held first (G944).
/// The number of parameters is that of the functions the name is bound to in this
/// module; where the text does not show it, the checker does the same with the
/// name's type (etaExpandFunctionKernelSeeded).
let private reassignedKernelsAsCalls (program: Program) : Program =
    let mapPre = Blade.Unfold.mapExprPre
    let inModule (m: ModuleDecl) : ModuleDecl =
        let assigned = Blade.Unfold.assignedNamesOf m.Decls
        if assigned.Count = 0 then m
        else
            let fixedArity (types: TypeExpr option list) =
                if types.IsEmpty || types |> List.exists (function Some (TyPoly _) | Some (TyNamed ("Poly", _)) -> true | _ -> false) then None
                else Some types.Length
            let declared =
                m.Decls |> List.choose (fun d ->
                    match d.Value with
                    | DeclFunction f -> fixedArity (f.Params |> List.map _.Type) |> Option.map (fun k -> (f.Name, k))
                    | _ -> None)
                |> Map.ofList
            let arities = System.Collections.Generic.Dictionary<string, Set<int>>()
            let bind (pattern: Pattern) (value: Expr) =
                let arity =
                    match value.Kind with
                    | ExprKind.ExprLambda (ps, _, _) -> fixedArity (ps |> List.map _.Type)
                    | ExprKind.ExprVar f -> Map.tryFind f declared
                    | _ -> None
                match pattern.Kind, arity with
                | PatternKind.PatVar name, Some k when assigned.Contains name ->
                    arities[name] <- Set.add k (match arities.TryGetValue name with | true, ks -> ks | _ -> Set.empty)
                | _ -> ()
            let rec note (s: Stmt) =
                match unwrapStmt s with
                | StmtLet b -> bind b.Pattern b.Value
                | StmtForIn (_, _, body) -> body |> List.iter note
                | _ -> ()
            for d in m.Decls do
                (match d.Value with DeclLet b -> bind b.Pattern b.Value | _ -> ())
                for (_, e) in neverWrittenScopes d.Value do
                    mapPre (fun x ->
                        (match x.Kind with
                         | ExprKind.ExprBlock (ss, _) -> ss |> List.iter note
                         | ExprKind.ExprLet (b, _) -> bind b.Pattern b.Value
                         | _ -> ())
                        None) e |> ignore
            let call (k: Expr) : Expr option =
                match k.Kind with
                | ExprKind.ExprVar name ->
                    (match arities.TryGetValue name with
                     | true, one when one.Count = 1 ->
                         let at kind = inheritSpan k kind
                         let names = [ for i in 1 .. one.MinimumElement -> $"__r{i}" ]
                         Some (at (ExprKind.ExprLambda (
                                       names |> List.map (fun n -> { Name = n; Type = None; Default = None; NameSpan = noSpan } : LambdaParam),
                                       None, at (ExprKind.ExprApp (k, names |> List.map (fun n -> at (ExprKind.ExprVar n)))))))
                     | _ -> None)
                | _ -> None
            let rec rw (x: Expr) : Expr = mapPre f x
            and f (x: Expr) : Expr option =
                let re k = Some (inheritSpan x k)
                match x.Kind with
                | ExprKind.ExprBinOp (mode, OpApply, l, r) when (call r).IsSome -> re (ExprBinOp (mode, OpApply, rw l, (call r).Value))
                | ExprKind.ExprBinOp (mode, OpFunctor, l, r) when (call l).IsSome -> re (ExprBinOp (mode, OpFunctor, (call l).Value, rw r))
                | ExprKind.ExprObjectFor k when (call k).IsSome -> re (ExprObjectFor (call k).Value)
                | ExprKind.ExprReduce (a, k, init, ax) when (call k).IsSome -> re (ExprReduce (rw a, (call k).Value, Option.map rw init, ax))
                | ExprKind.ExprReynolds (k, anti) when (call k).IsSome -> re (ExprReynolds ((call k).Value, anti))
                | ExprKind.ExprSort (a, k) when (call k).IsSome -> re (ExprSort (rw a, (call k).Value))
                | ExprKind.ExprMask (a, p) when (call p).IsSome -> re (ExprMask (rw a, (call p).Value))
                | _ -> None
            if arities.Count = 0 then m
            else
                let rwFn (fd: FunctionDecl) = { fd with Body = rw fd.Body; Params = fd.Params |> List.map (fun p -> { p with Default = Option.map rw p.Default }) }
                { m with
                    Decls =
                        m.Decls |> List.map (fun d ->
                            match d.Value with
                            | DeclLet b -> { d with Value = DeclLet { b with Value = rw b.Value } }
                            | DeclStatic b -> { d with Value = DeclStatic { b with Value = rw b.Value } }
                            | DeclFunction fd -> { d with Value = DeclFunction (rwFn fd) }
                            | DeclImpl impl -> { d with Value = DeclImpl { impl with Methods = impl.Methods |> List.map rwFn } }
                            | _ -> d) }
    { program with Modules = program.Modules |> List.map inModule }

/// A LET-BOUND LAMBDA VALUE IN KERNEL POSITION IS INSTANTIATED PER USE (gap
/// G205; G172 (b), G114). The checker resolves a kernel `inc` through its
/// binding to the ONE typed lambda and unifies that lambda's parameters with
/// the element (`inferApply`), so its first kernel use fixed its types for
/// every later one: `method_for(a32) <@> inc` then `method_for(a64) <@> inc`
/// was BL3001, and a literal partner (`x + 1.0`) never saw the operand's
/// width (the G110 / G114 seeding reads a lambda WRITTEN at the use). A call
/// `inc(f)` instantiates per call; a kernel use now does too: the source
/// lambda is spliced at each KERNEL position -- the right operand of `<@>`,
/// `object_for(..)`, a fold kernel `reduce(xs, ..)`, `reynolds(..)`, a sort
/// key, a mask predicate -- exactly as if it were written there, so it is
/// typed afresh per use (fresh parameter ids and type variables, the same
/// captured bindings) and stays INLINE (no eta call, no std::function per
/// cell). The binding itself is kept for its other uses (pipeline fusion
/// already splices a let-bound stage the same way, Grad.fuseProgram).
///
/// Admission (fail closed; anything else keeps today's resolve-at-apply):
///   * a top-level `let NAME = lambda(...) -> body` (not `mut`, no type
///     annotation on the binding, not self-referencing), NAME never assigned;
///   * no free name of the lambda is ever assigned anywhere in the module (a
///     lambda captures at its creation, a spliced copy reads at its use);
///   * HYGIENE: in the using declaration, neither NAME nor any free name of
///     the lambda is bound by ANY binder (its parameters, lets, match / for /
///     let-rec binders, lambda parameters) -- so every name of the spliced
///     copy denotes what it denoted at the definition (a top-level name is
///     unique per module, BL2009).
/// A stored former (`let o = object_for(inc)`) is one value: spliced once,
/// still ONE instance for every application of `o` (gap G205 remainder).
///
/// ANOTHER MODULE'S kernel uses are spliced the same way (G302): `reduce(xs,
/// Lib.op)` is `reduce(xs, op)` of the program written as one module. The copy
/// names the defining module's bindings through the import (`Lib.k`; a
/// selective import, which brings none of them into scope, is given a
/// synthetic qualified one, `hiddenAliasOf`), so it reads what the lambda
/// reads. The types, index types, structs and constructors its text names are
/// qualified the same way (`Lib.I`, G565: `qualifiedText`), and so are its units
/// and the statics its types read (G730); a type variable is renamed. A text with
/// a type that means something only at home (crossingTypesOf) is left to the
/// unspliced reading there.
type private CrossingTypes =
    { /// The module's types a text may name through an import, and the
      /// constructors of its sum types.
      Types: Set<string>
      Ctors: Set<string>
      /// The units a type of this module may name: its own and those its imports bring.
      Units: Set<string>
      /// Its `let static` names, which a bound or an extent in a type may read.
      Statics: Set<string>
      /// Every other name a type of this module may mean something by: a type it
      /// declares that does not cross, or one it imports.
      Others: Set<string> }

type private ExportedLambda =
    { /// The lambda as its own module spells it.
      Source: Expr
      /// The types its text may name, and whether it names any.
      Crossing: CrossingTypes
      NamesTypes: bool
      /// Its binding's pattern object (splicedLambdaBindings).
      Binding: Pattern
      /// The module that defines it, and the names of that module it reads.
      Owner: QualifiedName
      OwnNames: Set<string>
      /// The other names it reads (intrinsics).
      OuterNames: Set<string> }

/// A lambda kernel uses may be spliced with, where the pass stands.
type private LiveLambda =
    { /// What a kernel position spells: `op`, or `Lib.op` through an import.
      Key: string
      /// Every name whose rebinding makes the spliced copy mean another thing.
      Names: Set<string>
      Text: Expr
      Pat: Pattern
      /// The synthetic import the text reads through, if any.
      Through: QualifiedName option
      Imported: bool
      Export: ExportedLambda option }

/// The qualified name a spliced lambda reads its own module through where the
/// importer brought none in: no source text can spell it (`'` is no identifier
/// character), and it does not start with `__`, which marks a compiler-made value.
let private hiddenAliasOf (owner: QualifiedName) : string = String.concat "." owner + "'"

/// The types of a module that mean the same read through an import of it (G565):
/// those the checker holds as a finished definition (TypeEnv.TypeDefs, exported
/// under the type's identity), an index alias lowered from its body at each use
/// (its names are looked up in its own module: TypeLower.aliasHome), and those
/// whose bounds or constraints read only the module's statics
/// (exportedTypeTexts). Fail closed on the rest: an extent that is not static,
/// a generic type, a mutual group.
let private crossingTypesOf (units: Set<string>) (importedNames: Set<string>) (decls: Located<Decl> list) : CrossingTypes =
    let statics =
        decls |> List.collect (fun d -> match d.Value with DeclStatic b -> patternNames b.Pattern | _ -> []) |> Set.ofList
    let fixedValue (e: Expr) = Set.isSubset (collectFreeVars Set.empty e) statics
    let foldable = StaticEval.knownBuiltinNames ()
    // a bound or a constraint reads the type's fields and the module's statics
    // (exportedTypeTexts folds them or reads them through the module)
    let constraintText (fields: FieldDecl list) (e: Expr) =
        Set.isSubset (StaticEval.collectFreeNames e) (Set.unionMany [ statics; foldable; fields |> List.map _.Name |> Set.ofList ])
    let boundText fields (b: FieldBound) = [ b.Lo; b.Hi ] |> List.choose id |> List.forall (constraintText fields)
    let declared = decls |> List.collect (fun d -> match d.Value with DeclType _ -> introducedNames d.Value | _ -> []) |> Set.ofList
    let crossing =
      decls |> List.fold (fun (acc: CrossingTypes) d ->
        let rec finished (t: TypeExpr) =
            match t with
            | TyInt32 | TyInt64 | TyFloat32 | TyFloat64 | TyComplex64 | TyComplex128 | TyBool | TyString -> true
            | TyNamed (n, args) when isBuiltinScalar n && n <> "Poly" -> args |> List.forall (function TyWildcard -> false | _ -> true)
            | TyNamed (n, []) -> acc.Types.Contains n
            | TySymIdx (_, SymBaseExtent { Kind = ExprKind.ExprVar n }) | TyAntisymIdx (_, SymBaseExtent { Kind = ExprKind.ExprVar n })
                when acc.Types.Contains n -> true
            | TyIdx e | TyHermitianIdx e | TyEnumIdx e
            | TySymIdx (_, SymBaseExtent e) | TyAntisymIdx (_, SymBaseExtent e) -> fixedValue e
            | TySymIdx (_, (SymBaseIndex _ | SymBaseProduct _)) | TyAntisymIdx (_, (SymBaseIndex _ | SymBaseProduct _))
            | TyDepIdx _ | TyProduct _ | TyChunked _ | TyRaggedIdx _ | TyCompoundIdx _ | TySparseIdx _ -> true
            | TyArray (el, ixs) -> finished el && ixs |> List.forall finished
            | TyTuple ts -> ts |> List.forall finished
            | TyBounded (inner, lo, hi) -> finished inner && [ lo; hi ] |> List.choose id |> List.forall fixedValue
            | _ -> false
        match d.Value with
        | DeclType (TyDeclAlias (n, [], body)) when finished body -> { acc with Types = acc.Types.Add n }
        | DeclType (TyDeclStruct (n, [], fields, constraints, _))
                when fields |> List.forall (fun f -> f.Bound |> Option.forall (boundText fields))
                     && constraints |> List.forall (constraintText fields) ->
            { acc with Types = acc.Types.Add n }
        | DeclType (TyDeclSum (n, [], variants)) ->
            { acc with Types = acc.Types.Add n; Ctors = variants |> List.fold (fun s v -> Set.add v.Name s) acc.Ctors }
        | _ -> acc) { Types = Set.empty; Ctors = Set.empty; Units = units; Statics = statics; Others = Set.empty }
    { crossing with Others = Set.union declared importedNames - crossing.Types }

/// The lambda's text as a module that imports its own spells it: every type,
/// struct and constructor of `crossing` in a type or pattern position is read
/// as `<through>.<name>` (D11), and the answer says whether there was one. (A
/// constructor in EXPRESSION position is a free name, qualified with the
/// values.) None = the text does not mean the same there. Fail closed: a form
/// that carries a type expression or a pattern not listed here stays home.
let private qualifiedText (crossing: CrossingTypes) (through: string) (lambda: Expr) : (Expr * bool) option =
    let mutable ok = true
    let mutable named = false
    let refuse (x: 'a) : 'a = ok <- false; x
    let qualified (n: string) = named <- true; $"{through}.{n}"
    let closed (e: Expr) = Set.isEmpty (collectFreeVars Set.empty e)
    // names the text binds: a type inside it may mean one of them
    let bound = System.Collections.Generic.HashSet<string>()
    let rec binders (e: Expr) =
        Blade.Unfold.mapExprPre (fun x ->
            (match x.Kind with
             | ExprKind.ExprLambda (ps, _, _) -> for p in ps do bound.Add p.Name |> ignore
             | ExprKind.ExprLet (b, _) -> bound.UnionWith (patternNames b.Pattern)
             | ExprKind.ExprBlock (stmts, _) ->
                 for s in stmts do
                     match unwrapStmt s with
                     | StmtLet b -> bound.UnionWith (patternNames b.Pattern)
                     | StmtForIn (v, _, _) -> bound.Add v |> ignore
                     | _ -> ()
             | ExprKind.ExprMatch (_, cases) -> for c in cases do bound.UnionWith (patternNames c.Pattern)
             | ExprKind.ExprRecArray def ->
                 bound.UnionWith (def.Name :: def.PrefixVar :: def.StepVar :: def.StepRest @ (def.SeedArm |> Option.map fst |> Option.toList))
             | _ -> ())
            None) e |> ignore
    binders lambda
    // an expression inside a type: its names are the module's statics
    let staticReadUnder (own: Set<string>) (e: Expr) : Expr =
        let free = collectFreeVars own e
        if not (Set.isSubset free crossing.Statics) || free |> Set.exists bound.Contains then refuse e
        elif free.IsEmpty then e
        else
            named <- true
            Blade.Unfold.substFree (free |> Seq.map (fun n -> (n, inheritSpan e (ExprKind.ExprField (inheritSpan e (ExprKind.ExprVar through), n)))) |> Map.ofSeq) e
    let staticRead = staticReadUnder Set.empty
    // `T` of `lambda(x: T, y: T)`: a name that is nothing else in the module. It is
    // renamed, for the importer may have a type or a unit of that name.
    let isTypeVar (n: string) =
        n.Substring 1 |> Seq.forall System.Char.IsDigit
        && not (crossing.Types.Contains n || crossing.Units.Contains n || crossing.Others.Contains n)
    let typeVar (n: string) = named <- true; $"{n}'"
    let rec unit (u: UnitExpr) : UnitExpr =
        match u with
        | UnitNamed n when crossing.Units.Contains n -> UnitNamed (qualified n)
        | UnitNamed _ -> refuse u
        | UnitMul (a, b) -> UnitMul (unit a, unit b)
        | UnitDiv (a, b) -> UnitDiv (unit a, unit b)
        | UnitPow (a, n) -> UnitPow (unit a, n)
        | UnitOne | UnitScaleLit _ -> u
    let unitArg (t: TypeExpr) : TypeExpr option =
        match t with
        | TyNamed (n, []) when crossing.Units.Contains n -> Some (TyNamed (qualified n, []))
        | TyVar (n, k) when crossing.Units.Contains n -> Some (TyVar (qualified n, k))
        | TyUnitExpr u -> Some (TyUnitExpr (unit u))
        | _ -> None
    let rec ty (t: TypeExpr) : TypeExpr =
        match t with
        | TyNamed (n, [ arg ]) when (isBuiltinScalar n || isTypeVar n) && (unitArg arg).IsSome ->
            TyNamed ((if isBuiltinScalar n then n else typeVar n), [ (unitArg arg).Value ])
        // (a bare unit is read before a type of that name: lowerTypeExpr)
        | TyNamed (n, []) when crossing.Units.Contains n -> TyNamed (qualified n, [])
        | TyNamed (n, []) when isTypeVar n -> TyNamed (typeVar n, [])
        | TyVar (n, k) when isTypeVar n -> TyVar (typeVar n, k)
        | TyAbstractArray (inner, rank, sym) when closed rank -> TyAbstractArray (ty inner, rank, sym)
        | TyBounded (inner, lo, hi) -> TyBounded (ty inner, Option.map staticRead lo, Option.map staticRead hi)
        | TyIdx e -> TyIdx (staticRead e)
        | TyInt32 | TyInt64 | TyFloat32 | TyFloat64 | TyBool | TyRaggedIdxOpaque -> t
        | TyNamed (n, []) when isBuiltinScalar n -> t
        | TyNamed (n, []) when crossing.Types.Contains n -> TyNamed (qualified n, [])
        // the position type of an index (`Nat<I>`)
        | TyNamed (("Nat" | "Nat32" | "Nat64" | "Int32" | "Int64") as n, [ TyNamed (i, []) ]) when crossing.Types.Contains i ->
            TyNamed (n, [ TyNamed (qualified i, []) ])
        | TyArray (el, ixs) -> TyArray (ty el, List.map ty ixs)
        | TyTuple ts -> TyTuple (List.map ty ts)
        | TyProduct ts -> TyProduct (List.map ty ts)
        | TySymIdx (r, b) -> TySymIdx (r, symBase b)
        | TyAntisymIdx (r, b) -> TyAntisymIdx (r, symBase b)
        | TyDepIdx (outer, row, TyIdx e) -> TyDepIdx (ty outer, row, TyIdx (staticReadUnder (Set.singleton row) e))
        | _ -> refuse t
    and symBase (b: SymIdxBase) : SymIdxBase =
        match b with
        | SymBaseExtent ({ Kind = ExprKind.ExprVar n } as e) when crossing.Types.Contains n ->
            SymBaseExtent (inheritSpan e (ExprKind.ExprVar (qualified n)))
        | SymBaseExtent e -> SymBaseExtent (staticRead e)
        | SymBaseIndex t -> SymBaseIndex (ty t)
        | SymBaseProduct ts -> SymBaseProduct (List.map ty ts)
    let slot (t: TypeExpr) =
        match t with
        | TyHalo (inner, offsets) when closed offsets -> TyHalo (ty inner, offsets)
        | _ -> ty t
    let rec letPattern (p: Pattern) =
        match p.Kind with
        | PatternKind.PatWildcard | PatternKind.PatLit _ -> true
        | PatternKind.PatVar n -> not (crossing.Ctors.Contains n)
        | PatternKind.PatTuple ps -> ps |> List.forall letPattern
        | PatternKind.PatCons (h, t) -> letPattern h && letPattern t
        | PatternKind.PatStruct _ | PatternKind.PatVariant _ | PatternKind.PatGuarded _ | PatternKind.PatTyped _ -> false
    let rec armPattern (p: Pattern) : Pattern =
        match p.Kind with
        // (a bare name of a constructor is that constructor: checkPattern)
        | PatternKind.PatVar n when crossing.Ctors.Contains n -> inheritPatSpan p (PatVariant (qualified n, None))
        | PatternKind.PatWildcard | PatternKind.PatVar _ | PatternKind.PatLit _ -> p
        | PatternKind.PatTuple ps -> inheritPatSpan p (PatTuple (List.map armPattern ps))
        | PatternKind.PatCons (h, t) -> inheritPatSpan p (PatCons (armPattern h, armPattern t))
        | PatternKind.PatVariant (n, arg) when crossing.Ctors.Contains n ->
            inheritPatSpan p (PatVariant (qualified n, Option.map armPattern arg))
        | PatternKind.PatStruct (n, fields) when crossing.Types.Contains n ->
            inheritPatSpan p (PatStruct (qualified n, fields |> List.map (fun (f, x) -> (f, armPattern x))))
        | PatternKind.PatStruct _ | PatternKind.PatVariant _ | PatternKind.PatGuarded _ | PatternKind.PatTyped _ -> refuse p
    let rec text (e: Expr) : Expr = Blade.Unfold.mapExprPre visit e
    and binding (b: Binding) : Binding =
        if not (letPattern b.Pattern) then ok <- false
        { b with Type = Option.map ty b.Type; Value = text b.Value }
    and stmt (s: Stmt) : Stmt =
        match s with
        | StmtSpanned (inner, sp) -> StmtSpanned (stmt inner, sp)
        | StmtLet b -> StmtLet (binding b)
        | StmtForIn (v, range, body) -> StmtForIn (v, text range, List.map stmt body)
        | StmtAssign _ | StmtExpr _ -> Blade.Unfold.mapStmtPre visit s
    and visit (x: Expr) : Expr option =
        let re k = Some (inheritSpan x k)
        match x.Kind with
        | ExprKind.ExprRange slots -> re (ExprRange (List.map slot slots))
        | ExprKind.ExprReverse t -> re (ExprReverse (ty t))
        | ExprKind.ExprHalo (inner, offsets) when closed offsets -> re (ExprHalo (ty inner, offsets))
        | ExprKind.ExprStruct (n, fields, spread) when crossing.Types.Contains n ->
            re (ExprStruct (qualified n, fields |> List.map (fun (f, v) -> (f, text v)), Option.map text spread))
        | ExprKind.ExprHalo _ | ExprKind.ExprStruct _ | ExprKind.ExprQualified _ | ExprKind.ExprStatic _
        | ExprKind.ExprAlign (_, Some { Boundary = Ast.BoundaryMode.BndPad _ }) -> refuse None
        | ExprKind.ExprTyped (e, t) -> re (ExprTyped (text e, ty t))
        | ExprKind.ExprLambda (ps, wc, body) ->
            if ps |> List.exists _.Default.IsSome then ok <- false
            (match wc with
             | Some w when not (w.TDims.IsEmpty && w.Custom.IsEmpty) -> ok <- false
             | _ -> ())
            re (ExprLambda (ps |> List.map (fun p -> { p with Type = Option.map ty p.Type }), wc, text body))
        | ExprKind.ExprLet (b, body) -> re (ExprLet (binding b, text body))
        | ExprKind.ExprBlock (stmts, fin) -> re (ExprBlock (List.map stmt stmts, Option.map text fin))
        | ExprKind.ExprMatch (scrutinee, cases) ->
            re (ExprMatch (text scrutinee, cases |> List.map (fun c ->
                { c with Pattern = armPattern c.Pattern; Guard = Option.map text c.Guard; Body = text c.Body })))
        | _ -> None
    let spelled = text lambda
    if ok then Some (spelled, named) else None

/// The names a module's types may use: its units, its own and those its imports
/// bring (an importer gets them all), and the types it declares or imports.
type private ModuleTypeNames = { Units: Set<string>; Types: Set<string> }

let private importedTypeNames (known: Map<string, ModuleTypeNames>) (modul: ModuleDecl) : ModuleTypeNames =
    modul.Decls |> List.fold (fun acc d ->
        match d.Value with
        | DeclUnit u -> { acc with Units = acc.Units.Add u.Name }
        | DeclType _ -> { acc with Types = Set.union acc.Types (Set.ofList (introducedNames d.Value)) }
        | DeclImport (qn, style) ->
            let brought = Map.tryFind (String.concat "." qn) known |> Option.defaultValue { Units = Set.empty; Types = Set.empty }
            (match style with
             | ImportQualified _ -> { Units = Set.union acc.Units brought.Units; Types = Set.union acc.Types brought.Types }
             | ImportSelective names ->
                 let names = Set.ofList names
                 { Units = Set.union acc.Units (Set.intersect names brought.Units)
                   Types = Set.union acc.Types (names - brought.Units) })
        | _ -> acc) { Units = Set.empty; Types = Set.empty }

/// What a checked module exports of the texts its types carry (TypeModuleExport).
type private ExportedTypeTexts =
    { Defs: Map<string, TypeDefInfo>
      Aliases: Map<string, TypeExpr>
      Structs: Map<string, StaticEval.StructStaticInfo>
      Reads: Map<string, VarInfo> }

/// A constraint, or a `min=` / `max=` bound, is an expression its type carries to
/// every use, so an importer types it in ITS scope: `where b <= lo` read the
/// importer's own `lo`, or none. Here each variable of the module it names is read
/// through the module (`Lib'.lo`, as a spliced lambda's are), and the static ones
/// of a `static struct` are folded (it is enumerated, not run).
let private exportedTypeTexts (env: TypeEnv) (owner: QualifiedName) : ExportedTypeTexts =
    let through = hiddenAliasOf owner
    let mutable reads : Map<string, VarInfo> = Map.empty
    let read (at: Expr) (name: string) =
        let key = $"{through}.{name}"
        reads <- Map.add key env.Variables[name] reads
        inheritSpan at (ExprKind.ExprField (inheritSpan at (ExprKind.ExprVar through), name))
    // a qualified name of this module's own imports (`Math.pi`), and one that is
    // already read through its module
    let qualified (e: Expr) =
        e |> Blade.Unfold.mapExprPre (fun x ->
            match x.Kind with
            | ExprKind.ExprField ({ Kind = ExprKind.ExprVar q }, n) when env.Variables.ContainsKey $"{q}.{n}" ->
                if q.EndsWith "'" then
                    reads <- Map.add $"{q}.{n}" env.Variables[$"{q}.{n}"] reads
                    Some x
                else Some (read x $"{q}.{n}")
            | _ -> None)
    let home (locals: Set<string>) (e: Expr) : Expr =
        let e = qualified e
        let names = collectFreeVars Set.empty e |> Set.filter (fun n -> not (locals.Contains n) && env.Variables.ContainsKey n)
        Blade.Unfold.substFree (names |> Seq.map (fun n -> (n, read e n)) |> Map.ofSeq) e
    let own = env.LocalTypeNames |> Map.toList
    let ownIdents = own |> List.map snd |> Set.ofList
    let defs =
        env.TypeDefs |> Map.map (fun _ info ->
            match info with
            | TDIStruct (ident, ps, fields, constraints) when not constraints.IsEmpty ->
                let read = if ownIdents.Contains ident then home (fields |> List.map fst |> Set.ofList) else qualified
                TDIStruct (ident, ps, fields, constraints |> List.map read)
            | _ -> info)
    // the bounds of an alias; the types around them are read from TypeDefs
    let rec bounds (t: TypeExpr) : TypeExpr option =
        match resolveSurfaceAlias env 8 t with
        | TyArray (elem, ixs) -> bounds elem |> Option.map (fun elem -> TyArray (elem, ixs))
        | TyBounded (inner, lo, hi) ->
            // (an endpoint the compiler knows is its value: a static fold of the importer reads it too)
            let endpoint = Blade.TypeCheckInfer.foldedEndpoint env >> home Set.empty
            Some (TyBounded (inner, Option.map endpoint lo, Option.map endpoint hi))
        | _ -> None
    let aliases =
        own |> List.choose (fun (source, ident) ->
            if env.SurfaceAliases.ContainsKey ident then bounds (TyNamed (source, [])) |> Option.map (fun b -> (ident, b))
            else None)
        |> Map.ofList
    let foldable = StaticEval.knownBuiltinNames ()
    // None = it reads something with no literal (a static function): the struct
    // is then no index type in an importer, which refuses `range<..>` of it
    let foldedDomain (info: StaticEval.StructStaticInfo) : StaticEval.StructStaticInfo option =
        let fields = Set.ofList info.Fields
        let literal (v: int64) =
            let magnitude (n: int64) = mkExpr noSpan (ExprKind.ExprLit (LitInt n))
            if v < 0L then mkExpr noSpan (ExprKind.ExprUnaryOp (OpNeg, magnitude (-v))) else magnitude v
        let literals =
            env.StaticValues |> Map.toSeq
            |> Seq.choose (fun (n, v) ->
                match v with
                | _ when fields.Contains n -> None
                | StaticEval.SVInt k -> Some (n, literal k)
                | StaticEval.SVInt32 k -> Some (n, literal (int64 k))
                | StaticEval.SVNat32 k -> Some (n, literal (int64 k))
                | StaticEval.SVNat64 k when k <= uint64 System.Int64.MaxValue -> Some (n, literal (int64 k))
                | StaticEval.SVFloat f -> Some (n, mkExpr noSpan (ExprKind.ExprLit (LitFloat f)))
                | StaticEval.SVBool b -> Some (n, mkExpr noSpan (ExprKind.ExprLit (LitBool b)))
                | _ -> None)
            |> Map.ofSeq
        let mutable closed = true
        let fold (e: Expr) =
            let e = Blade.Unfold.substFree literals e
            if not (Set.isSubset (StaticEval.collectFreeNames e) (Set.union fields foldable)) then closed <- false
            e
        let axis (t: TypeExpr) =
            match t with
            | TyNamed (("Nat" | "Nat32" | "Nat64") as n, [ TyNamed (a, []) ]) ->
                (match env.LocalTypeNames.TryFind a |> Option.orElse (env.ImportedTypeNames.TryFind a) with
                 | Some ident -> TyNamed (n, [ TyNamed (ident, []) ])
                 | None -> t)
            | _ -> t
        let folded =
            { info with
                Conjuncts = List.map fold info.Conjuncts
                Declared = List.map fold info.Declared
                FieldDecls =
                    info.FieldDecls |> List.map (fun f ->
                        { f with
                            Type = axis f.Type
                            Bound = f.Bound |> Option.map (fun b -> { b with Lo = Option.map fold b.Lo; Hi = Option.map fold b.Hi }) }) }
        if closed then Some folded else None
    let structs =
        own |> List.choose (fun (source, ident) ->
            match Map.tryFind source env.StructStatics, Map.tryFind ident env.TypeDefs with
            | Some info, Some (TDIStruct (_, _, _, _)) when info.IsStatic -> foldedDomain info |> Option.map (fun i -> (ident, i))
            | _ -> None)
        |> Map.ofList
    { Defs = defs; Aliases = aliases; Structs = structs; Reads = reads }

/// One module of the pass. `exported`: what the modules before it export, by
/// module and name. Returns the module's declarations and its own exports.
/// `defaulted`: per module, the callables it exports that take a DEFAULT
/// argument (this module's are returned too).
let private instantiateModuleLambdaKernels (elsewhere: string -> (string * Located<Decl> list) list)
                                           (exported: Map<string, Map<string, ExportedLambda>>)
                                           (defaulted: Map<string, Set<string>>)
                                           (typeNames: Map<string, ModuleTypeNames>)
                                           (modul: ModuleDecl)
                                           : Located<Decl> list * Map<string, ExportedLambda> * Set<string> =
    let imports, decls = modul.Imports, modul.Decls
    let mapPre = Blade.Unfold.mapExprPre
    let scopesOf (d: Decl) : Expr list =
        let fnScopes (f: FunctionDecl) = f.Body :: (f.Params |> List.choose (_.Default))
        match d with
        | DeclLet b | DeclStatic b -> [ b.Value ]
        | DeclFunction f -> fnScopes f
        | DeclImpl impl -> impl.Methods |> List.collect fnScopes
        | DeclType (TyDeclStruct (_, _, _, cs, _)) | DeclType (TyDeclMutualGroup (_, cs)) -> cs
        | DeclType _ | DeclInterface _ | DeclUnit _ | DeclImport _ -> []
    // every name the module ASSIGNS (the shared test, G448)
    let assigned = Blade.Unfold.assignedNamesOf decls
    // every name any binder of declaration `d` binds (a superset is safe)
    let bindersOf (d: Decl) : System.Collections.Generic.HashSet<string> =
        let acc = System.Collections.Generic.HashSet<string>()
        (match d with
         | DeclFunction f -> for p in f.Params do acc.Add p.Name |> ignore
         | DeclImpl impl -> for m in impl.Methods do for p in m.Params do acc.Add p.Name |> ignore
         | _ -> ())
        let rec stmts (ss: Stmt list) =
            for s in ss do
                match unwrapStmt s with
                | StmtLet b -> for n in patternNames b.Pattern do acc.Add n |> ignore
                | StmtForIn (v, _, body) -> acc.Add v |> ignore; stmts body
                | _ -> ()
        for e in scopesOf d do
            mapPre (fun x ->
                (match x.Kind with
                 | ExprKind.ExprLambda (ps, _, _) -> for p in ps do acc.Add p.Name |> ignore
                 | ExprKind.ExprLet (b, _) -> for n in patternNames b.Pattern do acc.Add n |> ignore
                 | ExprKind.ExprMatch (_, cases) -> for c in cases do for n in patternNames c.Pattern do acc.Add n |> ignore
                 | ExprKind.ExprBlock (ss, _) -> stmts ss
                 | ExprKind.ExprRecArray def ->
                     acc.Add def.Name |> ignore
                     acc.Add def.PrefixVar |> ignore
                     acc.Add def.StepVar |> ignore
                     def.StepRest |> List.iter (fun n -> acc.Add n |> ignore)
                     (match def.SeedArm with Some (v, _) -> acc.Add v |> ignore | None -> ())
                 | _ -> ())
                None) e |> ignore
        acc
    let introduces = introducedNames
    // a TYPE, unit or import declaration can change what an ANNOTATION of
    // the lambda (`lambda(x: T)`) means; the free-name walk does not see
    // annotations, so such a declaration ends every earlier candidate's reach
    let typeLevel (d: Decl) =
        match d with
        | DeclType _ | DeclUnit _ | DeclImport _ | DeclInterface _ -> true
        | _ -> false
    // same-module functions with a DEFAULT argument: a call that omits it
    // elaborates the default expression at the call site, a dependency the
    // free-name walk does not see -- a lambda calling one is not spliced
    // (a let-bound lambda with a default too, and an imported one:
    // namesUnknownImport; a module importing names wholesale is left as it is)
    let withDefaults =
        decls |> List.choose (fun ld ->
            match ld.Value with
            | DeclFunction f when f.Params |> List.exists (_.Default.IsSome) -> Some f.Name
            | DeclLet b | DeclStatic b ->
                (match b.Pattern.Kind, b.Value.Kind with
                 | PatternKind.PatVar n, ExprKind.ExprLambda (ps, _, _) when ps |> List.exists (_.Default.IsSome) -> Some n
                 | _ -> None)
            | _ -> None)
        |> Set.ofList
    let importsAll =
        imports |> List.exists (fun i ->
            match i.Items with
            | None -> true
            | Some items -> items |> List.exists (function ImportHiding _ -> true | ImportName _ -> false))
    let imported =
        (imports |> List.collect (fun i ->
            (match i.Alias with Some a -> [ a ] | None -> [])
            @ (match i.Items with
               | Some items -> items |> List.choose (function ImportName n -> Some n | ImportHiding _ -> None)
               | None -> [])
            @ [ String.concat "." i.Module; List.last i.Module ]))
        @ (decls |> List.collect (fun ld ->
            match ld.Value with
            | DeclImport _ -> introduces ld.Value
            | _ -> []))
        |> Set.ofList
    // An imported callee is judged as one of this module: a program module's
    // export that takes no default may be named by a spliced lambda; a name of
    // any other module (a provider, a built-in one) may not.
    let namesUnknownImport (free: Set<string>) (lambda: Expr) : bool =
        let used = Set.intersect free imported
        not used.IsEmpty
        && (let qualified, selective =
                decls |> List.fold (fun (q, s) ld ->
                    match ld.Value with
                    | DeclImport (qn, style) ->
                        (match Map.tryFind (String.concat "." qn) defaulted, style with
                         | Some ds, ImportQualified alias -> Map.add (alias |> Option.defaultValue (List.last qn)) ds q, s
                         | Some ds, ImportSelective ids -> q, ids |> List.fold (fun s n -> Map.add n ds s) s
                         | None, _ -> q, s)
                    | _ -> q, s) (Map.empty, Map.empty)
            let plain (n: string) = match Map.tryFind n selective with Some ds -> not (ds.Contains n) | None -> false
            // every qualified read, taken out; a use of an alias left is not a read of a member
            let mutable known = true
            let rest =
                mapPre (fun x ->
                    match x.Kind with
                    | ExprKind.ExprField ({ Kind = ExprKind.ExprVar a }, n) when used.Contains a ->
                        (match Map.tryFind a qualified with
                         | Some ds when not (ds.Contains n) -> ()
                         | _ -> known <- false)
                        Some (inheritSpan x (ExprLit (LitBool true)))
                    | _ -> None) lambda
            not (known && (Set.intersect imported (collectFreeVars Set.empty rest) |> Set.forall plain)))
    let arr = List.toArray decls
    let brought = importedTypeNames typeNames modul
    let crossing = crossingTypesOf brought.Units (brought.Types - brought.Units) decls
    // A splice must not detach an application from the one lambda value
    // retained by an alias, argument, tuple member or capture (formalism 4.3).
    // Erase only the kernel occurrences this pass can actually replace, then
    // use the shared binder-aware free-name walk on what remains. A direct call
    // keeps no value (G205: the calls left after the splice make the binding a
    // generic declaration, generalizeArrowLetLambdas).
    let retainsValueIn (later: Located<Decl> seq) (typeLevel: Decl -> bool) (neverSpliced: bool) name arity dependencies =
        let erase (k: Expr) =
            match k.Kind with
            | ExprKind.ExprVar n when n = name -> inheritSpan k (ExprLit (LitBool true))
            | _ -> k
        let rec strip (e: Expr) : Expr = mapPre owned e
        and owned (e: Expr) : Expr option =
            let re k = Some (inheritSpan e k)
            match e.Kind with
            | ExprKind.ExprBinOp (m, OpApply, l, r) -> re (ExprBinOp (m, OpApply, strip l, strip (erase r)))
            | ExprKind.ExprObjectFor k -> re (ExprObjectFor (strip (erase k)))
            | ExprKind.ExprReduce (a, k, init, ax) -> re (ExprReduce (strip a, strip (erase k), Option.map strip init, ax))
            | ExprKind.ExprReynolds (k, anti) -> re (ExprReynolds (strip (erase k), anti))
            | ExprKind.ExprSort (a, k) -> re (ExprSort (strip a, strip (erase k)))
            | ExprKind.ExprMask (a, k) -> re (ExprMask (strip a, strip (erase k)))
            | _ -> None
        let mutable reachable = true
        let mutable retained = false
        for ld in later do
            let d = ld.Value
            let intro = introduces d |> Set.ofList
            if typeLevel d || not (Set.isEmpty (Set.intersect dependencies intro)) then reachable <- false
            let binders = bindersOf d
            let canSplice = neverSpliced || (reachable && not (dependencies |> Set.exists binders.Contains))
            // (a parameter of the same name is another value)
            let bound =
                match d with
                | DeclFunction f -> f.Params |> List.map _.Name |> Set.ofList
                | _ -> Set.empty
            let rec dropCalls (x: Expr) : Expr option =
                match x.Kind with
                | ExprKind.ExprApp ({ Kind = ExprKind.ExprVar n }, args)
                        // (a partial application keeps the lambda in a closure)
                        when n = name && args.Length >= arity && not (args |> List.exists _.Kind.IsExprWildcard) ->
                    Some (inheritSpan x (ExprKind.ExprTuple (args |> List.map (mapPre dropCalls))))
                | _ -> None
            for scope in scopesOf d do
                let remaining = mapPre dropCalls (if canSplice then strip scope else scope)
                if (collectFreeVars bound remaining).Contains name then retained <- true
        retained
    // An importer's `import` lines are not declarations of the program written
    // as one module, so they end no imported lambda's reach by themselves.
    let importedTypeLevel (d: Decl) = match d with DeclImport _ -> false | _ -> typeLevel d
    let retainsValue start name arity dependencies (export: ExportedLambda option) =
        retainsValueIn (Seq.skip (start + 1) arr) typeLevel false name arity dependencies
        || (elsewhere name |> List.exists (fun (local, ds) ->
                match export with
                | Some x ->
                    let deps = if local.Contains "." then x.OuterNames else Set.add local x.OuterNames
                    retainsValueIn ds importedTypeLevel false local arity deps
                // (a kernel use that cannot be spliced over there is no reason
                // to stop splicing the ones here)
                | None -> retainsValueIn ds importedTypeLevel true local arity Set.empty))
    // a name another module assigns holds no one lambda (or captured value)
    let assignedElsewhere (name: string) =
        elsewhere name |> List.exists (fun (local, ds) -> (Blade.Unfold.assignedNamesOf ds).Contains local)
    // CANDIDATES are processed in declaration order over the REWRITTEN
    // declarations, so a candidate spliced into a later candidate's body is
    // already expanded when that one is spliced (any nesting depth).
    let cur = Array.copy arr
    let live = System.Collections.Generic.List<LiveLambda>()
    let hidden = System.Collections.Generic.HashSet<QualifiedName>()
    for j in 0 .. arr.Length - 1 do
        // a declaration that introduces a name a live candidate depends on
        // (or any type-level declaration) ends that candidate's reach,
        // including at this declaration itself
        let intro = introduces (arr[j].Value) |> Set.ofList
        live.RemoveAll(fun c ->
            (if c.Imported then importedTypeLevel (arr[j].Value) else typeLevel (arr[j].Value))
            || not (Set.isEmpty (Set.intersect c.Names intro))) |> ignore
        // an import brings the lambdas its module exports, spelled as the
        // importer spells them
        (match arr[j].Value with
         | DeclImport (qn, style) ->
             for KeyValue (name, x) in (Map.tryFind (String.concat "." qn) exported |> Option.defaultValue Map.empty) do
                 let qualifiedAs =
                     match style with
                     | ImportQualified alias -> Some (alias |> Option.defaultValue (List.last qn))
                     | ImportSelective ids -> if List.contains name ids then None else Some ""
                 // (an intrinsic the importer has redefined is not the lambda's)
                 let redefined = arr |> Seq.truncate j |> Seq.exists (fun d -> introduces d.Value |> List.exists x.OuterNames.Contains)
                 if qualifiedAs <> Some "" && not redefined then
                     let through =
                         match qualifiedAs with
                         | Some a when qn = x.Owner -> a
                         | _ -> hiddenAliasOf x.Owner
                     let readsHome = x.NamesTypes || not x.OwnNames.IsEmpty
                     let text =
                         if not readsHome then x.Source
                         else
                             let read (n: string) =
                                 inheritSpan x.Source (ExprKind.ExprField (inheritSpan x.Source (ExprKind.ExprVar through), n))
                             // (it crossed when it was exported, so it has a qualified spelling)
                             let source = qualifiedText x.Crossing through x.Source |> Option.map fst |> Option.defaultValue x.Source
                             Blade.Unfold.substFree (x.OwnNames |> Seq.map (fun n -> (n, read n)) |> Map.ofSeq) source
                     live.Add
                         { Key = (match qualifiedAs with Some a -> $"{a}.{name}" | None -> name)
                           Names =
                               Set.unionMany
                                   [ (if qualifiedAs.IsNone then Set.singleton name else Set.empty)
                                     (if readsHome then Set.singleton through else Set.empty)
                                     x.OuterNames ]
                           Text = text
                           Pat = x.Binding
                           Through =
                               (if readsHome && through = hiddenAliasOf x.Owner then Some x.Owner else None)
                           Imported = true
                           Export = Some x }
         | _ -> ())
        if live.Count > 0 then
            let binders = bindersOf (arr[j].Value)
            let here =
                live
                |> Seq.filter (fun c -> not (c.Names |> Set.exists binders.Contains))
                |> Seq.map (fun c -> (c.Key, c))
                |> Map.ofSeq
            if not here.IsEmpty then
                let find (k: Expr) : LiveLambda option =
                    match k.Kind with
                    | ExprKind.ExprVar n -> Map.tryFind n here
                    | ExprKind.ExprField ({ Kind = ExprKind.ExprVar a }, n) -> Map.tryFind $"{a}.{n}" here
                    | _ -> None
                let splice (k: Expr) : Expr option =
                    find k |> Option.map (fun c ->
                        (try splicedLambdaBindings.AddOrUpdate(c.Pat, box true) with _ -> ())
                        c.Through |> Option.iter (hidden.Add >> ignore)
                        { c.Text with Span = k.Span })
                let rec rw (x: Expr) : Expr = mapPre f x
                and f (x: Expr) : Expr option =
                    let re k = Some (inheritSpan x k)
                    let kern (k: Expr) = match splice k with Some s -> s | None -> rw k
                    match x.Kind with
                    | ExprKind.ExprBinOp (m, OpApply, l, r) when (splice r).IsSome -> re (ExprBinOp (m, OpApply, rw l, kern r))
                    | ExprKind.ExprObjectFor k when (splice k).IsSome -> re (ExprObjectFor (kern k))
                    | ExprKind.ExprReduce (a, k, init, ax) when (splice k).IsSome ->
                        re (ExprReduce (rw a, kern k, Option.map rw init, ax))
                    | ExprKind.ExprReynolds (k, anti) when (splice k).IsSome -> re (ExprReynolds (kern k, anti))
                    | ExprKind.ExprSort (a, k) when (splice k).IsSome -> re (ExprSort (rw a, kern k))
                    | ExprKind.ExprMask (a, p) when (splice p).IsSome -> re (ExprMask (rw a, kern p))
                    | _ -> None
                let rwFn (fd: FunctionDecl) =
                    { fd with Body = rw fd.Body
                              Params = fd.Params |> List.map (fun p -> { p with Default = Option.map rw p.Default }) }
                let v =
                    match cur[j].Value with
                    | DeclLet b -> DeclLet { b with Value = rw b.Value }
                    | DeclStatic b -> DeclStatic { b with Value = rw b.Value }
                    | DeclFunction fd -> DeclFunction (rwFn fd)
                    | DeclImpl impl -> DeclImpl { impl with Methods = impl.Methods |> List.map rwFn }
                    | other -> other
                cur[j] <- { cur[j] with Value = v }
        // this declaration as a candidate, its (rewritten) source
        match cur[j].Value with
        | DeclLet b when b.Mutability = BindLet && b.Type.IsNone ->
            (match b.Pattern.Kind, b.Value.Kind with
             | PatternKind.PatVar name, ExprKind.ExprLambda (parms, _, _) when not parms.IsEmpty ->
                 let free = collectFreeVars Set.empty b.Value
                 let export =
                     let hiddenAlias = hiddenAliasOf modul.Name
                     qualifiedText crossing hiddenAlias b.Value |> Option.bind (fun (spelled, namesTypes) ->
                         // (the free names of the QUALIFIED text: a match arm `Red`
                         // of the source reads as a binder of `Red`)
                         let free = collectFreeVars Set.empty spelled
                         let own = arr |> Seq.collect (fun d -> introduces d.Value) |> Set.ofSeq |> Set.intersect free
                         // names of the module that are not VALUES (a unit) are
                         // read by other rules there; a constructor, and a type
                         // given as an argument (`segments(A)`), is read through
                         // the import as a value is
                         let values =
                             arr |> Seq.collect (fun d ->
                                 match d.Value with
                                 | DeclLet _ | DeclStatic _ | DeclFunction _ -> introduces d.Value
                                 | _ -> [])
                             |> Set.ofSeq
                             |> Set.union crossing.Ctors
                             |> Set.union crossing.Types
                         // (a text that itself reads another module through a
                         // synthetic import has no reading where there is none)
                         let throughHidden = free |> Set.exists (fun n -> n.EndsWith "'")
                         if Set.isSubset own values && Set.isEmpty (Set.intersect free imported) && not throughHidden then
                             Some { Source = b.Value; Binding = b.Pattern; Owner = modul.Name
                                    Crossing = crossing; NamesTypes = namesTypes
                                    OwnNames = own; OuterNames = free - own }
                         else None)
                 if not (importsAll || free.Contains name || assigned.Contains name
                         || (free |> Set.exists assigned.Contains)
                         || (free |> Set.exists withDefaults.Contains)
                         || namesUnknownImport free b.Value
                         || assignedElsewhere name || (free |> Set.exists assignedElsewhere)
                         || retainsValue j name parms.Length (Set.add name free) export) then
                     live.Add
                         { Key = name; Names = Set.add name free; Text = b.Value; Pat = b.Pattern
                           Through = None; Imported = false; Export = export }
             | _ -> ())
        | _ -> ()
    let exports =
        live |> Seq.choose (fun c ->
            match c.Export with
            | Some x when not (c.Key.Contains ".") -> Some (c.Key, x)
            | _ -> None)
        |> Map.ofSeq
    let synthetic =
        hidden |> Seq.choose (fun owner ->
            let alias = hiddenAliasOf owner
            let present =
                cur |> Array.exists (fun d ->
                    match d.Value with
                    | DeclImport (qn, ImportQualified (Some a)) -> qn = owner && a = alias
                    | _ -> false)
            if present then None else Some { Value = DeclImport (owner, ImportQualified (Some alias)); Span = noSpan })
        |> List.ofSeq
    let reexported =
        decls |> List.collect (fun d ->
            match d.Value with
            | DeclImport (qn, ImportSelective ids) ->
                (match Map.tryFind (String.concat "." qn) defaulted with
                 | Some ds -> ids |> List.filter ds.Contains
                 | None -> [])
            | _ -> [])
        |> Set.ofList
    synthetic @ List.ofArray cur, exports, Set.union withDefaults reexported

/// The pass over a program, its modules in dependency order (an importer after
/// what it imports: ModuleResolve).
let private instantiateLetLambdaKernels (program: Program) : Program =
    let program = program |> reynoldsLetsAsLambdas |> reassignedKernelsAsCalls
    let elsewhere = usesElsewhere program
    let modules, _ =
        program.Modules |> List.mapFold (fun (exported, defaulted, typeNames) m ->
            let key = String.concat "." m.Name
            let decls, exports, withDefaults = instantiateModuleLambdaKernels (elsewhere m) exported defaulted typeNames m
            { m with Decls = decls },
            (Map.add key exports exported, Map.add key withDefaults defaulted, Map.add key (importedTypeNames typeNames m) typeNames))
            (Map.empty, Map.empty, Map.empty)
    { program with Modules = modules }

// ---- THE NEVER-WRITTEN PROOF: what one declaration's text says --------------

/// The value names a declaration binds.
let private neverWrittenBinders (d: Decl) : string list =
    match d with
    | DeclLet b | DeclStatic b -> patternNames b.Pattern |> List.filter (fun n -> n <> "_")
    | DeclFunction f -> [ f.Name ]
    | DeclImpl impl -> impl.Methods |> List.map (_.Name)
    | _ -> []

/// `visit` at every expression node. mapExprPre does not descend into a
/// lambda's parameter DEFAULTS, an align's pad expression or a halo's offsets
/// (Codex review of this rule, finding 2: a write inside a default escaped),
/// so those are walked here.
let rec private visitEveryExpr (visit: Expr -> unit) (e: Expr) : unit =
    Blade.Unfold.mapExprPre (fun x ->
        visit x
        (match x.Kind with
         | ExprKind.ExprLambda (ps, _, _) -> for p in ps do Option.iter (visitEveryExpr visit) p.Default
         | ExprKind.ExprAlign (_, Some { Boundary = Ast.BoundaryMode.BndPad p }) -> visitEveryExpr visit p
         | ExprKind.ExprHalo (_, offsets) -> visitEveryExpr visit offsets
         | _ -> ())
        None) e |> ignore

/// The parameters of one declaration (its own and those of every lambda in it)
/// that are ARRAYS BY THEIR ANNOTATION, so that `a(i)` reads a cell: an
/// unannotated parameter's `a(i)` may call a function (gap G612). Fail closed:
/// a name must be an array wherever a parameter binds it, and no `let`, `match`
/// or `for` may bind it too. An element type that does not spell a number
/// (`T^1`, a type alias) may be a function, so the name is dropped when the
/// text could apply a CELL of it: `a(i)(x)`, a cell in a kernel position, or a
/// `let` of a cell that is applied later.
let private arrayParameterNames (d: Decl) (scopes: (Set<string> * Expr) list) : Set<string> =
    // Some true: numbers; Some false: an array of anything; None: no array
    let elementOf (t: TypeExpr option) : bool option =
        let number (e: TypeExpr) =
            match e with
            | TyInt32 | TyInt64 | TyFloat32 | TyFloat64 | TyComplex64 | TyComplex128 | TyBool -> true
            | TyNamed (n, _) -> isBuiltinScalar n
            | _ -> false
        match t with
        | Some (TyArray (e, _ :: _)) -> Some (number e)
        | Some (TyVar (_, Some k)) when k >= 1 -> Some false
        | Some (TyAbstractArray (e, { Kind = ExprKind.ExprLit (LitInt k) }, _)) when k >= 1L -> Some (number e)
        | _ -> None
    let declared = ResizeArray<string * bool option>()
    let rebound = System.Collections.Generic.HashSet<string>()
    let applied = System.Collections.Generic.HashSet<string>()
    let cellUse = System.Collections.Generic.HashSet<string>()
    let cellLets = ResizeArray<string * string list>()
    let rec cellOf (e: Expr) =
        match e.Kind with
        | ExprKind.ExprApp ({ Kind = ExprKind.ExprVar n }, _) -> Some n
        | ExprKind.ExprApp (h, _) | ExprKind.ExprTyped (h, _) -> cellOf h
        | _ -> None
    let useCell (e: Expr) = cellOf e |> Option.iter (cellUse.Add >> ignore)
    let bindLet (b: Binding) =
        let names = patternNames b.Pattern
        for n in names do rebound.Add n |> ignore
        cellOf b.Value |> Option.iter (fun a -> cellLets.Add ((a, names)))
    let rec stmts (ss: Stmt list) =
        for s in ss do
            match unwrapStmt s with
            | StmtLet b -> bindLet b
            | StmtForIn (v, _, body) -> rebound.Add v |> ignore; stmts body
            | _ -> ()
    let functionParams (f: FunctionDecl) = for p in f.Params do declared.Add ((p.Name, elementOf p.Type))
    (match d with
     | DeclFunction f -> functionParams f
     | DeclImpl impl -> impl.Methods |> List.iter functionParams
     | _ -> ())
    for (_, e) in scopes do
        visitEveryExpr (fun x ->
            match x.Kind with
            | ExprKind.ExprLambda (ps, _, _) -> for p in ps do declared.Add ((p.Name, elementOf p.Type))
            | ExprKind.ExprLet (b, _) -> bindLet b
            | ExprKind.ExprMatch (_, cases) -> for c in cases do for n in patternNames c.Pattern do rebound.Add n |> ignore
            | ExprKind.ExprBlock (ss, _) -> stmts ss
            | ExprKind.ExprApp ({ Kind = ExprKind.ExprVar n }, _) -> applied.Add n |> ignore
            | ExprKind.ExprApp (h, _) -> useCell h
            | ExprKind.ExprBinOp (_, (OpApply | OpBind | OpFunctor | OpComposeObj | OpComposeMeth | OpCompose), l, r) -> useCell l; useCell r
            | ExprKind.ExprObjectFor k | ExprKind.ExprReynolds (k, _) | ExprKind.ExprReduce (_, k, _, _)
            | ExprKind.ExprSort (_, k) | ExprKind.ExprMask (_, k) -> useCell k
            | ExprKind.ExprFor (src, _, k) ->
                (match src with ForKernel k -> useCell k | ForArrays _ -> ())
                Option.iter useCell k
            | _ -> ()) e
    for (a, names) in cellLets do
        if names |> List.exists applied.Contains then cellUse.Add a |> ignore
    declared
    |> Seq.groupBy fst
    |> Seq.choose (fun (n, uses) ->
        let elements = uses |> Seq.map snd |> List.ofSeq
        let numbers = elements |> List.forall ((=) (Some true))
        if elements |> List.forall Option.isSome && not (rebound.Contains n) && (numbers || not (cellUse.Contains n)) then Some n
        else None)
    |> Set.ofSeq

/// (holds an assignment to anything, a recursive array or a call through one
/// of its parameters; names a qualified name). `arrays`: the parameters whose
/// application is a read (arrayParameterNames).
let private assignsAnything (arrays: Set<string>) (scopes: (Set<string> * Expr) list) : bool * bool =
    let mutable assigns = false
    let mutable qualified = false
    // A call through a parameter is unresolved here and counts as a write
    // (G510; stricter than the IR alias proof, which judges the code where
    // it is passed). Track lambda parameters as well as the declaration's
    // parameters; an application of one whose annotation is an array is a
    // read (G612). A parameter handed on as a kernel (`<@> k`) is no write
    // here: a function value writes only what its own declaration names, and
    // that declaration is judged (G1524).
    let parameterNames =
        let mutable all = scopes |> List.map fst |> Set.unionMany
        for (_, e) in scopes do
            Blade.Unfold.mapExprPre (fun x ->
                match x.Kind with
                | ExprKind.ExprLambda (ps, _, _) ->
                    all <- Set.union all (ps |> List.map _.Name |> Set.ofList)
                    None
                | _ -> None) e |> ignore
        Set.difference all arrays
    let rec stmts (ss: Stmt list) =
        for s in ss do
            match unwrapStmt s with
            | StmtAssign _ -> assigns <- true
            | StmtForIn (_, _, body) -> stmts body
            | _ -> ()
    for (_, e) in scopes do
        visitEveryExpr (fun x ->
            match x.Kind with
            | ExprKind.ExprAssign _ | ExprKind.ExprRecArray _ -> assigns <- true
            | ExprKind.ExprApp ({ Kind = ExprKind.ExprVar n }, _) when parameterNames.Contains n -> assigns <- true
            | ExprKind.ExprBlock (ss, _) -> stmts ss
            | ExprKind.ExprQualified _ -> qualified <- true
            | _ -> ()) e
    (assigns, qualified)

// ---- ...and across an import (L14, G610) ------------------------------------
//
// A declaration that names another module's code was declined whole ("its
// writes are not judged here"), so `let R2 = R` lost `R`'s identity in every
// program whose kernel calls `stats.mean`. The other module's SOURCE is part of
// the program (TypeEnv.ProgramModules), so its declarations are judged by the
// same syntactic closure: the imported name's declaration and everything it
// reaches, through further imports too, must write nothing at all.
//
// STRICTER than the same-module rule, because the read-only alias plan must
// agree (Optimize.recordAliasIdentity: a disagreement is BL9001) and it
// resolves call heads by callable id, through the module's own `let` aliases
// only. So, over everything a declaration that crosses an import reaches, a
// call or a kernel position whose callee the text does not name as a declared
// function, a lambda written there or an operator is a possible write
// (`unresolvedCallee`), and so is an imported `let` that is neither plain data
// nor a lambda written there (`isNamedLambda`): a call's result, a loop object,
// an uncomputed map.

/// What a module's imports bind: the aliases and the selected names of the
/// PROGRAM's modules, and the names of every other import (a provider, a
/// built-in module), whose code no one can judge here.
type private ImportScope =
    { Qualified: Map<string, string>
      Selected: Map<string, string>
      Unjudged: Set<string> }

let private importScopeOf (programModules: Set<string>) (decls: Located<Decl> list) (imports: ImportDecl list) : ImportScope =
    let bind (n: string) (target: string) (known: Map<string, string>) (scope: ImportScope) : Map<string, string> * ImportScope =
        match Map.tryFind n known with
        | Some other when other <> target -> known, { scope with Unjudged = scope.Unjudged.Add n }
        | _ -> Map.add n target known, scope
    let scope0 =
        { Qualified = Map.empty
          Selected = Map.empty
          Unjudged =
              imports |> List.collect (fun i ->
                  (match i.Alias with Some a -> [ a ] | None -> [])
                  @ (match i.Items with
                     | Some items -> items |> List.choose (fun it -> match it with ImportName n -> Some n | ImportHiding _ -> None)
                     | None -> [])
                  @ [ String.concat "." i.Module; List.last i.Module ])
              |> Set.ofList }
    decls |> List.fold (fun scope d ->
        match d.Value with
        | DeclImport (qn, style) ->
            let target = String.concat "." qn
            if not (programModules.Contains target) then
                { scope with Unjudged = Set.union scope.Unjudged (Set.ofList (introducedNames d.Value)) }
            else
                match style with
                | ImportQualified alias ->
                    let q, scope = bind (alias |> Option.defaultValue (List.last qn)) target scope.Qualified scope
                    { scope with Qualified = q }
                | ImportSelective ids ->
                    ids |> List.fold (fun scope n ->
                        let s, scope = bind n target scope.Selected scope
                        { scope with Selected = s }) scope
        | _ -> scope) scope0

/// A qualified read of a program module (`Lib.f`, parsed as a field read of the
/// alias) as ONE variable spelled `Lib.f`, which no binder can introduce: the
/// checker resolves the qualified name first too, whatever the alias names.
let private flattenQualifiedReads (scope: ImportScope) (e: Expr) : Expr =
    if scope.Qualified.IsEmpty then e
    else
        Blade.Unfold.mapExprPre (fun x ->
            match x.Kind with
            | ExprKind.ExprField ({ Kind = ExprKind.ExprVar a }, n) when scope.Qualified.ContainsKey a ->
                Some (inheritSpan x (ExprKind.ExprVar $"{a}.{n}"))
            | _ -> None) e

/// The first callee of a declaration that its text does not resolve, described;
/// and every name it applies. A head is resolved when it is a name no binder of
/// the declaration binds (its declaration is judged where the name leads), a
/// lambda written there, or a local array (`arrays`: a parameter annotated as
/// one) read by position; a kernel position when it holds one of the first two
/// or an operator.
let private unresolvedCallee (arrays: Set<string>) (scopes: (Set<string> * Expr) list) : string option * Set<string> =
    let locals = System.Collections.Generic.HashSet<string>()
    let maybeCallable = System.Collections.Generic.HashSet<string>()
    let bindOpen (n: string) = locals.Add n |> ignore; (if not (arrays.Contains n) then maybeCallable.Add n |> ignore)
    let rec isArrayValue (e: Expr) =
        match e.Kind with
        | ExprKind.ExprTyped (_, TyArray _) -> true
        | ExprKind.ExprTyped (x, _) -> isArrayValue x
        | ExprKind.ExprCompute _ | ExprKind.ExprArrayLit _ | ExprKind.ExprDotDot _ | ExprKind.ExprRange _
        | ExprKind.ExprReverse _ | ExprKind.ExprTranspose _ | ExprKind.ExprDecompact _ | ExprKind.ExprGram _
        | ExprKind.ExprGramApply _ | ExprKind.ExprStack _ | ExprKind.ExprJoin _ | ExprKind.ExprSubset _ | ExprKind.ExprSort _
        | ExprKind.ExprUnique _ | ExprKind.ExprMask _ | ExprKind.ExprUnaryOp _
        | ExprKind.ExprBinOp (_, (OpAdd | OpSub | OpMul | OpDiv | OpMod | OpCaret), _, _) -> true
        | _ -> false
    let bindLet (b: Binding) =
        let isArray =
            (match b.Pattern.Kind with PatternKind.PatVar _ -> true | _ -> false)
            && ((match b.Type with Some (TyArray _) -> true | _ -> false) || isArrayValue b.Value)
        for n in patternNames b.Pattern do
            if isArray then locals.Add n |> ignore else bindOpen n
    let rec stmts (ss: Stmt list) =
        for s in ss do
            match unwrapStmt s with
            | StmtLet b -> bindLet b
            | StmtForIn (v, _, body) -> bindOpen v; stmts body
            | _ -> ()
    for (bound, e) in scopes do
        for n in bound do bindOpen n
        visitEveryExpr (fun x ->
            match x.Kind with
            | ExprKind.ExprLambda (ps, _, _) -> for p in ps do bindOpen p.Name
            | ExprKind.ExprLet (b, _) -> bindLet b
            | ExprKind.ExprMatch (_, cases) -> for c in cases do for n in patternNames c.Pattern do bindOpen n
            | ExprKind.ExprBlock (ss, _) -> stmts ss
            | _ -> ()) e
    let mutable why : string option = None
    let mutable applied = Set.empty
    let stop (text: string) = if why.IsNone then why <- Some text
    let rec isCode (e: Expr) =
        match e.Kind with
        | ExprKind.ExprVar n -> not (locals.Contains n)
        | ExprKind.ExprLambda _ | ExprKind.ExprSection _ | ExprKind.ExprPartialApp _ | ExprKind.ExprMethodFor _ -> true
        | ExprKind.ExprObjectFor k | ExprKind.ExprReynolds (k, _) -> isCode k
        // (each side is judged at its own node)
        | ExprKind.ExprBinOp (_, op, _, _) ->
            (match op with
             | OpApply | OpBind | OpParallel | OpFusion | OpArrayProd | OpFunctor | OpChoice | OpFallback
             | OpComposeObj | OpComposeMeth | OpCompose -> true
             | _ -> false)
        | _ -> false
    // `object_for(k) <@> A`: the right operand is data; under any other loop it
    // may be the kernel.
    let rec takesArrays (e: Expr) =
        match e.Kind with
        | ExprKind.ExprObjectFor _ -> true
        | ExprKind.ExprBinOp (_, OpComposeObj, l, _) -> takesArrays l
        | _ -> false
    // Forms that are operands of a loop, never its kernel.
    let isOperandForm (e: Expr) =
        match e.Kind with
        | ExprKind.ExprTuple _ | ExprKind.ExprZip _ | ExprKind.ExprArrayLit _ | ExprKind.ExprCompute _
        | ExprKind.ExprDotDot _ | ExprKind.ExprRange _ -> true
        | _ -> false
    let kernel (what: string) (k: Expr) =
        if not (isCode k) then stop $"takes {what} from a value (what it calls is not known here)"
    let head (h: Expr) =
        match h.Kind with
        | ExprKind.ExprVar n when not (locals.Contains n) -> applied <- applied.Add n
        | ExprKind.ExprVar n when not (maybeCallable.Contains n) -> ()
        | ExprKind.ExprVar n -> stop $"calls the local value `{n}` (what it calls is not known here)"
        | ExprKind.ExprLambda _ -> ()
        | _ -> stop "calls a computed function value (what it calls is not known here)"
    for (_, e) in scopes do
        visitEveryExpr (fun x ->
            match x.Kind with
            | ExprKind.ExprApp ({ Kind = ExprKind.ExprApp _ } as inner, _) ->
                // `A(i)(j)` of a local array reads it; any other `f(x)(y)` calls f's result
                let rec root (e: Expr) = match e.Kind with ExprKind.ExprApp (g, _) -> root g | _ -> e
                (match (root inner).Kind with
                 | ExprKind.ExprVar n when locals.Contains n && not (maybeCallable.Contains n) -> ()
                 | _ -> stop "calls a computed function value (what it calls is not known here)")
            | ExprKind.ExprApp (h, _) -> head h
            | ExprKind.ExprBinOp (_, OpApply, l, r) ->
                kernel "a loop object" l
                if not (takesArrays l || isOperandForm r) then kernel "a map's kernel" r
            | ExprKind.ExprBinOp (_, (OpComposeObj | OpComposeMeth | OpCompose), l, r) ->
                kernel "a stage" l
                kernel "a stage" r
            | ExprKind.ExprBinOp (_, OpFunctor, l, _) -> kernel "a stage" l
            | ExprKind.ExprBinOp (_, OpBind, _, r) -> kernel "a stage" r
            | ExprKind.ExprObjectFor k -> kernel "a loop object's kernel" k
            | ExprKind.ExprReynolds (k, _) -> kernel "a symmetrized kernel" k
            | ExprKind.ExprReduce (_, k, _, _) -> kernel "a fold kernel" k
            | ExprKind.ExprSort (_, k) -> kernel "a sort key" k
            | ExprKind.ExprMask (_, p) -> kernel "a mask predicate" p
            | ExprKind.ExprFor (src, _, k) ->
                (match src with ForKernel k -> kernel "a loop object's kernel" k | ForArrays _ -> ())
                k |> Option.iter (kernel "a map's kernel")
            | _ -> ()) e
    (why, applied)

/// What the text of one declaration says, for the imported half of the proof.
type private NeverWrittenText =
    { /// Its free names; a qualified read is `alias.name`.
      Free: Set<string>
      /// The names it applies.
      Applied: Set<string>
      /// The qualified reads `p.x` whose `p` a binder of the declaration also
      /// binds: a field read of the local, unless the module has an `x` (the
      /// checker resolves the qualified name first).
      Shadowed: Set<string>
      /// The first reason the text itself may write.
      Why: string option }

/// One module's declarations as the imported half of the proof reads them.
type private NeverWrittenModule =
    { Key: string
      Imports: ImportScope
      DeclsOf: Map<string, int list>
      Decls: Decl array
      /// Types, constructors, units and interfaces: names that run nothing.
      NotValues: Set<string>
      /// The names some assignment of the module writes.
      Assigned: Lazy<Set<string>>
      Texts: Lazy<NeverWrittenText> array }

/// Is the declaration a lambda under a name nothing reassigns (`let f =
/// lambda(x: Float64) -> ..`)? A call `Lib.f(x)` then runs that text, which is
/// judged like a function's, and the alias plan resolves the name to the same
/// callable (OptimizeTranspose.CallableLetProgram, gap G612).
let private isNamedLambda (m: NeverWrittenModule) (i: int) : bool =
    match m.Decls[i] with
    | DeclLet { Mutability = BindLet; Type = None; Pattern = { Kind = PatternKind.PatVar n }; Value = { Kind = ExprKind.ExprLambda _ } } ->
        not (m.Assigned.Value.Contains n)
    | _ -> false

let private neverWrittenModuleOf (programModules: Set<string>) (key: string) (decls: Located<Decl> list) (imports: ImportDecl list) : NeverWrittenModule =
    let scope = importScopeOf programModules decls imports
    let arr = decls |> List.map _.Value |> List.toArray
    let textOf (d: Decl) =
        lazy (
            let asWritten = neverWrittenScopes d
            let scopes = asWritten |> List.map (fun (bound, e) -> (bound, flattenQualifiedReads scope e))
            let freeOf ss = ss |> List.map (fun (bound, e) -> collectFreeVars bound e) |> Set.unionMany
            let free0 = freeOf asWritten
            let free = freeOf scopes
            let arrays = arrayParameterNames d scopes
            let assigns, qualified = assignsAnything arrays scopes
            let callee, applied = unresolvedCallee arrays scopes
            let shadowed =
                free |> Set.filter (fun n ->
                    match n.LastIndexOf '.' with
                    | -1 -> false
                    | k -> not (free0.Contains (n.Substring (0, k))))
            // A pack's arity arms are chosen after typing, and the other
            // module's callables reach the alias plan with the untaken ones.
            let pack =
                match d with
                | DeclFunction f ->
                    f.Params |> List.exists (fun p ->
                        match p.Type with Some (TyPoly _) | Some (TyNamed ("Poly", _)) -> true | _ -> false)
                | _ -> false
            let why =
                if assigns then Some "holds an assignment, a recursive array or a call through a parameter"
                elif qualified then Some "names a qualified name"
                elif callee.IsSome then callee
                elif pack then Some "takes a parameter pack (its arity arms are not judged here)"
                else None
            { Free = free; Applied = applied; Shadowed = shadowed; Why = why })
    { Key = key
      Imports = scope
      Decls = arr
      DeclsOf =
          arr |> Array.mapi (fun i d -> neverWrittenBinders d |> List.map (fun n -> (n, i)))
          |> List.concat |> List.groupBy fst |> List.map (fun (n, xs) -> (n, List.map snd xs)) |> Map.ofList
      NotValues =
          arr |> Array.toList |> List.collect (fun d ->
              match d with
              | DeclType _ | DeclUnit _ | DeclInterface _ -> introducedNames d
              | _ -> []) |> Set.ofList
      Assigned =
          lazy (
              let mutable names = Set.empty
              let target (l: Expr) = names <- Set.union names (collectFreeVars Set.empty l)
              let rec stmts (ss: Stmt list) =
                  for s in ss do
                      match unwrapStmt s with
                      | StmtAssign (l, _, _) -> target l
                      | StmtForIn (_, _, body) -> stmts body
                      | _ -> ()
              for d in arr do
                  for (_, e) in neverWrittenScopes d do
                      visitEveryExpr (fun x ->
                          match x.Kind with
                          | ExprKind.ExprAssign (l, _) -> target l
                          | ExprKind.ExprBlock (ss, _) -> stmts ss
                          | _ -> ()) e
              names)
      Texts = arr |> Array.map textOf }

/// What a free name of a module's declaration leads to.
type private NamedCode =
    | JudgedDecl of owner: NeverWrittenModule * decl: int
    | RunsNothing
    | NotJudged of why: string

/// `n`, free in a declaration of `at`, followed through imports and re-exports;
/// None for a name nothing in the module binds (a builtin: it writes nothing).
let private namedCode (modules: Map<string, NeverWrittenModule>) (at: NeverWrittenModule) (n: string) : NamedCode option =
    let rec memberOf (fuel: int) (key: string) (name: string) : NamedCode =
        match Map.tryFind key modules with
        | None -> NotJudged $"module `{key}`'s source is not known here"
        | Some m ->
            match inModule fuel m name with
            | Some found -> found
            | None -> NotJudged $"`{key}` declares no `{name}`"
    and inModule (fuel: int) (m: NeverWrittenModule) (name: string) : NamedCode option =
        if m.Imports.Unjudged.Contains name then Some (NotJudged $"`{name}` is a name of a module that is no source of this program")
        else
        match Map.tryFind name m.DeclsOf, Map.tryFind name m.Imports.Selected with
        | Some [ i ], None -> Some (JudgedDecl (m, i))
        | None, Some target when fuel > 0 -> Some (memberOf (fuel - 1) target name)
        | None, None when m.NotValues.Contains name -> Some RunsNothing
        | None, None when m.Imports.Qualified.ContainsKey name -> Some (NotJudged $"the module name `{name}` is used as a value")
        | None, None -> None
        | _ -> Some (NotJudged $"`{name}` has more than one declaration in `{m.Key}`")
    match n.LastIndexOf '.' with
    | -1 -> inModule modules.Count at n
    | k ->
        match Map.tryFind (n.Substring (0, k)) at.Imports.Qualified with
        | Some target -> Some (memberOf modules.Count target (n.Substring (k + 1)))
        | None -> None

/// THE IMPORTED HALF: why evaluating the declaration `i` of `start`, and
/// everything its names lead to in any module, may write -- None when nothing
/// there can. `isPlainData owner name`: is a module `let` numbers or an array
/// of them (by its checked type), so that naming it runs no code of a kind the
/// alias plan cannot resolve? (A `let` of `start`'s own module is not asked:
/// its value may not be checked yet, and the plan reads that module whole.)
let private mayWriteAcrossImports (modules: Map<string, NeverWrittenModule>) (isPlainData: string -> string -> bool)
                                  (start: NeverWrittenModule) (at: NeverWrittenModule) (first: int) : string option =
    let seen = System.Collections.Generic.HashSet<struct (string * int)>()
    let shown (m: NeverWrittenModule) (i: int) =
        match neverWrittenBinders (m.Decls[i]) with
        | n :: _ when m.Key = start.Key -> $"`{n}`"
        | n :: _ -> $"`{m.Key}.{n}`"
        | [] -> $"a declaration of `{m.Key}`"
    // TAILCALLS-OFF: grows with the depth of the program's reference chain, one frame per declaration.
    let rec go (m: NeverWrittenModule) (i: int) : string option =
        if not (seen.Add (struct (m.Key, i))) then None
        else
            StackGuard.check "type checking" noSpan
            let text = m.Texts[i].Value
            match text.Why with
            | Some w -> Some $"{shown m i} {w}"
            | None ->
                text.Free |> Seq.tryPick (fun n ->
                    match namedCode modules m n with
                    | None -> None
                    | Some (NotJudged _) when text.Shadowed.Contains n -> None
                    | Some (NotJudged w) -> Some $"{shown m i} names code not judged here: {w}"
                    | Some RunsNothing ->
                        if text.Applied.Contains n then Some $"{shown m i} applies the constructor `{n}` (no declared function)" else None
                    | Some (JudgedDecl (owner, j)) ->
                        match owner.Decls[j] with
                        | DeclLet _ | DeclStatic _
                            when owner.Key <> start.Key
                                 && not (isNamedLambda owner j)
                                 && not (neverWrittenBinders (owner.Decls[j]) |> List.forall (isPlainData owner.Key)) ->
                            Some $"{shown m i} names {shown owner j}, which is not plain data (a computed function value, a loop object or an uncomputed map of another module)"
                        | _ -> go owner j)
    go at first

/// A CALL ROOT'S REACH ACROSS IMPORTS (gap G611): `let E = Lib.mk()` may share
/// its cells with whatever the declarations it leads to name, so the reach is
/// followed into the other modules, as the storage plan's is
/// (OptimizeTranspose.aliasPlanChain, reachOf). The other modules'
/// declarations it enters, or why it cannot be followed. A FUNCTION is entered
/// (a function has no cells). A `let` of numbers shares nothing and stops
/// there. A `let` ARRAY of another module refuses the reach: E may hold its
/// very cells, and what writes them is judged by no proof of this module.
let private reachAcrossImports (modules: Map<string, NeverWrittenModule>) (isNumber: string -> string -> bool)
                               (me: NeverWrittenModule) (from: int list) : Result<Set<struct (string * int)>, string> =
    let seen = System.Collections.Generic.HashSet<struct (string * int)>()
    let mutable entered = Set.empty
    // TAILCALLS-OFF: grows with the depth of the program's reference chain, one frame per declaration.
    let rec go (m: NeverWrittenModule) (i: int) : string option =
        if not (seen.Add (struct (m.Key, i))) then None
        else
            StackGuard.check "type checking" noSpan
            let text = m.Texts[i].Value
            text.Free |> Seq.tryPick (fun n ->
                match namedCode modules m n with
                | None | Some RunsNothing -> None
                | Some (NotJudged _) when text.Shadowed.Contains n -> None
                | Some (NotJudged w) -> Some w
                | Some (JudgedDecl (owner, j)) when owner.Key = me.Key -> go owner j
                | Some (JudgedDecl (owner, j)) ->
                    match owner.Decls[j] with
                    | DeclLet _ | DeclStatic _ when not (isNamedLambda owner j) ->
                        let names = neverWrittenBinders (owner.Decls[j])
                        if not names.IsEmpty && names |> List.forall (isNumber owner.Key) then None
                        else Some (System.String.Join (", ", names |> List.map (fun b -> $"`{owner.Key}.{b}`")) + " is a value of another module that may have cells to share")
                    | _ ->
                        entered <- Set.add (struct (owner.Key, j)) entered
                        go owner j)
    match from |> List.tryPick (go me) with
    | Some why -> Error why
    | None -> Ok entered

/// Every declaration of the program's OTHER modules that names one of
/// `entered`, transitively, with those: a value made by one of them may share
/// cells with what the same function made elsewhere, so each must write
/// nothing, as the storage plan's closure asks of every callable that names a
/// member of the reach.
let private namersAcrossImports (modules: Map<string, NeverWrittenModule>) (me: NeverWrittenModule)
                                (entered: Set<struct (string * int)>) : Set<struct (string * int)> =
    if entered.IsEmpty then entered
    else
        let named =
            [ for KeyValue (key, m) in modules do
                if key <> me.Key then
                    for i in 0 .. m.Decls.Length - 1 do
                        let targets =
                            m.Texts[i].Value.Free |> Set.toList |> List.choose (fun n ->
                                match namedCode modules m n with
                                | Some (JudgedDecl (owner, j)) -> Some (struct (owner.Key, j))
                                | _ -> None)
                        if not targets.IsEmpty then (struct (key, i), targets) ]
        let mutable members = entered
        let mutable changed = true
        while changed do
            changed <- false
            for (d, targets) in named do
                if not (members.Contains d) && targets |> List.exists members.Contains then
                    members <- members.Add d
                    changed <- true
        members

/// THE NEVER-WRITTEN PROOF OF STORED ALIASES, the checker's half
/// (docs/plans/plan-identity-transpose-compute.md 2.1 second step, 2.6;
/// TypeCheckSupport.recordStoredAliasMember is its one reader). Identity is
/// decided at TYPECHECK -- the output type of `method_for(A, B) <@> comm-
/// kernel` depends on it -- while a write that would refute it may come later
/// in the source, so this is a PRE-PASS over the module's SURFACE
/// declarations, computed before any declaration is checked: a syntactic,
/// module-wide, fail-closed closure that mirrors the read-only alias plan's
/// IR closure (Optimize.aliasWriteClosure) and is STRICTER than it at every
/// point, so an alias given its root's identity is always one the plan may
/// share storage for (Lowering cross-checks and records the plan's verdict,
/// `[alias-identity v1]`). Names, not binder ids (nothing is resolved yet);
/// a top-level name is unique per module (BL2009), and a local binder that
/// shadows one is scoped out by collectFreeVars.
///
/// Per top-level declaration: its binders, its FREE names, whether it holds
/// any assignment (`x = ..`, `A(i) = ..`, `p.f = ..`, `s += ..`, anywhere in
/// it, lambdas and blocks included, to ANY target -- a write to local storage
/// counts, as in the IR closure), and whether it names foreign code: a
/// qualified name, or -- through any chain of this module's names -- a name an
/// import binds, when what that leads to may write (mayWriteAcrossImports).
/// A recursive array (`let rec`) counts as an assignment: its
/// desugar writes the rows into a buffer, which is an assignment to the IR
/// closure, and this proof must be the stricter one (G426). A WRITING definition is one that does any of that, or names
/// a writing definition (least fixpoint). For seeds S (the root, the alias's
/// source, the alias; for a CALL root also every top-level name the root's
/// declaration reaches through references, transitively -- a call's result
/// may share storage with its arguments or with what the callee reads; a reach
/// that enters another module is followed there, reachAcrossImports), the
/// MEMBERS are S plus every top-level binder whose declaration names a member
/// (a view, alias, tuple, map or call result derived from one may share its
/// storage), to a fixpoint. Ok iff no other module of the program imports
/// this one and no declaration that names a member is writing. A call written
/// through a parameter (`k(x)`) is conservatively writing; a parameter handed
/// on as a kernel is judged where the function value is named, as in the IR
/// proof. Other writing definitions propagate through named references.
/// Builtins are assumed to write
/// nothing (no builtin takes a `mut` argument). For one module without imports the
/// closure is modelled (proof link stored-alias); the crossing of imports is not.
let internal storedAliasWriteProof (modul: ModuleDecl) (programModules: ModuleDecl list) (isPlainData: string -> string -> bool)
                                  (isNumber: string -> string -> bool)
                                  (importedElsewhere: string option)
                                  : string -> bool -> string list -> Result<string, string> =
    let decls = modul.Decls
    // (binders, free names, assigns anything, names a qualified name)
    let facts =
        decls |> List.map (fun d ->
            let scopes = neverWrittenScopes d.Value
            let free = scopes |> List.map (fun (bound, e) -> collectFreeVars bound e) |> Set.unionMany
            let assigns, qualified = assignsAnything (arrayParameterNames d.Value scopes) scopes
            (neverWrittenBinders d.Value, free, assigns, qualified))
        |> List.toArray
    let topNames = facts |> Array.collect (fun (bs, _, _, _) -> List.toArray bs) |> Set.ofArray
    let refsTop = facts |> Array.map (fun (_, free, _, _) -> Set.intersect free topNames)
    let declOf =
        facts |> Array.mapi (fun i (bs, _, _, _) -> bs |> List.map (fun n -> (n, i))) |> List.concat |> Map.ofList
    // THE DECLARATIONS THAT CROSS AN IMPORT -- one that names an import, or
    // names one that does -- and, for each, why what it leads to may write
    // (None: judged, and it writes nothing). Built on the first question: most
    // programs ask none.
    let texts : Lazy<NeverWrittenModule * Map<string, NeverWrittenModule>> =
        lazy (
            let moduleKey (m: ModuleDecl) = String.concat "." m.Name
            let keys = programModules |> List.map moduleKey |> Set.ofList
            let me = neverWrittenModuleOf keys (moduleKey modul) decls modul.Imports
            let modules =
                programModules
                |> List.filter (fun m -> moduleKey m <> me.Key)
                |> List.map (fun m -> (moduleKey m, neverWrittenModuleOf keys (moduleKey m) m.Decls m.Imports))
                |> Map.ofList
                |> Map.add me.Key me
            (me, modules))
    let crossing : Lazy<Map<int, string option>> =
        lazy (
            let me, modules = texts.Value
            if me.Imports.Qualified.IsEmpty && me.Imports.Selected.IsEmpty && me.Imports.Unjudged.IsEmpty then Map.empty
            else
                let namesImport (i: int) =
                    let text = me.Texts[i].Value
                    text.Free |> Set.exists (fun n ->
                        me.Imports.Unjudged.Contains n || me.Imports.Selected.ContainsKey n || me.Imports.Qualified.ContainsKey n
                        || (n.Contains "."
                            && (match namedCode modules me n with
                                | Some (NotJudged _) -> not (text.Shadowed.Contains n)
                                | found -> found.IsSome)))
                let mutable cross = [ 0 .. facts.Length - 1 ] |> List.filter namesImport |> Set.ofList
                let mutable changed = not cross.IsEmpty
                while changed do
                    changed <- false
                    let names = cross |> Seq.collect (fun i -> let (bs, _, _, _) = facts[i] in bs) |> Set.ofSeq
                    for i in 0 .. facts.Length - 1 do
                        if not (cross.Contains i) && not (Set.isEmpty (Set.intersect (refsTop[i]) names)) then
                            cross <- cross.Add i
                            changed <- true
                cross |> Seq.map (fun i -> (i, mayWriteAcrossImports modules isPlainData me me i)) |> Map.ofSeq)
    let crossingWhy (i: int) : string option = crossing.Value |> Map.tryFind i |> Option.flatten
    let writingNamesLazy = lazy (
        let mutable w = Set.empty
        let mutable writingDecls = Set.empty
        for i in 0 .. facts.Length - 1 do
            let (bs, _, assigns, foreign) = facts[i]
            if assigns || foreign || (crossingWhy i).IsSome then
                writingDecls <- writingDecls.Add i
                w <- Set.union w (Set.ofList bs)
        let mutable changed = true
        while changed do
            changed <- false
            for i in 0 .. facts.Length - 1 do
                if not (writingDecls.Contains i) && not (Set.isEmpty (Set.intersect (refsTop[i]) w)) then
                    let (bs, _, _, _) = facts[i]
                    writingDecls <- writingDecls.Add i
                    w <- Set.union w (Set.ofList bs)
                    changed <- true
        w)
    let writingDecl (i: int) =
        let (_, _, assigns, foreign) = facts[i]
        assigns || foreign || (crossingWhy i).IsSome
        || not (Set.isEmpty (Set.intersect (refsTop[i]) writingNamesLazy.Value))
    let nameOfDecl (i: int) =
        match facts[i] with
        | (b :: _, _, _, _) -> $"`{b}`"
        | _ -> $"the declaration at line {decls[i].Span.StartLine}"
    let named (ns: Set<string>) = ns |> Set.toList |> List.map (fun n -> $"`{n}`") |> String.concat ", "
    fun (root: string) (rootIsCall: bool) (seedNames: string list) ->
        match importedElsewhere with
        | Some why -> Error why
        | None ->
        // A call's result may share storage with whatever its declaration
        // reaches (arguments, the callee's captures, transitively): those are
        // seeds too, never written either.
        let backward =
            if not rootIsCall then Set.empty
            else
                let mutable seen = Set.empty
                let rec visit (n: string) =
                    if not (seen.Contains n) then
                        seen <- seen.Add n
                        match Map.tryFind n declOf with
                        | Some i -> for m in refsTop[i] do visit m
                        | None -> ()
                visit root
                seen.Remove root
        let seeds = Set.union (Set.ofList seedNames) backward
        // A root that needs its reach is judged by its OWN declaration too, and
        // by every declaration in the reach: what the root's value may share
        // is decided by that code.
        let reachDecls =
            if not rootIsCall then []
            else (Set.add root backward) |> Set.toList |> List.choose (fun n -> Map.tryFind n declOf)
        // The reach's part in other modules, with what names it there.
        let foreignReach =
            if reachDecls |> List.exists crossing.Value.ContainsKey then
                let me, modules = texts.Value
                reachAcrossImports modules isNumber me reachDecls |> Result.map (namersAcrossImports modules me)
            else Ok Set.empty
        match foreignReach with
        | Error why ->
            Error $"the call that makes `{root}` leads to another module's code whose cells its value may share: {why}"
        | Ok foreign ->
        // ... and this module's declarations that name it: `let Z = Lib.mk()`
        // beside `let E = Lib.mk()` is a member, as in the IR closure.
        let namesForeign =
            if foreign.IsEmpty then Set.empty
            else
                let me, modules = texts.Value
                [ 0 .. facts.Length - 1 ]
                |> List.filter (fun i ->
                    me.Texts[i].Value.Free |> Set.exists (fun n ->
                        match namedCode modules me n with
                        | Some (JudgedDecl (owner, j)) -> foreign.Contains (struct (owner.Key, j))
                        | _ -> false))
                |> Set.ofList
        let mutable members = seeds
        let mutable changed = true
        while changed do
            changed <- false
            for i in 0 .. facts.Length - 1 do
                let (bs, _, _, _) = facts[i]
                if (namesForeign.Contains i || not (Set.isEmpty (Set.intersect (refsTop[i]) members)))
                   && bs |> List.exists (fun b -> not (members.Contains b)) then
                    members <- Set.union members (Set.ofList bs)
                    changed <- true
        let foreignWriter =
            if foreign.IsEmpty then None
            else
                let me, modules = texts.Value
                foreign |> Seq.tryPick (fun (struct (key, j)) ->
                    Map.tryFind key modules |> Option.bind (fun m -> mayWriteAcrossImports modules isPlainData me m j))
        match foreignWriter with
        | Some why ->
            Error $"the call that makes `{root}` leads to another module's code, and code that names it there may write ({why})"
        | None ->
        let offender =
            (reachDecls |> List.tryFind writingDecl)
            |> Option.orElse (
                [ 0 .. facts.Length - 1 ] |> List.tryFind (fun i ->
                    (namesForeign.Contains i || not (Set.isEmpty (Set.intersect (refsTop[i]) members))) && writingDecl i))
        match offender with
        | Some i ->
            let (_, _, assigns, foreign) = facts[i]
            let how =
                if assigns then "holds an assignment or a recursive array, whose rows are assignments (a write to local storage counts: the copy it relies on is the one an identity-transparent alias removes)"
                elif foreign then "names a qualified name (its writes are not judged here)"
                else
                    match crossingWhy i with
                    | Some why -> $"may write through another module's code ({why})"
                    | None -> $"""names a definition that may write ({named (Set.intersect (refsTop[i]) writingNamesLazy.Value)})"""
            let hit = Set.intersect (refsTop[i]) members
            if hit.IsEmpty then Error $"{nameOfDecl i} (in the reach of `{root}`, whose cells may be shared with what it names) {how}"
            else Error $"{nameOfDecl i} names {named hit} and {how}"
        | None ->
            let derived = Set.difference members seeds
            let seedTxt = named (Set.ofList seedNames)
            let backTxt =
                (if backward.IsEmpty then "" else $"; the call's reach ({named backward}) is never written either")
                + (if foreign.IsEmpty then "" else "; the other modules' code it leads to writes nothing")
            Ok ($"never written (module-wide, syntactic): no assignment, mutating call or writing definition names {seedTxt}"
                + (if derived.IsEmpty then "" else $" or a value that may share their storage ({named derived})")
                + backTxt
                + "; no other module imports this one")

/// A module whose declarations are all checked and whose types are not decided
/// for good yet: a type its own program leaves open -- a one-value lambda's
/// parameter, a stored former's kernel -- may still be fixed by a use another
/// module makes of it (`let f = { lambda(v) -> v * v }` here, `Lib.f(n)`
/// there), as a later line of the same module may. checkProgram takes every
/// module this far, then settles and finishes them (settleOpenTypes,
/// finishModule); a default taken at a module's end would make the types
/// depend on where the program was cut (G302).
type private CheckedModule =
    { Module: ModuleDecl
      Env: TypeEnv
      Decls: TypedDecl list
      /// The array and sharing instances its check made: (origin, instance).
      Variants: (IRId * TypedDecl) list
      StaticErrors: CompileError list
      Errors: CompileError list
      /// Its never-written proof (SharedTables.StoredAliasNeverWritten holds
      /// the module's being checked).
      NeverWritten: string -> bool -> string list -> Result<string, string> }

/// A static function, and a `let static`, may be named before the line that
/// declares it. A static function with a parameter left open is a generic
/// declaration, and a use can only take its own instance of a declaration that
/// has been checked; a `let` that reads a static needs its value to be there.
/// So those that `pending[pos]` names are moved in front of it, with the ones
/// they need. Not moved, and so read at one placeholder type as before: one in
/// a circle with `pending[pos]`, or that needs anything else declared between.
let private staticsReadFirst (pending: ResizeArray<Located<Decl>>) (pos: int) : unit =
    let readsOf (d: Located<Decl>) =
        match d.Value with
        | DeclLet b | DeclStatic b -> collectFreeVars Set.empty b.Value
        | DeclFunction f -> collectFreeVars (f.Params |> List.map _.Name |> Set.ofList) f.Body
        | _ -> Set.empty
    let staticNames (d: Located<Decl>) =
        match d.Value with
        | DeclFunction f when f.IsStatic -> [ f.Name ]
        | DeclStatic b -> patternNames b.Pattern
        | _ -> []
    let mustPrecede (d: Located<Decl>) =
        match d.Value, pending[pos].Value with
        | DeclFunction f, _ -> f.Params |> List.exists _.Type.IsNone
        | DeclStatic _, DeclLet _ -> true
        | _ -> false
    let later = pending |> Seq.skip (pos + 1) |> Seq.collect (fun d -> staticNames d |> List.map (fun n -> (n, d))) |> Map.ofSeq
    if later |> Map.exists (fun _ d -> mustPrecede d) then
        let rec needed (seen: Set<string>) (n: string) =
            match Map.tryFind n later with
            | Some d when not (seen.Contains n) -> readsOf d |> Set.fold needed (seen + Set.ofList (staticNames d))
            | _ -> seen
        let moveInFront (name: string) : bool =
            let group = needed Set.empty name
            let inGroup (d: Located<Decl>) = staticNames d |> List.exists group.Contains
            let last = pending.FindLastIndex(fun d -> inGroup d)
            let passed = pending |> Seq.skip pos |> Seq.truncate (last - pos + 1) |> Seq.filter (inGroup >> not) |> List.ofSeq
            let mentioned = group |> Seq.map (fun n -> readsOf later[n]) |> Set.unionMany
            let independent (d: Located<Decl>) =
                match d.Value with
                | DeclLet b | DeclStatic b -> patternNames b.Pattern |> List.forall (mentioned.Contains >> not)
                | DeclFunction f -> not (mentioned.Contains f.Name)
                | DeclType _ | DeclUnit _ | DeclImport _ | DeclInterface _ | DeclImpl _ -> false
            passed |> List.forall independent
            && (let moved = pending |> Seq.skip pos |> Seq.filter inGroup |> List.ofSeq
                for i in pending.Count - 1 .. -1 .. pos do (if inGroup pending[i] then pending.RemoveAt i)
                pending.InsertRange (pos, moved)
                true)
        // (one at a time: `pending[pos]` is reached again behind those moved)
        readsOf pending[pos]
        |> Seq.filter (fun n -> match Map.tryFind n later with Some d -> mustPrecede d | None -> false)
        |> Seq.exists moveInFront |> ignore

/// The declarations of a module, checked in order. (Its named lambdas were
/// read as declarations or spliced by checkProgram, over the whole program.)
let private checkModule (env: TypeEnv) (modul: ModuleDecl) : CheckedModule =
    // The never-written proof of top-level stored aliases (plan 2.1 second
    // step): over the WHOLE module's surface, before any declaration is
    // checked (TypeCheckSupport.recordStoredAliasMember reads it).
    (let importedElsewhere =
        match env.ProgramModules with
        | [] -> Some "the program's other modules are not known to this check (fail closed)"
        | mods ->
            let me = modul.Name
            let related (qn: string list) =
                let n = min qn.Length me.Length
                n > 0 && List.truncate n qn = List.truncate n me
            let importsMe (m: ModuleDecl) =
                m.Name <> me
                && ((m.Imports |> List.exists (fun i -> related i.Module))
                    || (m.Decls |> List.exists (fun d -> match d.Value with DeclImport (qn, _) -> related qn | _ -> false)))
            match mods |> List.tryFind importsMe with
            | Some m -> Some $"""module `{String.concat "." m.Name}` imports this module (its writes are not judged here)"""
            | None -> None
     // Another module's `let` as DATA, by the type its own check gave it (a
     // type still open is not data: fail closed).
     let isPlainData (owner: string) (name: string) =
         let rec plain (t: IRType) =
             match IR.stripUnits (env.Shared.Subst.Resolve t) with
             | IRTScalar _ -> true
             | IRTIdxTagged (t, _) -> plain t
             | IRTTuple ts -> ts |> List.forall plain
             | ArrayElem at -> not at.IsVirtual && plain at.ElemType
             | _ -> false
         match Map.tryFind owner env.ModuleExports |> Option.bind (fun x -> Map.tryFind name x.Variables) with
         | Some vi -> plain vi.Type
         | None -> false
     // ... and as one NUMBER (it has no cells a call's result could share).
     let isNumber (owner: string) (name: string) =
         let rec number (t: IRType) =
             match IR.stripUnits (env.Shared.Subst.Resolve t) with
             | IRTScalar _ -> true
             | IRTIdxTagged (t, _) -> number t
             | _ -> false
         match Map.tryFind owner env.ModuleExports |> Option.bind (fun x -> Map.tryFind name x.Variables) with
         | Some vi -> number vi.Type
         | None -> false
     env.Shared.StoredAliasNeverWritten.Value <- storedAliasWriteProof modul env.ProgramModules isPlainData isNumber importedElsewhere)
    // MODULE-scope ring (rec-window, P3 print replay): a module-level `let
    // rec` read by another module is observed beyond this module's tail scan.
    let ringImportedElsewhere =
        match env.ProgramModules with
        | [] -> Some "the program's other modules are not known to this check (fail closed)"
        | mods ->
            let me = modul.Name
            let related (qn: string list) =
                let n = min qn.Length me.Length
                n > 0 && List.truncate n qn = List.truncate n me
            let importsMe (m: ModuleDecl) =
                m.Name <> me
                && ((m.Imports |> List.exists (fun i -> related i.Module))
                    || (m.Decls |> List.exists (fun d -> match d.Value with DeclImport (qn, _) -> related qn | _ -> false)))
            match mods |> List.tryFind importsMe with
            | Some m -> Some ("module `" + String.concat "." m.Name + "` imports this module (its reads of the trajectory are not scanned)")
            | None -> None
    // Binder ids restart per compile: a block-local id from an earlier module
    // or program must not stop this module's reduce alias chase (G60).
    Blade.TypeCheckInferReduce.blockLocalVidsStorage.Value <- System.Collections.Generic.HashSet<_>()
    // Fresh module: drop any span the PREVIOUS module's decl loop left in the
    // side-channel. The static-assertion errors below are raised before this
    // module's first `checkDecl` (which is where the per-decl reset lives), so
    // without this they would be located in the previous module's coordinates.
    // `typeCheck` resets on entry too; this covers module-to-module inside one
    // compilation, and callers that reach checkProgram by another route.
    resetCurrentStmtSpan ()
    // The checker of arrow parameters' ARRAY INSTANCES, which the call
    // judgment reaches through a forward reference (it re-checks a
    // declaration). Installed here, at the one entry every check passes.
    arrowVariantHook.Value <- checkArrowVariant
    // ...and of identity-sensitive declarations' SHARING INSTANCES (plan 2.2).
    sharingVariantHook.Value <- checkSharingVariant
    // ...and the observer of an array of EnumIdx keys at a generic call (R3).
    enumKeyArgHook.Value <- Blade.TypeCheckInfer.enumKeyArgTyped
    // (The callee-fact tables -- defaults, where-conjuncts, `mut` positions,
    // co-iteration, units -- are keyed by binder id, program-unique, and
    // shared by reference across the program's modules: a module's entries
    // stay valid for every module that imports it, and nothing is cleared.)
    // Resolve compile-time-known static VALUES up front (the same
    // StaticEval.resolveStatics the lowering phase runs), so type-checking
    // can consult them (e.g. a `replicate` count written as `let static`).
    // `let static` is an assertion -- fold or fail loudly, not a silent
    // demotion to a runtime binding (lambda statics excepted). A circular
    // dependency, which would otherwise be silently swallowed, also lands
    // as an error on the first static decl.
    // Cross-module static import seeding (see the comment above this
    // function): seed env.StaticValues with imported entries so other
    // StaticValues consumers see them, AND splice literal substitutions
    // into a copy of this module's OWN static decls so resolveStatics's
    // fold assertion can see through a `let static x = M.k + 1` reference.
    let crossModuleStaticSeed = importedStaticSeed env modul.Decls
    let env = { env with StaticValues = Map.fold (fun acc k v -> Map.add k (StaticEval.normalizeStatic v) acc) env.StaticValues crossModuleStaticSeed }
    // One that carries a unit is not spliced (a literal has none): the fold reads
    // it by name, with it (G770).
    let quantitySeed, literalSeed = crossModuleStaticSeed |> Map.partition (fun _ v -> StaticEval.carriesUnit v)
    let declsForStaticResolution = seedImportedStaticsIntoDecls literalSeed modul.Decls
    let importedUnits =
        StaticEval.importedEntries true (fun m -> Map.tryFind m env.ModuleExports |> Option.map _.Units) modul.Decls
        |> Map.fold (fun m n u -> Map.add n u m) env.Units
    let importedAliases = StaticEval.importedEntries true (fun m -> Map.tryFind m env.ModuleExports |> Option.map _.Aliases) modul.Decls
    // A static that did not fold may read a TYPE (`rank(xs)`, a static function that
    // asks no more of a run-time argument), which is known when its declaration is
    // checked: it waits for that (`TypeStatics`), and is reported there if it still
    // does not fold. (formalism 5.4; gap G864)
    let unsettled = System.Collections.Generic.Dictionary<Span, StaticEval.StaticFailure>()
    let notFolded (env: TypeEnv) (f: StaticEval.StaticFailure) =
        let msg =
            $"""`let static {(f.Names |> String.concat ", ")}` does not evaluate at compile time: {f.Reason.TrimEnd '.'}. `let static` asserts a compile-time value -- use plain `let` for values computed at runtime."""
        locateError f.Span env (StaticEvalErr msg)
    let importedTypeStatics =
        StaticEval.importedEntries false (fun m -> Map.tryFind m env.ModuleExports |> Option.map _.TypeStatics) modul.Decls
    let env = { env with TypeStatics = importedTypeStatics |> Map.fold (fun m n s -> Map.add n s m) env.TypeStatics }
    let mutable statics = StaticEval.emptyStaticEnv ()
    // What the imports bring to the fold: units, aliases, the statics whose value
    // carries a unit, and the static functions, each with the statics of its own
    // module (G617).
    let importedStatics : StaticEval.StaticEnv =
        { importedStaticFunctions env modul.Decls with Units = importedUnits; Aliases = importedAliases; Quantities = quantitySeed }
    let env, staticAssertErrors =
        match StaticEval.resolveStaticsWith importedStatics declsForStaticResolution with
        | Ok (se, failures) ->
            staticWidths.Clear()
            for kv in se.Widths do staticWidths[kv.Key] <- kv.Value
            let env' = { env with StaticValues = Map.fold (fun acc k v -> Map.add k v acc) env.StaticValues se.Values
                                  StaticQuantities = se.Quantities }
            statics <- se
            let errs =
                failures |> List.choose (fun (f: StaticEval.StaticFailure) ->
                  match f.Misfit with
                  | Some (sp, msg) ->
                    // R19 / R28: a literal or a static value folding would
                    // narrow is reported where it stands (BL3020).
                    Some (locateError sp env' (ImplicitNumericMix msg))
                  | None ->
                    unsettled[f.Span] <- f
                    None)
            let waiting = unsettled.Values |> Seq.collect _.Names |> Seq.fold (fun m n -> Map.add n false m) env'.TypeStatics
            { env' with TypeStatics = waiting }, errs
        | Error msg ->
            let span =
                modul.Decls
                |> List.tryPick (fun d -> match d.Value with DeclStatic _ -> Some d.Span | _ -> None)
                |> Option.defaultValue noSpan
            env, [locateError span env (StaticEvalErr msg)]
    // Pre-pass: register static functions and static values with placeholder types
    // so forward references and mutual recursion resolve correctly. The values first: a
    // static function may read a static written below it, and C++ declares in the order of
    // the ids (G866). A folded value says its type; under a written one the declaration does.
    let isStaticLambda (b: Binding) = match b.Value.Kind with ExprKind.ExprLambda _ -> true | _ -> false
    let valuesFirst =
        modul.Decls |> List.partition (fun d -> match d.Value with DeclStatic b -> not (isStaticLambda b) | _ -> false) |> fun (a, b) -> a @ b
    let preEnv =
        valuesFirst |> List.fold (fun (e: TypeEnv) locDecl ->
            match locDecl.Value with
            | DeclFunction funcDecl when funcDecl.IsStatic ->
                let paramTypes = funcDecl.Params |> List.map (fun p ->
                    match p.Type with Some t -> lowerTypeExpr e t | None -> e.Shared.Subst.Fresh())
                let retType = match funcDecl.ReturnType with
                              | Some t -> lowerTypeExpr e t
                              | None -> e.Shared.Subst.Fresh()
                let funcType = mkFuncArrow paramTypes retType
                let funcVarId = e.Shared.Builder.FreshId()
                e.Shared.DeclaredFuncIds.Add funcVarId |> ignore
                let e' = bindVarSimple funcDecl.Name funcVarId funcType e
                // Stash the AST so lowerIndexTypeList can inline the body when
                // this function appears in an eta-reduced DepIdx position.
                { e' with StaticFunctions = Map.add funcDecl.Name funcDecl e'.StaticFunctions
                          ForwardStatics = Map.add funcDecl.Name funcVarId e'.ForwardStatics }
            | DeclStatic binding ->
                let isWritten = binding.Type.IsSome
                // (the names a static takes apart are constants, or not in scope ahead of it)
                let names = patternNames binding.Pattern
                let known = binding.Pattern.Kind.IsPatVar || names |> List.forall statics.Values.ContainsKey
                (if known then names else []) |> List.fold (fun (e: TypeEnv) name ->
                    let varId = e.Shared.Builder.FreshId()
                    let folded = Map.tryFind name statics.Values |> Option.map (StaticEval.atRecordedWidth statics name)
                    let ty =
                        match folded with
                        | Some v when not (isWritten && StaticEval.holdsArray v) -> typeOfStaticValue e v
                        | _ -> e.Shared.Subst.Fresh()
                    let e' = bindVarSimple name varId ty e
                    { e' with ForwardStatics = Map.add name varId e'.ForwardStatics }) e
            // (a signature that names a static still to be settled: its placeholder is as open as an unwritten one)
            | _ -> e) { env with TypeStatics = Map.empty; ForwardStatics = Map.empty }
    env.Shared.StaticTypeReads <- Some Blade.TypeCheckInfer.staticTypeReader

    let mutable currentEnv = { preEnv with TypeStatics = env.TypeStatics }
    let mutable staticErrors = staticAssertErrors
    // The statics as the fold reads them: an imported one is its value.
    let foldedDecls =
        declsForStaticResolution |> List.choose (fun d -> match d.Value with DeclStatic b -> Some (d.Span, b) | _ -> None) |> dict
    // Settle a waiting static at its declaration. The value stands only if the
    // declaration checks as the same plain `let` would.
    let settle (at: Span) (envAt: TypeEnv) : TypeError option =
        match unsettled.TryGetValue at with
        | false, _ -> None
        | true, waiting ->
            unsettled.Remove at |> ignore
            let binding = foldedDecls[at]
            let ahead = unsettled.Values |> Seq.collect _.Names |> Set.ofSeq
            let known = { statics with TypeReads = Some (Blade.TypeCheckInfer.staticTypeReader envAt); Unsettled = ahead }
            let settledAs (value: bool option) =
                currentEnv <- { currentEnv with
                                  TypeStatics = waiting.Names |> List.fold (fun m n -> match value with Some v -> Map.add n v m | None -> Map.remove n m) currentEnv.TypeStatics }
            match StaticEval.settleStatic known binding at with
            | Error f ->
                settledAs None
                // (the type reads stamp expression spans; the refusal is the declaration's)
                resetCurrentStmtSpan ()
                staticErrors <-
                    staticErrors @ [ (match f.Misfit with
                                      | Some (sp, msg) -> locateError sp envAt (ImplicitNumericMix msg)
                                      | None -> notFolded envAt f) ]
                None
            | Ok folded ->
                statics <- { folded with TypeReads = None; Unsettled = Set.empty }
                for n in waiting.Names do
                    match Map.tryFind n folded.Widths with
                    | Some w -> staticWidths[n] <- w
                    | None -> staticWidths.Remove n |> ignore
                let ofThese (table: Map<string, StaticEval.StaticValue>) (into: Map<string, StaticEval.StaticValue>) =
                    waiting.Names |> List.fold (fun m n -> match Map.tryFind n table with Some v -> Map.add n v m | None -> m) into
                let clash =
                    let undo = Blade.TypeCheckInfer.trialRestorePoint envAt
                    let judged = try Blade.TypeCheckInfer.inferLetBindingValue envAt binding with TypeErrorRaised (te, _) -> Error te
                    undo ()
                    match judged with
                    // a static-only builtin has no run-time binding
                    | Error (UnboundVariable n) when (StaticEval.knownBuiltinNames ()).Contains n -> None
                    | Error te -> Some te
                    | Ok _ -> None
                currentEnv <- { currentEnv with
                                  StaticValues = ofThese folded.Values currentEnv.StaticValues
                                  StaticQuantities = ofThese folded.Quantities currentEnv.StaticQuantities }
                settledAs (Some true)
                clash
    let mutable decls = []
    let mutable errors = []
    // Module-scope names already declared, first span each (BL2009), one
    // map per namespace: values (`let`/`static`/`function` share one -- the
    // bool marks a function, which keeps the function-vs-function message),
    // types, units.
    let mutable declaredValues : Map<string, Span * bool> = Map.empty
    let mutable declaredTypes : Map<string, Span> = Map.empty
    // Every type this module declares, by line; and the names of refused type
    // declarations and bindings (a store that did not load has no axes): a
    // declaration whose types name one of the latter is not judged.
    let typeDeclLines =
        modul.Decls
        |> List.collect (fun d -> match d.Value with DeclType td -> typeDeclNames td |> List.map (fun n -> n, d.Span.StartLine) | _ -> [])
        |> Map.ofList
    let mutable failedTypes : Set<string> = Set.empty
    let mutable declaredUnits : Map<string, Span> = Map.empty

    // A WORK LIST rather than a plain `for`: a module-level `let rec` the ring
    // admits (TypeCheckInfer.recArrayModuleDecision) inserts its replay sweep
    // and snapshot declarations after itself and rewrites the later fixed-row
    // reads, before any of them is checked.
    let pendingDecls = ResizeArray<Located<Decl>>(modul.Decls)
    let replayDecls = System.Collections.Generic.HashSet<string>()
    let mutable declPos = 0
    while declPos < pendingDecls.Count do
        staticsReadFirst pendingDecls declPos
        let d = pendingDecls[declPos]
        declPos <- declPos + 1
        (match d.Value with
         | DeclLet b when (match b.Value.Kind with ExprKind.ExprRecArray _ -> true | _ -> false) ->
             (match Blade.TypeCheckInfer.recArrayModuleDecision currentEnv ringImportedElsewhere b
                        (pendingDecls |> Seq.skip declPos |> List.ofSeq) with
              | Some rest ->
                  (match b.Pattern.Kind with
                   | PatternKind.PatVar n -> replayDecls.Add (Blade.IR.recReplayBindingPrefix + n) |> ignore
                   | _ -> ())
                  pendingDecls.RemoveRange (declPos, pendingDecls.Count - declPos)
                  pendingDecls.AddRange rest
              | None -> ())
         | _ -> ())
        // BL2009 -- duplicate top-level `function` name. Without this the
        // later declaration silently rebinds the name (checkFunctionDecl's
        // bindVarSimple), and a call matching the FIRST signature dies with a
        // rank/type mismatch blaming the caller. Refuse here, at module decl
        // level, so nested `function`s (desugared to block lets, checked in
        // inferBlock) keep their legal shadowing of outer names, and imports
        // (DeclImport, not DeclFunction) cannot trip it. The duplicate decl is
        // NOT checked: references keep resolving against the first declaration,
        // so the refusal is the only diagnostic instead of the root cause plus
        // downstream mismatch noise. Prerequisite for same-name clause
        // dispatch (plan-match-statements.md §5 R1).
        //
        // The same refusal covers every other top-level namespace: a second
        // `let x` (or a `let x` beside a `function x`), a second `type`/
        // `struct`/sum type `T`, a second `Unit u`. A top-level re-`let`
        // passed the checker and then died in g++ as a redeclaration, while
        // the interpreter SHADOWED it -- two lanes, two meanings; a duplicate
        // type silently let the last declaration win. Wildcard `_` binds
        // nothing and never clashes.
        let firstSiteOf (firstSpan: Span) =
            let where = $"line {firstSpan.StartLine}, column {firstSpan.StartCol}"
            match firstSpan.File, d.Span.File with
            | Some f1, Some f2 when f1 <> f2 -> $"{f1}, {where}"
            | _ -> where
        let claim (names: string list) (table: Map<string, Span>) (kind: string) =
            match names |> List.tryPick (fun n -> Map.tryFind n table |> Option.map (fun sp -> (n, sp))) with
            | Some (n, sp) -> Some (DuplicateDecl (kind, n, firstSiteOf sp, None)), table
            | None -> None, (names |> List.fold (fun t n -> Map.add n d.Span t) table)
        let duplicateOf =
            match d.Value with
            | DeclFunction f ->
                match Map.tryFind f.Name declaredValues with
                | Some (firstSpan, true) -> Some (DuplicateFunctionDecl (f.Name, firstSiteOf firstSpan))
                | Some (firstSpan, false) -> Some (DuplicateDecl ("value", f.Name, firstSiteOf firstSpan, None))
                | None ->
                    declaredValues <- Map.add f.Name (d.Span, true) declaredValues
                    None
            | DeclLet b | DeclStatic b ->
                let names = patternNames b.Pattern |> List.filter (fun n -> n <> "_")
                match names |> List.tryPick (fun n -> Map.tryFind n declaredValues |> Option.map (fun (sp, _) -> (n, sp))) with
                | Some (n, sp) -> Some (DuplicateDecl ("value", n, firstSiteOf sp, None))
                | None ->
                    for n in names do declaredValues <- Map.add n (d.Span, false) declaredValues
                    None
            | DeclType td ->
                let err, table = claim (typeDeclNames td) declaredTypes "type"
                declaredTypes <- table
                err
            | DeclUnit u ->
                let err, table = claim [ u.Name ] declaredUnits "unit"
                declaredUnits <- table
                err
            | _ -> None
        // What is reported from here to checkDecl's own reset (a duplicate, a
        // mixed inline EnumIdx, a static settled at its declaration) is this
        // declaration's: without this reset, locateError's precision order
        // picks the PREVIOUS declaration's expression span.
        resetCurrentStmtSpan ()
        match duplicateOf with
        | Some dupErr ->
            let ce = locateError d.Span currentEnv dupErr
            errors <- ce :: errors
        | None ->

        // Pre-validation: inline TyEnumIdx<[mixed values]> occurrences. The
        // alias-site check in registerTypeDecl catches `type X = EnumIdx<[...]>`
        // declarations but not inline embeddings like `let x: Array<EnumIdx<[1,
        // "two"]> like ...> = ...`. Each finding becomes an error attached to
        // the decl's span.
        let mixedFindings = collectMixedEnumIdxInDecl d.Value
        for values in mixedFindings do
            let problem = enumValuesProblem values |> Option.defaultValue "mixed values"
            let err = IndexTypeErr $"inline EnumIdx<[...]>: {problem}. {enumValuesRule}"
            let ce = locateError d.Span currentEnv err
            errors <- ce :: errors

        let declName =
            match d.Value with
            | DeclLet b -> $"""in let binding '{(match b.Pattern.Kind with PatternKind.PatVar n -> n | _ -> "_")}'"""
            | DeclStatic b -> $"""in static binding '{(match b.Pattern.Kind with PatternKind.PatVar n -> n | _ -> "_")}'"""
            | DeclFunction f -> $"in function '{f.Name}'"
            | DeclType td ->
                match td with
                | TyDeclAlias (n, _, _) | TyDeclStruct (n, _, _, _, _) | TyDeclSum (n, _, _) -> $"in type '{n}'"
                | TyDeclMutualGroup (members, _) ->
                    $"""in mutual group '{(members |> List.map fst |> String.concat ", ")}'"""
            | DeclInterface i -> $"in interface '{i.Name}'"
            | DeclImpl impl -> $"in impl for '{Blade.StructIdxFence.typeExprLabel impl.ForType}'"
            | DeclImport (qn, _) -> $"""in import '{(String.concat "." qn)}'"""
            | DeclUnit u -> $"in unit '{u.Name}'"
        let settleClash = settle d.Span (pushContext declName currentEnv)
        let envWithCtx = pushContext declName currentEnv
        // A module ring's replay sweep re-checks its recursion's step: the
        // warnings it raises are x's own, already reported (rollback).
        let isReplayDecl =
            match d.Value with
            | DeclLet { Pattern = { Kind = PatternKind.PatVar n } } ->
                n.StartsWith Blade.IR.recReplayBindingPrefix && replayDecls.Contains n
            | _ -> false
        let restoreWarnings =
            if isReplayDecl then
                let w = Blade.TypeCheckInfer.warningChannelsRestorePoint currentEnv
                let d0 = Blade.Effects.Decisions.mark ()
                let undoIdentities = currentEnv.Shared.RestoreIdentities()
                (fun () -> w (); undoIdentities (); Blade.Effects.Decisions.rollback d0)
            else ignore
        // A user error the type lowering found where it has no error channel
        // (TypeEnv.TypeErrorRaised) is this declaration's error like any other.
        // A type name nothing answers is refused before anything is typed with it
        // (TypeCheckValidate.unknownTypeNames).
        let typeNames =
            let declaredLater = typeDeclLines |> Map.filter (fun n line -> line > d.Span.StartLine && not (declaredTypes.ContainsKey n))
            unknownTypeNames currentEnv declaredLater failedTypes d.Span d.Value
        for (at, err) in typeNames.Unknown do
            resetCurrentStmtSpan ()
            errors <- locateError at currentEnv err :: errors
        let declResult, raisedCode =
            if not typeNames.Unknown.IsEmpty || typeNames.NamesFailed then None, None
            else
            match settleClash with
            | Some te -> Some (Error te), None
            | None ->
            try Some (checkDecl envWithCtx d.Value), None
            with TypeErrorRaised (te, code) -> Some (Error te), code
        restoreWarnings ()
        // A held declaration error (SharedTables.HeldDeclErrors, BL3040) is
        // this declaration's, reported beside a declaration that registered.
        for held in currentEnv.Shared.HeldDeclErrors do
            errors <- locateError d.Span currentEnv held :: errors
        currentEnv.Shared.HeldDeclErrors.Clear()
        match declResult with
        | Some (Ok (td, env')) ->
            decls <- td :: decls
            let env' =
                match d.Value with
                | DeclStatic { Pattern = { Kind = PatternKind.PatVar mask } } ->
                    (match Blade.TypeCheckInferDecl.keptEnumDecl env' mask with
                     | Some (kept, withKept) ->
                         decls <- kept :: decls
                         withKept
                     | None -> env')
                | _ -> env'
            // Carry forward env' but restore original context (don't nest)
            currentEnv <- { env' with Context = currentEnv.Context }
        // A static function made to be unfolded (`if k == 1 then x else (x, rep(x,
        // k - 1))`) has no one run-time type. Nothing is wrong until the program
        // uses it at run time (G1055; settleUnfoldingOnly).
        | Some (Error (TypeMismatchErr why))
                when why = Blade.Unify.infiniteType
                     && (match d.Value with
                         | DeclFunction fd -> fd.IsStatic && Set.contains fd.Name (collectFreeVars Set.empty fd.Body)
                         | _ -> false) ->
            let name = match d.Value with DeclFunction fd -> fd.Name | _ -> ""
            let varId = currentEnv.Shared.Builder.FreshId()
            currentEnv.Shared.UnfoldingOnly[varId] <- (name, d.Span)
            currentEnv <- bindVarSimple name varId (currentEnv.Shared.Subst.Fresh()) currentEnv
        | refused ->
            // (None: reported above, or at the type declaration it names)
            (match refused with
             | Some (Error err) ->
                 let ce = { locateError d.Span currentEnv err with Code = raisedCode }
                 errors <- ce :: errors
             | _ -> ())
            (match d.Value with
             | DeclType td -> failedTypes <- Set.union failedTypes (Set.ofList (typeDeclNames td))
             | DeclLet b | DeclStatic b -> failedTypes <- Set.union failedTypes (Set.ofList (patternNames b.Pattern))
             | _ -> ())
            // Continue with pre-failure env, but bind the failed decl's
            // name(s) to a FRESH inference var so downstream references
            // resolve to *some* type instead of erroring `Unbound variable`.
            // Without this, one bad annotation smears ~N spurious
            // Unbound-variable diagnostics across the rest of the module and
            // buries the real root cause. A fresh (unsolved) var unifies with
            // anything, so it silences the cascade without manufacturing a
            // second layer of false errors the way binding the *annotation*
            // type would. (Value bindings only -- type/interface/impl/import/
            // unit decls don't produce value-scope names that cascade here.)
            let recoveryNames =
                match d.Value with
                | DeclLet b | DeclStatic b -> patternNames b.Pattern
                | DeclFunction f -> [f.Name]
                | _ -> []
            for n in recoveryNames do
                let varId = currentEnv.Shared.Builder.FreshId()
                currentEnv.Shared.FailedNames.Add varId |> ignore
                currentEnv <- bindVarSimple n varId (currentEnv.Shared.Subst.Fresh()) currentEnv

    // What an importer's calls of this module's static functions read (G617): the
    // statics as they stand at the module's end, those settled at their declarations
    // included, and the types of THIS module's names.
    let home : StaticEval.StaticEnv = { statics with TypeReads = Some (Blade.TypeCheckInfer.staticTypeReader currentEnv) }
    for d in modul.Decls do
        match d.Value with
        | DeclFunction fd when fd.IsStatic -> env.Shared.StaticHomes[fd] <- home
        | _ -> ()
    // (Instances made while this module was checked are this module's to emit.)
    let variants = List.ofSeq currentEnv.Shared.ArrowVariantDecls
    currentEnv.Shared.ArrowVariantDecls.Clear()
    // (one whose declaration was not checked, a duplicate's)
    resetCurrentStmtSpan ()
    for f in unsettled.Values do staticErrors <- staticErrors @ [ notFolded currentEnv f ]
    { Module = modul; Env = currentEnv; Decls = List.rev decls; Variants = variants
      StaticErrors = staticErrors; Errors = List.rev errors
      NeverWritten = env.Shared.StoredAliasNeverWritten.Value }

/// The static functions with no one run-time type (SharedTables.UnfoldingOnly, gap
/// G1055), once every module is checked: one the program uses at run time is an
/// error where it is used. A static function that only such a one
/// needs (`function twice(x) = rep(x, 2)`), and that nothing else uses, is for
/// unfolding too, and is not emitted.
let private settleUnfoldingOnly (modules: CheckedModule list) : CheckedModule list =
    match List.tryLast modules with
    | None -> []
    | Some last when last.Env.Shared.UnfoldingOnly.Count = 0 -> modules
    | Some last ->
    let held = last.Env.Shared.UnfoldingOnly
    // (where each name stands first)
    let usedBy (d: TypedDecl) : Map<IRId, Span> =
        let ids = System.Collections.Generic.Dictionary<IRId, Span>()
        let rec walk (e: TypedExpr) =
            // TAILCALLS-OFF: recurses over one expression; guarded by StackGuard.
            StackGuard.check "type checking" e.Span
            match e.Kind with
            | TExprVar (_, id, _) -> ids.TryAdd (id, e.Span) |> ignore
            | _ -> typedExprChildren e |> List.iter walk
        (match d with
         | TDeclLet b | TDeclStatic b ->
             walk b.Value
             for (_, guard) in b.PostChecks do walk guard
         | TDeclFunction f -> walk f.Body
         | TDeclImpl i -> for m in i.Methods do walk m.Body
         | TDeclType _ | TDeclInterface _ | TDeclUnit _ | TDeclImport _ -> ())
        ids |> Seq.map (fun kv -> kv.Key, kv.Value) |> Map.ofSeq
    let sites = modules |> List.collect (fun m -> m.Decls @ List.map snd m.Variants) |> List.map (fun d -> (d, usedBy d))
    let uses = sites |> List.map (fun (d, at) -> (d, at |> Map.keys |> Set.ofSeq))
    let statics = uses |> List.choose (fun (d, ids) -> match d with TDeclFunction f when f.IsStatic -> Some (f.FuncId, ids) | _ -> None) |> Map.ofList
    let rec grow (step: Set<IRId> -> Set<IRId>) (ids: Set<IRId>) =
        let more = step ids
        if more = ids then ids else grow step more
    // The static functions that need a held one, directly or through another.
    let needing =
        Set.ofSeq held.Keys |> grow (fun ids ->
            statics |> Map.fold (fun acc id its -> if Set.isEmpty (Set.intersect its ids) then acc else Set.add id acc) ids)
    let isNeeding (d: TypedDecl) = match d with TDeclFunction f -> f.IsStatic && needing.Contains f.FuncId | _ -> false
    // What the rest of the program uses, through those functions.
    let live =
        uses |> List.filter (fun (d, _) -> not (isNeeding d)) |> List.map snd |> Set.unionMany
        |> grow (fun ids ->
            statics |> Map.fold (fun acc id its -> if needing.Contains id && acc.Contains id then Set.union acc its else acc) ids)
    // The first run-time use of a function that needs `id`: that function's name and the place.
    let useOf (id: IRId) =
        let reaches =
            Set.singleton id |> grow (fun ids ->
                statics |> Map.fold (fun acc f its -> if needing.Contains f && not (Set.isEmpty (Set.intersect its ids)) then Set.add f acc else acc) ids)
        let nameOf (f: IRId) =
            match held.TryGetValue f with
            | true, (n, _) -> Some n
            | _ -> sites |> List.tryPick (fun (d, _) -> match d with TDeclFunction fd when fd.FuncId = f -> Some fd.Name | _ -> None)
        sites |> List.tryPick (fun (d, at) ->
            if isNeeding d then None
            else at |> Map.tryPick (fun f span -> if reaches.Contains f then nameOf f |> Option.map (fun n -> (n, span)) else None))
    // (After another error, a use may stand in a declaration that did not check.)
    let otherErrors = modules |> List.exists (fun m -> not m.Errors.IsEmpty)
    modules |> List.map (fun m ->
        let refused =
            [ for KeyValue (id, (name, at)) in held do
                let declaredHere =
                    m.Module.Decls |> List.exists (fun d ->
                        d.Span = at && (match d.Value with DeclFunction fd -> fd.Name = name | _ -> false))
                if declaredHere
                   && (live.Contains id || (otherErrors && modules |> List.exists (fun o -> Blade.Unfold.referencedIn o.Module.Decls name))) then
                    let used, where = useOf id |> Option.defaultValue (name, at)
                    resetCurrentStmtSpan ()
                    yield locateError (if where.StartLine > 0 then where else at) m.Env (StaticEvalErr (Blade.Unfold.onlyUnfolds used)) ]
        { m with
            Errors = m.Errors @ refused
            Decls = m.Decls |> List.filter (fun d -> not (isNeeding d && not (match d with TDeclFunction f -> live.Contains f.FuncId | _ -> false))) })

/// The types the whole program decided, once every module is checked: what is
/// still pending is settled, and calls whose arguments are known only now are
/// judged again.
let private settleOpenTypes (modules: CheckedModule list) : CheckedModule list =
    match List.tryLast modules with
    | None -> []
    | Some last ->
    // The module an error belongs to: the one whose file it points into.
    let ownerOf (span: Span) =
        modules |> List.tryFindIndex (fun m ->
            span.File.IsSome && m.Module.Decls |> List.exists (fun d -> d.Span.File = span.File))
        |> Option.defaultValue (modules.Length - 1)
    let addErrors (found: (Span * TypeError) list) (modules: CheckedModule list) =
        let placed = found |> List.map (fun (span, err) -> ownerOf span, (span, err))
        modules |> List.mapi (fun i m ->
            let mine = placed |> List.filter (fun (o, _) -> o = i) |> List.map snd
            if mine.IsEmpty || not m.Errors.IsEmpty then m
            else
                { m with
                    Errors =
                        mine |> List.map (fun (span, err) ->
                            resetCurrentStmtSpan ()
                            locateError span m.Env err) })
    // ARROW APPLICATIONS still pending (TypeEnv.ArrowApplication): a head bound
    // since (a kernel's row, a later call's argument) types its application
    // now, and a head nothing ever reached is read as a FUNCTION of its
    // arguments -- the safer bet, and never a zonk-defaulted scalar applied in
    // g++. A refusal is located at the application; it is reported only on an
    // otherwise clean module (after an earlier error the heads may be the
    // recovery's fresh variables, and the refusal would be a cascade).
    // R10's OPEN-ARGUMENT LINKS still pending (top-level code, or an argument
    // decided after its declaration's end): settled now and again after the
    // arrow applications below (one may decide a link's argument: a window
    // read), the links still open then dropped -- all before zonk's default
    // (TypeCheckSupport.settleOpenArgLinks). In the last module's environment:
    // it knows every type identity the program's modules declare.
    let linkErrors0 = settleOpenArgLinks last.Env false
    let arrowErrors = settleArrowApps last.Env true
    let linkErrors = linkErrors0 @ settleOpenArgLinks last.Env true
    // The generic declarations held as VALUES (TypeEnv.GenericValueUse): the
    // instance each use has become, and what its body asks of the use's types.
    let useErrors = settleGenericValueUses last.Env 0 true @ judgeGenericValueUses last.Env 0
    let modules = modules |> addErrors linkErrors |> addErrors arrowErrors |> addErrors useErrors
    settleOpenRanks last.Env
    // ARRAY INSTANCES of arrow parameters (TypeEnv.ArrowVariant). A call whose
    // arrow argument was still open when it was judged and is an array now is
    // re-targeted at its declaration's array instance (retargetArrowCalls),
    // over each module's declarations and every instance made meanwhile --
    // whose own bodies may hold such calls.
    // (The axis records of declared parameters: a use of a declaration names none.)
    let declaredAxes = System.Collections.Generic.HashSet<IRId>()
    for m in modules do
        for d in m.Decls do
            match d with
            | TDeclFunction f ->
                for p in f.Params do
                    match IR.stripUnits (m.Env.Shared.Subst.Resolve p.Type) with
                    | ArrayElem at -> for ix in at.IndexTypes do declaredAxes.Add ix.Id |> ignore
                    | _ -> ()
            | _ -> ()
    let modules =
        modules |> List.map (fun m ->
            if not m.Errors.IsEmpty then m
            else
                m.Env.Shared.StoredAliasNeverWritten.Value <- m.NeverWritten
                let walked = System.Collections.Generic.HashSet<IRId>(HashIdentity.Structural)
                let found = ResizeArray<Span * TypeError>()
                let bodiesOf (instances: (IRId * TypedDecl) seq) =
                    instances
                    |> Seq.choose (fun (_, d) ->
                        match d with
                        | TDeclFunction f when walked.Add f.FuncId -> Some f.Body
                        | _ -> None)
                    |> List.ofSeq
                let topBindings = m.Decls |> List.choose (function TDeclLet b -> Some b | _ -> None)
                let rec settle (roots: TypedExpr list) (fuel: int) =
                    found.AddRange (retargetArrowCalls m.Env declaredAxes topBindings roots)
                    let fresh = bodiesOf m.Env.Shared.ArrowVariantDecls
                    if not fresh.IsEmpty && fuel > 0 then settle fresh (fuel - 1)
                // Every instance made so far is walked from the module's
                // declarations or below; one made by the walk is walked in turn.
                settle ((m.Decls |> List.collect declExprs) @ bodiesOf m.Variants) 64
                let made = List.ofSeq m.Env.Shared.ArrowVariantDecls
                m.Env.Shared.ArrowVariantDecls.Clear()
                { m with
                    Variants = m.Variants @ made
                    Errors =
                        [ for (span, err) in found do
                            resetCurrentStmtSpan ()
                            yield locateError span m.Env err ] })
    // An instance a later module made may now be named by an earlier one too
    // (a call here whose argument that module decided): it is emitted with the
    // first module that names it.
    if modules |> List.tail |> List.forall (fun m -> m.Variants.IsEmpty) then modules
    else
        let homeOf = System.Collections.Generic.Dictionary<IRId, int>()
        let instanceOf = System.Collections.Generic.Dictionary<IRId, TypedFunctionDecl>()
        modules |> List.iteri (fun i m ->
            for (_, d) in m.Variants do
                match d with
                | TDeclFunction f ->
                    homeOf[f.FuncId] <- i
                    instanceOf[f.FuncId] <- f
                | _ -> ())
        let rec visit (i: int) (e: TypedExpr) =
            match last.Env.Shared.ArrowRetargets.TryGetValue e with
            | true, t when not (obj.ReferenceEquals(t, e)) -> visit i t
            | _ ->
                (match e.Kind with
                 | TExprVar (_, id, _) ->
                     (match homeOf.TryGetValue id with
                      | true, home when home > i ->
                          homeOf[id] <- i
                          visit i instanceOf[id].Body
                      | _ -> ())
                 | _ -> ())
                typedExprChildren e |> List.iter (visit i)
        modules |> List.iteri (fun i m ->
            m.Decls |> List.collect declExprs |> List.iter (visit i)
            for (_, d) in m.Variants do
                match d with
                | TDeclFunction f when homeOf[f.FuncId] = i -> visit i f.Body
                | _ -> ())
        let all = modules |> List.collect (_.Variants)
        modules |> List.mapi (fun i m ->
            { m with
                Variants =
                    all |> List.filter (fun (_, d) ->
                        match d with
                        | TDeclFunction f -> homeOf[f.FuncId] = i
                        | _ -> m.Variants |> List.exists (fun (_, x) -> obj.ReferenceEquals(x, d))) })

/// The module's types decided for good: its instances placed, every type
/// resolved or defaulted, and the judgments that need every type known.
let private finishModule (checkedModule: CheckedModule) : TypedModule * CompileError list =
    let modul, currentEnv = checkedModule.Module, checkedModule.Env
    let staticAssertErrors, errors = checkedModule.StaticErrors, checkedModule.Errors
    resetCurrentStmtSpan ()
    currentEnv.Shared.StoredAliasNeverWritten.Value <- checkedModule.NeverWritten
    // Each array instance is placed right after its ORIGIN declaration (before
    // every use of it, since a use follows the origin), or -- an origin of an
    // earlier module -- after this module's imports.
    let decls =
        let ordered, variants = checkedModule.Decls, checkedModule.Variants
        if variants.IsEmpty then ordered
        else
            let ofOrigin (fid: IRId) = variants |> List.filter (fun (o, _) -> o = fid) |> List.map snd
            let here =
                ordered |> List.choose (fun d -> match d with TDeclFunction f -> Some f.FuncId | _ -> None) |> Set.ofList
            let foreign = variants |> List.filter (fun (o, _) -> not (here.Contains o)) |> List.map snd
            let placed =
                ordered |> List.collect (fun d ->
                    match d with
                    | TDeclFunction f -> d :: ofOrigin f.FuncId
                    | _ -> [ d ])
            let lastImport = placed |> List.tryFindIndexBack (fun d -> match d with TDeclImport _ -> true | _ -> false)
            match lastImport with
            | Some k ->
                let before, after = List.splitAt (k + 1) placed
                before @ foreign @ after
            | None -> foreign @ placed
    let typedModule = { Name = Some modul.Name; Decls = decls }
    // Zonk: resolve all IRTInfer through the substitution, default unsolved to Float64
    // The zonk walk also retypes index POSITIONS and guards unproven
    // subscripts into named index types (Zonk.fs, SUBSCRIPT POSITIONS AND
    // GUARDS); its context carries the builder for guard bindings.
    let enumKeyErrorSink = System.Collections.Generic.List<Span * string>()
    let zonked =
        let saved = subscriptGuardCtx.Value
        let rangeFedSet, rangeFedBounds = rangeFedLambdaParamsWithBounds typedModule
        let assignedVars = assignedUserVariables currentEnv.Shared.Builder typedModule
        let isLabelType tag = (textEnumLabelsOfTag currentEnv tag).IsSome
        subscriptGuardCtx.Value <-
            Some { FreshId = (fun () -> currentEnv.Shared.Builder.FreshId())
                   // An assigned variable holds whatever was last written:
                   // never a proven index (G474).
                   Positions = assignedVars
                   // (a copy: Positions grows during zonk)
                   Assigned = System.Collections.Generic.HashSet<IRId>(assignedVars)
                   LabelOrdinals = System.Collections.Generic.HashSet<IRId>()
                   IsCompilerName = currentEnv.Shared.Builder.IsCompilerName
                   Proven = System.Collections.Generic.HashSet<IRId>()
                   DataVars = System.Collections.Generic.HashSet<IRId>()
                   EnumKeyErrors = enumKeyErrorSink
                   RangeFedParams = rangeFedSet
                   RangeFedBounds = rangeFedBounds
                   CoordVars = System.Collections.Generic.HashSet<IRId>()
                   Retargets = currentEnv.Shared.ArrowRetargets
                   Subscripts = currentEnv.Shared.ArrowSubscripts
                   GroupOuter = fun id ->
                       match currentEnv.Shared.GroupOuters.TryGetValue id with
                       | true, gk -> Some gk
                       | _ -> None
                   EnumLabels = textEnumLabelsOfTag currentEnv
                   EnumKeys = fun tag -> intEnumKeysOfTag currentEnv tag
                   KeptFrom = fun tag -> match currentEnv.Shared.KeptEnums.TryGetValue tag with | true, parent -> Some parent | _ -> None
                   IndexExtent = fun tag ->
                       match Map.tryFind tag currentEnv.TypeDefs with
                       | Some (TDIIndexType (_, idx, _)) when idx.IxKind = IxKPlain && idx.Symmetry = SymNone ->
                           tryEvalIntIR idx.Extent
                       | _ -> None
                   IndexExtentVar = fun tag ->
                       match Map.tryFind tag currentEnv.TypeDefs with
                       | Some (TDIIndexType (_, idx, _)) when idx.IxKind = IxKPlain && idx.Symmetry = SymNone ->
                           // `Idx<nr>` over a runtime `let nr` lowers to the
                           // symbolic IRParam "nr" (TypeLower.lowerExtentExpr);
                           // the module binding of that name is the extent.
                           (match idx.Extent with
                            | IRParam (name, _, _) when name <> "?" ->
                                (match lookupVar name currentEnv with
                                 | Some vi ->
                                     (match currentEnv.Shared.Subst.Resolve vi.Type |> IR.stripUnits with
                                      | IRTScalar (ETInt64 | ETInt32 | ETNat32 | ETNat64) as t -> Some (name, vi.VarId, t)
                                      | _ -> None)
                                 | None -> None)
                            | _ -> None)
                       | _ -> None }
        // (read under the context above: a compound range's coordinates are
        // named by the axes in its record, IR.coordinateTags)
        subscriptGuardCtx.Value |> Option.iter (fun ctx ->
            ctx.LabelOrdinals.UnionWith (labelOrdinalParams isLabelType assignedVars typedModule))
        try zonkModule currentEnv.Shared.Subst typedModule
        finally subscriptGuardCtx.Value <- saved
    // Late direct-application rank check, on the zonked tree -- see
    // collectAppRankErrors. Suppressed when the module already has errors:
    // a failed decl binds its name to a fresh var (the cascade guard above),
    // and calls through that var would report rank noise on top of the real
    // root cause.
    let rankErrors =
        if List.isEmpty errors && List.isEmpty staticAssertErrors then
            zonked.Decls |> List.collect declExprs
                         |> List.collect (collectAppRankErrors currentEnv.Shared.Subst)
        else []
    // Tree-slot laundering and same-rank tree-shape mismatch at direct
    // applications -- the safety half of P5's open signature door, sharing this
    // sweep's zonked-module reasoning and its cascade suppression (a failed decl
    // binds a fresh var, and calls through it would report tree noise over the
    // real root cause). See collectAppTreeErrors: both refusals were measured to
    // pass silently before it existed.
    let treeArgErrors =
        if List.isEmpty errors && List.isEmpty staticAssertErrors then
            zonked.Decls |> List.collect declExprs
                         |> List.collect (collectAppTreeErrors currentEnv.Shared.Subst)
        else []
    // The subscript judgment's post-zonk half (collectSubscriptErrors): the
    // class and nominal rules over every subscript and every index-typed
    // call argument, now that no kernel parameter is still open. Same
    // cascade suppression as the rank sweep.
    let subscriptErrors =
        if List.isEmpty errors && List.isEmpty staticAssertErrors then
            zonked.Decls |> List.collect declExprs
                         |> List.collect (collectSubscriptErrors currentEnv)
        else []
    // The mixing rule's post-zonk half (collectNumericMixErrors): operators
    // whose operands were open when inferBinOp met them, judged now that no
    // kernel parameter is. Same cascade suppression as the rank sweep; one
    // error per declaration (the first offender is the root cause).
    let mixErrors =
        if List.isEmpty errors && List.isEmpty staticAssertErrors && List.isEmpty subscriptErrors then
            // On the UNZONKED tree: a variable nothing pinned (a returned
            // section's parameter) is still open there, where zonk's
            // Float64 default would invent a mix nobody wrote.
            typedModule.Decls |> List.collect declExprs
                              |> List.collect (collectNumericMixErrors currentEnv)
            |> fun found ->
                // (a cell that was open when it met a parameter of one type with another: SharedTables.OpenCellElems)
                if not found.IsEmpty then found
                else
                    currentEnv.Shared.OpenCellElems |> Seq.toList |> List.choose (fun (cell, et, span, clash) ->
                        match IR.stripUnits (currentEnv.Shared.Subst.Resolve (IRTInfer cell)) with
                        | IRTScalar found when found <> et ->
                            Some (locateError span currentEnv (clash () |> Option.defaultValue (TypeMismatch (IRTScalar et, IRTScalar found))))
                        | _ -> None)
            |> List.truncate 1
        else []
    // A function with a parameter pack held as a value (collectPackValueErrors).
    let packValueErrors =
        if List.isEmpty errors && List.isEmpty staticAssertErrors then
            typedModule.Decls |> List.collect (function
                | TDeclLet b when isPackAlias currentEnv b -> []
                | d -> declExprs d |> List.collect (collectPackValueErrors currentEnv))
        else []
    // Misplaced provider writes: structural, inference-independent (an
    // unresolved receiver simply fails the IRTNamed match), so unlike the rank
    // sweep it runs even when the module already has errors.
    // A literal of an integer EnumIdx that is none of its keys
    // (collectUnknownEnumKeys): judged on the UNZONKED tree.
    let enumKeyErrors =
        if List.isEmpty errors && List.isEmpty staticAssertErrors then
            (typedModule.Decls |> List.collect declExprs
                               |> List.collect (collectUnknownEnumKeys currentEnv))
            @ (enumKeyErrorSink |> Seq.map (fun (sp, msg) ->
                   ({ Error = EnumKeyObserved msg; Span = sp; Context = []; Code = None } : CompileError))
               |> Seq.distinctBy (_.Span) |> List.ofSeq)
        else []
    // A `zero` at a sum type (collectValuelessZeros): judged on the zonked
    // types, with the same cascade suppression as the subscript sweep.
    let zeroErrors =
        if List.isEmpty errors && List.isEmpty staticAssertErrors then
            zonked.Decls |> List.collect declExprs
                         |> List.collect (collectValuelessZeros currentEnv)
        else []
    let writeErrors =
        zonked.Decls |> List.collect declWriteRoots
                     |> List.collect (fun (nested, e) -> collectMisplacedProviderWrites currentEnv.Shared.Subst nested e)
    // group_keys escapes: structural like the write sweep (IRTGroupKeys is
    // minted in exactly one place and never inferred), so it runs even when
    // the module already has errors.
    let groupKeysErrors =
        zonked.Decls |> List.collect declGroupKeysRoots
                     |> List.collect (fun (pos, e) -> collectGroupKeysEscapes currentEnv.Shared.Subst pos e)
    // `group_by` over something that is no grouping (G573). Quiet beside other
    // errors: an unresolved operand proves nothing, and a grouping passed as an
    // argument is reported at the argument (BL3017 above).
    let nonGroupingErrors =
        if List.isEmpty errors && List.isEmpty staticAssertErrors && List.isEmpty groupKeysErrors then
            zonked.Decls |> List.collect declExprs
                         |> List.collect (collectNonGroupings currentEnv.Shared.Subst)
        else []
    // Grouped values returned out of a callable (R7): structural on the
    // zonked types, so it runs beside the group_keys sweep. Suppressed when
    // the module already has errors (an unresolved body type proves nothing).
    let groupedReturnErrors =
        if List.isEmpty errors && List.isEmpty groupKeysErrors && List.isEmpty nonGroupingErrors then
            zonked.Decls |> List.collect (collectGroupedReturnEscapes currentEnv.Shared.Subst)
        else []
    // Escaping closures that share a reassigned local (collectMutCaptureEscapes):
    // structural, so it runs even when the module already has errors.
    let mutCaptureErrors =
        zonked.Decls |> List.collect declMutCaptureRoots
                     |> List.collect (fun (pos, e) -> collectMutCaptureEscapes currentEnv.Shared.Subst pos e)
    // R10: a NUMBER handed to a one-value callee's open parameter without
    // binding it (an alias, a section: SharedTables.NumericMetOpenParams) must not
    // see that parameter decided NON-numeric by anything later -- a Bool call,
    // a kernel unification, an `if` merging two lambdas -- or the earlier call
    // would convert its number. Judged once every unification is done, at the
    // numeric argument.
    let numericMetErrors =
        if List.isEmpty errors && List.isEmpty staticAssertErrors && List.isEmpty mixErrors then
            currentEnv.Shared.NumericMetOpenParams
            |> Seq.choose (fun kv ->
                let what =
                    match currentEnv.Shared.Subst.Resolve (IRTInfer kv.Key) |> IR.stripUnits with
                    | IRTScalar ETBool -> Some "Bool"
                    | IRTScalar ETString -> Some "String"
                    | IRTIdxTagged _ -> Some "index value"
                    | IRTNamed n ->
                        (match lookupTypeDef n currentEnv with
                         | Some (TDIStruct _) | Some (TDIVariant _) -> Some (Blade.Types.TypeOrigins.sourceName n)
                         | _ -> None)
                    | _ -> None
                what |> Option.map (fun w ->
                    ({ Error = TypeMismatchErr (
                                 $"this argument is a number, and the called function's parameter -- left open by its body -- "
                                 + $"is decided a {w} by a later use of the same function: the number would be converted, and "
                                 + "Blade converts nothing implicitly. Annotate the parameter, or use separate functions.")
                       Span = kv.Value; Context = []; Code = None } : CompileError)))
            |> Seq.truncate 1 |> List.ofSeq
        else []
    // (The table is the program's: reported once, with the first module to finish.)
    if not numericMetErrors.IsEmpty then currentEnv.Shared.NumericMetOpenParams.Clear()
    // G290: a field read / tuple projection of a value of a GENERIC variable
    // (TypeCheckValidate.collectGenericProjectionErrors), on the unzonked tree.
    let genericProjectionErrors =
        if List.isEmpty errors && List.isEmpty staticAssertErrors && List.isEmpty mixErrors then
            typedModule.Decls |> List.collect declExprs
                              |> List.collect (collectGenericProjectionErrors currentEnv)
                              |> List.truncate 1
        else []
    // The unit conversions inside lambda bodies (TypeCheckUnitSettle), last: the
    // walk reads the types every sweep above has judged.
    let settled, unitErrors =
        if [ errors; staticAssertErrors; rankErrors; subscriptErrors; mixErrors ] |> List.forall List.isEmpty then
            Blade.TypeCheckUnitSettle.settleModuleUnits currentEnv typedModule zonked
        else zonked, []
    (settled, staticAssertErrors @ errors @ rankErrors @ treeArgErrors @ subscriptErrors @ mixErrors @ packValueErrors @ enumKeyErrors @ zeroErrors @ writeErrors @ groupKeysErrors @ nonGroupingErrors @ groupedReturnErrors @ mutCaptureErrors @ numericMetErrors @ genericProjectionErrors @ unitErrors)

/// BL2009 for a C++ GLOBAL TYPE name two origins define (deep review R1, a
/// D11 leftover). A provider load's generated types (`<b>__vars`, `<b>__dims`,
/// `<b>_cols`, one alias per store axis -- env.Shared.ProviderEmittedTypes) keep
/// their spelling in every module; a second definition of one passed check
/// and died in g++. Every declared TYPE is entered under the name the back
/// end emits: a main-module or `__` declaration bare, any other module's
/// `<Module>__<Name>` (so module `t`'s `struct vars` is `t__vars`, as a load
/// `t`'s vars struct is). Only a STRUCT or a variant TYPE (an `enum` /
/// `std::variant` name) beside any other type of its name is refused: that is
/// always a C++ conflict. Two `using` aliases are legal whenever their targets
/// agree (two loads of one store, a dim beside `type x = Int64` or an alias
/// chain), which syntax cannot decide, so alias-vs-alias pairs are left alone
/// (staged, with functions / values and reserved-word sanitization, for a
/// census of the names the emitter actually writes). Constructors and
/// functions are not entered (a constructor function beside a struct of its
/// name is legal C++). The refusal points at the provider load.
let private providerTypeClashErrors (env: TypeEnv) (program: Program) : CompileError list =
    // name -> (description, kind): kind `struct`, `type`, or `alias:<target>`
    let seen = System.Collections.Generic.Dictionary<string, string * string>()
    let clashes (k1: string) (k2: string) =
        k1 = "struct" || k1 = "type" || k2 = "struct" || k2 = "type"
    let moduleCount = program.Modules.Length
    for (mi, m) in List.indexed program.Modules do
        let modName = m.Name |> String.concat "."
        let isMain = Blade.Types.TypeOrigins.isMainModule mi moduleCount || modName = ""
        let owner = if isMain then "the main module" else $"module '{modName}'"
        for d in m.Decls do
            let at = $"{owner}, line {d.Span.StartLine}"
            let declare (n: string) (kind: string) (what: string) =
                let emitted =
                    if isMain || n.StartsWith "__" then n
                    else (modName + "." + n).Replace(".", "__")
                if not (seen.ContainsKey emitted) then
                    seen[emitted] <- ($"the {what} '{n}' declared in {at}", kind)
            let enumTarget (values: Expr) =
                match values.Kind with
                | ExprKind.ExprArrayLit es when not es.IsEmpty
                                             && es |> List.forall (fun e -> match e.Kind with ExprKind.ExprLit (LitString _) -> true | _ -> false) ->
                    "alias:string"
                | ExprKind.ExprArrayLit es
                    when es |> List.forall (fun e -> match e.Kind with ExprKind.ExprLit (LitInt _) -> true | _ -> false) ->
                    "alias:int64"
                | _ -> "alias:?"
            match d.Value with
            | DeclType (TyDeclAlias (n, _, body)) ->
                let kind =
                    match body with
                    | TyIdx _ -> "alias:int64"
                    | TyEnumIdx values -> enumTarget values
                    | _ -> "alias:?"
                declare n kind "type"
            | DeclType (TyDeclStruct (n, _, _, _, _)) -> declare n "struct" "struct"
            | DeclType (TyDeclSum (n, _, _)) -> declare n "type" "variant type"
            | DeclType (TyDeclMutualGroup (members, _)) -> for (n, _) in members do declare n "alias:?" "mutual-group type"
            | _ -> ()
    let errors = ResizeArray<CompileError>()
    for (n, kind, binding, modName, span) in env.Shared.ProviderEmittedTypes do
        let site = if modName = "" then "in the main module" else $"in module '{modName}'"
        let shown = if kind = "struct" then "struct" elif kind = "type" then "type" else "type alias"
        match seen.TryGetValue n with
        | true, (other, otherKind) when clashes kind otherKind ->
            resetCurrentStmtSpan ()
            errors.Add (locateError span env (ProviderTypeClash (n, shown, binding, site, other)))
        | true, _ -> ()
        | _ -> seen[n] <- ($"the provider load '{binding}' {site}", kind)
    List.ofSeq errors

/// `written`: the `__` names of the program as parsed (Unfold.reservedNamesWritten);
/// `program` has been through the elaborators, whose own names share the prefix.
let checkProgram (written: System.Collections.Generic.HashSet<string>) (program: Program) : TypedProgram * IRBuilder * CompileError list * string list =
    Blade.Types.StoredAliasIdentity.reset ()
    // What each named lambda is -- spliced at its kernel uses, the declaration
    // it abbreviates, or one value -- is decided over the whole program.
    let program = instantiateLetLambdaKernels program
    let program =
        let elsewhere = usesElsewhere program
        let declaredTypes =
            program.Modules |> List.collect _.Decls |> List.collect (fun d ->
                match d.Value with
                | DeclType (TyDeclAlias (n, _, _)) | DeclType (TyDeclSum (n, _, _))
                | DeclType (TyDeclStruct (n, _, _, _, _)) -> [ n ]
                | DeclType (TyDeclMutualGroup (members, _)) -> members |> List.map fst
                | _ -> [])
            |> Set.ofList
        { program with
            Modules = program.Modules |> List.map (fun m -> { m with Decls = generalizeArrowLetLambdas (elsewhere m) declaredTypes m.Decls }) }
    let env = emptyEnv ()
    env.Shared.Builder.WrittenReservedNames.UnionWith written
    // A binding assigned anywhere has no body for a prover (G448).
    for m in program.Modules do
        for n in Blade.Unfold.assignedNamesOf m.Decls do env.Shared.AssignedNames.Add n |> ignore
    let mutable modules = []
    let mutable moduleExports = Map.empty<string, TypeModuleExport>
    for (i, modul) in List.indexed program.Modules do
        let moduleName = modul.Name |> String.concat "."
        // D11: a non-main module's declarations get the identity
        // `<module>.<name>` (Types.TypeOrigins); the main module -- the
        // entry, which every program-assembling path puts LAST (the rule
        // Lowering.qualifyModuleNames uses for values) -- keeps bare names.
        let qualifier =
            if Blade.Types.TypeOrigins.isMainModule i program.Modules.Length || moduleName = "" then None
            else Some moduleName
        let envWithExports = { env with ModuleExports = moduleExports; ModuleQualifier = qualifier; ProgramModules = program.Modules }
        let identities = env.Shared.StructuralIdentities
        let first = identities.Count
        let checkedModule = checkModule envWithExports modul
        for j = first to identities.Count - 1 do
            identities[j] <- Blade.StructuralReplay.inModule moduleName identities[j]
        let finalEnv = checkedModule.Env
        modules <- checkedModule :: modules
        // Build export from this module's checked environment. TYPES: every
        // qualified identity the module's tables hold (its own and,
        // transitively, the ones its API mentions) under its identity; the
        // module's own names as TypeNames / CtorNames for the importer's
        // scope keys; other undotted entries (provider structs) as before.
        // Provider axes (`store.index.d`) stay out: dotted but no identity.
        let isScopeKey (k: string) =
            finalEnv.LocalTypeNames.ContainsKey k || finalEnv.ImportedTypeNames.ContainsKey k
        let isCtorScopeKey (k: string) =
            finalEnv.LocalCtorNames.ContainsKey k || finalEnv.ImportedCtorNames.ContainsKey k
        let typeTexts = exportedTypeTexts finalEnv modul.Name
        let export : TypeModuleExport = {
            Variables = finalEnv.Variables |> Map.filter (fun k _ -> not (k.Contains(".")))
            TypeDefs =
                typeTexts.Defs |> Map.filter (fun k _ ->
                    Blade.Types.TypeOrigins.isQualified k || (not (k.Contains(".")) && not (isScopeKey k)))
            VariantTags =
                finalEnv.VariantTags |> Map.filter (fun k _ ->
                    Blade.Types.TypeOrigins.isQualified k || (not (k.Contains(".")) && not (isCtorScopeKey k)))
            TypeNames = finalEnv.LocalTypeNames
            Aliases =
                finalEnv.LocalTypeNames |> Map.toList
                |> List.choose (fun (source, ident) ->
                    Map.tryFind ident finalEnv.SurfaceAliases
                    |> Option.map (fun body -> (source, Blade.TypeCheckInfer.portableAlias finalEnv body)))
                |> Map.ofList
            CtorNames = finalEnv.LocalCtorNames
            Units = finalEnv.Units |> Map.filter (fun k _ -> not (k.Contains "."))
            SurfaceAliases = typeTexts.Aliases
            StructStatics = typeTexts.Structs
            HomeReads = typeTexts.Reads
            Segmentations = finalEnv.Segmentations
            StaticFunctions = finalEnv.StaticFunctions |> Map.filter (fun k _ -> not (k.Contains(".")))
            StaticValues = finalEnv.StaticValues |> Map.filter (fun k _ -> not (k.Contains(".")))
            TypeStatics = finalEnv.TypeStatics |> Map.filter (fun k _ -> not (k.Contains(".")))
        }
        moduleExports <- Map.add moduleName export moduleExports
    let finished = settleOpenTypes (settleUnfoldingOnly (List.rev modules)) |> List.map finishModule
    let mutable allErrors = (finished |> List.collect snd) @ crossModuleDeclErrors env program
    if List.isEmpty allErrors then allErrors <- providerTypeClashErrors env program
    // The held-back antisymmetric reynolds advice (design-finding note 9): a
    // map no stage, map or choice reads draws it now (TypeCheckInferApply,
    // buildApplySymmetry; SharedTables.ReynoldsAntiAdvice).
    for KeyValue (kernelSpan, held) in env.Shared.ReynoldsAntiAdvice |> Seq.sortBy (fun kv -> kv.Key) do
        if not (env.Shared.ReynoldsStagedKernels.Contains kernelSpan) then
            for (msg, span) in held do
                emitWarning env "BL4010" span msg
                PinSuggestions.add msg span
    // env.Shared.Warnings is shared by reference across all envWithExports updates
    // (mutable ResizeArray, not a Map), so all module-scope warnings
    // accumulate here.
    let warnings = env.Shared.Warnings |> Seq.toList
    // G190 (c): the declared `mut` positions, for lowering's storage check
    Blade.Types.MutParamTable.publish env.Shared.MutParamPositions
    ({ Modules = List.map fst finished; StructuralIdentities = List.ofSeq env.Shared.StructuralIdentities
       DerivedTypeVars = env.Shared.Subst.OpenDerivedVars }, env.Shared.Builder, allErrors, warnings)

// 13. Public Entry Point

/// Type check a program. Returns the typed program, builder, and any
/// non-fatal warnings in the Ok case; or compile errors in the Error case.
/// (Warnings emitted before a hard error is encountered are currently
/// dropped on the Error path; that's a separate refinement.)
///
/// Pre-pass: IndexTypeValidator enforces the rules for where index types may
/// appear in declaration-level type expressions. Validation errors abort
/// compilation early -- once an AST passes validation, downstream lowering
/// can assume index types only appear in their permitted positions.
/// IDE side-channel: the partial typed program + builder from the most recent
/// checkProgram. typeCheck discards these when the checker reports errors, but
/// editor tooling (Ide.fs) still wants bindings/types for the parts that DID
/// check, so a file with errors keeps its hovers. Reset at the top of typeCheck
/// and recorded after checkProgram; None means the pre-check pipeline failed
/// (no typed program produced). AsyncLocal, like ProviderRegistry.IdeStores.
module IdePartial =
    let private slot = new System.Threading.AsyncLocal<(TypedProgram * IRBuilder) option>()
    let reset () = slot.Value <- None
    let record (tp: TypedProgram) (b: IRBuilder) = slot.Value <- Some (tp, b)
    let get () : (TypedProgram * IRBuilder) option =
        match box slot.Value with null -> None | _ -> slot.Value

/// The stores this program loads that CANNOT BE READ at compile time, as
/// BL2008 errors at their load sites.
///
/// The checker reports exactly this when it reaches `let store =
/// alias.load("path")` -- but the elaborations run first, and they resolve
/// `store.index.<dim>` and provider-backed statics through a reader that
/// answers "not foldable" for a store it cannot open. So the first stage to
/// need a static extent from a missing store refuses with an error about
/// ITSELF (`ifft2: every axis extent ... must be statically known`), the
/// pipeline stops there, and the load site is never reached. This is the
/// same question asked directly, so the cause can be reported with (and
/// ahead of) its consequence.
///
/// Consulted ONLY after a stage has already failed: a program that checks
/// pays nothing, and no store is read twice on the success path. A native
/// library that will not load is left to the checker's BL2007.
let private unreadableStoreErrors (program: Program) : CompileError list =
    let program = Blade.ProviderDesugar.desugarOrIdentity program
    [ for m in program.Modules do
        let aliases =
            m.Decls |> List.fold (fun acc d ->
                match d.Value with
                | DeclImport ([pname], ImportQualified aliasOpt)
                    when (Blade.ProviderRegistry.tryFind pname).IsSome ->
                    Map.add (aliasOpt |> Option.defaultValue pname) pname acc
                | _ -> acc) Map.empty
        if not aliases.IsEmpty then
            for d in m.Decls do
                match d.Value with
                | DeclLet { Pattern = { Kind = PatternKind.PatVar root }; Value = ({ Kind = ExprKind.ExprApp ({ Kind = ExprKind.ExprField ({ Kind = ExprKind.ExprVar alias }, "load") }, [{ Kind = ExprKind.ExprLit (LitString path) }]) } as value) }
                | DeclStatic { Pattern = { Kind = PatternKind.PatVar root }; Value = ({ Kind = ExprKind.ExprApp ({ Kind = ExprKind.ExprField ({ Kind = ExprKind.ExprVar alias }, "load") }, [{ Kind = ExprKind.ExprLit (LitString path) }]) } as value) }
                    when aliases.ContainsKey alias ->
                    let pname = aliases[alias]
                    let failure =
                        try
                            (Blade.ProviderRegistry.tryFind pname).Value.LoadAsModule (IRBuilder()) root path |> ignore
                            None
                        with
                        | :? System.DllNotFoundException -> None
                        | :? System.TypeInitializationException as tix
                            when (tix.InnerException :? System.DllNotFoundException) -> None
                        | ex when not (Blade.Failure.mustSurface ex) -> Some ex.Message
                    match failure with
                    | Some detail ->
                        yield { Error = ProviderStoreUnresolvable (pname, path, detail)
                                Span = (if value.Span = noSpan then d.Span else value.Span)
                                Context = []
                                Code = None }
                    | None -> ()
                | _ -> () ]

/// F5 (floor round, the lead's ruling of 2026-11-19): a float literal whose
/// SPELLING rounds to an infinity (`1e400`), or to zero while it is not zero
/// (`1e-400`), FITS NO WIDTH -- not Float32 (R19 already refused it there)
/// and not Float64, whose double is exactly that infinity or zero (formalism
/// 2.4: a literal is never rounded to an infinity or to zero). Refused at the
/// literal, BL3020, in every context: one walk over the program AS PARSED,
/// before any elaboration or inference, so every position a literal can be
/// written in reaches it -- bindings, `let static`, function and lambda bodies
/// and parameter defaults, struct field defaults, bounds and conjuncts, impl
/// methods, generic bodies whatever their instances. The parser marks exactly
/// these literals (Ast.DegenerateFloatLiterals, on the literal's own span
/// object), so a synthesized literal is never judged. The operand of a cast is
/// refused as any other (`Float64(1e400)`, decision D15); a SUBNORMAL spelling
/// (`5e-324`) is a Float64 value (decision D16).
let private degenerateFloatLiteralErrors (program: Program) : CompileError list =
    let found = ResizeArray<Span * string>()
    // (types too -- the review's member of the class: a literal inside a TYPE,
    // a bound `Float64<min=0.0, max=1e400>`, an extent, an offset set, in an
    // alias, an annotation, a parameter, a return, a typed expression, a range)
    let rec walkTy (ty: TypeExpr) : unit =
        match ty with
        | TyNamed (_, args) -> args |> List.iter walkTy
        | TyBounded (b, lo, hi) -> walkTy b; lo |> Option.iter walk; hi |> Option.iter walk
        | TyArray (el, ixs) -> walkTy el; ixs |> List.iter walkTy
        | TyDist (o, el, axes) -> walk o; walkTy el; axes |> List.iter walkTy
        | TyAbstractArray (el, r, _) -> walkTy el; walk r
        | TyFunc (args, ret) -> args |> List.iter walkTy; walkTy ret
        | TyTuple ts -> ts |> List.iter walkTy
        | TyIdx e | TyCompoundIdx e | TySparseIdx e | TyHermitianIdx e | TyEnumIdx e
        | TyRaggedIdx e | TyIrrepsIdx e | TyTreeIdx e | TyLeafIdx e | TyNodeIdx e -> walk e
        | TyPgIrrepsIdx (_, e) -> walk e
        | TySymIdx (_, b) | TyAntisymIdx (_, b) | TyOrbIdx (_, b) ->
            (match b with
             | SymBaseExtent e -> walk e
             | SymBaseIndex t -> walkTy t
             | SymBaseProduct ts -> ts |> List.iter walkTy)
        | TyProduct factors -> factors |> List.iter walkTy
        | TyBoundedIdx (lo, hi) -> walk lo; walk hi
        | TyChunked (inner, spec) -> walkTy inner; walk spec
        | TyEquivIdx (d, g, r) -> walk d; walkTy g; walkTy r
        | TyDepIdx (o, _, body) -> walkTy o; walkTy body
        | TyHalo (inner, offs) -> walkTy inner; walk offs
        | TyConstrained (t, _) | TyPoly t -> walkTy t
        | _ -> ()
    and walkBinding (b: Binding) = b.Type |> Option.iter walkTy
    and walk (e: Expr) : unit =
        Blade.Unfold.mapExprPre (fun x ->
            match x.Kind with
            | ExprKind.ExprLit (LitFloat _) ->
                (match DegenerateFloatLiterals.spellingOf x.Span with
                 | Some text -> found.Add((x.Span, text))
                 | None -> ())
                None
            // (the walk does not enter parameter lists or types: here)
            | ExprKind.ExprLambda (ps, _, _) ->
                for p in ps do
                    p.Default |> Option.iter walk
                    p.Type |> Option.iter walkTy
                None
            | ExprKind.ExprTyped (_, ty) -> walkTy ty; None
            | ExprKind.ExprRange tys -> tys |> List.iter walkTy; None
            | ExprKind.ExprReverse ty -> walkTy ty; None
            | ExprKind.ExprHalo (ty, offs) -> walkTy ty; walk offs; None
            | ExprKind.ExprLet (b, _) -> walkBinding b; None
            | ExprKind.ExprBlock (stmts, _) ->
                let rec st (s: Stmt) =
                    match s with
                    | StmtLet b -> walkBinding b
                    | StmtSpanned (inner, _) -> st inner
                    | _ -> ()
                stmts |> List.iter st
                None
            | _ -> None) e |> ignore
    let walkParams (ps: ParamDecl list) =
        for p in ps do
            p.Default |> Option.iter walk
            p.Type |> Option.iter walkTy
    let walkFn (f: FunctionDecl) =
        walkParams f.Params
        f.ReturnType |> Option.iter walkTy
        walk f.Body
    for m in program.Modules do
        for d in m.Decls do
            match d.Value with
            | DeclFunction f -> walkFn f
            | DeclLet b | DeclStatic b -> walkBinding b; walk b.Value
            | DeclImpl impl -> walkTy impl.ForType; impl.Methods |> List.iter walkFn
            | DeclInterface i -> for s in i.Methods do walkParams s.Params; walkTy s.ReturnType
            | DeclType (TyDeclStruct (_, _, fields, constraints, _)) ->
                for fd in fields do
                    walkTy fd.Type
                    fd.Default |> Option.iter walk
                    fd.Bound |> Option.iter (fun b -> b.Lo |> Option.iter walk; b.Hi |> Option.iter walk)
                constraints |> List.iter walk
            | DeclType (TyDeclMutualGroup (members, constraints)) ->
                for (_, ty) in members do walkTy ty
                constraints |> List.iter walk
            | DeclType (TyDeclAlias (_, _, body)) -> walkTy body
            | DeclType (TyDeclSum (_, _, variants)) -> for v in variants do v.Data |> Option.iter walkTy
            | DeclUnit _ | DeclImport _ -> ()
    found
    |> Seq.distinctBy fst
    |> Seq.map (fun (sp, text) ->
        let digits = text.TrimStart('-', '+')
        let v = match System.Double.TryParse(digits, System.Globalization.NumberStyles.Float, System.Globalization.CultureInfo.InvariantCulture) with
                | true, v -> v
                | _ -> 0.0
        let what =
            if System.Double.IsInfinity v then
                "rounds to an infinity at every width: its magnitude lies beyond Float64's finite range (the largest Float64 is about 1.7976931348623157e308)"
            else
                "rounds to zero at every width, but it is not zero: its magnitude lies below the smallest Float64 (about 4.9406564584124654e-324)"
        let msg =
            $"the float literal `{text}` {what}, so it fits no float type -- Blade never rounds a literal to an infinity or to zero (formalism 2.4). "
            + "Write a literal that fits (`0.0` if zero is meant), or produce the value by arithmetic"
        ({ Error = ImplicitNumericMix msg; Span = sp; Context = []; Code = None } : CompileError))
    |> List.ofSeq

/// DESIGN-FINDING NOTE 4 (ruled 2026-12-19): a DIMENSION WITH NO CONTENT
/// WRITTEN IN THE SOURCE is refused, BL3039 -- "Idx<0> isn't something a user
/// would write intentionally"; where an empty case is needed it is `zero`, a
/// fold's seed or a let-rec base arm. One walk over the program AS PARSED,
/// like the float-literal pass above, so only the user's own text is judged
/// (an extent the compiler mints, a deduced empty compact pool, a range or a
/// filter empty at run time are legal). What it refuses:
///   * an index type whose extent is statically zero: `Idx<0>`, `SymIdx<r, 0>`,
///     `AntisymIdx<r, 0>`, `HermitianIdx<0>`, a factor of a product
///     (`<Idx<3>, Idx<0>>`, G618) -- an extent the static evaluator
///     folds to 0, so any `let static` it names counts however that static was
///     written: `%`, `^`, a static function, a decided `if`, another module's
///     static (G615). Any position a type is written: an alias, an annotation,
///     a parameter, a return, a `range<...>`, a typed expression;
///   * an empty array literal `[]` written as a value (not as a row of an
///     enclosing literal: the last row of a strict triangle, `[[1, 2], [3], []]`,
///     and a ragged literal's empty row are content of a non-empty array).
/// The static range `lo..hi` with lo >= hi is refused where it is typed
/// (TypeCheckInfer.inferDotDotRange), the static evaluator being there.
/// The same walk refuses an extent PAST ITS WIDTH (BL4003, G619): one whose
/// value, or whose arithmetic on the way, leaves the width it is computed at
/// (StaticEval.foldExtent), so that the dimension would have a wrapped length;
/// and one that folds below zero (BL4003, G735), in any of these positions.
/// What the evaluator does not fold is UNREAD, never refused and never another
/// error here: a run-time or generic length, a failing static (BL4002 reports
/// it), one read from a provider's store, an `ml.*` size (its call has no
/// meaning before the ML elaboration). An imported static function is folded
/// as its own module folds it (G617).
let private emptyDimensionErrors (program: Program) : CompileError list =
    // (where, what, was the extent read through a name, the statics it names
    // whose own arithmetic wrapped)
    let found = ResizeArray<struct (Span * string * bool * string list)>()
    let pastWidth = ResizeArray<struct (Span * ElemType)>()
    let negative = ResizeArray<struct (Span * int64 * bool)>()
    // Each module's statics, folded at the first extent that names one, in the
    // module that defines them: an imported name is the value its own module
    // gave it, an imported static function is evaluated over that module's
    // statics, and only a module before this one is known, as in checkModule.
    let staticsOf = System.Collections.Generic.Dictionary<string, StaticEval.FoldedStatics>()
    let foldStatics (m: ModuleDecl) : StaticEval.FoldedStatics =
        // (the modules folded so far: a later one is not this module's to read)
        let before = staticsOf |> Seq.map (fun kv -> (kv.Key, kv.Value)) |> Map.ofSeq
        lazy (
            let imported, importedWrapped = StaticEval.importedStatics (fun n -> Map.tryFind n before) m.Decls
            StaticEval.resolveExactStatics imported m.Decls
            |> Option.map (fun (env, wrapped) -> env, Set.union wrapped importedWrapped))
    let current = ref (lazy None)
    // `bound`: the parameters and locals in scope, which hide a static of the
    // same name (TypeEnv.hideStatic). An extent over one of them (a dependent
    // row length, `n * n - i`) is judged in its parts that name none, and for
    // their width only: `whole` is None there.
    let rec judgeExtent (bound: Set<string>) (whole: string option) (e: Expr) =
        let names = StaticEval.collectFreeNames e
        if Set.isEmpty (Set.intersect names bound) then
            let env, wrapped =
                match (if Set.isEmpty names then None else current.Value.Value) with
                | Some statics -> statics
                | None -> StaticEval.emptyStaticEnv (), Set.empty
            match StaticEval.foldExtent env e, whole with
            | StaticEval.ExtentIs 0L, Some what ->
                found.Add (struct (e.Span, what, not (Set.isEmpty names), Set.toList (Set.intersect names wrapped)))
            | StaticEval.ExtentIs n, Some _ when n < 0L -> negative.Add (struct (e.Span, n, not (Set.isEmpty names)))
            | StaticEval.ExtentPastWidth w, _ -> pastWidth.Add (struct (e.Span, w))
            | _ -> ()
        else
            match e.Kind with
            | ExprKind.ExprBinOp (_, _, l, r) -> judgeExtent bound None l; judgeExtent bound None r
            | ExprKind.ExprUnaryOp (_, x) -> judgeExtent bound None x
            | _ -> ()
    let extent (bound: Set<string>) (what: string) (e: Expr) = judgeExtent bound (Some what) e
    let rec walkTy (bound: Set<string>) (ty: TypeExpr) : unit =
        let go = walkTy bound
        match ty with
        | TyIdx e -> extent bound "Idx<0>" e
        | TyHermitianIdx e -> extent bound "HermitianIdx<0>" e
        | TySymIdx (_, b) | TyAntisymIdx (_, b) | TyOrbIdx (_, b) ->
            (match b with
             | SymBaseExtent e -> extent bound "a compact index type over a base of extent 0" e
             | SymBaseIndex t -> go t
             | SymBaseProduct ts -> ts |> List.iter go)
        // a product slot has no content when one factor has none (G618)
        | TyProduct factors -> factors |> List.iter go
        | TyNamed (_, args) -> args |> List.iter go
        | TyBounded (b, _, _) -> go b
        | TyArray (el, ixs) -> go el; ixs |> List.iter go
        | TyDist (_, el, axes) -> go el; axes |> List.iter go
        | TyAbstractArray (el, _, _) -> go el
        | TyFunc (args, ret) -> args |> List.iter go; go ret
        | TyTuple ts -> ts |> List.iter go
        | TyChunked (inner, _) -> go inner
        | TyEquivIdx (_, g, r) -> go g; go r
        | TyDepIdx (o, p, body) -> go o; walkTy (Set.add p bound) body
        | TyHalo (inner, _) -> go inner
        | TyConstrained (t, _) | TyPoly t -> go t
        | _ -> ()
    let walkBinding (bound: Set<string>) (b: Binding) = b.Type |> Option.iter (walkTy bound)
    let binding (bound: Set<string>) (b: Binding) = Set.union bound (Blade.Unfold.patternBinders b.Pattern)
    let rec walk (bound: Set<string>) (e: Expr) : unit =
        Blade.Unfold.mapExprPre (fun x ->
            match x.Kind with
            | ExprKind.ExprArrayLit [] -> found.Add (struct (x.Span, "an empty array literal `[]`", false, [])); None
            // a row of a literal is content of the enclosing array: its
            // elements' own expressions are still walked
            | ExprKind.ExprArrayLit elems ->
                let rec rows (el: Expr) =
                    match el.Kind with
                    | ExprKind.ExprArrayLit inner -> inner |> List.iter rows
                    | _ -> walk bound el
                elems |> List.iter rows
                Some x
            | ExprKind.ExprTyped (_, ty) -> walkTy bound ty; None
            | ExprKind.ExprRange tys -> tys |> List.iter (walkTy bound); None
            | ExprKind.ExprReverse ty -> walkTy bound ty; None
            | ExprKind.ExprHalo (ty, _) -> walkTy bound ty; None
            // the binding forms: each body is walked under its own binders
            | ExprKind.ExprLambda (ps, _, body) ->
                let inner = ps |> List.fold (fun s p -> Set.add p.Name s) bound
                for p in ps do
                    p.Default |> Option.iter (walk bound)
                    p.Type |> Option.iter (walkTy inner)
                walk inner body
                Some x
            | ExprKind.ExprLet (b, body) ->
                walkBinding bound b
                walk bound b.Value
                walk (binding bound b) body
                Some x
            | ExprKind.ExprBlock (stmts, final) ->
                let inner = stmts |> List.fold walkStmt bound
                final |> Option.iter (walk inner)
                Some x
            | ExprKind.ExprMatch (scrutinee, cases) ->
                walk bound scrutinee
                for c in cases do
                    let inner = Set.union bound (Blade.Unfold.patternBinders c.Pattern)
                    c.Guard |> Option.iter (walk inner)
                    walk inner c.Body
                Some x
            | ExprKind.ExprRecArray def ->
                let self = Set.add def.Name bound
                def.SeedArm |> Option.iter (fun (v, seed) -> walk (Set.add v self) seed)
                let inner = Set.union self (Set.ofList (def.PrefixVar :: def.StepVar :: def.StepRest))
                def.Guard |> Option.iter (walk inner)
                walk inner def.SliceExpr
                Some x
            | _ -> None) e |> ignore
    and walkStmt (bound: Set<string>) (s: Stmt) : Set<string> =
        match s with
        | StmtLet b -> walkBinding bound b; walk bound b.Value; binding bound b
        | StmtAssign (l, _, r) -> walk bound l; walk bound r; bound
        | StmtExpr x -> walk bound x; bound
        | StmtForIn (v, range, body) -> walk bound range; body |> List.fold walkStmt (Set.add v bound) |> ignore; bound
        | StmtSpanned (inner, _) -> walkStmt bound inner
    let walkParams (outer: Set<string>) (ps: ParamDecl list) : Set<string> =
        let inner = ps |> List.fold (fun s p -> Set.add p.Name s) outer
        for p in ps do
            p.Default |> Option.iter (walk outer)
            p.Type |> Option.iter (walkTy inner)
        inner
    let walkFn (f: FunctionDecl) =
        let inner = walkParams (Set.ofList f.TypeParams) f.Params
        f.ReturnType |> Option.iter (walkTy inner)
        walk inner f.Body
    for m in program.Modules do
        current.Value <- foldStatics m
        for d in m.Decls do
            match d.Value with
            | DeclFunction f -> walkFn f
            | DeclLet b | DeclStatic b -> walkBinding Set.empty b; walk Set.empty b.Value
            | DeclImpl impl -> walkTy Set.empty impl.ForType; impl.Methods |> List.iter walkFn
            | DeclInterface i -> for s in i.Methods do walkTy (walkParams Set.empty s.Params) s.ReturnType
            | DeclType (TyDeclStruct (_, tps, fields, _, _)) ->
                let inner = Set.ofList (tps @ (fields |> List.map (_.Name)))
                for fd in fields do
                    walkTy inner fd.Type
                    fd.Default |> Option.iter (walk inner)
            | DeclType (TyDeclMutualGroup (members, _)) -> for (_, ty) in members do walkTy Set.empty ty
            | DeclType (TyDeclAlias (_, tps, body)) -> walkTy (Set.ofList tps) body
            | DeclType (TyDeclSum (_, tps, variants)) -> for v in variants do v.Data |> Option.iter (walkTy (Set.ofList tps))
            | DeclUnit _ | DeclImport _ -> ()
        staticsOf[String.concat "." m.Name] <- current.Value
    // A static struct with no cell is refused at its own constraint (BL3040),
    // and `idx_card` of it is 0: the extents that name a static wait for that
    // report rather than hide it.
    let anEmptyStruct =
        lazy (staticsOf.Values |> Seq.exists (fun s ->
                match s.Value with
                | Some (env, _) ->
                    env.Structs |> Map.exists (fun n info ->
                        info.IsStatic && (match Blade.StructIdxSpec.structCard env n with Ok 0 -> true | _ -> false))
                | None -> false))
    let empty =
      found
      |> Seq.filter (fun (struct (_, _, named, _)) -> not (named && anEmptyStruct.Value))
      |> Seq.distinctBy (fun (struct (sp, _, _, _)) -> sp)
      |> Seq.map (fun (struct (sp, what, _, wrapped)) ->
        let wrapNote =
            match wrapped with
            | [] -> ""
            | names ->
                let list = names |> List.map (fun n -> $"`{n}`") |> String.concat ", "
                $". Here the 0 is what integer overflow left: the arithmetic of {list} passes its width and wraps around (compute it at Int64: `let static n: Int64 = 65536`)"
        let msg =
            $"{what} is a dimension with no content: Blade never writes one (design-finding note 4). "
            + "Give the dimension its content, or let the data be empty at run time (a range with a run-time bound, "
            + "a mask that keeps nothing); where the empty case itself is meant, it is `zero` -- a fold's starting value "
            + "(`reduce(xs, op, seed)`) or a recursive array's base arm" + wrapNote
        ({ Error = EmptyDimensionErr msg; Span = sp; Context = []; Code = None } : CompileError))
      |> List.ofSeq
    let past =
        pastWidth
        |> Seq.distinctBy (fun (struct (sp, _)) -> sp)
        |> Seq.map (fun (struct (sp, w)) ->
            let msg = StaticEval.pastWidthMessage "the extent of this index type" w
            ({ Error = IndexTypeErr msg; Span = sp; Context = []; Code = None } : CompileError))
        |> List.ofSeq
    let below =
        negative
        |> Seq.distinctBy (fun (struct (sp, _, _)) -> sp)
        |> Seq.map (fun (struct (sp, n, computed)) ->
            let msg =
                if computed then $"an index type's extent is a count of positions and must be non-negative, but this one folds to {n}."
                else $"the extent of this index type must be a non-negative integer, but it is {n}."
            ({ Error = IndexTypeErr msg; Span = sp; Context = []; Code = None } : CompileError))
        |> List.ofSeq
    empty @ past @ below

/// `let k = lambda(a) -> E |> compute` pipes the LAMBDA into `compute` (formalism 15.1: a lambda's body ends before
/// `|>`), and a function computed is the function that computes: `lambda(a) -> (E |> compute)`. Rewritten on the program
/// as written, so that such a name is a named lambda to every later stage, the declaration it abbreviates (formalism
/// 4.3): `function k(a) = E |> compute` reads the same way. It was one value, whose first use decided its parameters.
let private computedLambdas (program: Program) : Program =
    let rec rw (e: Expr) : Expr = Blade.Unfold.mapExprPre visit e
    and visit (e: Expr) : Expr option =
        match e.Kind with
        | ExprKind.ExprCompute { Kind = ExprKind.ExprLambda (parms, clause, body); Span = at } ->
            Some { Kind = ExprKind.ExprLambda (parms, clause, { Kind = ExprKind.ExprCompute (rw body); Span = body.Span }); Span = at }
        | _ -> None
    let func (f: FunctionDecl) = { f with Body = rw f.Body }
    { program with
        Modules =
            program.Modules |> List.map (fun m ->
                { m with
                    Decls =
                        m.Decls |> List.map (fun d ->
                            { d with
                                Value =
                                    match d.Value with
                                    | DeclLet b -> DeclLet { b with Value = rw b.Value }
                                    | DeclStatic b -> DeclStatic { b with Value = rw b.Value }
                                    | DeclFunction f -> DeclFunction (func f)
                                    | DeclImpl impl -> DeclImpl { impl with Methods = List.map func impl.Methods }
                                    | other -> other }) }) }

/// G288 (a), floor round (the lead's ruling, reading 1, accepted by the
/// user): an operator SECTION bound to a name (`let op = (+)`) IS the lambda
/// it abbreviates, `lambda(x, y) -> x + y`, so formalism 4.3 applies to it
/// unchanged -- a direct call by its name (`op(a, b)`, the named infix
/// `a :op: b`) decides its types like any let-bound lambda's, and a call
/// through a value use (an alias, a tuple member, an argument) decides
/// nothing (BL3020 on a width it does not have). It was lifted over Float64
/// parameters whatever it met: `op(1, 2)` was 3.0, an Int64 product a
/// double. Rewritten on the program as written, before any elaboration, so
/// every later stage sees an ordinary lambda. A section in a KERNEL slot
/// (`reduce(A, (+))`, `method_for(A, B) <@> (*)`) is not a binding and is
/// untouched, and so is a `let mut` one (it may be reassigned another
/// callable) and every non-operator section (`(<&!>)` and the combinators).
let private sectionValuesAsLambdas (program: Program) : Program =
    let valueOp (op: BinOp) =
        match op with
        | OpAdd | OpSub | OpMul | OpDiv | OpMod | OpCaret
        | OpEq | OpNeq | OpLt | OpLe | OpGt | OpGe | OpAnd | OpOr -> true
        | _ -> false
    let lambdaOf (at: Expr) (op: BinOp) : Expr =
        let p (n: string) : LambdaParam = { Name = n; Type = None; Default = None; NameSpan = noSpan }
        let v (n: string) = inheritSpan at (ExprKind.ExprVar n)
        inheritSpan at (ExprKind.ExprLambda ([ p "x"; p "y" ], None, inheritSpan at (ExprKind.ExprBinOp (Elementwise, op, v "x", v "y"))))
    // A NAME bound to a section and used DIRECTLY as the kernel of a `reduce` is
    // that section there (an apply slot keeps the lambda twin: the lead's ruling), as
    // on master (the lead's follow-up: `let op = (+); reduce(codes, op)` folds
    // EnumIdx keys as `reduce(codes, (+))` does). Only a name bound exactly ONCE
    // in the program (not shadowed anywhere, no parameter of that name) and never
    // assigned; every other use keeps the lambda.
    let binders = System.Collections.Generic.Dictionary<string, int>()
    let assigned = System.Collections.Generic.HashSet<string>()
    let sectionOf = System.Collections.Generic.Dictionary<string, BinOp>()
    let uses = System.Collections.Generic.Dictionary<string, int>()
    let kernelUses = System.Collections.Generic.Dictionary<string, int>()
    let count (d: System.Collections.Generic.Dictionary<string, int>) (n: string) = d[n] <- (match d.TryGetValue n with | true, c -> c + 1 | _ -> 1)
    let bind (n: string) = binders[n] <- (match binders.TryGetValue n with | true, c -> c + 1 | _ -> 1)
    let rec rootName (e: Expr) =
        match e.Kind with
        | ExprKind.ExprVar n -> Some n
        | ExprKind.ExprApp (b, _) | ExprKind.ExprField (b, _) | ExprKind.ExprTupleIndex (b, _) -> rootName b
        | _ -> None
    // EVERY name a pattern can introduce is a binder (fail closed: a shadowing
    // destructure or match arm makes the name ineligible).
    let rec patBinders (pat: Pattern) : string list =
        match pat.Kind with
        | PatternKind.PatVar n -> [ n ]
        | PatternKind.PatWildcard | PatternKind.PatLit _ -> []
        | PatternKind.PatTuple ps -> ps |> List.collect patBinders
        | PatternKind.PatCons (h, tl) -> patBinders h @ patBinders tl
        | PatternKind.PatStruct (_, fs) -> fs |> List.collect (snd >> patBinders)
        | PatternKind.PatVariant (_, po) -> po |> Option.map patBinders |> Option.defaultValue []
        | PatternKind.PatGuarded (q, _) | PatternKind.PatTyped (q, _) -> patBinders q
    let scanBinding (b: Binding) =
        patBinders b.Pattern |> List.iter bind
        match b.Pattern.Kind, b.Mutability, b.Value.Kind with
        | PatternKind.PatVar n, (BindLet | BindConst), ExprKind.ExprSection op when valueOp op -> sectionOf[n] <- op
        | _ -> ()
    let rec scanStmt (s: Stmt) =
        match s with
        | StmtLet b -> scanBinding b
        | StmtAssign (l, _, _) -> rootName l |> Option.iter (assigned.Add >> ignore)
        | StmtSpanned (inner, _) -> scanStmt inner
        | StmtForIn (v, _, body) -> bind v; body |> List.iter scanStmt
        | StmtExpr _ -> ()
    let scan (e: Expr) =
        Blade.Unfold.mapExprPre (fun x ->
            (match x.Kind with
             | ExprKind.ExprBlock (stmts, _) -> stmts |> List.iter scanStmt
             | ExprKind.ExprLet (b, _) -> scanBinding b
             | ExprKind.ExprLambda (ps, _, _) -> for p in ps do bind p.Name
             | ExprKind.ExprMatch (_, cases) -> for c in cases do patBinders c.Pattern |> List.iter bind
             | ExprKind.ExprRecArray def ->
                 bind def.Name; bind def.PrefixVar; bind def.StepVar; List.iter bind def.StepRest
                 def.SeedArm |> Option.iter (fst >> bind)
             | ExprKind.ExprAssign (l, _) -> rootName l |> Option.iter (assigned.Add >> ignore)
             | ExprKind.ExprVar n -> count uses n
             | ExprKind.ExprReduce (_, { Kind = ExprKind.ExprVar n }, _, _) -> count kernelUses n
             | _ -> ())
            None) e |> ignore
    let scanFn (f: FunctionDecl) = bind f.Name; (for p in f.Params do bind p.Name); scan f.Body
    // the module whose top level binds the section, for a use in another module
    let homeOf = System.Collections.Generic.Dictionary<string, QualifiedName>()
    for m in program.Modules do
        for d in m.Decls do
            match d.Value with
            | DeclLet b | DeclStatic b ->
                (match b.Pattern.Kind, b.Value.Kind with
                 | PatternKind.PatVar n, ExprKind.ExprSection _ -> homeOf[n] <- m.Name
                 | _ -> ())
                scanBinding b; scan b.Value
            | DeclFunction f -> scanFn f
            | DeclImpl impl -> impl.Methods |> List.iter scanFn
            | _ -> ()
    // (a section name used ONLY in kernel slots stays the section binding it was
    // on master, untouched: nothing calls it, so it needs no lambda and no rewrite)
    // FAIL CLOSED across modules (the lead's review): another module may reach the
    // binding (`Lib.op`, `from Lib import op`), so only a SINGLE-module program
    // keeps a fold-only section binding raw; it needs at least one fold use.
    let onlyKernel (n: string) =
        program.Modules.Length = 1
        && (match kernelUses.TryGetValue n with | true, k -> k > 0 | _ -> false)
        && binders[n] = 1 && not (assigned.Contains n)
        && (match uses.TryGetValue n with | true, u -> u | _ -> 0) = (match kernelUses.TryGetValue n with | true, k -> k | _ -> 0)
    let oneSection (n: string) = sectionOf.ContainsKey n && binders[n] = 1 && not (assigned.Contains n) && not (onlyKernel n)
    // Is the top-level section `n` a name of module `at` -- its own, or brought
    // in by a `from M import n` whose M has it? (G302: an importer's `reduce(xs,
    // Lib.op)` is the defining module's `reduce(xs, op)`.)
    let rec names (fuel: int) (at: QualifiedName) (n: string) : bool =
        match homeOf.TryGetValue n with
        | false, _ -> false
        | true, home ->
            home = at
            || (fuel > 0
                && program.Modules |> List.exists (fun m ->
                    m.Name = at
                    && m.Decls |> List.exists (fun d ->
                        match d.Value with
                        | DeclImport (qn, ImportSelective ids) -> List.contains n ids && names (fuel - 1) qn n
                        | _ -> false)))
    let rewriteDecls (modul: ModuleDecl) : Located<Decl> list =
        let kernelSection (e: Expr) : Expr option =
            let section n = Some (inheritSpan e (ExprKind.ExprSection (sectionOf[n])))
            match e.Kind with
            | ExprKind.ExprVar n when oneSection n && (not (homeOf.ContainsKey n) || names program.Modules.Length modul.Name n) -> section n
            | ExprKind.ExprField ({ Kind = ExprKind.ExprVar alias }, n)
                when oneSection n && not (binders.ContainsKey alias)
                     && modul.Decls |> List.exists (fun d ->
                         match d.Value with
                         | DeclImport (qn, ImportQualified a) ->
                             Option.defaultValue (List.last qn) a = alias && names program.Modules.Length qn n
                         | _ -> false) -> section n
            | _ -> None
        let rec rw (e: Expr) : Expr = Blade.Unfold.mapExprPre visit e
        and visit (x: Expr) : Expr option =
            match x.Kind with
            | ExprKind.ExprReduce (a, k, init, ax) when (kernelSection k).IsSome ->
                Some (inheritSpan x (ExprKind.ExprReduce (rw a, (kernelSection k).Value, Option.map rw init, ax)))
            | ExprKind.ExprBlock (stmts, fin) -> Some (inheritSpan x (ExprKind.ExprBlock (stmts |> List.map rwStmt, Option.map rw fin)))
            | ExprKind.ExprLet (b, body) -> Some (inheritSpan x (ExprKind.ExprLet (rwBinding b, rw body)))
            | _ -> None
        and rwStmt (s: Stmt) : Stmt =
            match s with
            | StmtLet b -> StmtLet (rwBinding b)
            | StmtSpanned (inner, sp) -> StmtSpanned (rwStmt inner, sp)
            | other -> Blade.Unfold.mapStmtPre visit other
        and rwBinding (b: Binding) : Binding =
            match b.Mutability, b.Pattern.Kind, b.Value.Kind with
            | (BindLet | BindConst), PatternKind.PatVar n, ExprKind.ExprSection op when valueOp op && onlyKernel n -> b
            | (BindLet | BindConst), PatternKind.PatVar _, ExprKind.ExprSection op when valueOp op ->
                { b with Value = lambdaOf b.Value op }
            | _ -> { b with Value = rw b.Value }
        let rwFn (f: FunctionDecl) =
            { f with Body = rw f.Body
                     Params = f.Params |> List.map (fun p -> { p with Default = Option.map rw p.Default }) }
        modul.Decls |> List.map (fun d ->
            let v =
                match d.Value with
                | DeclLet b -> DeclLet (rwBinding b)
                | DeclStatic b -> DeclStatic { b with Value = rw b.Value }
                | DeclFunction f -> DeclFunction (rwFn f)
                | DeclImpl impl -> DeclImpl { impl with Methods = impl.Methods |> List.map rwFn }
                | other -> other
            { d with Value = v })
    { program with Modules = program.Modules |> List.map (fun m -> { m with Decls = rewriteDecls m }) }

/// The value of a checked `let static` as source, each number at its width (StaticEval.staticValueToExpr's
/// spelling); None where it is no plain literal.
let rec private checkedStaticAsSource (t: TypedExpr) : Expr option =
    let cast (name: string) (lit: Literal) =
        Some (mkExpr t.Span (ExprKind.ExprApp (mkExpr t.Span (ExprKind.ExprVar name), [ mkExpr t.Span (ExprKind.ExprLit lit) ])))
    match t.Kind, IR.stripUnits t.Type with
    | TExprLit (LitInt n), IRTScalar (ETInt32 | ETNat32 | ETNat64 as et) -> cast (Blade.Types.castNameOf et) (LitInt n)
    | TExprLit (LitInt n), _ -> cast "Int64" (LitInt n)
    | TExprTuple es, _ ->
        let parts = es |> List.map checkedStaticAsSource
        if parts |> List.forall Option.isSome then Some (mkExpr t.Span (ExprKind.ExprTuple (parts |> List.map Option.get))) else None
    | _ -> None

let rec typeCheck (program: Program) : Result<TypedProgram * IRBuilder * string list, CompileError list> =
    let program = settleStaticsByChecking program
    match typeCheckStages program with
    | Ok _ as ok -> ok
    | Error errors ->
        let isStoreError (e: CompileError) =
            match e.Error with
            | ProviderStoreUnresolvable _ | ProviderNativeLoadFailure _ -> true
            | _ -> false
        // The checker already named a store: nothing to add.
        if errors |> List.exists isStoreError then Error errors
        else
            // The store scan only adds a cause to errors already found: any failure
            // of its own answers "nothing to add" -- but an internal failure or a
            // stack-guard trip surfaces as itself (K17).
            match (try unreadableStoreErrors program with ex when not (Blade.Failure.mustSurface ex) -> []) with
            | [] -> Error errors
            // Cause first, then what it broke.
            | stores -> Error (stores @ errors)

/// A STATIC THAT READS THE TYPE OF AN ARRAY WHOSE SHAPE ONLY THE CHECKER INFERS (gap G864): `let static n = extents(xs)`
/// over the result of a map or a call. The domain modules and the static formers are expanded before any type is known,
/// and the shapes ElabShapes can tell do not reach such an array, so an axis `Idx<n>` was not static to `sp.fft(z)`.
/// The checker answers: the declarations up to the static are checked as a program of their own, and the value the
/// static has there takes the place of its right side. Only in a module that has something to expand, only for a static
/// that is declared above everything that names it, and only where the shapes gave no answer; an earlier error leaves
/// the program as written, and the check of the whole program reports it.
and private settleStaticsByChecking (program: Program) : Program =
    let expands (m: ModuleDecl) =
        m.Decls |> List.exists (fun d ->
            match d.Value with
            | DeclImport ([ ("ml" | "sgs" | "ppl" | "math" | "rand" | "spectra") ], _) -> true
            | DeclLet b | DeclStatic b ->
                let mutable former = false
                Blade.Unfold.mapExprPre (fun x -> (if x.Kind.IsExprStatic then former <- true); None) b.Value |> ignore
                former
            | _ -> false)
    let candidates (m: ModuleDecl) = m.Decls |> List.exists (fun d -> match d.Value with DeclStatic _ -> true | _ -> false) && expands m
    if not (program.Modules |> List.exists candidates) then program
    else
        // (what the stages below install before they fold a static: each call is idempotent)
        Blade.ProviderStatics.install ()
        Blade.StructIdxSpec.install ()
        Blade.Sgs.Elaborate.registerShapes ()
        Blade.Ppl.Elaborate.registerShapes ()
        Blade.Math.Elaborate.registerShapes ()
        Blade.Spectra.Elaborate.registerShapes ()
        Blade.ML.Elaborate.registerShapes ()
        Blade.ML.Statics.install ()
        /// The first static of `m`, after the declaration `after`, that nothing here gives a value.
        let unsettled (modules: ModuleDecl list) (after: int) (m: ModuleDecl) =
            match Blade.ElabShapes.resolveStaticsByShapes modules m.Decls with
            | Error _ -> None
            | Ok (_, failures) ->
                m.Decls |> List.indexed |> List.tryPick (fun (i, d) ->
                    match d.Value with
                    | DeclStatic b when i > after && i < m.Decls.Length - 1
                                        && failures |> List.exists (fun f -> f.Span = d.Span && f.Misfit.IsNone)
                                        && not (StaticEval.collectPatternBindings b.Pattern |> Set.exists (Blade.Unfold.referencedIn (List.take i m.Decls))) ->
                        Some (i, d, b)
                    | _ -> None)
        let rec settle (before: ModuleDecl list) (after: int) (m: ModuleDecl) : ModuleDecl =
            match unsettled (before @ [ m ]) after m with
            | None -> m
            | Some (i, d, b) ->
                let mark = Blade.Effects.Decisions.mark ()
                let upTo = { program with Modules = before @ [ { m with Decls = List.take (i + 1) m.Decls } ] }
                let checkedValue =
                    match typeCheck upTo with
                    | Ok (typed, _, _) ->
                        typed.Modules |> List.tryLast
                        |> Option.bind (fun tm -> List.tryLast tm.Decls)
                        |> Option.bind (function TDeclStatic tb -> checkedStaticAsSource tb.Value | _ -> None)
                    | Error _ -> None
                Blade.Effects.Decisions.rollback mark
                match checkedValue with
                | None -> m
                | Some value ->
                    let settled = { d with Value = DeclStatic { b with Value = value } }
                    settle before i { m with Decls = m.Decls |> List.mapi (fun k x -> if k = i then settled else x) }
        let modules =
            program.Modules |> List.fold (fun (before: ModuleDecl list) m ->
                before @ [ if candidates m then settle before (-1) m else m ]) []
        { program with Modules = modules }

/// `program` with each selective import relieved of the names the importing
/// module declares itself as a function or a `let static`: such a declaration is
/// the module's own everywhere in it (it is known before the first line), so the
/// import binds nothing there -- `from Lib import f` beside `static function f`
/// (G737). A plain `let` hides an imported name from its own line on, which the
/// checker does. A name the library exports as a TYPE too is left to the
/// checker (bindImportedTypeName).
and private withoutHiddenImports (program: Program) : Program =
    let typesOf =
        program.Modules |> List.map (fun m ->
            (m.Name, m.Decls |> List.collect (fun d -> match d.Value with DeclType td -> typeDeclNames td | DeclUnit u -> [ u.Name ] | _ -> []) |> Set.ofList))
        |> Map.ofList
    let trim (m: ModuleDecl) =
        let own =
            m.Decls |> List.map (fun d ->
                match d.Value with
                | DeclFunction f -> Set.singleton f.Name
                | DeclStatic b -> StaticEval.collectPatternBindings b.Pattern
                | _ -> Set.empty)
            |> Set.unionMany
        let hides qname n = own.Contains n && (match Map.tryFind qname typesOf with Some ts -> not (ts.Contains n) | None -> false)
        if m.Decls |> List.exists (fun d -> match d.Value with DeclImport (q, ImportSelective ns) -> ns |> List.exists (hides q) | _ -> false) then
            { m with
                Decls =
                    m.Decls |> List.map (fun d ->
                        match d.Value with
                        | DeclImport (q, ImportSelective ns) -> { d with Value = DeclImport (q, ImportSelective (ns |> List.filter (hides q >> not))) }
                        | _ -> d) }
        else m
    { program with Modules = program.Modules |> List.map trim }

and private typeCheckStages (program: Program) : Result<TypedProgram * IRBuilder * string list, CompileError list> =
    // AST -> AST expansions, in order: ML-op elaboration first (so grad()
    // sees the generated functions as plain Blade source and can inline
    // them), then grad() expansion. Both synthesize ordinary declarations
    // that flow through validation, checking, lowering and codegen exactly
    // like user code.
    // Provider-backed statics: install the compile-time data reader before
    // ANY resolveStatics pass runs (the ML and PPL elaborations each run
    // their own; all inherit the fold through StaticEval's hook).
    Blade.ProviderStatics.install ()
    // A fresh fold log for this program (the run record's `content`-identity
    // inputs; see ProviderStatics.resetFoldLog).
    Blade.ProviderStatics.resetFoldLog ()
    // The constrained-index counting layer's `idx_card(R)` builtin, on the
    // same footing and for the same reason: registered before ANY
    // resolveStatics pass, so every elaboration's own statics can size
    // against it.
    Blade.StructIdxSpec.install ()
    // The `__ad_body` conjunct Grad stamps on synthesized derivatives (its
    // body scope vetoes implicit unit-scale conversions -- Constraints.fs).
    Blade.Constraints.registerAdBody ()
    // ... and the mark of a library kernel that has a native body.
    Blade.Constraints.registerNativeBody ()
    IdePartial.reset ()
    PinSuggestions.reset ()
    WarningLog.reset ()
    DeducedFacts.reset ()
    // Error-location side-channel: AsyncLocal, so without this a second
    // compilation in one process inherits the FIRST one's last-stamped span.
    // `checkDecl` resets it per declaration, but errors raised before any
    // declaration is checked -- the elaborations below, and `checkModule`'s
    // `let static` fold assertion -- run before that and would otherwise be
    // located in the previous source's coordinates. The real exposure is the
    // long-lived `blade ide check` path, not just the test host.
    resetCurrentStmtSpan ()
    // Phase B typed rep-deduction channel: same lifecycle as the facts channel
    // beside it. The per-module SUMMARY tables need no reset -- they hang off
    // the TypeEnv that `emptyEnv ()` builds fresh below -- but the proposal
    // channel and the skipped-polymorphic tally are AsyncLocal and would
    // otherwise accumulate across compilations in one process (the test host).
    Blade.DeduceRep.TypedCertProposals.reset ()
    Blade.DeduceRep.SkippedPolymorphic.reset ()
    // The rep-check's two channels, same lifecycle: the disagreement list must not
    // carry across compilations (it becomes compile errors), and the census
    // must count THIS program's certified decls, not the test host's history.
    Blade.DeduceRep.RepCheckDisagreements.reset ()
    Blade.DeduceRep.RepCheckCensus.reset ()
    // Register the typed polynomial engine as DeduceRep's discharger.
    // DeduceRep compiles at index 29 and cannot name Blade.ML.PolyExtractTyped
    // (index 120), so the dependency is inverted through the hook slot, tied
    // here where both are visible. Registered at every `typeCheck` entry
    // (idempotent) so the production adapter is ALWAYS installed for a real
    // compilation even if a test cleared the slot; `EngineDischarge.clear ()`
    // stays usable for test isolation.
    //
    // LIEGUARDFAILURE IS CONVERTED, NOT SWALLOWED: `engineVerdict` deliberately
    // RE-RAISES `LieDischarge.LieGuardFailure` (the post-accept float guard, a
    // compiler-bug assert, not a decoder refusal). Left alone it would be
    // eaten by an outer try/with and lost silently. Catching it HERE and
    // returning a refutation preserves its meaning: in CHECKING it surfaces
    // as a disagreement (correct for an internal guard trip); in DEDUCTION
    // it is simply a decline. No other exception gets this treatment.
    Blade.DeduceRep.EngineDischarge.register (fun resolve parms sg body ->
        try
            match Blade.ML.PolyExtractTyped.engineVerdict resolve parms sg body with
            | Some Blade.ML.PolyExtractTyped.EngineHolds ->
                Some Blade.DeduceRep.EngineConfirms
            | Some (Blade.ML.PolyExtractTyped.EngineRefutes msg) ->
                Some (Blade.DeduceRep.EngineRefutes msg)
            | None -> None
        with Blade.ML.LieDischarge.LieGuardFailure msg ->
            Some (Blade.DeduceRep.EngineRefutes
                    $"the Lie-discharge post-accept guard tripped while validating this body: {msg}"))
    IdeDeductions.reset ()
    let program = withoutHiddenImports program
    // F5: a float literal that rounds to an infinity or a false zero fits no
    // width -- judged on the program as written, before anything rewrites it.
    match degenerateFloatLiteralErrors program @ emptyDimensionErrors program with
    | _ :: _ as errs -> Error errs
    | [] ->
    // Whose a `__` name is, read before any pass mints one (G409).
    let writtenReservedNames = Blade.Unfold.reservedNamesWritten program
    // `subset` and `split` get their meaning first: every pass below sees the node and plain bindings.
    match Blade.SubsetForms.expand writtenReservedNames program with
    | Error misspelled -> Error (misspelled |> List.map (fun (at, msg) -> { Error = SubsetForm msg; Span = at; Context = []; Code = None }))
    | Ok program ->
    // G288 (a): a section bound to a name is the lambda it abbreviates.
    let program = program |> computedLambdas |> sectionValuesAsLambdas
    // Provider checkout desugar BEFORE EVERYTHING: `repo.checkout("v1.0",
    // ic.tag)` becomes the ordinary load shape `ic.load("path@tag:v1.0")`,
    // so typecheck, every elaborator's own `resolveStatics`, and
    // `checkModule`'s provider-roots scan all see a form they already
    // handle. It has to be first because Unfold, immediately below, is
    // itself the earliest `resolveStatics` consumer -- and StaticEval's miss
    // would be SILENT ("not foldable"), not an error. No-op, and
    // reference-equal, for programs with no `import icechunk`.
    // #62: every domain registers its surface ops' result shapes with the shared oracle (Blade.ElabShapes) BEFORE the
    // first elaboration pass, so a pass that runs before a domain's own (sgs and ppl before math, math before spectra)
    // reads the shape of that domain's call it meets. Idempotent.
    Blade.Sgs.Elaborate.registerShapes ()
    Blade.Ppl.Elaborate.registerShapes ()
    Blade.Math.Elaborate.registerShapes ()
    Blade.Spectra.Elaborate.registerShapes ()
    Blade.ML.Elaborate.registerShapes ()
    // (and the `ml` sizes, which the unfolding of a static former may count by: G737)
    Blade.ML.Statics.install ()
    match Blade.ProviderDesugar.expand (Blade.Unfold.nameConstants program) with
    | Error diags -> Error (diags |> List.map (compileErrorOfDiagnostic ["provider checkout desugar"]))
    | Ok program ->
    // Staged-former unfold FIRST of the elaborations: `static
    // method_for/object_for/for` argument lists elaborate to plain formers
    // before any other stage (ML/PPL/math/grad and the checker never see
    // ExprStatic).
    match Blade.Unfold.expand Blade.ElabShapes.resolveStaticsByShapes program with
    | Error diags -> Error (diags |> List.map (compileErrorOfDiagnostic ["static unfold"]))
    | Ok program ->
    match Blade.ML.Elaborate.expand program with
    | Error diags -> Error (diags |> List.map (compileErrorOfDiagnostic ["ML elaboration"]))
    | Ok program ->
    // sgs runs AFTER ML so the (future) ml.galilean judgment sees surface
    // `sgs.*` op calls at ML's seam, and before PPL/Math/Grad so its
    // generated plain source flows through them untouched.
    match Blade.Sgs.Elaborate.expand program with
    | Error diags -> Error (diags |> List.map (compileErrorOfDiagnostic ["sgs elaboration"]))
    | Ok program ->
    match Blade.Ppl.Elaborate.expand program with
    | Error diags -> Error (diags |> List.map (compileErrorOfDiagnostic ["PPL elaboration"]))
    | Ok program ->
    match Blade.Math.Elaborate.expand program with
    | Error diags -> Error (diags |> List.map (compileErrorOfDiagnostic ["math elaboration"]))
    | Ok program ->
    match Blade.Rand.Elaborate.expand program with
    | Error diags -> Error (diags |> List.map (compileErrorOfDiagnostic ["rand elaboration"]))
    | Ok program ->
    match Blade.Spectra.Elaborate.expand program with
    | Error diags -> Error (diags |> List.map (compileErrorOfDiagnostic ["spectra elaboration"]))
    | Ok program ->
    // display LAST of the module elaborations: a frame is a side effect on an
    // already-elaborated payload, so nothing downstream needs to see the
    // surface `alias.emit(...)` call.
    match Blade.Display.Elaborate.expand program with
    | Error diags -> Error (diags |> List.map (compileErrorOfDiagnostic ["display elaboration"]))
    | Ok program ->
    // C7: fuse `>>@` / `@>>` / `<$>` pipelines into ordinary maps for EVERY
    // program, not just differentiated ones. The proved Compose-Apply
    // identity (formalism.md 10.3), so it cannot change an answer -- and it
    // is what makes three-stage chains, multi-operand pipelines, and
    // function-body `let p = o1 >>@ o2` / `f <$> c` / `c1 @>> c2` emit at
    // all. Shapes it declines fall through to the IRComposeApply path
    // unchanged. Runs BEFORE grad expansion so AD inherits fused bodies.
    // G205: a let-bound lambda value is spliced at each KERNEL use (typed per
    // use, inline), ahead of fusion, which reads the same surface
    let program = instantiateLetLambdaKernels program
    let program = Blade.Grad.fuseProgram program
    match Blade.Grad.expand program with
    | Error diags -> Error (diags |> List.map (compileErrorOfDiagnostic ["grad expansion"]))
    | Ok program ->
    let validationErrors = IndexTypeValidator.validateProgram program
    if not validationErrors.IsEmpty then
        let compileErrors =
            validationErrors |> List.map (fun e ->
                { Error = IndexTypeErr e.Message; Span = e.Span; Context = [e.DeclName]; Code = Some "BL4003" })
        Error compileErrors
    else
        let (tp, builder, errors, warnings) = checkProgram writtenReservedNames program
        IdePartial.record tp builder
        // Certificate suggestions (BL4011 equivariance, BL4014 galilean) ride
        // the ordinary warning channel like the BL4010 storage pins: plain
        // strings here (what the CLI prints), structured (message, span)
        // pairs in Equiv.CertSuggestions / Galilean.GalCertSuggestions (what
        // the editor ghost-renders). Appended AFTER the checker's own --
        // equiv then galilean -- the same order
        // `Lowering.typeCheckWarningDiagnostics` assembles, so strings and
        // diagnostics stay parallel.
        let warnings =
            warnings
            @ (Blade.ML.Equiv.CertSuggestions.get () |> List.map fst)
            @ (Blade.ML.Galilean.GalCertSuggestions.get () |> List.map fst)
        // Drain the declared-certificate agreement channel. An entry here
        // means the typed walker and the seam checker reached CONTRADICTORY
        // judgments about the same certified body -- not the user's fault,
        // since the seam already accepted the program. Surfaces as an
        // INTERNAL COMPILER ERROR (BL9004) and stops the build: a compiler
        // that knows two of its own judgments disagree must not quietly
        // emit code. Abstentions are silent by construction and never reach
        // here.
        let repIce =
            Blade.DeduceRep.RepCheckDisagreements.get ()
            |> List.map (fun (owner, detail, span) ->
                { Error =
                    InternalErr $"internal compiler error: equivariance certificate validation disagrees with the elaboration checker for '{owner}': {detail}. This is a bug in the Blade compiler, not in your program -- please report it (the certificate itself was accepted by the checking authority; only the typed second opinion dissents)"
                  Span = span
                  Context = [ "equiv certificate validation" ]
                  Code = Some "BL9004" })
        let errors = errors @ repIce
        if errors.IsEmpty then Ok (tp, builder, warnings)
        else Error errors

// Re-exported so Ide.fs/Cli keep their single Blade.TypeCheck surface for
// these two; the AsyncLocal channel MODULES cannot be re-exported (module
// abbreviations are file-private in F#), so their consumers open
// Blade.TypeCheckIde directly.
let typedExprChildren = TypeCheckSupport.typedExprChildren
let builtinScalarNames = TypeLower.builtinScalarNames

// Pre-inference support: lambda capture analysis (collectFreeVars, an
// exhaustive-match walker), capture building, comm/antisym group and OMP
// helpers, bidirectional pattern checking, application/index dispatch
// (dispatchAppOrIndex), array-argument validation, and the unit-transform
// plumbing.
module Blade.TypeCheckSupport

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


// 5. Capture Analysis

/// Collect free variables in an expression (names not bound in local scope).
///
/// This is the CAPTURE ANALYSIS for lambdas: a name it fails to report is a
/// name that never rides the capture list, and the lifted kernel then emits a
/// dangling reference (BL6001). So the match is deliberately EXHAUSTIVE with
/// no wildcard arm -- a new ExprKind case must fail to compile (FS0025) rather
/// than silently join the dropped set, the same discipline `Unfold.mapExprPre`
/// follows. Over-reporting is safe (`buildCaptures` drops names that resolve
/// to no binding); under-reporting is the bug.
let rec collectFreeVars (bound: Set<string>) (expr: Expr) : Set<string> =
    match expr.Kind with
    | ExprKind.ExprVar name ->
        if Set.contains name bound then Set.empty else Set.singleton name
    | ExprKind.ExprLit _ -> Set.empty
    | ExprKind.ExprBinOp (_, _, l, r) ->
        Set.union (collectFreeVars bound l) (collectFreeVars bound r)
    | ExprKind.ExprUnaryOp (_, e) -> collectFreeVars bound e
    | ExprKind.ExprApp (f, args) ->
        Set.unionMany (collectFreeVars bound f :: (args |> List.map (collectFreeVars bound)))
    | ExprKind.ExprLambda (parms, _, body) ->
        let bound' = parms |> List.fold (fun s p -> Set.add p.Name s) bound
        // A default's free variables are captures too: at the kernel-apply
        // seam the default is spliced into the body as a body-entry let, so a
        // name it reads from the enclosing scope must ride the capture list.
        // Walked with every param bound, matching the top-level lambda checker
        // (a default may reference required params; BL3012 rejects references
        // to other DEFAULTED ones, so they can never be genuinely free here).
        // The where-clause holds only parameter idents -- comm/anticomm/omp
        // groups -- never expressions, so it contributes nothing.
        let defaultFree =
            parms
            |> List.choose (_.Default)
            |> List.map (collectFreeVars bound')
            |> List.fold Set.union Set.empty
        Set.union defaultFree (collectFreeVars bound' body)
    | ExprKind.ExprLet (binding, body) ->
        let valFree = collectFreeVars bound binding.Value
        let names = patternNames binding.Pattern
        let bound' = names |> List.fold (fun s n -> Set.add n s) bound
        Set.union valFree (collectFreeVars bound' body)
    | ExprKind.ExprIf (c, t, e) ->
        Set.unionMany [collectFreeVars bound c; collectFreeVars bound t; collectFreeVars bound e]
    | ExprKind.ExprTuple es | ExprKind.ExprArrayLit es | ExprKind.ExprZip es | ExprKind.ExprStack es | ExprKind.ExprSequence es ->
        es |> List.map (collectFreeVars bound) |> Set.unionMany
    | ExprKind.ExprJoin (es, _) ->
        es |> List.map (collectFreeVars bound) |> Set.unionMany
    | ExprKind.ExprMatch (scr, cases) ->
        let scrFree = collectFreeVars bound scr
        let caseFree = cases |> List.map (fun c ->
            let names = patternNames c.Pattern
            let bound' = names |> List.fold (fun s n -> Set.add n s) bound
            let guardFree = c.Guard |> Option.map (collectFreeVars bound')
                            |> Option.defaultValue Set.empty
            Set.union guardFree (collectFreeVars bound' c.Body))
        Set.union scrFree (Set.unionMany caseFree)
    | ExprKind.ExprBlock (stmts, finalExpr) ->
        let mutable b = bound
        let mutable free = Set.empty
        for stmt in stmts do
            match unwrapStmt stmt with
            | StmtSpanned _ -> ()  // unreachable: unwrapStmt strips the annotation
            | StmtLet binding ->
                free <- Set.union free (collectFreeVars b binding.Value)
                b <- patternNames binding.Pattern |> List.fold (fun s n -> Set.add n s) b
            | StmtAssign (lhs, _, rhs) ->
                free <- Set.union free (Set.union (collectFreeVars b lhs) (collectFreeVars b rhs))
            | StmtExpr e ->
                free <- Set.union free (collectFreeVars b e)
            | StmtForIn (varName, rangeExpr, bodyStmts) ->
                free <- Set.union free (collectFreeVars b rangeExpr)
                // Recurse over the body with the loop variable bound; nested
                // for-in loops recurse through the same walker. NOTE: like
                // the outer StmtLet case, lets inside the body extend the
                // bound set for SUBSEQUENT statements.
                let rec walkForBody (bound: Set<string>) (stmts: Stmt list) =
                    let mutable bb = bound
                    for bodyStmt in stmts do
                        match unwrapStmt bodyStmt with
                        | StmtSpanned _ -> ()  // unreachable: unwrapStmt strips the annotation
                        | StmtLet binding ->
                            free <- Set.union free (collectFreeVars bb binding.Value)
                            bb <- patternNames binding.Pattern |> List.fold (fun s n -> Set.add n s) bb
                        | StmtAssign (lhs, _, rhs) ->
                            free <- Set.union free (Set.union (collectFreeVars bb lhs) (collectFreeVars bb rhs))
                        | StmtExpr e ->
                            free <- Set.union free (collectFreeVars bb e)
                        | StmtForIn (v2, range2, body2) ->
                            free <- Set.union free (collectFreeVars bb range2)
                            walkForBody (Set.add v2 bb) body2
                walkForBody (Set.add varName b) bodyStmts
        match finalExpr with
        | Some e -> Set.union free (collectFreeVars b e)
        | None -> free
    | ExprKind.ExprMethodFor arrays -> arrays |> List.map (collectFreeVars bound) |> Set.unionMany
    | ExprKind.ExprObjectFor kernel -> collectFreeVars bound kernel
    | ExprKind.ExprPure e | ExprKind.ExprCompute e | ExprKind.ExprRead e | ExprKind.ExprRank e -> collectFreeVars bound e
    | ExprKind.ExprGuard (c, b) -> Set.union (collectFreeVars bound c) (collectFreeVars bound b)
    | ExprKind.ExprMask (a, p) -> Set.union (collectFreeVars bound a) (collectFreeVars bound p)
    | ExprKind.ExprCompound (d, m) -> Set.union (collectFreeVars bound d) (collectFreeVars bound m)
    | ExprKind.ExprSparse (v, k) -> Set.union (collectFreeVars bound v) (collectFreeVars bound k)
    | ExprKind.ExprIntersect (a, b) -> Set.union (collectFreeVars bound a) (collectFreeVars bound b)
    | ExprKind.ExprUnion (a, b) -> Set.union (collectFreeVars bound a) (collectFreeVars bound b)
    | ExprKind.ExprUnique a -> collectFreeVars bound a
    | ExprKind.ExprContains (a, v) -> Set.union (collectFreeVars bound a) (collectFreeVars bound v)
    | ExprKind.ExprGroupBy (v, k) -> Set.union (collectFreeVars bound v) (collectFreeVars bound k)
    | ExprKind.ExprGroupKeys ks -> ks |> List.map (collectFreeVars bound) |> Set.unionMany
    | ExprKind.ExprGroupBucket gk -> collectFreeVars bound gk
    | ExprKind.ExprSort (a, k) -> Set.union (collectFreeVars bound a) (collectFreeVars bound k)
    | ExprKind.ExprReduce (a, k, i, _) ->
        let baseVars = Set.union (collectFreeVars bound a) (collectFreeVars bound k)
        match i with
        | Some e -> Set.union baseVars (collectFreeVars bound e)
        | None -> baseVars
    | ExprKind.ExprExtents a -> collectFreeVars bound a
    | ExprKind.ExprReynolds (k, _) -> collectFreeVars bound k
    | ExprKind.ExprField (e, _) -> collectFreeVars bound e
    | ExprKind.ExprTupleIndex (t, i) -> Set.union (collectFreeVars bound t) (collectFreeVars bound i)
    | ExprKind.ExprStruct (_, fields, spread) ->
        let spreadRefs = spread |> Option.map (collectFreeVars bound) |> Option.defaultValue Set.empty
        Set.union spreadRefs (fields |> List.map (snd >> collectFreeVars bound) |> Set.unionMany)
    | ExprKind.ExprReplicate (n, b) -> Set.union (collectFreeVars bound n) (collectFreeVars bound b)
    | ExprKind.ExprDotDot (lo, hi) | ExprKind.ExprSubset (lo, _, hi) -> Set.union (collectFreeVars bound lo) (collectFreeVars bound hi)
    | ExprKind.ExprTyped (e, _) -> collectFreeVars bound e
    | ExprKind.ExprAssign (l, r) -> Set.union (collectFreeVars bound l) (collectFreeVars bound r)
    | ExprKind.ExprFor (src, _, kernelOpt) ->
        let srcFree = match src with
                      | ForArrays (arrs, inOpt) -> 
                          let arrFree = arrs |> List.map (collectFreeVars bound) |> Set.unionMany
                          let inFree = inOpt |> Option.map (collectFreeVars bound) |> Option.defaultValue Set.empty
                          Set.union arrFree inFree
                      | ForKernel k -> collectFreeVars bound k
        let kFree = kernelOpt |> Option.map (collectFreeVars bound) |> Option.defaultValue Set.empty
        Set.union srcFree kFree
    | ExprKind.ExprAlign (es, spec) ->
        // A BndPad boundary carries a pad EXPRESSION, which reads the
        // enclosing scope exactly like the aligned operands do.
        // Enumerated rather than wildcarded for the same reason the outer
        // match is: a future boundary mode carrying an expression must fail
        // to compile here instead of silently dropping its captures.
        let padFree =
            match spec with
            | None -> Set.empty
            | Some s ->
                match s.Boundary with
                | Ast.BoundaryMode.BndPad p -> collectFreeVars bound p
                | Ast.BoundaryMode.BndShrink
                | Ast.BoundaryMode.BndPeriodic
                | Ast.BoundaryMode.BndReflect -> Set.empty
        Set.union padFree (es |> List.map (collectFreeVars bound) |> Set.unionMany)
    | ExprKind.ExprTranspose (array, _, _) -> collectFreeVars bound array
    | ExprKind.ExprDecompact (array, _) -> collectFreeVars bound array
    | ExprKind.ExprGram (left, right) ->
        Set.union (collectFreeVars bound left) (collectFreeVars bound right)
    | ExprKind.ExprGramApply (left, right, vec) ->
        Set.unionMany [ collectFreeVars bound left; collectFreeVars bound right; collectFreeVars bound vec ]
    | ExprKind.ExprHalo (_, offsets) -> collectFreeVars bound offsets
    | ExprKind.ExprPartialApp (_, e, _) -> collectFreeVars bound e
    | ExprKind.ExprStatic e -> collectFreeVars bound e
    | ExprKind.ExprRecArray def ->
        // `let rec NAME = match NAME with | prefix :: n -> prefix :: SLICE`.
        // NAME is the family being defined -- a self-reference, not a capture
        // from an enclosing scope. PrefixVar and StepVar are the inductive
        // arm's binders; the seed arm carries its own step-var name instead
        // (its prefix position is the literal `zero`, which binds nothing).
        let selfBound = Set.add def.Name bound
        let seedFree =
            match def.SeedArm with
            | Some (seedStep, seedExpr) ->
                collectFreeVars (Set.add seedStep selfBound) seedExpr
            | None -> Set.empty
        let sliceBound = Set.union selfBound (set (def.PrefixVar :: def.StepVar :: def.StepRest))
        // The `while` guard scopes like the slice -- prefix/step are its
        // binders; anything else it reads is a genuine capture. Missing this
        // walk would silently drop guard captures from closure conversion.
        let guardFree =
            match def.Guard with
            | Some g -> collectFreeVars sliceBound g
            | None -> Set.empty
        Set.unionMany [ seedFree; guardFree; collectFreeVars sliceBound def.SliceExpr ]
    // ---- Leaves: nothing to walk, for a stated reason ----
    | ExprKind.ExprWildcard
    | ExprKind.ExprNth
    | ExprKind.ExprZero
    | ExprKind.ExprSection _ -> Set.empty
    // A qualified name (Module.Sub.name) never resolves to a LOCAL binding,
    // so it can never be a capture.
    | ExprKind.ExprQualified _ -> Set.empty
    // `arity(p)` is a compile-time query: monomorphization resolves it to an
    // integer literal (IR.IRArity), so the named param is never read as a
    // runtime value and never needs to ride the capture list.
    | ExprKind.ExprArity _ -> Set.empty
    // Type-level operands only. Extents written inside these TypeExprs must be
    // statically evaluable -- literals or `let static`, which lower as globals
    // rather than locals -- so no runtime value reaches them to be captured.
    // Same reasoning covers the TypeExpr halves of ExprBlocked / ExprHalo /
    // ExprTyped, whose expression halves are walked above.
    | ExprKind.ExprRange _
    | ExprKind.ExprReverse _ -> Set.empty

/// Extract variable names bound by a pattern.
and patternNames (pat: Pattern) : string list =
    match pat.Kind with
    | PatternKind.PatWildcard -> []
    | PatternKind.PatVar name -> [name]
    | PatternKind.PatLit _ -> []
    | PatternKind.PatTuple pats -> pats |> List.collect patternNames
    | PatternKind.PatCons (h, t) -> patternNames h @ patternNames t
    | PatternKind.PatStruct (_, fields) -> fields |> List.collect (fun (_, p) -> patternNames p)
    | PatternKind.PatVariant (_, Some p) -> patternNames p
    | PatternKind.PatVariant (_, None) -> []
    | PatternKind.PatGuarded (p, _) -> patternNames p
    | PatternKind.PatTyped (p, _) -> patternNames p

/// Build TypedVarInfo capture list from free variable names.
///
/// Two names are dropped: one that resolves to no binding at all (over-reporting
/// by `collectFreeVars` is deliberately safe), and one that resolves to a NAMED
/// function declaration. The latter lowers to an IRCallable at C++ global scope,
/// so the lambda body already emits its own -- possibly monomorphized -- name;
/// capturing it only mints a dead parameter that every call site then forwards
/// by SOURCE name, which no longer denotes anything once the callee is
/// monomorphized. One level of nesting hid this (the lambda is inlined into its
/// loop and the dead parameter goes with it); two levels made the outer lambda a
/// real call and the forwarded name a hard C++ error.
let buildCaptures (env: TypeEnv) (freeVars: Set<string>) : TypedVarInfo list =
    freeVars |> Set.toList |> List.choose (fun name ->
        let info = match Map.tryFind name env.OuterScope with
                   | Some i -> Some i
                   | None -> Map.tryFind name env.Variables
        info
        |> Option.filter (fun i -> not (env.Shared.DeclaredFuncIds.Contains i.VarId))
        |> Option.map (fun i ->
            { Name = name; Type = i.Type; Identity = i.Identity
              IsMutable = (i.Assign <> ReadOnly); VarId = i.VarId }))

// 6. Commutativity Extraction

/// Resolve one where-clause conjunct's parameter NAMES to parameter INDICES.
/// Names that match no parameter are dropped.
let internal groupsToIndices (parms: LambdaParam list) (groups: Ident list list) : int list list =
    groups |> List.map (fun names ->
        names |> List.choose (fun name ->
            parms |> List.tryFindIndex (fun p -> p.Name = name)))

let extractCommGroups (parms: LambdaParam list) (whereClause: WhereClause option) : int list list =
    match whereClause with
    | Some wc -> groupsToIndices parms wc.Commutativity
    | None -> []

/// `where anticomm(...)` groups, by parameter index -- the signed twin of
/// extractCommGroups. Kept as its own extractor (rather than folded into the
/// comm list) because the two declarations mean different things to the
/// stage-3 validators and to output storage; the consumers that only need
/// GROUPING concatenate them.
let extractAntisymGroups (parms: LambdaParam list) (whereClause: WhereClause option) : int list list =
    match whereClause with
    | Some wc -> groupsToIndices parms wc.Antisymmetry
    | None -> []

/// Rewrite a parallel-strategy list so its `omp(var: n)` variable names refer to
/// a WRAPPER lambda's parameter names instead of the original callee's.
///
/// Needed because a named function used in kernel position is eta-expanded into
/// `lambda(__k<uid>_0, ..) -> f(__k<uid>_0, ..)`, whose params are positionally
/// 1:1 with `f`'s but carry synthesized names -- while `Lowering.extractParallelism`
/// resolves an omp var to a param INDEX by NAME. Unmapped names (a var naming no
/// parameter -- see checkOmpVarNames) are passed through unchanged rather than
/// dropped, so this stays purely a renaming. `cuda`/`mpi` carry no variable
/// names and pass through untouched.
let remapParallelVars (calleeNames: string list) (wrapperNames: string list)
                      (strategies: ParallelStrategy list) : ParallelStrategy list =
    strategies |> List.map (function
        | Omp o ->
            Omp { o with
                    Vars = o.Vars |> List.map (fun (n, dims) ->
                        match List.tryFindIndex ((=) n) calleeNames with
                        | Some i when i < List.length wrapperNames -> (wrapperNames[i], dims)
                        | _ -> (n, dims)) }
        | s -> s)

/// Warn when an `omp(v: n)` clause names a variable that is not a parameter.
///
/// Nothing rejects this at parse time: `Lowering.extractParallelism` resolves
/// names to param indices with `List.choose`, so an unmatched name is simply
/// DROPPED, leaving `IsOmpParallel = true` with an empty depth list. Since
/// `omp(a: n)` is a licence, that silently decides "parallelized at the
/// outermost level only" instead of erroring on the typo -- this warning is
/// what makes the typo visible. buildLoopNestCodeGen's outermost-level
/// fallback keeps the typo from silently serializing the whole nest.
let checkOmpVarNames (env: TypeEnv) (paramNames: string list)
                     (whereClause: WhereClause option) (owner: string) : unit =
    match whereClause with
    | Some wc ->
        wc.Parallel
        |> List.iter (function
            | Omp o ->
                o.Vars |> List.iter (fun (v, _) ->
                    if not (List.contains v paramNames) then
                        // BL4001 (constraint violation): a `where`-clause
                        // conjunct that names nothing. `noSpan` is honest here --
                        // checkOmpVarNames takes no span, and threading one in
                        // means editing its two callers; the render degrades to
                        // a header-only line.
                        emitWarning env "BL4001" noSpan
                            (sprintf "omp(%s: ...) on %s names no parameter (parameters: %s). The clause is ignored for that variable; parallelization falls back to the outermost loop level only."
                                     v owner
                                     (if List.isEmpty paramNames then "none"
                                      else String.concat ", " paramNames)))
            | _ -> ())
    | None -> ()

/// Warn when a `comm(...)` / `anticomm(...)` clause names a variable that is
/// not a parameter (N12). `groupsToIndices` drops an unmatched name, so
/// `where comm(x, q)` silently became a one-member group -- a clause that
/// claims nothing -- while the same typo in `omp(q: 1)` warned. Same code and
/// shape as checkOmpVarNames: BL4001, the conjunct names nothing.
let checkSymmetryVarNames (env: TypeEnv) (paramNames: string list)
                          (whereClause: WhereClause option) (owner: string) : unit =
    match whereClause with
    | Some wc ->
        let check (clause: string) (groups: Ident list list) =
            groups |> List.iter (fun names ->
                names |> List.iter (fun v ->
                    if not (List.contains v paramNames) then
                        emitWarning env "BL4001" noSpan
                            (sprintf "%s(%s) on %s names `%s`, which is no parameter (parameters: %s). The name is ignored, so the clause does not cover it."
                                     clause (String.concat ", " names) owner v
                                     (if List.isEmpty paramNames then "none"
                                      else String.concat ", " paramNames))))
        check "comm" wc.Commutativity
        check "anticomm" wc.Antisymmetry
    | None -> ()

// Parallel-fold reorder licence (docs/plan-cpp-perf-exploitation.md section 2)
//
// `where ... omp` on a FOLD kernel asks codegen to split the reduced axis into
// per-thread chunks and combine the partials. That reassociates AND reorders, so
// the kernel must be commutative and associative. Two licences are accepted:
//
//   1. a declared `comm(a, b)` -- the user's word, already cross-checked against
//      body parity (CommContradictsBody rejects a provably antisymmetric body);
//   2. a BUILTIN body, which carries both properties outright and needs nothing
//      declared.
//
// The predicates below answer (2) at the surface/typed level. Codegen re-derives
// the same fact from the LOWERED body (CodeGen.foldKernelBuiltinOp) because that
// is what picks the emission path; these two must stay in step. They are
// deliberately narrow -- exactly `p <op> q` over the two parameters -- so
// "recognised builtin" means the same thing at both ends, and anything richer
// takes the `comm` route instead of silently drifting apart.

/// Commutative AND associative surface ops. The pair
/// `CodeGen.isCommutativeOp && CodeGen.isAssociativeOp` over the IR ops these
/// lower to (IRAdd/IRMul/IRAnd/IROr) -- comparison ops are commutative but not
/// associative, so they are not here.
let foldBuiltinCommAssocOp (op: BinOp) : bool =
    match op with
    | OpAdd | OpMul | OpAnd | OpOr -> true
    | _ -> false

/// Surface form: is `body` exactly `p0 <op> p1` (either order) over the
/// declaration's two parameters, for a comm+assoc builtin op? Used for NAMED
/// functions, whose bodies are invisible at the reduce seam (see
/// SharedTables.FuncFoldBuiltin).
let isBuiltinFoldBodySurface (paramNames: string list) (body: Expr) : bool =
    match paramNames, body.Kind with
    | [p0; p1], ExprKind.ExprBinOp (_, op, l, r) when foldBuiltinCommAssocOp op ->
        (match l.Kind, r.Kind with
         | ExprKind.ExprVar a, ExprKind.ExprVar b ->
            (a = p0 && b = p1) || (a = p1 && b = p0)
         | _ -> false)
    | _ -> false

/// Typed form of the same predicate, for lambda kernels (whose TypedLambdaInfo
/// IS in hand at the reduce seam). Matches on parameter VarIds rather than
/// names, so shadowing cannot fake a licence.
let isBuiltinFoldBodyTyped (ps: TypedParam list) (body: TypedExpr) : bool =
    match ps, body.Kind with
    | [p0; p1], TExprBinOp (_, op, l, r) when foldBuiltinCommAssocOp op ->
        (match l.Kind, r.Kind with
         | TExprVar (_, ia, _), TExprVar (_, ib, _) ->
            (ia = p0.VarId && ib = p1.VarId) || (ia = p1.VarId && ib = p0.VarId)
         | _ -> false)
    | _ -> false

// 7. Array Type Utilities

/// Shape-only view of a literal array. A numeric array cast retains a
/// TExprCompute boundary so its width cannot adapt again; that boundary
/// does not change the literal's row lengths or compact storage profile.
let rec tryLiteralArrayElements (e: TypedExpr) : TypedExpr list option =
    match e.Kind with
    | TExprArrayLit (cells, _) -> Some cells
    | TExprCompute inner -> tryLiteralArrayElements inner
    | _ -> None

let inferElemType (exprs: TypedExpr list) : IRType =
    // Empty literal defaults to Float64 -- empty literals are rank-0
    // placeholders with no useful elem type to infer. For non-empty:
    // extract from the first expr's type.
    if List.isEmpty exprs then IRTScalar ETFloat64
    else
        match exprs[0].Type with
        | ArrayElem arr -> arr.ElemType  // Already IRType
        | IRTScalar _ as t -> t          // Pass through
        | t -> t                          // Other types (Named, Tuple, etc.) -- propagate

let inferArrayLitType (builder: IRBuilder) (exprs: TypedExpr list) : IRArrayType =
    let elemType = inferElemType exprs

    // Check for ragged structure at the second level. A ragged literal is one
    // where outer entries are themselves arrays whose lengths differ. When
    // detected, produce a RaggedIdx-typed result instead of a rectangular one.
    //
    // Note: we only check at the immediate inner level. Deeper raggedness
    // (rank-3+ with internal raggedness) is not yet supported; the checker
    // refuses such literals (TypeCheckInfer.inferArrayOfCells).
    let isRaggedAtSecondLevel =
        match exprs with
        | [] -> false
        | first :: _ ->
            match tryLiteralArrayElements first with
            | Some _ ->
                let innerLengths =
                    exprs |> List.map (tryLiteralArrayElements >> Option.map List.length)
                // Ragged when lengths exist for all entries and differ
                match innerLengths |> List.choose id with
                | [] -> false
                | first :: rest -> rest |> List.exists (fun n -> n <> first)
            | _ -> false

    // Array-valued elements: when entries are expressions whose TYPE is
    // already an array (e.g. `method_for(..) |> compute` bound to a name,
    // not a bracket sub-literal), the bracket contributes only the outer
    // dimension -- inner index structure comes from the element's own
    // array type. Without this, getShape (which walks TExprArrayLit
    // nesting only) infers rank-1 scalars and codegen assigns Array
    // wrappers into scalar slots. Restricted to plain dense element index
    // types (rank-1, no symmetry/dependencies, not virtual).
    let rowTypedElemArr =
        match exprs with
        | first :: _ ->
            match tryLiteralArrayElements first, first.Type with
            | Some _, _ -> None
            | _, ArrayElem elemArr when
                not elemArr.IsVirtual
                && not elemArr.IndexTypes.IsEmpty
                && elemArr.IndexTypes |> List.forall (fun ix ->
                    ix.Rank = 1 && ix.Symmetry = SymNone && ix.Dependencies.IsEmpty) ->
                Some elemArr
            | _ -> None
        | [] -> None

    // TRIANGULAR => SYMMETRIC: an unannotated nest whose rows are n, n-1,
    // ..., 1 IS the left-justified simplex of `SymIdx<2, n>`
    // (canon_left_justify's storage, cell for cell):
    //
    //     let B = [[3, 2, 1], [5, 4], [6]]     // Array<Int64 like SymIdx<2, 3>>
    //     B(1, 0) == B(0, 1) == 2
    //
    // RAGGED data of exactly this shape needs its annotation
    // (`Array<T like Idx<n>, RaggedIdx<lens>>`, corpus index-types/019); any
    // other row profile still infers rectangular or inline-ragged below.
    // Matched at ANY rank r (level seeded at p is n-p wide, p'=p+i), so
    // `[[[1,2,3],[4,5],[6]], [[7,8],[9]], [[10]]]` is `SymIdx<3, 3>`.
    //
    // INCLUSIVE only: the strict profile (n-1,...,1,0) is AntisymIdx's
    // storage, but antisymmetry is a SIGN claim no shape alone justifies.
    let triangularExtent =
        // The nest's depth, if every leaf sits at the same one and no level is
        // empty. A ragged/rectangular nest is rejected by the width walk below,
        // not here; this only establishes the r to walk against.
        let rec depthOf (e: TypedExpr) =
            match tryLiteralArrayElements e with
            | Some [] -> None
            | Some cs ->
                let ds = cs |> List.map depthOf
                match ds with
                | d :: rest when ds |> List.forall Option.isSome && rest |> List.forall (fun x -> x = d) ->
                    d |> Option.map (fun k -> k + 1)
                | _ -> None
            | _ -> Some 0
        // Width walk over one level's children: a level seeded at p holds
        // n - p of them, and child i seeds the next level at p + i. The leaf
        // level's children are the cells.
        let rec widthsOk (n: int) (rank: int) (depth: int) (seed: int) (cs: TypedExpr list) =
            cs.Length = n - seed
            && (depth = rank - 1
                || cs
                   |> List.mapi (fun i c ->
                       match tryLiteralArrayElements c with
                       | Some gs -> widthsOk n rank (depth + 1) (seed + i) gs
                       | _ -> false)
                   |> List.forall id)
        let n = List.length exprs
        if n < 2 then None
        else
            // The literal is one level deeper than its rows.
            let rowDepths = exprs |> List.map depthOf
            match rowDepths with
            | d :: rest when rowDepths |> List.forall Option.isSome
                             && rest |> List.forall (fun x -> x = d) ->
                let rank = Option.get d + 1
                if rank >= 2 && widthsOk n rank 0 0 exprs then Some (rank, n) else None
            | _ -> None

    if triangularExtent.IsSome then
        let (rank, n) = triangularExtent.Value
        let symIdx = {
            Id = builder.FreshId(); Rank = rank; Extent = IRLit (IRLitInt (int64 n))
            Symmetry = SymSymmetric; Tag = None; IxKind = IxKPlain; Kind = SDimension; Dependencies = []
        }
        { ElemType = elemType; IndexTypes = [symIdx]; IsVirtual = false; Identity = None }
    elif rowTypedElemArr.IsSome then
        let elemArr = rowTypedElemArr.Value
        let outerIdx = {
            Id = builder.FreshId(); Rank = 1; Extent = IRLit (IRLitInt (int64 exprs.Length))
            Symmetry = SymNone; Tag = None; IxKind = IxKPlain; Kind = SDimension; Dependencies = []
        }
        // Fresh Ids: the literal's dimensions are new index-space occurrences,
        // not the source rows' (mirrors the fresh-Id policy of the
        // rectangular branch below). Extent/Tag/Kind carry over.
        let innerIdxs = elemArr.IndexTypes |> List.map (fun ix -> { ix with Id = builder.FreshId() })
        { ElemType = elemArr.ElemType; IndexTypes = outerIdx :: innerIdxs; IsVirtual = false; Identity = None }
    elif isRaggedAtSecondLevel then
        // Build a RaggedIdx-typed array. Outer index has extent = number of
        // entries (rectangular at outer level). Inner index is RaggedIdx with
        // an IRRaggedLookup whose lengths reference is synthesized from the
        // literal's actual sub-array lengths (computed at codegen time).
        let n = List.length exprs
        let outerIdx = {
            Id = builder.FreshId(); Rank = 1; Extent = IRLit (IRLitInt (int64 n))
            Symmetry = SymNone; Tag = None; IxKind = IxKPlain; Kind = SDimension; Dependencies = []
        }
        // The lengths reference is a synthetic IRParam -- codegen recognizes
        // this and emits the lengths array inline from the literal structure.
        // The "__inline_lens" name is a sentinel that the codegen detects.
        let innerIdx = {
            Id = builder.FreshId(); Rank = 1
            Extent = IRRaggedLookup (IRParam ("__inline_lens", 0, IRTNat None))
            Symmetry = SymNone; Tag = Some "__raggedidx_inline"; IxKind = IxKRaggedInline
            Kind = SDimension; Dependencies = []
        }
        { ElemType = elemType; IndexTypes = [outerIdx; innerIdx]; IsVirtual = false; Identity = None }
    else
        // Rectangular: existing behavior -- first sub-array's length defines all rows.
        let rec getShape (es: TypedExpr list) : int list =
            match es with
            | [] -> [0]
            | first :: _ ->
                match tryLiteralArrayElements first with
                | Some inner -> List.length es :: getShape inner
                | _ -> [List.length es]
        let shape = getShape exprs
        let indexTypes = shape |> List.map (fun extent ->
            { Id = builder.FreshId(); Rank = 1; Extent = IRLit (IRLitInt (int64 extent))
              Symmetry = SymNone; Tag = None; IxKind = IxKPlain; Kind = SDimension; Dependencies = [] })
        { ElemType = elemType; IndexTypes = indexTypes; IsVirtual = false; Identity = None }

let getArrayType (env: TypeEnv) (expr: Expr) : IRArrayType =
    match expr.Kind with
    | ExprKind.ExprVar name ->
        match lookupVar name env with
        | Some info ->
            match info.Type with
            | ArrayElem arrTy -> arrTy
            | _ ->
                { ElemType = IRTScalar ETFloat64
                  IndexTypes = [{ Id = env.Shared.Builder.FreshId(); Rank = 1
                                  Extent = IRParam(name + "_n", 0, IRTNat None)
                                  Symmetry = SymNone; Tag = None; IxKind = IxKPlain; Kind = SDimension
                                  Dependencies = [] }]
                  IsVirtual = false; Identity = Some (AIDVariable name) }
        | None ->
            { ElemType = IRTScalar ETFloat64
              IndexTypes = [{ Id = env.Shared.Builder.FreshId(); Rank = 1
                              Extent = IRParam(name + "_n", 0, IRTNat None)
                              Symmetry = SymNone; Tag = None; IxKind = IxKPlain; Kind = SDimension
                              Dependencies = [] }]
              IsVirtual = false; Identity = Some (AIDVariable name) }
    | _ ->
        { ElemType = IRTScalar ETFloat64; IndexTypes = []; IsVirtual = false; Identity = None }

/// Read a loop operand's array SHAPE for a method_for / co-iteration former.
///
/// Resolve through Subst before matching (the same discipline buildApplyInfo
/// applies to kernel param types): an operand that is a COMPOUND expression --
/// `zip(A - m, B - m)`, the desugaring of `(A - m) * (B - m)` -- carries a type
/// that is still an unresolved IRTInfer var here, because only the substitution
/// knows it was unified with the rank-1 array the inner pipeline produces.
/// Matching the raw type let `ArrayElem` miss and dropped the operand to
/// `getArrayType`'s non-variable fallback, whose ZERO index records made
/// zipSharedRecords see minRank 0 and return no shared records -- collapsing the
/// co-iteration to rank 0, so an elementwise product of two compound operands
/// typed as a SCALAR and `reduce` over it rejected with "requires an array as
/// first argument". Naming the operands hid the bug, since getArrayType's
/// ExprVar arm recovers a rank-1 record from env.
///
/// The ELEMENT type keeps getArrayType's Float64 default whenever it is still
/// unresolved AND NOT HM-POLYMORPHIC. Codegen has no C++ spelling for a bare
/// inference var (it emits a BLADE_UNRESOLVED_ELEM_TYPE placeholder), so an
/// element nothing will ever pin has to default, and defaulting matches what
/// the getArrayType fallback already supplied on this path.
///
/// A DECLARATION's signature var is the one case that does get pinned:
/// `function f(xs: T^1)` -- once `requireArrayArgMinRank` gives `T` its shape,
/// the element is a polymorphic-marked var that IR-phase HM monomorphization
/// substitutes PER CALL SITE. Defaulting it here silently collapsed the
/// function to Float64 while its PARAMETER type stayed polymorphic, so a
/// specialization at Complex128 emitted `Array<complex<double>>` parameters
/// around a `double` loop body and `Array<double,1>` returns ("cannot convert
/// std::complex<double> to double in initialization").
///
/// INSIDE A LAMBDA BODY the marked var is kept too. A LAMBDA param may also be
/// written `T^1` (`lambda(r: T^1) -> ...`) and its var carries the same mark;
/// nothing monomorphizes a lambda, but the var is not stranded either -- it is
/// unified with the iterated ROW type moments later, in `buildApplyInfo`
/// (kernelParamUnifyResult), and Zonk re-resolves the ApplyInfo.ArrayTypes
/// snapshot through the final substitution (see the "ELEMENT TYPES TOO" note in
/// Zonk.fs), so a late binding reaches codegen. Defaulting here instead PINNED
/// the snapshot: a nested `row <@> f` inside `lambda(row: T^1)` handed `f`'s
/// param a Float64 row element, so a Complex128 named-function kernel refused
/// with BL3001 "expected Complex128, got Float64" at the OUTER apply -- while
/// the identical Float64 kernel compiled by coincidence (measured; the
/// unannotated-lambda spelling of the same kernel instead bound the param to
/// Float64 and died in g++ reading `double` off a complex row). An earlier form
/// of this arm defaulted every lambda-body element because the snapshot was
/// "never revisited"; that premise died when Zonk gained the ArrayTypes walk.
/// AN INDEX RECORD'S `Kind` IS A STATEMENT ABOUT ONE APPLY, NOT ABOUT THE VALUE.
/// `SDimension` means "this apply's grid iterates it"; `TDimension` means "this
/// apply's KERNEL contributed it" -- `kernelTDims` stamps the kernel's return
/// axes that way, and `deduceOutputType` bakes them into the result TYPE. The
/// resulting VALUE has no T-shaped axes: it is an array with n axes, and the
/// NEXT apply must iterate all of them.
///
/// `computeSDimsPerArray` counts only `SDimension`, so an operand carrying an
/// inherited `TDimension` record silently lost that axis at the next `<@>`.
/// Measured on `examples/lswosa.blade`: `ls_e` is the (freq x segment) grid a
/// grouped kernel returned, `transpose(ls_e, [0,1])` accepts it as rank 2, and
/// `ls_e <@> mag2` came back RANK 1 -- so `reduce(mod_avg, (+))` refused a value
/// that is an array (line 187). The same shape with a lambda kernel came back a
/// SCALAR, because the ragged-inner accounting in `kernelInputRanks` subtracts
/// the (undercounted) S-dims and re-attributes the difference to the kernel.
///
/// Unreachable before S3 -- an array-valued kernel return had no way to exist,
/// so no value ever carried a `TDimension` record into an operand slot. This
/// normalization runs BEFORE `buildApplyInfo` re-tags the fibers THIS apply
/// consumes, so the two compose: inherited kinds reset to S, then this apply
/// stamps its own T-dims.
let internal reSDimOperand (at: IRArrayType) : IRArrayType =
    if at.IndexTypes |> List.exists (fun ix -> ix.Kind <> SDimension) then
        { at with IndexTypes = at.IndexTypes |> List.map (fun ix -> { ix with Kind = SDimension }) }
    else at

// An ordinary lambda's unmarked element is also pending until its outer
// apply supplies the row type. Freezing that snapshot at Float64 makes a
// Float32 source buffer acquire Float64 loop cells (including through an
// explicit element cast in a fused pipeline). Zonk resolves the shared var.
let loopOperandArrayType (env: TypeEnv) (fallback: unit -> IRArrayType) (ty: IRType) : IRArrayType =
    match env.Shared.Subst.Resolve ty with
    | ArrayElem at0 ->
        let at = reSDimOperand at0
        match env.Shared.Subst.Resolve at.ElemType with
        | IRTInfer id when not env.InLambdaBody && not (env.Shared.Subst.IsPolymorphicId id) ->
            { at with ElemType = IRTScalar ETFloat64 }
        | _ -> at
    | _ -> fallback ()

/// The `object_for(k) <@> X` orientation's operand-shape fallback, and the
/// TypedExpr twin of `getArrayType`'s `ExprVar` arm.
///
/// The two orientations of the SAME apply disagreed about an operand whose type
/// is still an unresolved inference var. `method_for` falls back through
/// `getArrayType`, which recovers a RANK-1 record (extent `<name>_n`, Identity =
/// the variable) for a named operand; `object_for` degraded to a RANK-0 record,
/// which types the whole apply SCALAR. Measured on
///
///     function g(ws: T^1, t: T^1) = {
///         ws <@> lambda(w) -> { let wt = (w * t) |> compute
///                               let c = sin <@> wt
///                               reduce(c, (+)) } }
///
/// `wt <@> sin` compiled and ran; the identical `sin <@> wt` emitted
/// `double __v7 = 0; __v7 += std::sin(__v6);` -- `genApplyCombinator`'s
/// SCALAR-output accumulation path, with no loop and a phantom element name
/// g++ rejects ("'__v6' was not declared in this scope"). Only the abstract
/// (`T^k`) spelling reaches it: with concrete `Array<..>` params the operand
/// resolves to an array and neither fallback runs.
///
/// The rank-1 claim is NOT a guess: `<@>` has nothing to iterate unless the
/// operand is an array, so rank >= 1 is pinned by the apply itself. It is also
/// the CHEAP half of that claim -- a local metadata record, NOT a `Bind`. The
/// var stays open, so this cannot spend a declaration's HM-polymorphic
/// signature/return var (the S1 regression: `materializeArityVar`'s two call-site
/// guards exist precisely because BINDING one collapses every specialization).
/// Restricted to a still-unresolved `IRTInfer`: a var that already resolved to a
/// concrete SCALAR is not an unknown, so it keeps the rank-0 degradation and its
/// existing diagnostic.
let objectForOperandFallback (env: TypeEnv) (t: TypedExpr) : IRArrayType =
    let rank0 = { ElemType = IRTScalar ETFloat64; IndexTypes = []; IsVirtual = false; Identity = None }
    match t.Kind with
    | TExprVar (name, _, _) ->
        (match env.Shared.Subst.Resolve t.Type with
         | IRTInfer _ ->
             { ElemType = IRTScalar ETFloat64
               IndexTypes = [ { Id = env.Shared.Builder.FreshId(); Rank = 1
                                Extent = IRParam (name + "_n", 0, IRTNat None)
                                Symmetry = SymNone; Tag = None; IxKind = IxKPlain
                                Kind = SDimension; Dependencies = [] } ]
               IsVirtual = false; Identity = Some (AIDVariable name) }
         | _ -> rank0)
    | _ -> rank0

// 8. Helpers

let sequenceResults (results: TypeResult<'a> list) : TypeResult<'a list> =
    let rec loop acc = function
        | [] -> Ok (List.rev acc)
        | Ok x :: rest -> loop (x :: acc) rest
        | Error e :: _ -> Error e
    loop [] results

/// Infer the type of a literal.
let inferLiteralType lit =
    match lit with
    | LitInt n -> IRTScalar (LiteralDefaults.intDefault n)
    | LitFloat f -> IRTScalar (LiteralDefaults.floatDefault f)
    | LitBool _ -> IRTScalar ETBool
    | LitString _ -> IRTScalar ETString
    | LitChar _ -> IRTScalar ETInt32
    | LitUnit -> IRTUnit

/// Synthesize the type of a *value-position* literal. Numeric/bool literals
/// get a fresh, kind-seeded inference var (like `zero`) so they flex to
/// context -- lifting into `T`/`T^k` slots and pinning to the width a context
/// requires -- while the seed keeps an unpinned literal at its natural type
/// (`let x = 1` stays Int64). String/Char/Unit have no such flex and stay
/// concrete. NOTE: pattern literals keep `inferLiteralType` (they compare by
/// value), as do the explicit `checkExpr` literal arms.
let freshLiteralType (subst: Subst) lit =
    match lit with
    | LitInt n -> subst.FreshLiteral (LiteralDefaults.intDefault n)
    | LitFloat f -> subst.FreshLiteral (LiteralDefaults.floatDefault f)
    | LitBool _ -> subst.FreshLiteral ETBool
    | _ -> inferLiteralType lit

/// The SPAN-AWARE defaults (R19, lane a2): a float literal whose spelling its
/// double cannot hold (`1e400`, a nonzero `1e-400`) defaults to Float64 by
/// formalism 2.4's rule read on the spelling (LiteralDefaults.floatDefaultAt).
/// Value-position literals are typed through these.
let inferLiteralTypeAt lit (span: Span) =
    match lit with
    | LitFloat f -> IRTScalar (LiteralDefaults.floatDefaultAt f span)
    | LitInt _ when WideIntLiterals.isWide span -> IRTScalar ETNat64
    | _ -> inferLiteralType lit
let freshLiteralTypeAt (subst: Subst) lit (span: Span) =
    match lit with
    | LitFloat f -> subst.FreshLiteral (LiteralDefaults.floatDefaultAt f span)
    | LitInt _ when WideIntLiterals.isWide span -> IRTScalar ETNat64
    | _ -> freshLiteralType subst lit

// ROUND 6: LITERAL-ONLY EXPRESSIONS (formalism 2.4). A literal -- or an
// expression made only of literals -- has no committed width: synthesis gives
// it its DEFAULT (LiteralDefaults: Int32 / Float32 by fit and range) and the
// first thing that FIXES a width (an operator partner, an annotation, a
// parameter, a cast, a shared generic variable, a branch or array-literal
// partner, an index position) retypes the whole literal-only tree to that
// width within its class, widening or narrowing. Synthesis stays CONCRETE (see
// inferExprInner's literal arm): the retype is a structural rebuild of an
// already-typed tree, so it cannot leave an inference variable behind, and a
// seam that forgets to retype fails LOUDLY (a concrete width mismatch) rather
// than defaulting silently.

/// The numeric class of an element: 0 integer, 1 real float, 2 complex.
let litClassOf (et: ElemType) : int =
    match et with
    | ETInt32 | ETInt64 | ETNat32 | ETNat64 -> 0
    | ETFloat32 | ETFloat64 -> 1
    | ETComplex64 | ETComplex128 -> 2
    | _ -> -1

/// The wider of two widths of ONE class (None across classes).
let widerOfClass (a: ElemType) (b: ElemType) : ElemType option =
    if a = b then Some a
    elif litClassOf a <> litClassOf b || litClassOf a < 0 then None
    // no integer holds both the unsigned and the signed values
    elif isUnsigned a <> isUnsigned b then None
    else
        match litClassOf a with
        | 0 when isUnsigned a -> Some ETNat64
        | 0 -> Some ETInt64
        | 1 -> Some ETFloat64
        | _ -> Some ETComplex128

/// `f` of a numeric class (integer, float, complex), computed at most once: a
/// judgment over a list of peers asks it once per peer, and the cells of a large
/// literal are such a list.
let perNumericClass (f: int -> ElemType option) : int -> ElemType option =
    let answers = [| for cls in 0 .. 2 -> lazy (f cls) |]
    fun cls -> if cls >= 0 && cls < answers.Length then answers[cls].Value else None

/// The OLD (pre-round-6) wide width of a class: the flexible representation a
/// literal keeps beside a still-OPEN partner (a generic signature variable, an
/// unannotated kernel parameter), which IRMono.adaptFloatLiteralsModule narrows
/// per instance once the partner is concrete.
let wideOfClass (cls: int) : ElemType option =
    match cls with
    | 0 -> Some ETInt64
    | 1 -> Some ETFloat64
    | 2 -> Some ETComplex128
    | _ -> None

/// A literal-only node's numeric element, including a context-checked literal
/// whose width remains open until a shared generic argument fixes it.
let private loElem (subst: Subst) (e: TypedExpr) : ElemType option =
    match IR.stripUnits (subst.Resolve e.Type) with
    | IRTScalar (ETInt32 | ETInt64 | ETNat32 | ETNat64 | ETFloat32 | ETFloat64 | ETComplex64 | ETComplex128 as et) -> Some et
    | IRTInfer v -> subst.GetLiteralDefault v |> Option.filter (fun et -> litClassOf et >= 0)
    | _ -> None

/// LO := numeric literal | -LO | LO (+ - * / % ^ atan2 log_base) LO |
///       real math intrinsic of LO | complex(LO, LO); every node a numeric
///       scalar (units are preserved). Casts, names (statics included), calls,
///       branches and comparisons are not literal-only.
let rec isLiteralOnly (subst: Subst) (e: TypedExpr) : bool =
    (loElem subst e).IsSome &&
    (match e.Kind with
     | TExprLit (LitInt _ | LitFloat _) -> true
     | TExprUnaryOp ((OpNeg | OpMath _), x) -> isLiteralOnly subst x
     | TExprBinOp (Elementwise, (OpAdd | OpSub | OpMul | OpDiv | OpMod | OpCaret | OpMath2 _), l, r) ->
         isLiteralOnly subst l && isLiteralOnly subst r
     | TExprComplexLit (re, im) -> isLiteralOnly subst re && isLiteralOnly subst im
     | _ -> false)

/// The element a literal-only tree currently has (its root's).
let literalOnlyElem (subst: Subst) (e: TypedExpr) : ElemType option =
    if isLiteralOnly subst e then loElem subst e else None

/// A literal-only expression whose width an ASCRIPTION fixed (`(0.1 : Float32)`,
/// the owner's ruling on G567): a statement-less block around it. The ascription
/// is the literal's nearest context, so nothing outside retypes it -- the block
/// is not literal-only -- and a cast around it converts the value it names.
/// Zonk drops the block; an inference-time reader of a literal's VALUE looks
/// through it with `throughFixedLiteral`.
let fixedLiteral (e: TypedExpr) : TypedExpr =
    mkTypedSpan (TExprBlock ([], Some e)) e.Type e.Span

/// The literal under `fixedLiteral`; any other expression as it is.
let rec throughFixedLiteral (e: TypedExpr) : TypedExpr =
    match e.Kind with
    | TExprBlock ([], Some inner) -> throughFixedLiteral inner
    | _ -> e

/// The EXACT value of a literal-only tree (lead ruling, round 6): integers as
/// arbitrary-precision integers, floats in double (the value the lexer read).
/// None for a shape it does not model or an integer division by zero.
let rec literalOnlyValue (e: TypedExpr) : Choice<bigint, float> option =
    let asF (v: Choice<bigint, float>) = match v with Choice1Of2 i -> float i | Choice2Of2 f -> f
    match e.Kind with
    | TExprLit (LitInt n) -> Some (Choice1Of2 (if IR.stripUnits e.Type = IRTScalar ETNat64 then bigint (uint64 n) else bigint n))
    | TExprLit (LitFloat f) -> Some (Choice2Of2 f)
    | TExprUnaryOp (OpNeg, x) ->
        literalOnlyValue x |> Option.map (function Choice1Of2 i -> Choice1Of2 (-i) | Choice2Of2 f -> Choice2Of2 (-f))
    | TExprUnaryOp (OpMath name, x) ->
        literalOnlyValue x |> Option.bind (fun v -> LiteralDefaults.realIntrinsic name (asF v) |> Option.map Choice2Of2)
    | TExprBinOp (Elementwise, op, l, r) ->
        (match literalOnlyValue l, literalOnlyValue r with
         | Some (Choice1Of2 a), Some (Choice1Of2 b) ->
             (match op with
              | OpAdd -> Some (Choice1Of2 (a + b))
              | OpSub -> Some (Choice1Of2 (a - b))
              | OpMul -> Some (Choice1Of2 (a * b))
              | OpDiv when not b.IsZero -> Some (Choice1Of2 (bigint.Divide (a, b)))
              | OpMod when not b.IsZero -> Some (Choice1Of2 (bigint.Remainder (a, b)))
              | OpCaret when b.Sign >= 0 && b <= bigint 4096 -> Some (Choice1Of2 (bigint.Pow (a, int b)))
              | _ -> None)
         | Some a, Some b ->
             let x, y = asF a, asF b
             (match op with
              | OpAdd -> Some (x + y) | OpSub -> Some (x - y) | OpMul -> Some (x * y)
              | OpDiv -> Some (x / y) | OpMod -> Some (x % y) | OpCaret -> Some (x ** y)
              | OpMath2 "atan2" -> Some (atan2 x y) | OpMath2 "log_base" -> Some (log x / log y)
              | _ -> None)
             |> Option.map Choice2Of2
         | _ -> None)
    | _ -> None

/// Does a literal-only tree's exact value fall outside the unsigned `target`? Each
/// leaf of `0 - 5` fits, and no unsigned type has -5.
let private leavesUnsigned (target: ElemType) (e: TypedExpr) : bool =
    isUnsigned target
    && (match literalOnlyValue e with
        | Some (Choice1Of2 v) -> v.Sign < 0 || v > bigint (LiteralDefaults.unsignedMax target)
        | _ -> false)

/// Retype a literal-only tree to `target` (same class; a complex target
/// retypes `complex(LO, LO)` with its components at the component width).
/// None when the tree is not literal-only, the class differs, or a literal
/// value does not fit the target (an integer past Int32, a float past
/// Float32's finite range) -- the ordinary rules then judge it as it is.
let retypeLiteralOnly (subst: Subst) (target: ElemType) (e: TypedExpr) : TypedExpr option =
    let targetType (target: ElemType) (e: TypedExpr) =
        match IR.getUnits (subst.Resolve e.Type) with
        | Some u -> IRTUnitAnnotated (IRTScalar target, u)
        | None -> IRTScalar target
    let rec go (target: ElemType) (e: TypedExpr) : TypedExpr option =
        let cls = litClassOf target
        let at k = Some { e with Kind = k; Type = targetType target e }
        if (loElem subst e).IsNone then None else
        match e.Kind with
        // (a LitInt below zero is the 64 bits of a hexadecimal spelling or of one past
        // Int64's range, WideIntLiterals: a Nat; a negative number is a negation)
        | TExprLit (LitInt _) when target = ETNat64 -> Some { e with Type = targetType target e }
        | TExprLit (LitInt _) when WideIntLiterals.isWide e.Span -> None
        | TExprLit (LitInt n) when cls = 0 && LiteralDefaults.intFits target n ->
            Some { e with Type = targetType target e }
        | TExprLit (LitFloat f) when cls = 1 && LiteralDefaults.floatLiteralFits target f e.Span ->
            Some { e with Type = targetType target e }
        | TExprUnaryOp (OpNeg, ({ Kind = TExprLit (LitInt 2147483648L) } as x)) when target = ETInt32 ->
            // -2147483648 is Int32's minimum (R2).
            at (TExprUnaryOp (OpNeg, { x with Type = targetType ETInt32 x }))
        // (`-5` is judged whole: no unsigned value)
        | TExprUnaryOp (OpNeg, { Kind = TExprLit (LitInt n) }) when isUnsigned target && n <> 0L -> None
        | TExprUnaryOp (OpNeg, x) when cls >= 0 ->
            go target x |> Option.bind (fun x' -> at (TExprUnaryOp (OpNeg, x')))
        | TExprUnaryOp (OpMath n, x) when cls = 1 ->
            go target x |> Option.bind (fun x' -> at (TExprUnaryOp (OpMath n, x')))
        | TExprBinOp (Elementwise, (OpAdd | OpSub | OpMul | OpDiv | OpMod | OpMath2 _ as op), l, r) when cls >= 0 ->
            (match go target l, go target r with
             | Some l', Some r' -> at (TExprBinOp (Elementwise, op, l', r'))
             | _ -> None)
        | TExprBinOp (Elementwise, OpCaret, l, r) when cls >= 0 ->
            // The exponent of a power is polymorphic (an integer exponent is
            // legal with any base): only a same-class exponent follows the base.
            let r' =
                match loElem subst r with
                | Some re when litClassOf re = cls -> go target r
                | _ -> Some r
            (match go target l, r' with
             | Some l', Some r' -> at (TExprBinOp (Elementwise, OpCaret, l', r'))
             | _ -> None)
        | TExprComplexLit (re, im) when cls = 2 ->
            let comp = if target = ETComplex64 then ETFloat32 else ETFloat64
            (match go comp re, go comp im with
             | Some re', Some im' -> at (TExprComplexLit (re', im'))
             | _ -> None)
        | _ -> None
    if litClassOf target < 0 || not (isLiteralOnly subst e) || leavesUnsigned target e then None
    else go target e

/// Lead ruling (round 6): a literal-only expression whose EXACT value does not
/// fit its (default) width is widened -- `2 ^ 40` and `1000000 * 3000` are
/// Int64 like the literal `3000000000`; a float one whose value leaves
/// Float32's finite range, or rounds a nonzero value to zero or a subnormal,
/// is Float64. Not an adaptation: nothing outside the expression fixed it.
let widenLiteralOnlyByValue (subst: Subst) (te: TypedExpr) : TypedExpr =
    // The expression's exact value determines whether its width must grow.
    match literalOnlyElem subst te with
    | Some (ETInt32 | ETInt64 | ETNat32 | ETNat64 as cur) ->
        (match literalOnlyValue te with
         | Some (Choice1Of2 v) when v < bigint System.Int32.MinValue || v > bigint System.Int32.MaxValue ->
             (match retypeLiteralOnly subst ETInt64 te with
              | Some r -> r
              | None -> ignore cur; te)
         | _ -> te)
    | Some (ETFloat32 | ETFloat64) ->
        (match literalOnlyValue te with
         | Some (Choice2Of2 v) when not (LiteralDefaults.floatFits ETFloat32 v) ->
             retypeLiteralOnly subst ETFloat64 te |> Option.defaultValue te
         | _ -> te)
    | _ -> te

/// Every node of a literal-only tree typed `ty` (the width-flexible variable
/// of a synthesized binding, inferLetBindingValue).
let rec typeLiteralOnlyAs (ty: IRType) (e: TypedExpr) : TypedExpr =
    let k =
        match e.Kind with
        | TExprUnaryOp (op, x) -> TExprUnaryOp (op, typeLiteralOnlyAs ty x)
        | TExprBinOp (Elementwise, OpCaret, l, r) -> TExprBinOp (Elementwise, OpCaret, typeLiteralOnlyAs ty l, r)
        | TExprBinOp (m, op, l, r) -> TExprBinOp (m, op, typeLiteralOnlyAs ty l, typeLiteralOnlyAs ty r)
        | other -> other
    let ty =
        match IR.getUnits e.Type with
        | Some u -> IRTUnitAnnotated (IR.stripUnits ty, u)
        | None -> ty
    { e with Kind = k; Type = ty }

/// The CLASS (0 integer, 1 float) of a SURFACE literal-only expression --
/// literals, unary minus, `+ - * / % ^`, math intrinsics -- or None. Used
/// where a width must be pushed into an expression BEFORE it is typed (a fold
/// seed, a kernel's literal return).
let rec surfaceLiteralClass (e: Expr) : int option =
    if not (StaticEval.isLitOnly e) then None else
    match e.Kind with
    | ExprKind.ExprLit (LitInt _) -> Some 0
    | ExprKind.ExprLit (LitFloat _) -> Some 1
    | ExprKind.ExprUnaryOp (OpNeg, x) -> surfaceLiteralClass x
    | ExprKind.ExprBinOp (Elementwise, (OpAdd | OpSub | OpMul | OpDiv | OpMod), l, r) ->
        (match surfaceLiteralClass l, surfaceLiteralClass r with
         | Some a, Some b when a = b -> Some a
         | _ -> None)
    | ExprKind.ExprBinOp (Elementwise, OpCaret, l, r) ->
        (match surfaceLiteralClass l, surfaceLiteralClass r with
         | Some a, Some _ -> Some a
         | _ -> None)
    | _ -> None

/// The surface spelling of a numeric element type (for a synthesized
/// ascription `(e : Float64)`).
let typeExprOfElem (et: ElemType) : TypeExpr option =
    match et with
    | ETFloat64 -> Some TyFloat64
    | ETFloat32 -> Some TyFloat32
    | ETInt64 -> Some TyInt64
    | ETInt32 -> Some TyInt32
    | ETNat32 -> Some (TyNamed ("Nat32", []))
    | ETNat64 -> Some (TyNamed ("Nat64", []))
    | ETComplex64 -> Some TyComplex64
    | ETComplex128 -> Some TyComplex128
    | _ -> None

/// `e` ascribed at the numeric element `et` when `e` is a surface literal-only
/// expression of `et`'s class (an ascription is a CHECKED position: the
/// literal takes the width with no conversion node); `e` otherwise.
let ascribeLiteralOnly (et: ElemType) (e: Expr) : Expr =
    match surfaceLiteralClass e, typeExprOfElem et with
    | Some c, Some te when c = litClassOf et -> { Kind = ExprKind.ExprTyped (e, te); Span = e.Span }
    | _ -> e

/// Does an expression END IN an array literal -- is one of the values its `if`s,
/// `match`es and blocks may have written in brackets?
let rec endsInArrayLiteral (e: Expr) : bool =
    StackGuard.check "type checking" e.Span
    match e.Kind with
    | ExprKind.ExprArrayLit _ -> true
    | ExprKind.ExprIf (_, t, f) -> endsInArrayLiteral t || endsInArrayLiteral f
    | ExprKind.ExprMatch (_, cases) -> cases |> List.exists (fun c -> endsInArrayLiteral c.Body)
    | ExprKind.ExprBlock (_, Some final) -> endsInArrayLiteral final
    | _ -> false

/// An array-literal nest rebuilt with its literal-only leaves at `target`
/// (same class), marked ADAPTED. Fixed leaves already at that element are
/// preserved; a fixed leaf of another width makes adaptation fail.
let retypeArrayLiteralNest (subst: Subst) (target: ElemType) (e: TypedExpr) : TypedExpr option =
    let cls = litClassOf target
    let rec retypeElemDeep (t: IRType) =
        match subst.Resolve t with
        | ArrayElem a -> mkArrayLike { a with ElemType = retypeElemDeep a.ElemType }
        | IRTScalar et when litClassOf et = cls -> IRTScalar target
        | r -> r
    let rec alreadyTarget t =
        match IR.stripUnits (subst.Resolve t) with
        | ArrayElem a -> alreadyTarget a.ElemType
        | IRTScalar et -> et = target
        | _ -> false
    let rec nest (e: TypedExpr) : TypedExpr option =
        match e.Kind with
        | TExprArrayLit (elems, arrTy) when not elems.IsEmpty ->
            let elems' = elems |> List.map nest
            if elems' |> List.forall Option.isSome then
                let arrTy' =
                    match retypeElemDeep (mkArrayLike arrTy) with
                    | ArrayElem a -> a
                    | _ -> arrTy
                Some { e with Kind = TExprArrayLit (elems' |> List.map Option.get, arrTy'); Type = retypeElemDeep e.Type }
            else None
        | TExprArrayLit _ -> None
        | _ ->
            match literalOnlyElem subst e with
            | Some le when litClassOf le = cls -> retypeLiteralOnly subst target e
            | None when alreadyTarget e.Type -> Some e
            | _ -> None
    if cls < 0 then None
    else
        match e.Kind with
        | TExprArrayLit _ -> nest e
        | _ -> None

/// A row, or a whole literal, WRITTEN in brackets. An ascribed one is a value of
/// the type its ascription names, like any other array.
let isBracketRow (e: TypedExpr) : bool = e.Kind.IsTExprArrayLit && not e.IdentityBoundary

/// A bracket nest whose every level holds elements of type `elemTy` (the type
/// its cells agreed on; the cells are left as they are).
let rec withNestElem (elemTy: IRType) (e: TypedExpr) : TypedExpr =
    match e.Kind with
    | TExprArrayLit (cells, arrTy) when isBracketRow e ->
        let arrTy = { arrTy with ElemType = elemTy }
        { e with Kind = TExprArrayLit (cells |> List.map (withNestElem elemTy), arrTy); Type = mkArrayLike arrTy }
    | _ -> e

/// The WIDTH of each folded Float32 / Int32 `let static` of the module being
/// checked (StaticEval keeps it beside the normalized value, StaticEnv.Widths):
/// the static binding is typed at it (round 6). Set by TypeCheck.checkModule.
let staticWidths = System.Collections.Generic.Dictionary<string, ElemType>()

// 9. Pattern Type Checking

/// The declared constructors of a variant/enum type, in declaration order
/// (empty when `typeName` is not a variant type).
let variantConstructorsOf (env: TypeEnv) (typeName: string) : (string * bool) list =
    match Map.tryFind typeName env.TypeDefs with
    | Some (TDIVariant (_, _, variants)) -> variants |> List.map (fun (n, d) -> (n, d.IsSome))
    | _ -> []

/// The variant type a scrutinee of type `ty` resolves to, if any.
let scrutineeVariantType (env: TypeEnv) (ty: IRType) : string option =
    match env.Shared.Subst.Resolve ty with
    | IRTNamed n when not (List.isEmpty (variantConstructorsOf env n)) -> Some n
    | _ -> None

/// Constructor names a misspelled `name` plausibly meant: a case-insensitive
/// match, one transposition, or one character inserted/deleted/substituted.
let constructorSpellingCandidates (known: string list) (name: string) : string list =
    let close (a: string) (b: string) =
        if a.ToLowerInvariant() = b.ToLowerInvariant() then true
        elif abs (a.Length - b.Length) > 1 then false
        elif a.Length = b.Length then
            let diffs = Seq.zip a b |> Seq.filter (fun (x, y) -> x <> y) |> Seq.toList
            match diffs with
            | [] | [_] -> true
            | [(x1, y1); (x2, y2)] -> x1 = y2 && x2 = y1
            | _ -> false
        else
            let short, long = if a.Length < b.Length then a, b else b, a
            [0 .. long.Length - 1] |> List.exists (fun i -> long.Remove(i, 1) = short)
    known |> List.filter (fun k -> k <> name && close k name) |> List.distinct

/// The names a module exports, as a message lists them: values and types, not
/// the compiler's own names, at most twelve.
let exportedNamesListing (exports: TypeModuleExport) : string =
    Seq.append (Map.keys exports.Variables) (Map.keys exports.TypeNames)
    |> Seq.filter (fun k -> not (k.StartsWith "__") && not (k.Contains "."))
    |> Seq.distinct |> Seq.sort |> Seq.truncate 12
    |> String.concat ", "

/// `qualifier.name` where no binding is called `qualifier` (deep review 2, card
/// L7): the report is about the module the user named, not about an unbound
/// variable. The module's imports say which of the cases this is -- a member the
/// imported module does not have, a module imported under another name or by
/// member only, or nothing of that name at all.
let unboundQualifierError (env: TypeEnv) (qualifier: string) (name: string) : TypeError =
    let dotted (qn: QualifiedName) = String.concat "." qn
    let currentModule =
        match env.ModuleQualifier with
        | Some q -> env.ProgramModules |> List.tryFind (fun m -> dotted m.Name = q)
        | None -> List.tryLast env.ProgramModules
    let imports =
        currentModule |> Option.map _.Decls |> Option.defaultValue []
        |> List.choose (fun d ->
            match d.Value with
            // (an import the compiler added, TypeCheck.hiddenAliasOf, has an alias no source can spell)
            | DeclImport (_, ImportQualified (Some alias)) when alias.EndsWith "'" -> None
            | DeclImport (qn, style) when not qn.IsEmpty -> Some (qn, style)
            | _ -> None)
    let boundAs (qn: QualifiedName) (alias: Ident option) = alias |> Option.defaultValue (List.last qn)
    let imported =
        imports |> List.tryPick (fun (qn, style) ->
            match style with
            | ImportQualified alias when boundAs qn alias = qualifier ->
                Map.tryFind (dotted qn) env.ModuleExports |> Option.map (fun x -> dotted qn, x)
            | _ -> None)
    match imported with
    | Some (modul, exports) ->
        let known =
            Map.keys exports.Variables |> Seq.filter (fun k -> not (k.StartsWith "__") && not (k.Contains ".")) |> List.ofSeq
        let extends (a: string) (b: string) = a.Length >= 3 && b.StartsWith (a, System.StringComparison.OrdinalIgnoreCase)
        let near =
            constructorSpellingCandidates known name
            @ (known |> List.filter (fun k -> extends name k || extends k name))
            |> List.distinct
        let shownAs = if modul = qualifier then $"module '{modul}'" else $"module '{modul}' (imported as `{qualifier}`)"
        let what =
            if exports.TypeNames.ContainsKey name then
                $"'{name}' is a type of {shownAs}, not a value"
            elif exports.Units.ContainsKey name then
                $"'{name}' is a unit of {shownAs}, not a value; a unit is written bare, in a type (`Float64<{name}>`)"
            else
                $"{shownAs} has no member named '{name}'"
        let suggestion =
            match near with
            | [] -> ""
            | ks -> let alts = ks |> List.map (fun k -> $"`{qualifier}.{k}`") |> String.concat " or " in $" Did you mean {alts}?"
        let listing =
            match exportedNamesListing exports with
            | "" -> ""
            | names -> $" It exports: {names}."
        UnknownMemberErr $"{what}.{suggestion}{listing}"
    | None ->
        let advice =
            imports |> List.tryPick (fun (qn, style) ->
                if dotted qn = qualifier || List.last qn = qualifier || List.head qn = qualifier then
                    match style with
                    | ImportQualified alias ->
                        let a = boundAs qn alias
                        if a = qualifier then None
                        else
                            // `units.SI.newton`: what follows `units` is the module's own path.
                            let read = if List.contains name qn then $"`{a}.<member>`" else $"`{a}.{name}`"
                            Some $"The module '{dotted qn}' is imported here as `{a}`: write {read}."
                    | ImportSelective _ ->
                        Some $"The module '{dotted qn}' is imported here by member only (`from {dotted qn} import ...`), which binds no `{List.last qn}`: add `import {dotted qn}`, or import '{name}' the same way and write it bare."
                else None)
            |> Option.defaultValue
                $"`{qualifier}.{name}` reads a field of a value or a member of an imported module, and neither is in scope under that name. If `{qualifier}` is a module, import it first: `import {qualifier}`."
        UnboundNameErr $"Unbound variable: {qualifier}. {advice}"

/// A NAMED ARGUMENT, `f(x = 1.0)` (deep review 2, card L7): Blade has none, so
/// the argument parses as an assignment to `x`, which was reported as an unbound
/// variable. Matched only where the name is unbound -- an assignment to a
/// variable in scope keeps its own judgment -- in a call and in the kernel and
/// seed slots of `reduce` (whose one named argument, the final `axes = n`, the
/// parser has already taken out). `x += e` is the assignment it says it is.
[<return: Struct>]
let (|NamedArgument|_|) (env: TypeEnv) (kind: ExprKind) : struct (Expr * TypeError) voption =
    let rec firstNamed (args: Expr list) : (Expr * string) voption =
        match args with
        | [] -> ValueNone
        | { Kind = ExprKind.ExprAssign (({ Kind = ExprKind.ExprVar n } as target), value) } :: rest ->
            let compoundAssign =
                match value.Kind with
                | ExprKind.ExprBinOp (_, _, l, _) -> l.Span = target.Span
                | _ -> false
            if compoundAssign || (lookupVar n env).IsSome || env.VariantTags.ContainsKey n || env.AmbiguousCtors.ContainsKey n
            then firstNamed rest
            else ValueSome (target, n)
        | _ :: rest -> firstNamed rest
    let refusal (callee: string) (advice: string) (target: Expr) (n: string) =
        ValueSome (struct (target, UnboundNameErr $"`{n} = ...` among the arguments of {callee}: a call takes its arguments by position, so this reads as an assignment to a variable `{n}`, and none is in scope. {advice}"))
    match kind with
    | ExprKind.ExprApp (func, args) ->
        (match firstNamed args with
         | ValueNone -> ValueNone
         | ValueSome (target, n) ->
             let callee =
                 match func.Kind with
                 | ExprKind.ExprVar f -> $"`{f}`"
                 | ExprKind.ExprField ({ Kind = ExprKind.ExprVar m }, f) -> $"`{m}.{f}`"
                 | _ -> "this call"
             refusal callee "Write the value alone, in its parameter's position. (The one named argument in Blade is the last one of `reduce`, `axes = n`.)" target n)
    | ExprKind.ExprReduce (_, kernel, init, _) ->
        (match firstNamed (kernel :: Option.toList init) with
         | ValueNone -> ValueNone
         | ValueSome (target, n) ->
             refusal "`reduce`" "`reduce(A, kernel, seed, axes = n)` has one named argument, the final `axes = n`; the kernel and the seed are written alone, in their positions." target n)
    | _ -> ValueNone

/// The refusal for a constructor pattern that names no constructor: a typo'd
/// tag (`| Sqaure(w)`) or a Capitalized bare binder over a variant scrutinee
/// (`| Suoth ->`, which would bind a catch-all VARIABLE and kill every later
/// arm). `typeName` is the scrutinee's variant type when known.
let unknownConstructorError (env: TypeEnv) (name: string) (typeName: string option) (bare: bool) : TypeError =
    let known =
        match typeName with
        | Some t -> variantConstructorsOf env t |> List.map fst
        | None -> env.VariantTags |> Map.toList |> List.map fst |> List.sort
    let owner =
        match typeName with
        | Some t -> $"'{t}' has no constructor named {name}"
        | None -> $"{name} is not a constructor of any declared variant type"
    let listing =
        if List.isEmpty known then ""
        else
            let what = match typeName with Some _ -> "its constructors" | None -> "known constructors"
            let ks = String.concat ", " known in $" ({what}: {ks})"
    let suggestion =
        match constructorSpellingCandidates known name with
        | [] -> ""
        | cs -> let alts = String.concat " or " cs in $" Did you mean {alts}?"
    let why =
        if bare then
            $" A Capitalized name in a match over a variant type is read as a constructor -- as a variable it would match EVERYTHING and make every later arm dead. Fix the spelling, or use a lowercase binder (or `_`) if a catch-all is what you meant."
        else
            $" A constructor pattern `{name}(...)` must name a declared variant."
    UnknownConstructorPattern (name, $"pattern '{name}': {owner}{listing}.{suggestion}{why}")

/// The constructor a pattern's `name` denotes (D11): TYPE-DIRECTED first --
/// a scrutinee of variant type `A.Color` resolves `Red` among A.Color's own
/// constructors, whatever else the scope holds -- then by the scope tables
/// (`Red`, `U.Red`, `A.Red`). Answers (identity, parent type, payload).
let resolvePatternCtor (env: TypeEnv) (expected: IRType) (name: string) : (string * string * IRType option) option =
    let byType =
        match scrutineeVariantType env expected with
        | Some t when not (name.Contains ".") ->
            match ctorIdentityIn env t name, Map.tryFind t env.TypeDefs with
            | Some cid, Some (TDIVariant (_, _, variants)) ->
                variants |> List.tryPick (fun (c, payload) -> if c = cid then Some (cid, t, payload) else None)
            | _ -> None
        | _ -> None
    match byType with
    | Some hit -> Some hit
    | None ->
        match Map.tryFind name env.VariantTags with
        | Some (parent, payload) -> Some (ctorIdentityOfKey env parent name, parent, payload)
        | None -> None

/// Type-check a pattern against an expected type. Returns a TypedPattern
/// whose Bindings list contains every (name, varId, type) introduced.
let rec checkPattern (env: TypeEnv) (expected: IRType) (pat: Pattern)
    : TypeResult<TypedPattern> =
    match pat.Kind with
    | PatternKind.PatWildcard ->
        Ok { Kind = TPatWild; Type = expected; Bindings = [] }

    | PatternKind.PatVar name ->
        // Check if this name is a registered variant tag (enum constructor without data).
        // The parser can't distinguish `| North -> ...` (variant match) from `| x -> ...` (variable binding)
        // because it doesn't have type information. We resolve the ambiguity here.
        match resolvePatternCtor env expected name |> Option.map (fun (_, p, payload) -> (p, payload)) with
        | Some (_, None) ->
            // This is a no-payload variant constructor -- treat as PatVariant
            checkPattern env expected (inheritPatSpan pat (PatVariant (name, None)))
        | Some (parentName, Some _) ->
            // Variant with payload, used WITHOUT it. Treating this as a
            // variable binding (which it used to be) is a trap, not a
            // feature: `| Some -> ...` silently became an irrefutable
            // binder named Some, matched EVERYTHING, and killed every arm
            // after it -- `| None -> ...` below it was dead code with no
            // diagnostic. A payload-carrying constructor in pattern
            // position can only sensibly mean the variant test, so demand
            // the payload be spelled.
            Error (PatternErr $"pattern '{name}': this constructor of '{parentName}' carries a payload, so a bare '{name}' here would not test the variant -- it would bind a fresh VARIABLE named {name} that matches everything (making every later arm dead). Match it as {name}(p) (or {name}(_) to ignore the payload); rename the binder if a variable is what you meant.")
        | None when env.AmbiguousCtors.ContainsKey name ->
            setCurrentExprSpan pat.Span
            Error (AmbiguousImport ("constructor", name, env.AmbiguousCtors[name]))
        | None when name.Contains "." ->
            // A MODULE-QUALIFIED name (`U.Red`, parsed since D11's R1
            // leftovers) can only mean a constructor: it is never a binder.
            setCurrentExprSpan pat.Span
            Error (PatternErr $"pattern '{name}': a module-qualified name in a pattern must name an imported constructor (`<module>.<Constructor>`, e.g. `U.Red` after `import U`), and '{name}' names none. Check the module alias and the constructor's spelling; a bare constructor (`Red`) also resolves against the scrutinee's variant type.")
        | None ->
            // A Capitalized name that is NOT a constructor, in a match over a
            // variant type, is a misspelled constructor far more often than a
            // binder (values are snake_case): `| Suoth -> 2` used to bind a
            // catch-all variable and silently kill `| East -> 3` below it.
            match scrutineeVariantType env expected with
            | Some typeName when name.Length > 0 && System.Char.IsUpper (name[0]) ->
                setCurrentExprSpan pat.Span
                Error (unknownConstructorError env name (Some typeName) true)
            | _ ->
            let varId = env.Shared.Builder.FreshId()
            Ok { Kind = TPatVar (name, varId); Type = expected
                 Bindings = [(name, varId, expected)] }

    | PatternKind.PatLit lit ->
        // A pattern literal is an UNTYPED literal exactly as a value-position one
        // is, so it must adopt the scrutinee's numeric type instead of pinning it
        // to the literal's default. `match (a: Nat) with | 1 -> ...` otherwise
        // unified Int64 against Nat<?> and reported BL3001. The adopting cases
        // mirror `checkExpr`'s context-driven literal arms (sec. 4.18.3): an int
        // literal takes a Nat / unit-annotated Nat / index-tagged-int target.
        // Deliberately narrow -- every other combination still goes through
        // `unify`, so a float literal against a Nat scrutinee is the mismatch it
        // has always been, and no NON-literal ever flows across these edges.
        let adoptsExpected =
            match lit with
            // (one past Int64's range is a Nat64 and nothing else)
            | LitInt _ when WideIntLiterals.isWide pat.Span -> IR.stripUnits (env.Shared.Subst.Resolve expected) = IRTScalar ETNat64
            | LitInt n ->
                match env.Shared.Subst.Resolve expected with
                | IRTNat _
                | IRTUnitAnnotated (IRTNat _, _)
                | IRTIdxTagged (IRTScalar (ETInt32 | ETInt64), _) -> true
                // Round 6: a literal takes the scrutinee's WIDTH within its
                // class (`| 3 ->` over an Int64 scrutinee is an Int64 3).
                | IRTScalar et | IRTUnitAnnotated (IRTScalar et, _) -> LiteralDefaults.intFits et n
                | _ -> false
            | LitFloat f ->
                match env.Shared.Subst.Resolve expected with
                | IRTScalar et | IRTUnitAnnotated (IRTScalar et, _) -> LiteralDefaults.floatFits et f
                | _ -> false
            // A label pattern names a written value of a string EnumIdx, as an
            // integer one does.
            | LitString _ ->
                match env.Shared.Subst.Resolve expected with
                | IRTIdxTagged (IRTScalar ETString, _) -> true
                | _ -> false
            | _ -> false
        // ...so one that is none of its labels is refused (formalism 3.10), as a
        // literal of the type is.
        let unknownLabel =
            match lit, env.Shared.Subst.Resolve expected with
            | LitString s, IRTIdxTagged (IRTScalar ETString, IRefNamed tag) ->
                textEnumLabelsOfTag env tag
                |> Option.filter (fun labels -> not (List.contains s labels))
                |> Option.map (fun labels -> EnumIdxUnknownLabel (tag, s, labels))
            | _ -> None
        if unknownLabel.IsSome then
            setCurrentExprSpan pat.Span
            Error unknownLabel.Value
        elif adoptsExpected then
            Ok { Kind = TPatLit lit; Type = expected; Bindings = [] }
        else
        let litTy =
            match IR.stripUnits (env.Shared.Subst.Resolve expected), lit with
            | IRTInfer _, (LitInt _ | LitFloat _) ->
                // An unannotated kernel's scrutinee is still open here.
                // Defer the literal's width until the operand binds it:
                // `method_for(int64s) <@> lambda(k) -> match k with | 0 ...`
                // must not pin k to Int32 before seeing the array.
                let ty = freshLiteralTypeAt env.Shared.Subst lit pat.Span
                match IR.getUnits expected with
                | Some u -> IRTUnitAnnotated (ty, u)
                | None -> ty
            | _ -> inferLiteralTypeAt lit pat.Span
        unify env.Shared.Subst litTy expected |> Result.map (fun () ->
            { Kind = TPatLit lit; Type = expected; Bindings = [] })

    | PatternKind.PatTuple pats ->
        match env.Shared.Subst.Resolve expected with
        | IRTTuple tys when tys.Length = pats.Length ->
            List.zip pats tys |> List.map (fun (p, t) -> checkPattern env t p)
            |> sequenceResults |> Result.map (fun tPats ->
                { Kind = TPatTuple tPats; Type = expected
                  Bindings = tPats |> List.collect (_.Bindings) })
        | _ ->
            let tys = pats |> List.map (fun _ -> env.Shared.Subst.Fresh())
            let tupleTy = IRTTuple tys
            unify env.Shared.Subst tupleTy expected |> Result.bind (fun () ->
                List.zip pats tys |> List.map (fun (p, t) -> checkPattern env t p)
                |> sequenceResults |> Result.map (fun tPats ->
                    { Kind = TPatTuple tPats; Type = expected
                      Bindings = tPats |> List.collect (_.Bindings) }))

    | PatternKind.PatCons (headPat, tailPat) ->
        let headTy = env.Shared.Subst.Fresh()
        let tailTy = env.Shared.Subst.Fresh()
        checkPattern env headTy headPat |> Result.bind (fun tHead ->
        checkPattern env tailTy tailPat |> Result.bind (fun tTail ->
            Ok { Kind = TPatCons (tHead, tTail); Type = expected
                 Bindings = tHead.Bindings @ tTail.Bindings }))

    | PatternKind.PatVariant (srcTag, payloadPat) ->
        match resolvePatternCtor env expected srcTag with
        | Some (tag, parentName, payloadTy) ->
            let isEnum = isEnumType env parentName
            // THE CONSTRUCTOR'S PARENT TYPE MUST BE THE SCRUTINEE'S. Nothing
            // used to relate the two: `match One with | Three -> ...` (One of
            // `type A`, Three of `type B`) checked clean and matched at
            // runtime, because emission compares constructor ORDINALS and
            // both are zero. A concrete nominal disagreement is refused here;
            // an open scrutinee type is bound to the parent so it flows.
            // Anything else (an enum-index scrutinee typed through its tag,
            // an alias) keeps the historical acceptance.
            let nominalClash =
                match env.Shared.Subst.Resolve expected with
                | IRTNamed other when other <> parentName -> Some other
                | _ -> None
            match nominalClash with
            | Some _ -> Error (PatternTypeMismatch (srcTag, expected))
            | None ->
            (match env.Shared.Subst.Resolve expected with
             | IRTInfer _ -> unify env.Shared.Subst (IRTNamed parentName) expected |> ignore
             | _ -> ())
            match payloadPat, payloadTy with
            | Some p, Some ty ->
                checkPattern env ty p |> Result.map (fun tPayload ->
                    { Kind = TPatVariant (tag, Some tPayload, isEnum)
                      Type = IRTNamed parentName
                      Bindings = tPayload.Bindings })
            | None, None ->
                Ok { Kind = TPatVariant (tag, None, isEnum)
                     Type = IRTNamed parentName; Bindings = [] }
            | Some _, None ->
                Error (PatternTypeMismatch ($"{srcTag}(...)", expected))
            | None, Some _ ->
                Ok { Kind = TPatVariant (tag, None, isEnum)
                     Type = IRTNamed parentName; Bindings = [] }
        | None when env.AmbiguousCtors.ContainsKey srcTag ->
            setCurrentExprSpan pat.Span
            Error (AmbiguousImport ("constructor", srcTag, env.AmbiguousCtors[srcTag]))
        | None ->
            // Unknown variant tag. This used to be ACCEPTED ("allow it, bind
            // any payload") and reached g++ as an undeclared constructor --
            // a typo like `| Sqaure(w)` failed as a C++ compile error, or in
            // an enum match compared a garbage ordinal. Refused here, naming
            // the scrutinee type's real constructors.
            setCurrentExprSpan pat.Span
            Error (unknownConstructorError env srcTag (scrutineeVariantType env expected) false)

    | PatternKind.PatStruct (srcTypeName, fieldPats) ->
        // The struct the pattern names, through transparent aliases (`type Q =
        // P`, a mutual-group member): its identity (D11, as in a struct
        // literal) and fields. None = not (yet) declared.
        let rec resolveStruct (fuel: int) (name: string) =
            if fuel = 0 then None else
            match lookupTypeDef name env with
            | Some (TDIStruct (ident, _, fields, _)) -> Some (ident, fields)
            | Some (TDIAlias (IRTNamed next)) when next <> name -> resolveStruct (fuel - 1) next
            | _ -> None
        let declared = resolveStruct 16 srcTypeName
        match declared with
        | None when srcTypeName.Contains "." && env.AmbiguousTypes.ContainsKey srcTypeName ->
            setCurrentExprSpan pat.Span
            Error (AmbiguousImport ("type", srcTypeName, env.AmbiguousTypes[srcTypeName]))
        | None when srcTypeName.Contains "." ->
            // A MODULE-QUALIFIED struct pattern (`U.P { a }`, deep review R1)
            // names an imported, hence already declared, struct: an unknown
            // one is refused rather than matching any value with those fields.
            // (A bare unknown name keeps the old reading -- a struct declared
            // later in the module is not in scope yet.)
            setCurrentExprSpan pat.Span
            Error (PatternErr $"pattern '{srcTypeName} {{ ... }}': no struct named '{srcTypeName}' is imported. A module-qualified struct pattern names a struct the module declares (`<module>.<Struct>`); check the alias and the spelling.")
        | _ ->
        let typeName = match declared with Some (ident, _) -> ident | None -> srcTypeName
        let fieldTypes =
            match declared with
            | Some (_, fields) -> fields |> Map.ofList
            | None -> Map.empty
        // Same nominal rule as the variant arm: a struct pattern names a
        // TYPE, and a value of another struct type with the same field
        // spelling (`A { x = 12 }` against `B { x }`) is not an instance of
        // it. Refused on a concrete disagreement; an open scrutinee is bound.
        // A DECLARED empty struct (`E {}`) is judged too (it matched any
        // value: no fields to compare).
        let nominalClash =
            if declared.IsNone then None
            else
                match env.Shared.Subst.Resolve expected with
                | IRTNamed other when other <> typeName -> Some other
                | _ -> None
        match nominalClash with
        | Some _ -> Error (PatternTypeMismatch ($"{typeName} {{ ... }}", expected))
        | None ->
        (if declared.IsSome then
            match env.Shared.Subst.Resolve expected with
            | IRTInfer _ -> unify env.Shared.Subst (IRTNamed typeName) expected |> ignore
            | _ -> ())
        fieldPats |> List.map (fun (fname, fpat) ->
            let fTy = Map.tryFind fname fieldTypes |> Option.defaultValue (env.Shared.Subst.Fresh())
            checkPattern env fTy fpat |> Result.map (fun tp -> (fname, tp)))
        |> sequenceResults |> Result.map (fun tFields ->
            { Kind = TPatStruct (typeName, tFields)
              Type = (if declared.IsNone then expected else IRTNamed typeName)
              Bindings = tFields |> List.collect (fun (_, p) -> p.Bindings) })

    | PatternKind.PatGuarded (innerPat, _guardExpr) ->
        // Guard expression is type-checked in inferMatch when we have full env
        checkPattern env expected innerPat |> Result.map (fun tInner ->
            { Kind = TPatGuarded (tInner, mkTyped (TExprLit (LitBool true)) (IRTScalar ETBool))
              Type = expected; Bindings = tInner.Bindings })

    | PatternKind.PatTyped (innerPat, tyAnnotation) ->
        let annotTy = lowerTypeExpr env tyAnnotation
        unify env.Shared.Subst annotTy expected |> Result.bind (fun () ->
            checkPattern env annotTy innerPat)

/// Coverage warnings for a checked match, both STATIC facts about the arm
/// list (no value analysis):
///
///   BL3022  an arm no value can reach: it follows an unguarded catch-all
///           (`_` / a binder), or an unguarded arm that already took every
///           value of the same constructor (or, over a variant type, all of
///           them).
///   BL3023  a match over a variant/enum type that names neither every
///           constructor nor a catch-all: a missing constructor aborts at
///           run time (BL8002).
///
/// Only unguarded arms count as covering -- a guard may fall through.
let matchCoverageWarnings (env: TypeEnv) (scrutineeTy: IRType) (scrutineeSpan: Span)
                          (cases: MatchCase list) (tCases: TypedMatchCase list) : unit =
    let rec irrefutable (p: TypedPattern) =
        match p.Kind with
        | TPatWild | TPatVar _ -> true
        | TPatTuple ps -> List.forall irrefutable ps
        | _ -> false
    let variantType = scrutineeVariantType env scrutineeTy
    let constructors = variantType |> Option.map (variantConstructorsOf env >> List.map fst) |> Option.defaultValue []
    let mutable caughtAll = false
    let mutable covered = Set.empty<string>
    for (case, tCase) in List.zip cases tCases do
        let unguarded = tCase.Guard.IsNone
        let span = case.Pattern.Span
        if caughtAll then
            emitWarning env "BL3022" span
                "unreachable match arm: an earlier arm already matches every value that could reach this one (an unguarded `_` / variable binder, or every constructor of the type). Remove the arm, or move it above the arm that shadows it."
        else
            match tCase.Pattern.Kind with
            | TPatVariant (tag, payload, _) when Set.contains tag covered ->
                ignore payload
                emitWarning env "BL3022" span
                    $"unreachable match arm: an earlier unguarded arm already matches every {tag} value, so this one can never be selected. Remove it, or move it above the arm that shadows it."
            | TPatVariant (tag, payload, _) when unguarded && (payload |> Option.forall irrefutable) ->
                covered <- Set.add tag covered
                if not (List.isEmpty constructors) && constructors |> List.forall (fun c -> Set.contains c covered) then
                    caughtAll <- true
            | _ when unguarded && irrefutable tCase.Pattern -> caughtAll <- true
            | _ -> ()
    match variantType with
    | Some typeName when not caughtAll ->
        let missing = constructors |> List.filter (fun c -> not (Set.contains c covered))
        if not (List.isEmpty missing) then
            emitWarning env "BL3023" scrutineeSpan
                $"""non-exhaustive match on '{typeName}': no arm matches {String.concat ", " missing}. A value of an unmatched constructor aborts the program at run time (BL8002). Add an arm for each, or a `_ ->` catch-all."""
    | _ -> ()

// 10. Expression Type Inference (every Expr variant handled explicitly)

/// The kind an elementwise projection of a complex value makes of its operand's type (`abs`, `real`, `imag`, `arg`).
let internal projectionKind (op: UnaryOp) : DerivedKind option =
    match op with
    | OpMath "abs" -> Some RealCounterpart
    | OpReal | OpImag -> Some ComplexPart
    | OpArg -> Some ComplexAngle
    | _ -> None

/// Drive type inference for special forms (extents, mask, sort, intersect,
/// union, group_keys, group_by) when the array argument is unresolved
/// (typically an unannotated kernel parameter). Rejecting non-arrays on the
/// resolved type fails with "requires array" on an unbound IRTInfer even
/// though the special form could supply the constraint; this helper
/// inverts that by synthesizing a fresh IRTArray (rank 1, fresh elem type,
/// fresh anonymous index, Tag=None so it passes as "synthetic") and
/// unifying the argument with it. Concrete-but-not-an-array is still a
/// real type error. Centralized here rather than duplicated per special
/// form for IDE/language-server tooling.
///
/// `requireArrayArg` generalizes to a MINIMUM rank (`minRank` rank-1
/// slots): ops needing rank >= 2 (gram, transpose) must use this, since
/// rank-1 synthesis always failed on an unannotated argument otherwise.
///
/// DEFERRED: `decompact` is NOT switched over -- its demand is a
/// compact-GROUP slot (Rank >= 2, non-SymNone), not a rank COUNT, and needs
/// a symmetry-carrying synthesis.
///
/// A PROJECTION of a value that is still open (`real(r)`, `abs(r)`, an element
/// cast of one) hands the demand to that value (Subst.ShapeSources): the row
/// is what has a shape, and the projection's follows from it.
let rec requireArrayArgMinRank (env: TypeEnv) (tArr: TypedExpr) (opName: string) (minRank: int) : TypeResult<IRArrayType> =
    let resolved = env.Shared.Subst.Resolve(tArr.Type)
    let sources =
        match resolved with
        | OpenVar vid ->
            env.Shared.Subst.ShapeSources vid
            |> List.choose (fun s ->
                match env.Shared.Subst.Resolve (IRTInfer s) with
                | OpenVar leaf when leaf <> vid -> Some (IRTInfer leaf)
                | ArrayElem _ as t -> Some t
                | _ -> None)
        | _ -> []
    match resolved with
    | ArrayElem arrTy -> Ok arrTy
    | OpenVar _ when not sources.IsEmpty ->
        sources
        |> List.map (fun s -> requireArrayArgMinRank env { tArr with Type = s } opName minRank)
        |> List.fold (fun acc r -> acc |> Result.bind (fun rows -> r |> Result.map (fun row -> rows @ [ row ]))) (Ok [])
        |> Result.bind (fun rows ->
            match env.Shared.Subst.Resolve tArr.Type with
            | ArrayElem own ->
                // two sources of one projection are rows of one shape
                rows |> List.fold (fun acc row ->
                    acc |> Result.bind (fun () ->
                        unify env.Shared.Subst (mkArrayLike { row with ElemType = own.ElemType }) (mkArrayLike own))) (Ok ())
                |> Result.map (fun () -> own)
            | _ -> Error (IntrinsicBindArrayFailed opName))
    | OpenVar vid ->
        // RANK PIN. The caret on a `T^k` parameter is an EXACT rank claim,
        // but it lives in the SUBSTITUTION (`Subst.LookupOrCreateTypeVar`
        // records it in `arityConstraints`), not in the type: the var itself
        // is a bare `IRTInfer` that says nothing about rank. Synthesizing
        // rank-1 for every var therefore refused every abstract parameter of
        // rank >= 2 at the unify below -- `extents(x)` on a `T^2` param died
        // with "a `^2` type variable is a rank-2 array, but this position
        // supplies Array<..>" (rank 1): the checker refusing a shape it had
        // itself just minted. Read the pin.
        //
        // The ARITY PIN ONLY, deliberately -- NOT `GetRankLowerBound`, the
        // stage-2 deduced bound sitting right beside it. The two are different
        // kinds of fact and this seam is where the difference is enforced: the
        // caret is a DECLARATION, so synthesizing its rank is honouring what
        // the author wrote, while a rank lower bound is accumulated EVIDENCE
        // from other call sites, and `unify`'s rankBoundViolation exists to
        // CHECK the synthesis against it. Synthesizing from the bound instead
        // makes that check vacuous: functions/037 (`z` collects rank 1 from
        // `total(z)`, rank 2 from `tot2(z)`, then meets `extents(z)`) is a
        // genuine contradiction reported as BL3009, the dedicated
        // rank-deduction code, and reading the bound here demoted it to a
        // BL3001 rank mismatch pointing at an unrelated call.
        //
        // MAX rather than the pin outright: an op demanding rank >= minRank
        // over a var pinned BELOW it (gram on a `T^1`) keeps synthesizing
        // minRank and keeps failing at unify -- that refusal is correct, and
        // its message already names both ranks.
        let pinnedRank =
            match env.Shared.Subst.GetArityConstraint vid with
            | Some k when k > 0 -> k
            | _ -> 0
        let k = max (max 1 minRank) pinnedRank
        // The operation's name goes into the minted extent name, and that name into the C++ names of the instances, so
        // only what an identifier may hold is kept of it (a type-variable cast calls itself `T(x)`).
        let opName = opName |> String.filter (fun ch -> System.Char.IsAsciiLetterOrDigit ch || ch = '_')
        let freshIdx i =
            // The minted extent name carries the index record's own fresh id.
            // These names are IDENTITY, not just display: shape
            // monomorphization (IRMono.shapeMonomorphizeModules) bakes call-site
            // extents into a spec BY NAME, so two distinct inference vars
            // sharing a display name (`__method_for_inferred_n` minted once
            // for a caller's param and once inside its callee) would be baked
            // to ONE value -- measured: a grouped pipeline whose spec baked
            // the callee's freqs-length T-dim (4) to the caller's input
            // length (6), overflowing every row copy at runtime.
            let idxId = env.Shared.Builder.FreshId()
            { Id = idxId
              Rank = 1
              Extent =
                IRParam ((if k = 1 then $"__{opName}_inferred_n_{idxId}"
                          else $"__{opName}_inferred_n{i}_{idxId}"),
                         0, IRTNat None)
              Symmetry = SymNone
              Tag = None; IxKind = IxKPlain
              Kind = SDimension
              Dependencies = []
            }
        // ELEMENT POLYMORPHISM SURVIVES THE SHAPE. This synthesis is where a
        // `T^k` DECLARATION parameter used to lose its HM element
        // polymorphism: giving `T` its shape rewrites it to `Array<E, ..>`,
        // and with `E` a plain fresh var zonk defaulted `E` to whatever the
        // first call site wanted, so the function existed at exactly one
        // element type (`function variance(x: T^1) = { let n = extents(x);
        // ... }` over a real and then a complex series failed in g++ with
        // "could not convert Array<complex<double>> to Array<double>").
        //
        // Fix: when the var being given its shape is itself a signature var
        // (IsPolymorphicId -- i.e. it came from a declared type-var NAME),
        // mint `E` in the SUBSTITUTION's id space and carry the mark onto it.
        // Zonk then leaves `E` open, `hasTypeVarsInParams` still sees the
        // function as HM, and IR-phase monomorphization specializes it per
        // call site exactly as it did before the shape was known. Subst.Bind
        // propagates the mark on var-to-var binds so a deferral inside the
        // body cannot drop it.
        //
        // Non-signature vars (an unannotated kernel parameter, a synthesized
        // intermediate) keep the plain builder-minted var: they are
        // monomorphic by construction and marking them would keep genuinely
        // dead vars alive through zonk.
        let freshElem =
            if env.Shared.Subst.IsPolymorphicId vid then
                let e = env.Shared.Subst.Fresh()
                (match e with
                 | IRTInfer eid -> env.Shared.Subst.MarkPolymorphic eid
                 | _ -> ())
                e
            else env.Shared.Builder.FreshInferType()
        let freshArrType = {
            ElemType = freshElem
            IndexTypes = List.init k freshIdx
            IsVirtual = false
            Identity = None
        }
        unify env.Shared.Subst tArr.Type (mkArrayLike freshArrType)
        |> Result.bind (fun () ->
            // Re-resolve in case unification refined the elem type via
            // some other constraint already in the substitution.
            match env.Shared.Subst.Resolve(tArr.Type) with
            | ArrayElem a -> Ok a
            | _ -> Error (IntrinsicBindArrayFailed opName))
    | _ ->
        Error (IntrinsicNeedsArray opName)

let requireArrayArg (env: TypeEnv) (tArr: TypedExpr) (opName: string) : TypeResult<IRArrayType> =
    requireArrayArgMinRank env tArr opName 1

/// S1 (docs/plan-kernel-body-materialization.md, M-B): materialize a
/// caret-shorthand `T^k` operand into the rank-k array it is already pinned to
/// be.
///
/// A `T^k` parameter is an arity-constrained inference VAR, not an IRTArray
/// (Subst.LookupOrCreateTypeVar): the caret pins the RANK and the array shape
/// is only built when some demand supplies it. Every array INTRINSIC issues
/// that demand (`requireArrayArg`; see inferProdSum's note for the long
/// version) -- but the two seams that make an array-valued INTERMEDIATE
/// (an elementwise binop, and a nested `<@>` whose operand is the var) both
/// gate their array-producing arms on the operand RESOLVING to an array, so
/// against an unmaterialized var they fall to the scalar arm and the
/// intermediate is scalar-typed. Every array consumer downstream then honestly
/// refuses a value that IS an array.
///
/// This is NOT a guess. Unify.fs's arity invariant already says an arity-k var
/// can bind to nothing but a rank-k array (anything else is an outright type
/// error there), so supplying the shape early can only pre-compute a binding
/// unification would have been forced into later. Errors are therefore
/// swallowed: the demand is an optimization of WHEN, never of WHETHER, and a
/// failure leaves the var exactly as it was for the pre-existing diagnostic to
/// report. Non-arity vars are left alone -- an unannotated kernel parameter is
/// one of those and may still resolve to a scalar.
///
/// THE DEMAND IS NOT FREE, and both of its call-site restrictions were paid for
/// in regressions. Binding a `T^k` var SPENDS it: in a named function's
/// declaration body that var is the HM-polymorphic signature var the
/// monomorphizer specializes on, so an unguarded demand collapses the function
/// to one specialization -- or worse, hands codegen a synthetic shape whose
/// invented `__..._inferred_n` extent nothing ever declares. Measured:
///
///   * `function packsum1(A: Poly<T^1>) -> T^1` folding `head + packsum1(tail)`
///     lost every `_HM_..._arr_double__r1s0e2` suffix across arity/019, 020,
///     021, 022, 024, 025, 026, 028; the recursive call vanished from the
///     emitted C++ and the surviving loop read `arr0.extents[0]` off an
///     undeclared name. Guard: the binop seam demands only when the OTHER
///     operand pins the shape (there, both were unresolved).
///   * `function dbl(xs: T^1) = xs <@> lambda(x) -> x + x |> compute`, applied
///     to a Float array and then an Int array, collapsed to ONE specialization
///     ("could not convert Array<long long int> to Array<double>"). Guard: the
///     loop-former seam demands only inside a LAMBDA body, where the var is
///     monomorphic anyway -- `buildApplyInfo` unifies a kernel param with the
///     iterated row type moments later, so pre-computing can only agree with
///     what unification was about to do.
///
/// Both guards live at the call sites, since they differ per seam.
let materializeArityVar (env: TypeEnv) (tArg: TypedExpr) (opName: string) : unit =
    match env.Shared.Subst.Resolve tArg.Type with
    | IRTInfer vid ->
        (match env.Shared.Subst.GetArityConstraint vid with
         | Some k when k >= 1 -> requireArrayArgMinRank env tArg opName k |> ignore
         | _ -> ())
    | _ -> ()

/// A LOOP OPERAND that is a generic declaration's UNANNOTATED parameter
/// (`function t(v) = method_for(v) <@> k`, `for (a, b) in range<I> <@> k`
/// over `function co(a, b)`): its type is a bare signature var with no caret
/// arity, so `loopOperandArrayType` fell to `getArrayType`'s fallback -- a
/// rank-1 record with a FLOAT64 element, unlinked to the parameter. Every
/// kernel the loop applies (a lambda, a generic named function in a join leg
/// or a co-iteration) was then typed at Float64 once, for every instance:
/// `t([1, 2, 3])` instantiated `t` at Array<Int64> around a `double` kernel
/// and printed `14.0`, an implicit Int64 -> Float64 conversion nobody wrote.
///
/// The loop iterates the operand, so it is an array (rank >= 1 -- the rank
/// the fallback already assumed); give the var that shape exactly as an
/// array intrinsic over the same parameter does (`reduce(v, (+))`,
/// `requireArrayArg`): the element becomes a POLYMORPHIC var, the function
/// stays HM in it, and monomorphization instantiates the kernels per call --
/// what `v: T^1` already did. A rank-2 argument, which reached g++ before
/// (BL9002), is now a located rank mismatch at the call. Only a signature
/// var is touched: an unannotated kernel parameter is monomorphic and is
/// unified with the iterated row by `buildApplyInfo`. Errors are swallowed,
/// as in materializeArityVar: a failure leaves the var to the existing path.
let materializeGenericLoopOperand (env: TypeEnv) (tArg: TypedExpr) (opName: string) : unit =
    match env.Shared.Subst.Resolve tArg.Type with
    | IRTInfer vid when env.Shared.Subst.IsPolymorphicId vid && (env.Shared.Subst.GetArityConstraint vid).IsNone ->
        requireArrayArgMinRank env tArg opName 1 |> ignore
    | _ -> ()

/// A NAMED LOOP OPERAND the former cannot iterate as written (gap G125, round
/// 4 wave 4 lane K). Two members of one class -- the former's operand read
/// through `getArrayType`'s rank-1 fallback, which is never linked back to the
/// operand's own type:
///
///   * an UNANNOTATED KERNEL PARAMETER (`method_for(M) <@> lambda(row) ->
///     reduce(method_for(row) <@> lambda(v) -> v + 1.0, (+))`, M rank 2). The
///     inner former assumed a rank-1 `row` but left the var unresolved, so the
///     OUTER apply saw no array use of its parameter (`kernelInputRanks`' dense
///     arm), bound `row` to one ELEMENT, typed the result elementwise (rank 2)
///     and both lanes then iterated a double (`row.extents` on a `double`:
///     BL9002 in g++, with or without BLADE_HOIST). The former iterates its
///     operand, so it IS an array of rank >= 1 -- the very rank the fallback
///     assumed: give the var that shape exactly as `reduce(row, (+))` does
///     (`requireArrayArg`), and the outer apply sees the row consumer it is.
///     Only a monomorphic, uncarted var inside a lambda body (the kernel
///     parameter; `buildApplyInfo` unifies it with the iterated row moments
///     later) -- a signature var is materializeGenericLoopOperand's, a caret
///     var materializeArityVar's. Errors are swallowed as there: a failed
///     synthesis leaves the var to the existing path and its diagnostic.
///   * a SCALAR (`let x: Float64 = 2.0; method_for(x) <@> k`): nothing to
///     iterate. It typechecked as a rank-1 loop over an invented `x_n` extent
///     and reached g++ as `x.extents` (BL9002); refused here, BL3007.
let demandNamedLoopOperand (env: TypeEnv) (tArg: TypedExpr) (opName: string) : TypeResult<unit> =
    match tArg.Kind with
    | TExprVar (name, _, _) ->
        (match env.Shared.Subst.Resolve tArg.Type with
         // A PARAMETER only (no bound value): a let-bound intermediate whose
         // type is still open (`let wt = (w * t) |> compute` over caret
         // operands, loops/130) is resolved later by its own producer, and
         // minting its shape here broke that specialization.
         | IRTInfer vid when env.InLambdaBody && not (env.Shared.Subst.IsPolymorphicId vid)
                             && (env.Shared.Subst.GetArityConstraint vid).IsNone
                             && (match lookupVar name env with Some info -> info.TypedValue.IsNone | None -> false) ->
             requireArrayArgMinRank env tArg opName 1 |> ignore
             Ok ()
         | resolved ->
             match IR.stripUnits resolved with
             | IRTScalar et ->
                 Error (BuiltinArgErr (sprintf "%s: operand `%s` is a scalar (%s), not an array -- a loop former iterates the cells of an array; there is nothing to iterate. Apply the kernel to the value directly, or iterate an array or a range (`0..n`, `range<I>`)" opName name (ppIRType (IRTScalar et))))
             | _ -> Ok ())
    // A projection of an open value (`method_for(real(r))`): iterated, it is the row of that value (G1115).
    | TExprUnaryOp (op, _) when (projectionKind op).IsSome ->
        (match env.Shared.Subst.Resolve tArg.Type with
         | OpenVar vid when env.InLambdaBody && not (env.Shared.Subst.IsPolymorphicId vid)
                            && not (env.Shared.Subst.ShapeSources vid).IsEmpty ->
             requireArrayArgMinRank env tArg opName 1 |> ignore
             Ok ()
         | _ -> Ok ())
    | _ -> Ok ()

/// The array types a loop former iterates, one per operand: each operand is given the
/// shape its iteration demands (a caret variable's, a generic parameter's, a kernel
/// parameter's: the three demands above) BEFORE its type is read. An operand whose
/// shape stays unknown is read through `fallback`, by position, and that shape is
/// linked to nothing: every former takes its types from here (gap G943: a zip of two
/// `T^1` rows read the fallback, whose element is a Float64 for every instance).
let loopOperandArrayTypes (env: TypeEnv) (opName: string) (fallback: int -> IRArrayType) (operands: TypedExpr list)
                          : TypeResult<IRArrayType list> =
    for ta in operands do
        materializeArityVar env ta opName
        materializeGenericLoopOperand env ta opName
    operands |> List.map (fun ta -> demandNamedLoopOperand env ta opName) |> sequenceResults
    |> Result.map (fun _ -> operands |> List.mapi (fun i ta -> loopOperandArrayType env (fun () -> fallback i) ta.Type))

/// The fallback of an operand with no surface expression to read a shape from.
let unshapedOperand (_: int) : IRArrayType =
    { ElemType = IRTScalar ETFloat64; IndexTypes = []; IsVirtual = false; Identity = None }

/// Tag-check helper: validate that each index argument's nominal tag (if any)
/// agrees with the corresponding array slot's nominal tag. Slot tags starting
/// with "__" are internal synthetic markers and skipped. Untagged ints into
/// named slots are permissive (warning emitted, no error) -- iteration-tagging
/// typically resolves these later.
///
/// Pulled out as a separate helper so the same logic can run BOTH at the
/// indexing call site (eager check via dispatchAppOrIndex) AND as a
/// post-unification pass over a kernel body (revalidateBodyTagChecks).
/// Is this subscript target a COMPILER-SYNTHESIZED buffer? Desugarings that
/// build their own scratch arrays (`let rec`'s `__rec_x` / `__slice_x` /
/// `__seed_x` / `__lag<k>_x`, rank-k `reduce`'s `__rksrc<uid>`) walk them with
/// their own generated counters, which are plain Int64 -- the desugarer owns
/// both the buffer and the walk, so the index space is correct by
/// construction. The untagged-index NOTE below is advice to the AUTHOR ("cast,
/// or iterate via range<Tag>"), and on a `__`-named buffer there is no source
/// spelling that could take it: a `let rec` with ZERO subscripts in the source
/// still drew one note per tagged axis. Same rule, and the same reason, as the
/// `tagName.StartsWith "__"` guard below and BL4010's `__of13_0` guard: a
/// diagnostic the user cannot act on is noise. The ERROR arms are unaffected
/// -- only the advisory warning is suppressed, and only on names the surface
/// grammar reserves for the compiler.
/// (A `__` name the AUTHOR wrote is no synthesized buffer:
/// IRBuilder.IsCompilerName, G409.)
let internal isSynthesizedBuffer (env: TypeEnv) (tArr: TypedExpr) : bool =
    match tArr.Kind with
    | TExprVar (name, _, _) -> env.Shared.Builder.IsCompilerName name
    | _ -> false

/// The INDEX twin of `isSynthesizedBuffer`: a subscript that mentions a
/// compiler-reserved `__` name -- a desugarer's loop ordinal, possibly plus
/// the author's own offset arithmetic -- into a USER array. The reverse-mode
/// sweep reads the user's `Array<Float like H>` at `__hi3 + 2L` (or at
/// `__mi7 + (1L + one)`, when the author's window offset was a name) in a
/// loop it built itself; the author wrote neither the loop nor the
/// subscript, and the cast the note recommends has no source position to
/// land on. The surface grammar reserves `__` names for the compiler, so a
/// subscript mentioning one is never the author's. Only the advisory
/// warning is affected; the ERROR arms (a differently-tagged index) are not.
let internal isSynthesizedIndex (env: TypeEnv) (tArg: TypedExpr) : bool =
    let rec mentionsReserved (e: TypedExpr) : bool =
        match e.Kind with
        | TExprVar (name, _, _) -> env.Shared.Builder.IsCompilerName name
        | TExprBinOp (_, _, l, r) -> mentionsReserved l || mentionsReserved r
        | TExprUnaryOp (_, x) -> mentionsReserved x
        | TExprApp (f, args) -> mentionsReserved f || args |> List.exists mentionsReserved
        | TExprIf (c, t, f) -> mentionsReserved c || mentionsReserved t || mentionsReserved f
        | _ -> false
    mentionsReserved tArg

/// Render a witnessed law failure (Deduce.checkSwapLaw) for the
/// BL4013 witness messages. `others` pairs each other parameter's NAME with
/// its rendered fixed value; the witness's captured scalars are named with
/// the value they were sampled at. Values are rendered in their own kind:
/// exact integers for an integer kernel (formalism 2.4), G6 for floats.
let swapWitnessText (p1: string) (p2: string) (others: (string * string) list) (negate: bool)
                    (w: Blade.Deduce.LawWitness) : string =
    let fixedPart =
        let parts =
            (others |> List.map (fun (n, c) -> $"{n} = {c}"))
            @ (w.Captured |> List.map (fun (n, c) -> $"captured {n} sampled at {c}"))
        let joined = String.concat ", " parts
        if List.isEmpty parts then "" else $" (with {joined})"
    let capturedNote =
        if List.isEmpty w.Captured then ""
        else ". A captured variable is a free input of the claim: the law must hold for every value it can take, not only the one it has here"
    match w.Failure with
    | Blade.Deduce.SwapLawFails (x, y, u, v, required) ->
        let req = if negate || w.Reading <> "" then $", not {required}" else ""
        $"at {p1} = {x}, {p2} = {y}{fixedPart} the body is {u}, but with the two exchanged ({p1} = {y}, {p2} = {x}) it is {v}{req}{w.Reading}{capturedNote}"
    | Blade.Deduce.DiagonalNonzero (x, value) ->
        if w.Reading <> "" then
            $"at {p1} = {p2} = {x}{fixedPart} the body is {value}, which is not the negation of its own transpose{w.Reading}{capturedNote}"
        else
            $"at {p1} = {p2} = {x}{fixedPart} the body is {value}, not 0{capturedNote}"

/// The integer value of a LITERAL subscript: `3`, `-1`, and `(3 : I)` (the
/// ascription retypes the literal node and leaves it a literal).
let internal subscriptLiteralValue (a: TypedExpr) : int64 option =
    match a.Kind with
    | TExprLit (LitInt v) -> Some v
    | TNegIntLit v -> Some (-v)
    | _ -> None

/// Is this slot's tag a registered EnumIdx? Its int keys are stored RAW
/// (foreign-key semantics), so an int subscript there is a KEY, not a
/// position, and neither the class nor the range rule applies.
let internal slotIsEnumIdx (env: TypeEnv) (ix: IRIndexType) : bool =
    match ix.Tag with
    | Some t -> (match Map.tryFind t env.TypeDefs with Some (TDIEnumIdx _) -> true | _ -> false)
    | None -> false

/// An INTEGER-valued EnumIdx slot: its integer subscripts are KEYS (the D2
/// ruling), looked up among the type's keys (Zonk.enumKeyOrdinal).
let internal slotIsIntEnumIdx (env: TypeEnv) (ix: IRIndexType) : bool =
    match ix.Tag with
    | Some t -> (intEnumKeysOfTag env t).IsSome
    | None -> false

/// The static extent a POSITION subscript into this slot must stay below:
/// only a dense, one-coordinate slot has one (isDenseAxisKind: an irreps or
/// sequence axis included; a compact group's coordinates, a
/// compound/sparse/tree/ragged slot and an EnumIdx key space all count
/// something else).
let internal subscriptStaticExtent (env: TypeEnv) (ix: IRIndexType) : int64 option =
    // A `__`-tagged (compiler-kind) slot's extent may be a placeholder that
    // folds later (an anonymous `0..n` range reads 0 while typed), so only a
    // user-visible slot is range-checked.
    let synthetic = ix.IxKind = IxKPlain && (match ix.Tag with Some t -> isKindSentinelTag t | None -> false)
    if isDenseAxisKind ix.IxKind && ix.Symmetry = SymNone && ix.Rank <= 1 && not (slotIsEnumIdx env ix)
       && not synthetic
    then Blade.IRPrint.tryEvalIntIR ix.Extent
    else None

/// The static range of ONE flat coordinate of a compact group (SymIdx /
/// AntisymIdx / HermitianIdx, rank >= 2): every coordinate of `S(i, j)`
/// lies in `0 .. n-1` whatever the order (the read canonicalizes; an
/// antisymmetric diagonal reads its structural zero). Compact reads are not
/// run-time guarded (formalism 3.10: compact slots keep their own
/// discipline), so a literal coordinate is judged here instead.
let internal compactCoordExtent (ix: IRIndexType) : int64 option =
    let synthetic = match ix.Tag with Some t -> isKindSentinelTag t | None -> false
    match ix.Symmetry with
    | SymSymmetric | SymAntisymmetric | SymHermitian when ix.Rank >= 2 && ix.IxKind = IxKPlain && not synthetic ->
        Blade.IRPrint.tryEvalIntIR ix.Extent
    | _ -> None

/// A SUBSCRIPT OF AN `EnumIdx` AXIS IS OF ITS VALUES' TYPE (formalism 3.10, gap
/// G1001): text into an axis of text labels, an integer into one of integers. None
/// for a value of the axis's own type (a folded label, a range's coordinate) and for
/// one still open, which the call judges (GOSubscript). An integer into a text axis
/// used to read by position, with a warning.
let internal enumSubscriptError (env: TypeEnv) (tag: string) (t: IRType) : TypeError option =
    let refuse (labels: string) =
        Some (EnumKeyObserved
                ($"a subscript of an axis over the EnumIdx type '{tag}' is one of its values, {labels}, but this one is {ppIRType (env.Shared.Subst.Resolve t)}. "
                 + $"The position behind a value is never a subscript: write the value, or iterate the type with `range<{tag}>`."))
    let resolved = IR.stripUnits (env.Shared.Subst.Resolve t)
    match resolved with
    | IRTInfer _ | IRTUnit -> None
    | IRTIdxTagged (_, IRefNamed own) when own = tag -> None
    | ArrayElem at when at.IsVirtual -> Some (SubscriptIsRange tag)
    | ArrayElem _ -> None
    | _ ->
        let cell = match resolved with IRTIdxTagged (inner, _) -> IR.stripUnits (env.Shared.Subst.Resolve inner) | t -> t
        if (textEnumLabelsOfTag env tag).IsSome then
            (match cell with IRTScalar ETString -> None | _ -> refuse "text")
        elif (intEnumKeysOfTag env tag).IsSome then
            (match cell with IRTScalar (ETInt32 | ETInt64) -> None | _ -> refuse "integers")
        else None

/// The subscript judgment's CLASS and LITERAL rules for one subscript into
/// one slot (formalism 3.10):
///   * CLASS: a subscript is an integer or an index value. Float, Bool,
///     Complex and String are refused (they reached g++ as a `double`
///     subscript, or silently read `A(true)` as A(1)). An inference variable
///     is not judged yet; it is MARKED so zonk defaults it to Int64 rather
///     than Float64, and the post-zonk sweep judges what it became.
///   * LITERAL: an integer literal (`3`, `-1`, `(3 : I)`) is a known
///     position, checked against the slot's static extent here; a negative
///     literal is refused against any slot.
/// Sparse and EnumIdx slots are keyed, not positional, and stand down, as
/// does a `__`-named (compiler-synthesized) buffer's own walk.
let internal subscriptClassOrRangeError (env: TypeEnv) (synthetic: bool) (ix: IRIndexType) (tArg: TypedExpr) : TypeError option =
    // Keyed or window slots are not positions: a SparseIdx key, an EnumIdx
    // key, and a halo window's signed OFFSET (`w(-1)`) all stand down.
    let keyed =
        ix.IxKind = IxKSparse || slotIsEnumIdx env ix
        || (match ix.Tag with Some t -> t.StartsWith haloWinTagPrefix | None -> false)
    // A halo WINDOW read `w(o)` is the neighbour's position, resolved by the
    // halo machinery itself (BL3016 / BL8009 guard it); its node type is not
    // what codegen reads, and inside a generic body it may still be an
    // unconstrained (Float64-defaulted) variable.
    let windowRead =
        match tArg.Kind with
        | TExprApp (f, _) | TExprIndex (f, _, _) ->
            (match env.Shared.Subst.Resolve f.Type with
             | IRTIdxTagged (_, IRefNamed t) -> t.StartsWith haloWinTagPrefix
             | _ -> false)
        | _ -> false
    if windowRead || tArg.Kind.IsTExprWildcard then None
    elif keyed then
        match ix.Tag with
        | Some tag when ix.IxKind = IxKPlain && not synthetic && not (isSynthesizedIndex env tArg) ->
            enumSubscriptError env tag tArg.Type
        | _ -> None
    else
        let classErr =
            match IR.stripUnits (env.Shared.Subst.Resolve tArg.Type) with
            | IRTInfer vid ->
                if (env.Shared.Subst.GetArityConstraint vid).IsNone then env.Shared.Subst.MarkIndexDefault vid
                None
            | IRTScalar (ETFloat32 | ETFloat64 | ETBool | ETComplex64 | ETComplex128 | ETString) as t ->
                Some (SubscriptNotIntegral (ppIRType t))
            // A label indexes an axis of its own type only (stood down above).
            | IRTIdxTagged (IRTScalar ETString, _) as t when ix.IxKind = IxKPlain -> Some (SubscriptNotIntegral (ppIRType t))
            // A tuple is a SparseIdx key (keyed, stood down above) or a
            // CompoundIdx's refused spelling (CompoundTupleForm); into a
            // positional slot it reached g++ as a std::tuple subscript
            // (BL9002) and the interpreter read cell 0.
            | IRTTuple _ when ix.IxKind = IxKPlain -> Some (SubscriptTupleForm (ppIndexType ix))
            // A RANGE subscript (`A(1..3)`, `A(range<I>)`) reads like a slice,
            // and slicing is not built yet: it type-checked and died in
            // emission (BL7001 "no rule for IRRange in expression position").
            | ArrayElem at when at.IsVirtual -> Some (SubscriptIsRange (ppIndexType ix))
            | _ -> None
        match classErr with
        | Some e -> Some e
        // A compiler-synthesized buffer's own walk is the desugarer's to keep
        // in range (a `let rec` prefix read past the prefix is CLAMPED and
        // zeroed there), so the literal rule stands down on it.
        | None when synthetic -> None
        | None ->
            match subscriptLiteralValue tArg with
            | Some v when v < 0L && isDenseAxisKind ix.IxKind
                          && not (ix.IxKind = IxKPlain && (match ix.Tag with Some t -> isKindSentinelTag t | None -> false)) ->
                Some (SubscriptOutOfRange (v, None, ppIndexType ix))
            | Some v ->
                (match subscriptStaticExtent env ix |> Option.orElse (compactCoordExtent ix) with
                 | Some ext when v >= ext -> Some (SubscriptOutOfRange (v, Some ext, ppIndexType ix))
                 | _ -> None)
            | None -> None

/// THE CHECKED CONVERSION of a plain integer into a named index type I with
/// static extent n (formalism 3.10): the value is bound once and guarded
/// `0 <= v < n` at run time (BL8006), yielding a `Nat<I>`. An ordinary typed
/// block around an ordinary constraint check, so both backends (and every
/// IR pass) already know it. Shared by the cast `(e : I)` and the call
/// judgment's integer-into-index-parameter coercion.
let internal checkedIndexConversion (env: TypeEnv) (tE: TypedExpr) (annoTy: IRType)
                                    (tag: string) (n: int64) (span: Span) : TypedExpr =
    // (a coordinate of a front's interior is inside the domain by the interval
    // proof: the block keeps its shape, so every pass knows it, and its check is
    // the literal true, so the cell loop has no branch)
    let proved = match tE.Kind with TExprVar (v, _, _) -> v.StartsWith frontInteriorPrefix | _ -> false
    let ckName = $"{indexCastBindingPrefix}{env.Shared.Builder.FreshId()}"
    let ckId = env.Shared.Builder.FreshId()
    let intTy = IRTScalar ETInt64
    let boolTy = IRTScalar ETBool
    let mk k ty = mkTypedSpan k ty span
    let ckVar = mk (TExprVar (ckName, ckId, None)) tE.Type
    let cond =
        if proved then mk (TExprLit (LitBool true)) boolTy
        else
        mk (TExprBinOp (Elementwise, OpAnd,
                        mk (TExprBinOp (Elementwise, OpLe, mk (TExprLit (LitInt 0L)) intTy, ckVar)) boolTy,
                        mk (TExprBinOp (Elementwise, OpLt, ckVar, mk (TExprLit (LitInt n)) intTy)) boolTy)) boolTy
    let msg = $"index cast out of range: the value is outside {tag} (0 .. {n - 1L})"
    let tb : TypedBinding = {
        Name = ckName; VarId = ckId; Type = tE.Type
        Identity = None; IsMutable = false; IsLetMut = false; Ascribed = false; Value = tE
        SubBindings = []; Destructure = DSPositional; PostChecks = []; ErasedType = None }
    mk (TExprBlock ([ TStmtLet tb; TStmtExpr (mk (TExprConstraintCheck (cond, "BL8006", msg)) IRTUnit) ],
                    Some (mk (TExprVar (ckName, ckId, None)) annoTy)))
       annoTy

/// Arithmetic on an index value is a POSITION -- a plain integer, whatever
/// type the node took from an open operand (formalism 3.10, "Positions and
/// casts") -- so an index cast of one is the integer conversion, never the
/// foreign-tag refusal.
let internal isIndexPositionExpr (t: TypedExpr) : bool =
    match t.Kind with
    | TExprBinOp (_, (OpAdd | OpSub | OpMul | OpDiv | OpMod), _, _)
    | TExprUnaryOp (OpNeg, _) -> true
    | _ -> false

/// The named integer index type a parameter type demands, with its static
/// extent: `Nat<I>` / `I` where I is a registered plain dense index type.
let internal namedIndexParam (env: TypeEnv) (t: IRType) : (string * int64 option) option =
    match IR.stripUnits (env.Shared.Subst.Resolve t) with
    | IRTIdxTagged (IRTScalar (ETInt32 | ETInt64), IRefNamed tag) ->
        (match Map.tryFind tag env.TypeDefs with
         | Some (TDIIndexType (_, idx, _)) when idx.IxKind = IxKPlain && idx.Symmetry = SymNone ->
             Some (tag, Blade.IRPrint.tryEvalIntIR idx.Extent)
         | Some (TDIEnumIdx _) -> None
         | _ -> Some (tag, None))
    | _ -> None

/// A plain integer ARGUMENT meeting an index PARAMETER `Nat<I>` (the call
/// judgment allows untagged into tagged -- a literal `at(2)` is the common
/// case) passes through the same two doors as the cast `(e : I)`: a literal
/// is range-checked at compile time, a computed integer becomes the checked
/// conversion. Without it the parameter's index type promised a bound
/// nothing established.
/// A plain integer KEY entering an integer EnumIdx `R` (D2): looked up among
/// R's keys at run time, `{ let __ek = k; check(__ek == k0 || ..., BL8006);
/// if __ek == k0 then 0 else ... }`, typed `R` -- the position representing it.
let internal enumKeyToPosition (env: TypeEnv) (tag: string) (keys: int64 list) (a: TypedExpr) : TypedExpr =
    let span = a.Span
    let mk k ty = mkTypedSpan k ty span
    let intTy = IRTScalar ETInt64
    let boolTy = IRTScalar ETBool
    let vid = env.Shared.Builder.FreshId()
    let name = $"__ek{vid}"
    let v = mk (TExprVar (name, vid, None)) intTy
    let lit (n: int64) = mk (TExprLit (LitInt n)) intTy
    let eq (k: int64) = mk (TExprBinOp (Elementwise, OpEq, v, lit k)) boolTy
    let cond = keys |> List.map eq |> List.reduce (fun l r -> mk (TExprBinOp (Elementwise, OpOr, l, r)) boolTy)
    let check = TStmtExpr (mk (TExprConstraintCheck (cond, "BL8006", $"index out of bounds: a key that is not a key of {tag}")) IRTUnit)
    let ordinal =
        keys |> List.mapi (fun i k -> (int64 i, k)) |> List.rev
        |> List.fold (fun (acc: TypedExpr option) (i, k) ->
            match acc with
            | None -> Some (lit i)
            | Some rest -> Some (mk (TExprIf (eq k, lit i, rest)) intTy)) None
        |> Option.get
    let tb : TypedBinding = {
        Name = name; VarId = vid; Type = intTy
        Identity = None; IsMutable = false; IsLetMut = false; Ascribed = false; Value = a
        SubBindings = []; Destructure = DSPositional; PostChecks = []; ErasedType = None }
    mk (TExprBlock ([ TStmtLet tb; check ], Some ordinal)) (IRTIdxTagged (intTy, IRefNamed tag))

let internal coerceIndexArgs (env: TypeEnv) (paramTys: IRType list) (tArgs: TypedExpr list) : TypeResult<TypedExpr list> =
    let n = min paramTys.Length tArgs.Length
    tArgs
    |> List.mapi (fun i a ->
        if i >= n then Ok a
        else
            // An integer EnumIdx PARAMETER (`r: Nat<R>`): a plain integer
            // argument is a KEY -- a literal must be one of R's keys and is
            // retagged `R` (zonk represents it as its position); a computed
            // one is looked up at run time.
            let enumParam =
                match IR.stripUnits (env.Shared.Subst.Resolve (paramTys[i])) with
                | IntTaggedIndex tag ->
                    intEnumKeysOfTag env tag |> Option.map (fun ks -> (tag, ks))
                | _ -> None
            // (A `Nat<_>` value is such an integer: it names no type to be of.)
            match enumParam, IR.stripUnits (env.Shared.Subst.Resolve a.Type) with
            | Some (tag, keys), (IRTScalar (ETInt64 | ETInt32 | ETNat32 | ETNat64) | IRTIdxTagged (IRTScalar (ETInt64 | ETInt32 | ETNat32 | ETNat64), IRefAny))
                    when not (isSynthesizedIndex env a) ->
                (match subscriptLiteralValue a with
                 | Some k when List.contains k keys ->
                     Ok { a with Kind = TExprLit (LitInt k); Type = IRTIdxTagged (IRTScalar ETInt64, IRefNamed tag) }
                 | Some k -> Error (EnumIdxUnknownKey (tag, k, keys |> List.map string))
                 | None -> Ok (enumKeyToPosition env tag keys a))
            | Some _, _ -> Ok a
            // `Nat<_>`, an integer read as an index value is, handed an unsigned integer
            | None, IRTScalar (ETNat32 | ETNat64)
                    when (match IR.stripUnits (env.Shared.Subst.Resolve (paramTys[i])) with
                          | IRTIdxTagged (IRTScalar ETInt64, IRefAny) -> true
                          | _ -> false) ->
                Ok (mkTypedSpan (TExprUnaryOp (OpCast "Int64", a)) (IRTScalar ETInt64) a.Span)
            | None, _ ->
            match namedIndexParam env (paramTys[i]) with
            | None -> Ok a
            | Some (tag, ext) ->
                match subscriptLiteralValue a, ext with
                | Some v, _ when v < 0L -> Error (SubscriptOutOfRange (v, None, tag))
                | Some v, Some e when v >= e -> Error (SubscriptOutOfRange (v, Some e, tag))
                | Some _, _ -> Ok a
                | None, Some e ->
                    (match IR.stripUnits (env.Shared.Subst.Resolve a.Type) with
                     | IRTScalar (ETInt32 | ETInt64 | ETNat32 | ETNat64)
                     | IRTIdxTagged (IRTScalar (ETInt32 | ETInt64), IRefAny) when not (isSynthesizedIndex env a) ->
                         Ok (checkedIndexConversion env a (env.Shared.Subst.Resolve (paramTys[i])) tag e a.Span)
                     | _ -> Ok a)
                | None, None -> Ok a)
    |> sequenceResults

/// The coordinates of a key into a compound or sparse slot, each with the record
/// of the axis it belongs to (IR.coordinateRecords): the members of a written
/// tuple, the projections of a tuple value, or a one-coordinate key itself. A hole
/// and a bare position are not paired: a hole names no key, and a literal position's
/// membership is the lookup's to check. A literal cast to an index type,
/// `(2 : Position)`, says whose it is, and is; so is a literal over an `EnumIdx`,
/// which is one of its values or no key at all (gap G1007).
let internal keyedCoordinatePairs (env: TypeEnv) (h: IRIndexType) (key: TypedExpr) : (TypedExpr * IRIndexType) list =
    let records = coordinateRecords h
    let coords =
        match key.Kind, IR.stripUnits key.Type with
        | TExprTuple xs, _ -> xs
        | _ when records.Length = 1 -> [ key ]
        | _, IRTTuple ts ->
            ts |> List.mapi (fun i t ->
                mkTypedSpan (TExprTupleIndex (key, mkTypedSpan (TExprLit (LitInt (int64 i))) (IRTScalar ETInt64) key.Span)) t key.Span)
        | _ -> []
    if coords.Length > records.Length then [] else
    List.zip coords (List.truncate coords.Length records)
    |> List.filter (fun (x, ix) ->
        let isTagged = match IR.stripUnits x.Type with IRTIdxTagged (_, IRefNamed _) -> true | _ -> false
        not x.Kind.IsTExprWildcard && ((subscriptLiteralValue x).IsNone || isTagged || slotIsEnumIdx env ix))

/// A KEY OF UNTAGGED INTEGERS WHOSE COORDINATES COULD BE SWAPPED UNSEEN (gap G1003, the
/// owner's word): two or more computed coordinates that name no axis, for at least two
/// different named axes. The table checks that the key is one of its own, and the
/// swapped key may be. One warning for the key, in every spelling. Nothing is said of a
/// single such coordinate, of several for one axis, which tags would not tell apart
/// either, of a literal, or of an integer that is a label (an integer EnumIdx).
let internal swappableKeyWarning (env: TypeEnv) (h: IRIndexType) (key: TypedExpr) : (Span * string) option =
    let untagged =
        keyedCoordinatePairs env h key |> List.choose (fun (x, ix) ->
            match ix.Tag, env.Shared.Subst.Resolve x.Type with
            | Some axis, (IRTScalar (ETInt32 | ETInt64) | IRTIdxTagged (_, IRefAny))
                when not (axis.StartsWith "__") && not (slotIsEnumIdx env ix) && not (isSynthesizedIndex env x) -> Some axis
            | _ -> None)
    if (List.distinct untagged).Length < 2 then None else
    let axes = String.concat ", " untagged
    let spelled =
        untagged |> List.mapi (fun i axis -> $"({char (int 'a' + i % 26)} : {axis})") |> String.concat ", "
    Some (key.Span,
          $"the coordinates of this key are untagged integers for ({axes}), in that order: a key with two of them swapped cannot be told apart from the right one, and may read another cell. "
          + $"Tag them, `({spelled})`, and a swapped key is refused.")

/// The compound or sparse slot a read starts with, and its key as one tuple: a
/// compound's flat coordinates `B(i, j)` are packed.
let internal keyOf (arrTy: IRArrayType) (args: TypedExpr list) : (IRIndexType * TypedExpr) option =
    match arrTy.IndexTypes, args with
    | h :: _, a0 :: _ when h.IxKind = IxKSparse || (h.IxKind = IxKCompound && a0.Kind.IsTExprTuple) -> Some (h, a0)
    | h :: _, a0 :: _ when h.IxKind = IxKCompound ->
        Some (h, { a0 with Kind = TExprTuple (List.truncate (max 1 h.Rank) args) })
    | _ -> None

/// Pair each subscript with the index slot it addresses, for the subscript
/// judgment. One slot per argument, except: a COMPOUND head consumes k flat
/// coordinates, or the tuple they were already PACKED into (the typed node
/// dispatch builds), and a SPARSE head one tuple -- each coordinate meets its own
/// axis (keyedCoordinatePairs); and a rank-k COMPACT group (SymIdx / AntisymIdx /
/// HermitianIdx) read with its k flat coordinates pairs each coordinate with the
/// group.
let internal subscriptSlotPairs (env: TypeEnv) (arrTy: IRArrayType) (args: TypedExpr list) : (TypedExpr * IRIndexType) list =
    let zipTrunc (xs: TypedExpr list) (ys: IRIndexType list) =
        let n = min xs.Length ys.Length
        List.zip (List.truncate n xs) (List.truncate n ys)
    match keyOf arrTy args, arrTy.IndexTypes |> List.map IR.coordinateSlot with
    | Some (h, key), _ :: rest ->
        let taken = if h.IxKind = IxKCompound && not args.Head.Kind.IsTExprTuple then min args.Length (max 1 h.Rank) else 1
        keyedCoordinatePairs env h key @ zipTrunc (List.skip taken args) rest
    | _, ixs ->
        let isCompact (ix: IRIndexType) =
            ix.Rank >= 2
            && (match ix.Symmetry with
                | SymSymmetric | SymAntisymmetric | SymHermitian -> true
                | SymNone | SymWreath -> false)
        // More subscripts than records: they are coordinates, a compact group
        // taking k of them -- for a full read and for a read that stops at a
        // record boundary inside the coordinate count alike.
        let flatCompact = args.Length > ixs.Length
        // A PER-DIMENSION read of a product-framed compact group (the typed
        // tree keeps that spelling until zonk folds it): each coordinate
        // pairs with ITS factor, k copies of the d factors per group.
        let perDim =
            args.Length > flatSubscriptArity ixs && args.Length = perDimSubscriptArity ixs
        let slots =
            ixs |> List.collect (fun ix ->
                match (if perDim then productFrameFactorsOf ix else None) with
                | Some factors -> List.replicate ix.Rank factors |> List.concat
                | None ->
                    if flatCompact && isCompact ix then List.replicate ix.Rank ix
                    else [ ix ])
        zipTrunc args slots

/// A ragged (per-row extent) slot: a literal's inline lengths, a declared
/// RaggedIdx, or a DepIdx's inner axis.
let internal isRaggedSlot (ix: IRIndexType) : bool =
    ix.IxKind = IxKRaggedInline || ix.IxKind = IxKRagged || ix.IxKind = IxKDepInner

/// The row lengths of a ragged array whose VALUE is a literal the checker can
/// see: the literal itself, or an immutable `let` bound to one.
let rec internal raggedLiteralLens (env: TypeEnv) (t: TypedExpr) : int64 list option =
    match tryLiteralArrayElements t with
    | Some rows ->
        let lens = rows |> List.map (tryLiteralArrayElements >> Option.map (List.length >> int64))
        if lens |> List.forall Option.isSome then Some (lens |> List.map Option.get) else None
    | None ->
        match t.Kind with
        | TExprCompute inner -> raggedLiteralLens env inner
        | TExprVar (name, _, _) ->
            (match lookupVar name env with
             | Some vi when vi.Assign <> MutPassable -> vi.TypedValue |> Option.bind (raggedLiteralLens env)
             | _ -> None)
        | _ -> None

/// THE RAGGED INNER COORDINATE's literal rule (formalism 3.10, rule 3): the
/// outer coordinate of a ragged array was range-checked, its inner one never
/// was -- `u(0, 2)` on a length-1 row read row 1's cell. A negative literal
/// is refused on any ragged row; a literal against a row whose length the
/// checker can see (a literal, through an immutable `let`) is checked against
/// that length. A computed one is guarded at run time against the row's own
/// length (Zonk.guardSubscripts, BL8006).
let internal raggedInnerLiteralError (env: TypeEnv) (tArr: TypedExpr) (arrTy: IRArrayType) (tArgs: TypedExpr list) : TypeError option =
    let judge (baseArr: TypedExpr option) (outer: TypedExpr option) (inner: TypedExpr) =
        match subscriptLiteralValue inner with
        | Some j when j < 0L -> Some (SubscriptOutOfRange (j, None, "a ragged row"))
        | Some j ->
            (match outer |> Option.bind subscriptLiteralValue, baseArr |> Option.bind (raggedLiteralLens env) with
             | Some i, Some lens when i >= 0L && i < int64 lens.Length && j >= lens[int i] ->
                 Some (SubscriptOutOfRange (j, Some (lens[int i]), $"row {i} of the ragged array"))
             | _ -> None)
        | None -> None
    match arrTy.IndexTypes, tArgs with
    | [_; inner], [a0; a1] when isRaggedSlot inner -> judge (Some tArr) (Some a0) a1
    | [inner], [a1] when isRaggedSlot inner ->
        // The curried read `u(i)(j)`: the row is `u(i)`.
        (match tArr.Kind with
         | TExprApp (b, [a0]) | TExprIndex (b, [a0], _) -> judge (Some b) (Some a0) a1
         | _ -> judge None None a1)
    | _ -> None

let internal checkArrayIndexTags (env: TypeEnv) (tArr: TypedExpr) (arrTy: IRArrayType) (tArgs: TypedExpr list) : TypeResult<unit> =
    match raggedInnerLiteralError env tArr arrTy tArgs with
    | Some e -> Error e
    | None ->
    let synthetic = isSynthesizedBuffer env tArr
    let tagMismatch =
        subscriptSlotPairs env arrTy tArgs
        |> List.tryPick (fun (tArg, idxType) ->
            // THE SUBSCRIPT JUDGMENT (formalism 3.10), class and literal rules
            // first; the nominal tag rule below is the third.
            match subscriptClassOrRangeError env synthetic idxType tArg with
            | Some err -> Some err
            | None ->
            // An integer LITERAL proved in range against a static extent needs
            // no advice: the compiler has just checked the very thing the
            // untagged-integer note warns about.
            // Likewise a literal coordinate of a compact group (SymIdx<2, X>),
            // range-checked per coordinate by the class/literal rule above.
            if (subscriptLiteralValue tArg).IsSome
               && ((subscriptStaticExtent env idxType).IsSome || (compactCoordExtent idxType).IsSome) then None else
            match idxType.Tag with
            | Some tagName when not (tagName.StartsWith("__")) ->
                // A POSITION (arithmetic on an index value, `a((k * na) / 4)`
                // with `k` fed by range<Half>) keeps its operand's tag here:
                // into a slot of ANOTHER named index type it is the nominal
                // mismatch, refused like the bare index (formalism 3.10) --
                // the conversion is the caller's to spell, `((k * na) / 4 : Src)`.
                // (One carrying the slot's own tag is guarded, no advice.)
                match env.Shared.Subst.Resolve tArg.Type with
                | IRTIdxTagged (_, IRefNamed argName)
                    when argName = tagName -> None
                | IRTIdxTagged (_, IRefNamed argName) ->
                    Some (IndexTagMismatchNamed (tagName, argName))
                | IRTIdxTagged (_, IRefAnon _) ->
                    Some (IndexTagMismatchAnon tagName)
                // A `Base<_>` parameter declined to constrain the tag, so it
                // carries no more guarantee than an untagged int -- warn with
                // the same text rather than erroring, keeping the wildcard
                // usable as the documented escape hatch for raveled indices.
                | IRTIdxTagged (_, IRefAny)
                | IRTScalar (ETInt32 | ETInt64 | ETNat32 | ETNat64) ->
                    // BL4003 (index type violation) -- the warning twin of this
                    // very site: the ERROR branch two cases up raises
                    // IndexTagMismatchNamed, which is already BL4003.
                    // An integer into an integer-valued EnumIdx slot is a KEY,
                    // looked up and checked at run time -- nothing to advise.
                    // Nor into a compound or sparse key: the lookup checks it.
                    if not synthetic && not (isSynthesizedIndex env tArg) && not (slotIsIntEnumIdx env idxType)
                       && not (isKeyCoordinate idxType) then
                        emitWarning env "BL4003" tArg.Span ($"Array indexed with untagged integer where slot expects tag '{tagName}'. Consider an explicit cast like `(expr : {tagName})` or iterate via `range<{tagName}>` to flow the tag automatically.")
                    None
                | _ -> None
            | _ -> None)
    match tagMismatch with
    | Some err -> Error err
    | None ->
        (match keyOf arrTy tArgs with
         | Some (h, key) when not synthetic ->
             swappableKeyWarning env h key |> Option.iter (fun (span, text) -> emitWarning env "BL4003" span text)
         | _ -> ())
        Ok ()

/// EnumIdx label subscript: a STRING LITERAL index into an axis whose index
/// type is a registered EnumIdx folds to its ordinal HERE, so lowering,
/// codegen, and the interpreter all see a plain constant subscript -- the
/// CSV headered-column access idiom `obs.vars.data[i, "temp"]`. The folded
/// literal is retyped IRTIdxTagged so the nominal tag check accepts it.
/// Restricted to STRING literals: int-valued EnumIdx keys are stored raw
/// (foreign-key semantics, sql-foreign-keys corpus) and not position-folded.
/// An unknown label is a type error naming the available labels; runtime
/// (non-literal) label subscripts stay unsupported. Each argument meets the slot
/// it addresses (Zonk.subscriptSlots): a compact group takes k of them, so every
/// coordinate of `S(2, 2)` is a label and a later slot meets its own (gap G752).
/// The coordinates of a compound or sparse head are over the axes of its mask or
/// the components of its key type (IR.coordinateRecords): those over an EnumIdx
/// take labels too, inside a key's tuple as well (gaps G753, G754).
let internal foldEnumIdxLabels (env: TypeEnv) (arrTy: IRArrayType) (tArgs: TypedExpr list) : TypeResult<TypedExpr list> =
    let rec fold (a: TypedExpr, slot: IRIndexType option) =
        match slot with
        | None -> Ok a
        | Some ix ->
            match a.Kind, ix.Tag with
            // A key's members, each a label of its own axis (gaps G753, G754).
            | TExprTuple es, _ when isKeyedRecord ix ->
                let records = coordinateRecords ix
                es |> List.mapi (fun i e -> fold (e, List.tryItem i records))
                |> sequenceResults
                |> Result.map (fun es -> { a with Kind = TExprTuple es; Type = IRTTuple (es |> List.map (_.Type)) })
            | TExprLit (LitString s), Some tagName ->
                (match Map.tryFind tagName env.TypeDefs with
                 | Some (TDIEnumIdx (_, _, values, _)) ->
                     (match values |> List.tryFindIndex ((=) (EVString s)) with
                      | Some ord ->
                          Ok { a with
                                Kind = TExprLit (LitInt (int64 ord))
                                Type = IRTIdxTagged (IRTScalar ETInt64, IRefNamed tagName) }
                      | None ->
                          let avail = values |> List.map (function EVString v -> v | EVInt n -> string n)
                          Error (EnumIdxUnknownLabel (tagName, s, avail)))
                 | _ -> Ok a)
            // AN INTEGER KEY (the D2 ruling): a subscript into an integer-
            // valued EnumIdx slot is a KEY, read at that key's position, like
            // a string label. A literal key folds to its ordinal here (an
            // unknown one is BL4003); a computed key is looked up at run time
            // (Zonk.enumKeyOrdinal, BL8006 for a key that is none of the
            // type's). It used to be emitted raw as a position: `w(200)` read
            // `w[200]`, past the end, with no check.
            | (TExprLit (LitInt _) | TNegIntLit _), Some tagName ->
                (match intEnumKeysOfTag env tagName, subscriptLiteralValue a with
                 | Some keys, Some k ->
                     // The KEY stays the literal, typed `R`; zonk represents
                     // it as its position (Zonk.intEnumEdges), as it does
                     // every literal of the type.
                     if List.contains k keys then
                         Ok { a with
                                Kind = TExprLit (LitInt k)
                                Type = IRTIdxTagged (IRTScalar ETInt64, IRefNamed tagName) }
                     else
                         Error (EnumIdxUnknownKey (tagName, k, keys |> List.map string))
                 | _ -> Ok a)
            | _ -> Ok a
    List.zip tArgs (Blade.Zonk.subscriptSlots arrTy tArgs)
    |> List.map fold
    |> sequenceResults

/// Index-arity validation for a CompoundIdx slot (formalism 4.5): when the
/// NEXT slot is a compound of Rank k, the coordinate filling it must be a
/// single k-tuple `B((c0, ..., c_{k-1}))` (the canonical poly-index form,
/// 5.4) -- NOT the flat currying form `B(c0, c1)`, since currying one
/// coordinate at a time would make partial forms like `B(c0)(_)(c2)`
/// ambiguous with wildcards. Fires only when the head slot is compound;
/// validates the FIRST arg against it and lets remaining args flow to
/// trailing regular slots (`B((i,j), t)` is allowed). Rank-1 compound
/// (k=1) also accepts a bare scalar `B(i)` (the parser collapses a 1-tuple
/// to a bare expr); k >= 2 requires the tuple form.
///
/// Keyed on the head slot's IxKind:
///   COMPOUND -- FLAT positional subscripts like SymIdx: B(c0,...,c(k-1),t).
///       Full-arity only; tuple/wildcard/partial forms are rejected (moved
///       to SparseIdx). Also owns flat-count accounting (under/over-supply).
///   SPARSE -- one TUPLE per sparse axis (3.5 currying): S((a,b)), S((a,_)),
///       short prefix tuples; wildcards mark free axes.
let internal validateTabulatedIndex (env: TypeEnv) (arrTy: IRArrayType) (tArgs: TypedExpr list) : TypeResult<unit> =
    match arrTy.IndexTypes with
    | headSlot :: trailingSlots when headSlot.IxKind = IxKCompound ->
        let k = headSlot.Rank
        (match tArgs with
         | [] -> Ok ()  // bare array value; nothing to check
         | args ->
             let isWild (e: TypedExpr) = e.Kind.IsTExprWildcard
             let firstIsTuple =
                 args.Head.Kind.IsTExprTuple
                 || (env.Shared.Subst.Resolve args.Head.Type).IsIRTTuple
             if firstIsTuple then Error (CompoundTupleForm k)
             elif args |> List.exists isWild then Error (CompoundTupleForm k)
             elif args.Length < k then Error (CompoundUnderSupplied (k, args.Length))
             elif args.Length > k + trailingSlots.Length then Error (CompoundOverSupplied (k, args.Length))
             else Ok ())
    | headSlot :: _ when headSlot.IxKind = IxKSparse ->
        let k = headSlot.Rank
        match tArgs with
        | [] -> Ok ()  // no args consumed here (e.g. bare array value); nothing to check
        | firstArg :: _ ->
            // Wildcard sparse indexing: a FULL-arity tuple with `_` marking
            // FREE axes (3.5 currying: S((a,_)), S((_,b)), S((a,_,_)), ...).
            // Residual rank = wildcard count (1 free -> dense Idx gather;
            // >=2 -> residual SparseIdx). Multiple wildcards are ALLOWED
            // here, unlike function partial application (6.2.3, single `_`
            // only): S((a,_,_)) is the only way to pin a single leading
            // coordinate of a rank-3 sparse, since `(a)` collapses to a
            // bare scalar in the parser.
            let wildcardPositions =
                match firstArg.Kind with
                | TExprTuple elems ->
                    elems |> List.mapi (fun i e -> (i, e))
                          |> List.choose (fun (i, e) -> match e.Kind with TExprWildcard -> Some i | _ -> None)
                | _ -> []
            match firstArg.Kind, wildcardPositions with
            | TExprWildcard, _ ->
                // Bare `S(_)` (the parser collapses a 1-tuple `(_)` to the bare
                // hole). It pins nothing: on a rank-1 head the "residual"
                // would be the whole array, and on rank >= 2 it is not even a
                // tuple. Reject rather than let the hole flow as a coordinate.
                Error (SparseBareWildcard k)
            | _, (_ :: _) ->
                let tupleLen =
                    match firstArg.Kind with
                    | TExprTuple es -> es.Length
                    | _ -> 0
                if tupleLen <> k then
                    Error (SparseWildcardArity (k, tupleLen))
                elif wildcardPositions.Length = k then
                    Error (SparseAllFree k)
                else Ok ()
            | _, [] ->
              (match env.Shared.Subst.Resolve firstArg.Type with
               | IRTTuple tys when tys.Length >= 1 && tys.Length <= k -> Ok ()
                // 1 <= j <= k: full (j = k) or partial (j < k, leading-prefix)
                // index. The residual type is computed by tabulatedResidualType;
                // codegen reconstitutes it as a gather.
               | IRTTuple tys ->
                   Error (SparseOverSupplied (k, tys.Length))
               | _ when k = 1 -> Ok ()  // rank-1 head: bare scalar index is fine
               | _ ->
                   // k >= 2 but the first arg is not a tuple. This is the flat
                   // currying form S(c0, c1, ...) or a single scalar -- reject and
                   // point at the canonical tuple form.
                   Error (SparseNeedsTuple k))
    | _ -> Ok ()

/// The residual index-type fragment (formalism 4.5 currying table) that
/// REPLACES a rank-k compound slot after pinning j of its coordinates.
/// Pinned axes are the leading prefix (short tuple) or non-`_` positions
/// (full-arity wildcard tuple) -- shape depends only on the count, not
/// position. Pinned POSITIONS live in the index tuple itself (unit-literal
/// sentinels at free axes); codegen reads them to pick window vs gather.
///
///   j = k       -> []            (compound fully consumed; trailing dims follow)
///   k - j = 1   -> [dense Idx]   (contiguous window of present cells)
///   k - j >= 2  -> [CompoundIdx] (residual masked product over k-j axes)
///
/// `free` are the positions left free. Both residual cases carry
/// Extent = IRCompoundProject(parentIR, j, the free axes);
/// placementOf reads the residual RANK to pick dense vs tabulated.
let internal tabulatedResidualType (headSlot: IRIndexType) (parentIR: IRExpr) (free: int list) (fresh: unit -> IRId) : IRIndexType list =
    let k = headSlot.Rank
    let j = k - free.Length
    let axes = coordinateTags headSlot
    let freeAxes = free |> List.map (fun p -> List.tryItem p axes |> Option.flatten)
    let residualRank = k - j
    if residualRank <= 0 then
        []  // j = k: fully consumed
    elif residualRank = 1 then
        // Dense residual Idx: for a compound head, a contiguous [lo,hi)
        // window (prefix) or gather (scattered); for sparse, always a
        // gathered dense copy in key order.
        [ { Id = fresh (); Rank = 1
            Extent = IRCompoundProject (parentIR, j, freeAxes)
            Symmetry = SymNone; Tag = None; IxKind = IxKPlain
            Kind = SDimension; Dependencies = [] } ]
    else
        // Residual keeps the PARENT's kind (partial compound stays compound,
        // partial sparse stays sparse), so it's further indexable/partial-
        // indexable just like a top-level one.
        let tag, kind =
            match headSlot.IxKind with
            | IxKSparse -> Some "__sparseidx", IxKSparse
            | _ -> Some "__compoundidx", IxKCompound
        [ { Id = fresh (); Rank = residualRank
            Extent = IRCompoundProject (parentIR, j, freeAxes)
            Symmetry = SymNone; Tag = tag; IxKind = kind
            Kind = SDimension; Dependencies = [] } ]

/// Rank as CODEGEN will see it -- the `k` in `Array<elem, k>`, 0 for a
/// scalar -- when the type is concrete enough to know. `None` means
/// "unknown, stand down" (inference vars, poly packs, funcs, structs,
/// tuples, loops, dists); callers compare two `Some` ranks only, so an
/// unresolved type never manufactures a mismatch.
///
/// SINGLE SOURCE OF TRUTH for the direct-application rank check: the eager
/// check in `dispatchAppOrIndex`'s FuncElem arm and the post-unification
/// sweep `collectAppRankErrors` both call this, since the first cannot see
/// through an open variable and the two must agree on what a rank is.
let concreteRankOf (subst: Subst) (ty: IRType) : int option =
    let rec go t =
        match subst.Resolve t with
        | ArrayElem a -> Some (a.IndexTypes |> List.sumBy (fun i -> max 1 i.Rank))
        | IRTScalar _ -> Some 0
        | IRTUnitAnnotated (inner, _) -> go inner
        | IRTIdxTagged (inner, _) -> go inner
        | _ -> None
    go ty

/// Pair each argument with the parameter it binds, 1:1 and positional,
/// truncated to the shorter list: (0-based parameter position, param type,
/// arg type).
///
/// Stays 1:1, and that is the design: a tuple parameter takes ONE tuple
/// argument at a direct call (the regroup is retired, retiredRegroupRefusal),
/// so each per-pair check here compares one parameter against one value.
let appArgPairs (paramTys: IRType list) (argTys: IRType list)
                : (int * IRType * IRType) list =
    let n = min paramTys.Length argTys.Length
    List.zip (List.truncate n paramTys) (List.truncate n argTys)
    |> List.mapi (fun i (pTy, aTy) -> (i, pTy, aTy))

/// THE DIRECT-CALL REGROUP, RETIRED (owner ruling 2026-12-20, ledger G543):
/// a tuple parameter (declared `Tuple<k>` or `(T1, .., Tk)`; both lower to
/// `IRTTuple`) takes ONE tuple argument at a direct call, as it does at the
/// `<@>` seam -- `f((1.0, 2.0))` or `f(t)`, never `f(1.0, 2.0)`. Plain
/// arguments used to be gathered into it (Design C, 2026-08-08), and a lone
/// tuple argument used to be spliced over several tuple parameters; both are
/// gone, and a direct call never splices. This judges the call whose argument
/// list only the old regroup could have read -- the width schema of the
/// parameters is satisfied by gathering consecutive plain arguments -- and
/// refuses it, naming the grouping to write. Any other mismatch (a wrong
/// count, a wrong type) is left to the judgments that already report it.
let retiredRegroupRefusal (env: TypeEnv) (calleeName: string) (paramTys: IRType list) (tArgs: TypedExpr list)
                          : TypeError option =
    let subst = env.Shared.Subst
    let widthOf (t: IRType) =
        match subst.Resolve t with
        | IRTTuple ts when ts.Length >= 2 -> ts.Length
        | _ -> 1
    let widths = paramTys |> List.map widthOf
    let isTupleArg (a: TypedExpr) =
        match subst.Resolve a.Type with
        | IRTTuple ts -> ts.Length >= 2
        | _ -> false
    // Would the retired greedy regroup have read this argument list? A tuple
    // parameter facing a tuple argument of its width took it whole; otherwise
    // it gathered `w` consecutive arguments.
    let rec readsAsRegroup (ws: int list) (args: TypedExpr list) (gathered: bool) =
        match ws, args with
        | [], [] -> gathered
        | [], _ -> false
        | 1 :: wt, _ :: at -> readsAsRegroup wt at gathered
        | w :: wt, a :: at when (match subst.Resolve a.Type with IRTTuple ts -> ts.Length = w | _ -> false) ->
            readsAsRegroup wt at gathered
        | w :: wt, _ when args.Length >= w && not (args |> List.truncate w |> List.exists isTupleArg) ->
            readsAsRegroup wt (args |> List.skip w) true
        | _ -> false
    if List.sum widths = paramTys.Length || tArgs.Length = paramTys.Length then None
    elif not (readsAsRegroup widths tArgs false) then None
    else
        let mutable n = 0
        let next () = n <- n + 1; $"x{n}"
        let grouping =
            widths
            |> List.map (fun w ->
                if w = 1 then next ()
                else "(" + String.concat ", " (List.init w (fun _ -> next ())) + ")")
            |> String.concat ", "
        Some (KernelPackArity
                ($"this call passes {tArgs.Length} plain arguments, but '{calleeName}' declares a tuple parameter, which takes ONE tuple argument; plain arguments are never gathered into a tuple parameter. Write the grouping: `{calleeName}({grouping})`."))
/// The rank comparison itself, over a parameter list and an argument list:
/// the first position whose two ranks are both known and disagree, as
/// (0-based position, param rank, arg rank, param type, arg type).
///
/// Two arms stand down entirely rather than compete with a better
/// diagnostic:
///   * A `Poly<T^r>` pack param makes the arrow variadic -- positional
///     pairing is meaningless there (monomorphization owns the call).
///   * UNDER-application. Fewer args than params is an arity error, and the
///     arity message names the real defect; a rank complaint about the args
///     that ARE present would bury it. (OVER-application still checks the
///     prefix this arrow consumes -- the surplus re-dispatches against the
///     result type and gets its own pass.)
let firstArgRankClash (subst: Subst) (paramTys: IRType list) (argTys: IRType list)
                      : (int * int * int * IRType * IRType) option =
    let isVariadic =
        paramTys |> List.exists (fun t -> (subst.Resolve t).IsIRTPoly)
    if isVariadic || argTys.Length < paramTys.Length then None
    else
        appArgPairs paramTys argTys
        |> List.tryPick (fun (i, pTy, aTy) ->
            match concreteRankOf subst pTy, concreteRankOf subst aTy with
            | Some pr, Some ar when pr <> ar -> Some (i, pr, ar, pTy, aTy)
            | _ -> None)

/// The ABSTRACT-PARAMETER conflict: two argument positions that teach the
/// SAME open signature type variable two incompatible types.
///
/// `function add0(a: T^0, b: T^0)` declares ONE variable in two positions, so
/// `add0(A, s)` asks `T` to be both `Array<Float64 like Idx<3>>` and
/// `Float64`. Nothing refused it. The DECLARATION's `T` is never bound by a
/// call (the call judgment unifies an instantiated COPY -- see
/// `instantiateOpenVars`), so on the declaration `T` stays an open `IRTInfer`
/// and a rank check stands down on it: `concreteRankOf` DECLINES an open
/// variable. The eager seam's judgment also refuses these (its copy of `T`
/// is taught by the first argument); this predicate keeps the wording and
/// is what the post-zonk sweep runs on arguments still open at the seam.
/// IR-phase
/// monomorphization then took the FIRST teaching and silently discarded the
/// rest (`IRMono.unifyParamWithArg`'s "inconsistent" arm, whose comment said
/// the IR validator would catch it -- it does not), emitting a specialization
/// whose parameters all wear the first argument's type against a call site
/// that hands it the others verbatim. g++ rejected it. That is a typecheck
/// ESCAPE: `blade check` clean, then a C++ error carrying no BL code at all.
///
/// This is the refusal that closes it, and it is deliberately the exact
/// MIRROR of what monomorphization would drop -- the same structural walk, so
/// "the specializer would lose this binding" and "the typechecker refuses"
/// are one predicate rather than two that can drift apart.
///
/// COMPATIBILITY is EXACT agreement of the element (formalism 2.4: arguments
/// sharing one type variable agree exactly; the caller converts). Neither
/// order converts: `add0(3, 2.5)` and `add0(2.5, 3)` are both refused at the
/// second argument -- a literal's type is its spelling, so the fix is
/// `Float64(3)` or `3.0`. (The latter used to be accepted because the
/// monomorph built from argument 1 WIDENS an int64 silently; the order of the
/// arguments decided whether a call typed.) Units and index tags are peeled:
/// they are judged by their own rules. Arrays agree in rank and element;
/// their extents and index structure are not part of the variable's identity
/// (functions/199). Anything not determined here (an argument still open, a
/// shape this walk does not model) stands down rather than guessing, the same
/// discipline as its neighbours.
///
/// Reported as (first teaching's position, conflicting position, first type,
/// conflicting type), all 0-based.
let firstAbstractVarConflict (subst: Subst) (paramTys: IRType list) (argTys: IRType list)
                             : (int * int * IRType * IRType) option =
    // Peel the wrappers that are transparent to a monomorph's C++ signature:
    // a unit annotation and an index tag are both erased by codegen, so
    // neither can make two teachings genuinely different shapes.
    let rec peel (t: IRType) =
        match subst.Resolve t with
        | IRTUnitAnnotated (inner, _) -> peel inner
        | IRTIdxTagged (inner, _) -> peel inner
        | r -> r
    let rec compatible (first: IRType) (later: IRType) : bool =
        let f = peel first
        let l = peel later
        if f = l then true
        else
            match f, l with
            | ArrayElem fa, ArrayElem la ->
                fa.IndexTypes.Length = la.IndexTypes.Length
                && compatible fa.ElemType la.ElemType
            // A rank disagreement is the g++-fatal one: an `Array<double, 1>`
            // parameter cannot be handed a `double`, in either direction.
            | ArrayElem _, _ | _, ArrayElem _ -> false
            | IRTScalar fe, IRTScalar le -> fe = le
            // Not determined here, or a shape this walk does not model.
            | _ -> true
    // Same two stand-downs as `firstArgRankClash`, for the same reasons: a
    // variadic `Poly<T^r>` pack makes positional pairing meaningless
    // (monomorphization owns those calls), and under-application is an arity
    // error whose own message must not be buried.
    let isVariadic = paramTys |> List.exists (fun t -> (subst.Resolve t).IsIRTPoly)
    if isVariadic || argTys.Length < paramTys.Length then None
    else
        // What each argument position teaches, in `unifyParamWithArg`'s walk
        // order -- but KEEPING every teaching instead of the first, because
        // the discarded ones ARE the defect.
        let teachings = System.Collections.Generic.List<int * int * IRType>()
        let rec learn (pos: int) (pTy: IRType) (aTy: IRType) =
            match subst.Resolve pTy, subst.Resolve aTy with
            | IRTInfer n, t -> teachings.Add((n, pos, t))
            | ArrayElem pa, ArrayElem aa -> learn pos pa.ElemType aa.ElemType
            | IRTTuple pts, IRTTuple ats when pts.Length = ats.Length ->
                List.zip pts ats |> List.iter (fun (p, a) -> learn pos p a)
            | IRTUnitAnnotated (pi, _), _ -> learn pos pi aTy
            | _, IRTUnitAnnotated (ai, _) -> learn pos pTy ai
            | IRTIdxTagged (pi, _), IRTIdxTagged (ai, _) -> learn pos pi ai
            | _ -> ()
        appArgPairs paramTys argTys |> List.iter (fun (i, pTy, aTy) -> learn i pTy aTy)
        let seen = System.Collections.Generic.Dictionary<int, int * IRType>()
        teachings
        |> Seq.tryPick (fun (varId, pos, ty) ->
            match subst.Resolve ty with
            // An argument whose own type is still open teaches nothing: it
            // cannot conflict, and pinning it here would be a guess.
            | IRTInfer _ -> None
            | resolved ->
                match seen.TryGetValue varId with
                | true, (firstPos, firstTy) ->
                    if compatible firstTy resolved then None
                    else Some (firstPos, pos, firstTy, resolved)
                | _ ->
                    seen[varId] <- (pos, resolved)
                    None)

/// The message for a `firstAbstractVarConflict` verdict. Lives beside the
/// predicate so the eager seam (`dispatchAppOrIndex`) and the post-zonk sweep
/// (`collectAppRankErrors`) cannot word the same refusal two ways. Routed
/// through `GenericVarErr` (BL3024), the channel the sibling caret-arity refusal
/// already uses -- this is the same family of judgement about what a `T^k`
/// annotation claims.
let abstractVarConflictMessage (subst: Subst) (callee: string)
                               (firstPos: int) (conflictPos: int)
                               (firstTy: IRType) (conflictTy: IRType) : string =
    let rankOf t = concreteRankOf subst t |> Option.defaultValue -1
    let r1 = rankOf firstTy
    let r2 = rankOf conflictTy
    let rec elemOf (t: IRType) =
        match IR.stripUnits (subst.Resolve t) with
        | IRTScalar et -> Some et
        | IRTIdxTagged (inner, _) -> elemOf inner
        | ArrayElem arr -> elemOf arr.ElemType
        | _ -> None
    let elemClash =
        match elemOf firstTy, elemOf conflictTy with
        | Some a, Some b when a <> b -> Some (a, b)
        | _ -> None
    let tail =
        if elemClash.IsSome && not (r1 >= 1 && r2 >= 1 && r1 <> r2) then
            let a, b = elemClash.Value
            let conv =
                match promoteElemType a b with
                | Some target when target = a || target = b ->
                    let src = if target = a then b else a
                    let tn = ppIRType (IRTScalar target)
                    $"convert the {ppIRType (IRTScalar src)} argument with the type in call position, "
                    + $"`{tn}(x)` (`{tn}(xs)` for an array, elementwise), or spell a literal as the type "
                    + "it means (`1.0`, not `1`)."
                | _ -> "convert one of them with the type in call position (`Float64(x)`)."
            "arguments that share a type variable must agree EXACTLY: no argument is converted "
            + "implicitly, in either order, and a literal's CLASS is its spelling (`1` is an integer, "
            + "`1.0` a float; a literal adapts only its width) -- " + conv
        elif r1 >= 1 && r2 >= 1 then
            "two arrays of different ranks share no iteration space, so nothing here can deduce the "
            + "output rank -- reshape one of them, or spell the iteration you want with "
            + "`method_for(...) <@> ...`."
        elif r1 >= 1 || r2 >= 1 then
            "a bare `T` takes its value whole, and a function held as one value (a name assigned again, a "
            + "tuple's member) has one type for both parameters; a `T^k` parameter with k >= 1 is an ARRAY by "
            + "declaration, so a scalar in that position is the wrong shape. Pass an array of the "
            + "declared rank, drop the caret where the value is an element, give that parameter its "
            + "own concrete type (`b: Float64`), or call the `function` by its name."
        else
            "the specialization is built from the FIRST argument's type, so a later argument that would "
            + "have to NARROW into it is refused -- widen the earlier argument, or cast at the call site."
    // (`function td(x, y) = x * y` spells no variable: the product is what makes the two one, G949)
    $"arguments {firstPos + 1} and {conflictPos + 1} of {callee} disagree about one type: the two parameters "
    + $"have ONE type variable (the signature spells it in both positions, or the body computes with the two "
    + $"together), and argument {firstPos + 1} makes it {(ppIRType (subst.Resolve firstTy))} while argument {conflictPos + 1} "
    + $"makes it {(ppIRType (subst.Resolve conflictTy))}. " + tail

/// The unit a type carries, an array's being its element's; unitOpen included.
let internal carriedUnits (env: TypeEnv) (t: IRType) : UnitSig option =
    let ofElem (t: IRType) =
        match env.Shared.Subst.Resolve t with
        | IRTUnitAnnotated (_, u) -> Some u
        | _ -> None
    match env.Shared.Subst.Resolve t with
    | ArrayElem at -> ofElem at.ElemType
    | r -> ofElem r

/// The synthetic base dimension standing for parameter `i`'s unit while
/// `recordUnitScheme` walks a generic body. `Unit` declarations are ordinary
/// identifiers and a `UnitSig`'s dims are keyed by plain strings, so a name no
/// surface syntax can produce is a free variable of the unit algebra: whatever
/// exponent it carries OUT of the body is the exponent the body applies to that
/// argument.
let unitProbeBase (i: int) : string = $"__unit_probe_{i}"

/// What a running walk collects for its UnitScheme. Active only while
/// `recordUnitScheme` walks a body; `kernelBodyUnits` hands it the two sides of
/// every unit-equality op (`+ - %`, comparisons, atan2, branch agreement, a
/// transcendental's dimensionless argument) that mentions a synthetic base, and
/// the argument of every `sqrt` that does, instead of failing on it.
type internal UnitDemands = { Arity: int; Equal: ResizeArray<UnitSig * UnitSig>; Roots: ResizeArray<UnitSig> }

/// Per-thread, like every other piece of checker state that is not on the env.
let internal unitDemandsInWalk =
    new System.Threading.ThreadLocal<UnitDemands option ref>(fun () -> ref None)

let private unitProbePrefix = "__unit_probe_"

let internal unitSigMentionsProbe (u: UnitSig) : bool =
    (unitNormalize u).Dims |> Map.exists (fun k _ -> k.StartsWith unitProbePrefix)

/// Record `a = b` if a scheme is being computed and either side depends on a
/// parameter; false (nothing recorded) otherwise, so the caller keeps its verdict.
let internal recordUnitDemand (a: UnitSig) (b: UnitSig) : bool =
    match unitDemandsInWalk.Value.Value with
    | Some acc when unitSigMentionsProbe a || unitSigMentionsProbe b ->
        acc.Equal.Add((a, b))
        true
    | _ -> false

/// A signature over the synthetic bases without them: the unit the body itself writes.
let internal withoutProbes (u: UnitSig) : UnitSig =
    let n = unitNormalize u
    { n with Nominal = None; Dims = n.Dims |> Map.filter (fun k _ -> not (k.StartsWith unitProbePrefix)) }

/// The square root of `u`, or a new base for it when `u` depends on a parameter
/// and only the call can say whether it has one.
let internal unitRootOrDemand (u: UnitSig) : UnitSig option =
    unitSqrt u |> Option.orElseWith (fun () ->
        match unitDemandsInWalk.Value.Value with
        | Some acc when unitSigMentionsProbe u ->
            acc.Roots.Add u
            Some (unitOfDims (Map.ofList [ (unitProbeBase (acc.Arity + acc.Roots.Count - 1), 1) ]))
        | _ -> None)

/// `scheme` at a call whose arguments have the units `argUnits`: the result's
/// unit, or the demand the call violates. `callee` names the function in it. The
/// call site and the walk of a body that calls a generic (callUnits) both come
/// here, so the rule cannot drift between them.
///
/// A BARE argument counts as a plain number, as it does in the operators the body
/// is made of: `x * h` over a bare `x` is a length. A signature with nothing but
/// bare arguments in it claims nothing. An argument handed through unchanged keeps
/// its unit verbatim, its quantity included: `mean` of a `Speed` row is a `Speed`.
let internal unitSchemeTreeAt (callee: string) (scheme: UnitScheme) (argUnits: UnitSig option list) : TypeResult<UnitSig option * UnitTree option> =
    let roots = System.Collections.Generic.Dictionary<int, UnitSig option>()
    let unitOfBase (i: int) =
        if i < scheme.Params then List.tryItem i argUnits |> Option.flatten
        else match roots.TryGetValue i with | true, r -> r | _ -> None
    let instantiate (over: UnitSig) : UnitSig option =
        let n = unitNormalize over
        let bases, dims = n.Dims |> Map.partition (fun k _ -> k.StartsWith unitProbePrefix)
        let known = { n with Nominal = None; Dims = dims }
        let factors = bases |> Map.toList |> List.map (fun (k, e) -> (unitOfBase (int (k.Substring unitProbePrefix.Length)), e))
        let plain = dims.IsEmpty && unitSameScale known unitDimensionless
        match factors with
        | _ when over.Open -> Some over
        | [ (u, 1) ] when plain -> u
        | _ when plain && not factors.IsEmpty && factors |> List.forall (fun (u, _) -> u.IsNone) -> None
        | _ -> factors |> List.fold (fun acc (u, e) -> match u with Some u -> unitMul acc (unitPow u e) | None -> acc) known |> Some
    let rootClash =
        scheme.Roots |> List.indexed |> List.tryPick (fun (k, under) ->
            let u = instantiate under
            let root = u |> Option.bind unitRootOrDemand
            roots[scheme.Params + k] <- root
            match u, root with
            | Some u, None ->
                Some (UnitMismatch ($"sqrt() argument in the body of '{callee}'",
                                    "a unit with an exact square root (every dimension exponent even)", ppUnitSig u))
            | _ -> None)
    let clash () =
        scheme.Demands |> List.tryPick (fun (a, b) ->
            match instantiate a, instantiate b with
            | Some x, Some y when (not (unitCompatible x y) || not (unitSameScale x y)) && not (recordUnitDemand x y) ->
                Some (UnitMismatch ($"the arguments of '{callee}', whose body combines them as one quantity", ppUnitSig x, ppUnitSig y))
            | _ -> None)
    match rootClash |> Option.orElseWith clash with
    | Some e -> Error e
    | None ->
        let rec atCall (tree: UnitTree) =
            match tree with
            | UnitLeaf u -> UnitLeaf (u |> Option.bind instantiate)
            | UnitNode parts -> UnitNode (List.map atCall parts)
        Ok (scheme.Result |> Option.bind instantiate, scheme.Members |> Option.map atCall)

/// `unitSchemeTreeAt` for a result that is no tuple.
let internal unitSchemeAt (callee: string) (scheme: UnitScheme) (argUnits: UnitSig option list) : TypeResult<UnitSig option> =
    unitSchemeTreeAt callee scheme argUnits |> Result.map fst

/// Does this call put a bare number beside a quantity in a body that adds, compares
/// or chooses between its arguments? The bare one adopts the other's unit there
/// (`add(2.0, q)` is q's), which the body says and the record's equations do not.
let internal adoptsUnits (scheme: UnitScheme) (argUnits: UnitSig option list) : bool =
    not scheme.Demands.IsEmpty && List.exists Option.isNone argUnits && List.exists Option.isSome argUnits

/// The types of a tuple's members, or of those of an array's cells.
let internal memberTypes (env: TypeEnv) (t: IRType) : IRType list option =
    let ofTuple (t: IRType) = match env.Shared.Subst.Resolve t with IRTTuple parts -> Some parts | _ -> None
    match env.Shared.Subst.Resolve t with
    | ArrayElem at -> ofTuple at.ElemType
    | r -> ofTuple r

/// A tuple type whose members carry the units `tree` claims for them. A member
/// the tree says nothing of, or whose unit only a later call gives, is left.
let rec internal stampMembers (env: TypeEnv) (tree: UnitTree) (t: IRType) : IRType =
    match tree, env.Shared.Subst.Resolve t with
    | UnitNode _, ArrayElem at when (env.Shared.Subst.Resolve at.ElemType).IsIRTTuple ->
        IR.mkArrayLike { at with ElemType = stampMembers env tree at.ElemType }
    | UnitNode trees, IRTTuple parts when trees.Length = parts.Length -> IRTTuple (List.map2 (stampMembers env) trees parts)
    | UnitLeaf (Some u), r when not u.Open ->
        (match IR.stripUnits r with
         | IRTScalar (ETBool | ETString) -> r
         | IRTScalar _ | IRTInfer _ | ArrayElem _ -> IR.unitAnnotate (IR.dropElemUnits r) u
         | _ -> r)
    | _, r -> r

/// Carry a generic call's DEDUCED return unit, derived from its ARGUMENTS.
///
/// A `T^1 -> T^0` signature shares ONE inference variable between the
/// parameter's ELEMENT and the return -- measured, both are the same `IRTInfer`
/// id: `lowerTypeExpr` mints `T^1` and `T^0` under separate typeVarScope keys,
/// and checking the BODY against the declared return is what ties them. Direct
/// application never binds that DECLARATION variable (the call judgment below
/// unifies an instantiated copy, with units stripped), so the caller's unit
/// never reaches it, and every unit rule (`unitRulesForOpWith`,
/// `unitRulesForUnaryOp`, ascription) read `IR.getUnits` off a result carrying
/// no signature.
/// Measured: over a `Float<meters>` row and a `Float<seconds>` scalar,
/// `mean(x) + t` was ACCEPTED, while the same clash on a direct element read
/// `x((0 : Idx<3>)) + t` correctly gave BL3006. The ascription and arithmetic
/// seams were never the problem; the result type simply arrived bare.
///
/// PROPAGATING THE ARGUMENT'S UNIT UNCHANGED IS THE WRONG FIX, and measurably
/// so: `mean` preserves its row's unit but `variance` SQUARES it, so a
/// pass-through stamp turns `let v: Float<area> = variance(x)` -- correct, and
/// documented as correct in `stdlib/stats.blade` -- into a BL3006. What
/// transfers is the EXPONENT the body derives, recorded per declaration in
/// `FuncUnitSchemes` (see `recordUnitScheme`) and applied here.
///
/// Stamp the unit onto the RESULT NODE -- `IRTUnitAnnotated` over the still-open
/// variable, exactly the shape a written `T<u>^0` already lowers to
/// (lowerTypeExpr's `TyAbstractArray` arm) -- rather than BINDING the variable.
/// Binding is what must not happen: a `function` declaration's type is created
/// once with variables SHARED across every call site, so binding at the first
/// caller would both collapse the function to that caller's unit and defeat the
/// HM element polymorphism `requireArrayArgMinRank`'s polymorphic mark exists to
/// protect. A node stamp is per-call-site by construction, so two callers at
/// different units each get their own answer.
///
/// SILENT WHEN ANYTHING IS UNKNOWN: no recorded result (the body used a
/// construct the unit walk does not model) leaves the result unstamped, and an
/// argument whose own unit is still open, because the CALLER is generic too,
/// makes the result's unit open.
///
/// Rank-preserving: a `-> T^1` return stamps the result array's ELEMENT, the
/// same place `stampElemUnits` writes for synthesized kernel pipelines. A return
/// that already carries a signature (a written `-> Float<meters>`, or `T<u>^0`)
/// is left alone, so an explicit annotation still wins.
/// The call judgment unifies an INSTANTIATED copy of the signature with units
/// stripped, so a call whose result the arguments determine gets a concrete
/// result type (`resultRet`) -- still carrying no unit, since units are judged
/// by their own rule. `unitStampedReturnOnto` therefore decides "deduced" on
/// the DECLARED return (`declRet`) and stamps the scheme's unit onto the
/// result the judgment chose.
let internal unitStampedReturnOnto (env: TypeEnv) (scheme: UnitScheme option)
                                  (argUnits: UnitSig option list) (declRet: IRType) (resultRet: IRType) : IRType =
    // The element UNIT of a type, at the depth the unit lives: the type itself
    // for a scalar position, its `ElemType` for an array.
    let elemUnits (t: IRType) : UnitSig option =
        match env.Shared.Subst.Resolve t with
        | ArrayElem at -> IR.getUnits (env.Shared.Subst.Resolve at.ElemType)
        | r -> IR.getUnits r
    let resolvedDecl = env.Shared.Subst.Resolve declRet
    let deduced =
        // Only a DEDUCED return is in scope: one whose element is still an open
        // variable, or an unannotated one the body made concrete (a result unit
        // is recorded only for those -- recordUnitScheme). A declared
        // concrete return either carries its own signature or legitimately has
        // none.
        match resolvedDecl with
        | ArrayElem at when (env.Shared.Subst.Resolve at.ElemType).IsIRTInfer -> true
        | IRTInfer _ -> true
        | IRTUnitAnnotated (_, u) when u.Open -> true
        | _ -> scheme |> Option.exists (_.Result.IsSome)
    let resolvedRet = env.Shared.Subst.Resolve resultRet
    // A unit on the declared return is a written one, and wins -- unless the
    // scheme's result depends on an argument: then the return was unannotated,
    // and the unit is only the part the body's own constants give it (`x * km`
    // over an open `x` typed `<km>`), which the scheme holds with the arguments'.
    let ofArguments = scheme |> Option.bind _.Result |> Option.exists unitSigMentionsProbe
    let written = not ofArguments && ((elemUnits resolvedDecl).IsSome || (elemUnits resolvedRet).IsSome)
    if (memberTypes env resolvedRet).IsSome && (scheme |> Option.exists _.Members.IsSome) then
        match scheme |> Option.map (fun s -> unitSchemeTreeAt "" s argUnits) with
        | Some (Ok (_, Some members)) -> stampMembers env members resolvedRet
        | _ -> resultRet
    elif not deduced || written then resultRet
    else
        // (the call's clash, if any, was judged with its arguments)
        match scheme |> Option.map (fun s -> unitSchemeAt "" s argUnits) with
        | Some (Ok (Some u)) -> IR.unitAnnotate (IR.dropElemUnits resolvedRet) u
        | _ -> resultRet

// ---------------------------------------------------------------------------
// THE CALL JUDGMENT (docs/plans/plan-call-judgment.md)
//
// One judgment for "these arguments meet these parameters", shared by the
// unqualified and the module-qualified application seams (the qualified
// spelling is rewritten onto the unqualified path, so there is ONE caller).
// Its core is ordinary HM application: INSTANTIATE the callee's signature
// (fresh copies of every open variable in it), then UNIFY the copy against
// the arguments. A `function` declaration's type is bound once
// (`bindVarSimple`, no scheme), so its variables are shared by every call
// site -- which is exactly why the copy, and never the declaration, is what
// a call binds: the declaration stays open for IR-phase monomorphization,
// and each call learns its own instance.
// ---------------------------------------------------------------------------

/// Replace inference variables per `mapping`, through EVERY wrapper -- unlike
/// `TypeEnv.instantiate`'s walk, units and index tags are descended too, since
/// a `T<u>^0` parameter is a unit-annotated variable.
let rec internal substInferVars (mapping: Map<int, IRType>) (ty: IRType) : IRType =
    let go = substInferVars mapping
    match ty with
    | IRTInfer id -> Map.tryFind id mapping |> Option.defaultValue ty
    | IRTTuple ts -> IRTTuple (ts |> List.map go)
    | IRTArrow (slots, ret, identity) ->
        let slot = function
            | SVal t -> SVal (go t)
            | s -> s
        IRTArrow (slots |> List.map slot, go ret, identity)
    | IRTComputation t -> IRTComputation (go t)
    | IRTPoly (t, v) -> IRTPoly (go t, v)
    | IRTDist (order, elem, axes) -> IRTDist (order, go elem, axes)
    | IRTLoop lt ->
        IRTLoop { lt with
                    ArrayTypes = lt.ArrayTypes |> List.map go
                    KernelType = lt.KernelType |> Option.map go }
    | IRTUnitAnnotated (inner, u) -> IRTUnitAnnotated (go inner, u)
    | IRTIdxTagged (inner, r) -> IRTIdxTagged (go inner, r)
    | _ -> ty

/// INSTANTIATE: copy the open variables of `tys` (resolved) that `quantified`
/// admits to fresh ones -- for a declared function, the ones its declaration
/// minted (SharedTables.FuncSigVarRange), which is exactly what HM would
/// quantify; a variable shared with the environment is left alone.
/// The per-variable invariants that give a signature variable its meaning
/// travel with the copy -- the `T^k` exact-rank pin, a deduced rank lower
/// bound, a literal's value class -- so the copy refuses what the original
/// would. The polymorphic MARK does not travel: it tells zonk to keep a
/// DECLARATION's variable open for monomorphization, and a copy is never one.
/// Returns the copied types and the set of fresh ids.
let internal instantiateOpenVarsWithMap (subst: Subst) (quantified: int -> bool) (tys: IRType list)
                                        : IRType list * Set<int> * Map<int, int> =
    let resolved = tys |> List.map subst.Resolve
    // An element-cast (or derived, Subst.GetDerived) result's SOURCES are part of it (a chained result,
    // `Float64(x) > 0.5`, is "(T with element Float64) with element Bool"):
    // a source no type mentions -- the inner cast's variable -- is copied too,
    // or the copy's relation pointed at the DECLARATION's variable and never
    // settled (BL6001 at the instance).
    let rec withSources (fuel: int) (vs: Set<int>) =
        let more =
            vs |> Seq.collect (fun v ->
                (subst.GetElemCastSources v @ subst.GetDerivedSources v)
                |> List.collect (fun s -> freeInferVars subst (subst.Resolve (IRTInfer s)) |> Set.toList))
            |> Set.ofSeq
        let next = Set.union vs more
        if fuel <= 0 || next.Count = vs.Count then next else withSources (fuel - 1) next
    let free =
        resolved |> List.map (freeInferVars subst) |> Set.unionMany |> withSources 16 |> Set.filter quantified
    if free.IsEmpty then (resolved, Set.empty, Map.empty)
    else
        let pairs =
            free |> Set.toList |> List.map (fun v ->
                match (subst.Fresh() : IRType) with
                | IRTInfer fid ->
                    subst.CopyArityConstraint(v, fid)
                    subst.CopyRankLowerBound(v, fid)
                    subst.CopyLiteralDefault(v, fid)
                    (v, fid)
                | _ -> Blade.Failure.unreachable "type checker" "Subst.Fresh returned a type that is not IRTInfer")
        // An element-cast result (`Float64(x)` over `x: T`) is the cast of
        // the CALL's copy of its source.
        let copyOf = Map.ofList pairs
        for (v, fid) in pairs do
            subst.CopyElemCast(v, fid, fun s -> Map.tryFind s copyOf |> Option.defaultValue s)
            subst.CopyDerived(v, fid, fun s -> Map.tryFind s copyOf |> Option.defaultValue s)
        let mapping = pairs |> List.map (fun (v, fid) -> (v, IRTInfer fid)) |> Map.ofList
        (resolved |> List.map (substInferVars mapping), pairs |> List.map snd |> Set.ofList, Map.ofList pairs)

let internal instantiateOpenVars (subst: Subst) (quantified: int -> bool) (tys: IRType list)
                                 : IRType list * Set<int> =
    let (copied, ids, _) = instantiateOpenVarsWithMap subst quantified tys
    (copied, ids)

/// Which open variables a call through `tFunc` may instantiate, and whether
/// the callee's declaration is FINISHED. Only a declared function quantifies
/// anything (the ids its declaration minted, SharedTables.FuncSigVarRange); a
/// lambda, a function-typed parameter or a curried head quantifies nothing.
/// `closed` is false for a recursive call inside the declaration's own body,
/// whose signature is still being inferred.
///
/// Only POLYMORPHIC-marked variables are quantified: they are the ones zonk
/// keeps open and IR-phase monomorphization specializes per call site. A
/// declaration's UNANNOTATED parameter is one of them (checkFunctionDeclWith
/// marks it: an anonymous `x: T`), so `inc(6)` over `inc(x) = x + 1` is an
/// Int64 call of an Int64 instance. A plain variable that is not marked (a
/// literal's, a local's) is never instantiated -- a per-call copy of it would
/// type the call differently from the one body emitted for it.
///
/// The key a callable's DEFAULTS and where-conjuncts are recorded under
/// (SharedTables.FuncDefaults / FuncDefaultCaptures / FuncConstraints): a declared
/// function's binder id; for a `let`-bound LAMBDA, the id of its first
/// parameter -- program-unique, and known where the defaults are recorded
/// (the lambda is typed before its binding's id is minted, on four different
/// let paths). Either way it is reached from the binding a call head
/// RESOLVES to, so a local `f` shadowing a defaults-carrying `f` is never
/// filled from the outer one's defaults (they used to be keyed by name).
let internal defaultsKeyOfVar (vi: VarInfo) : IRId =
    match vi.TypedValue with
    | Some { Kind = TExprLambda li } when not li.Params.IsEmpty -> li.Params.Head.VarId
    | _ -> vi.VarId

let internal defaultsKeyOfName (env: TypeEnv) (name: string) : IRId option =
    lookupVar name env |> Option.map defaultsKeyOfVar

/// The DECLARATION binder a call head names: the head's own id, or -- for a
/// `let` ALIAS of a declared function (`let g = total`), which shares the
/// declaration's type, variables included -- the id the alias chain ends at.
let internal calleeDeclId (env: TypeEnv) (tFunc: TypedExpr) : IRId option =
    let rec declId (fuel: int) (name: string) (vid: IRId) : IRId =
        if env.Shared.FuncSigVarRange.ContainsKey vid || fuel <= 0 then vid
        else
            match lookupVar name env with
            | Some info ->
                (match info.TypedValue with
                 | Some { Kind = TExprVar (n2, vid2, _) } when vid2 <> vid -> declId (fuel - 1) n2 vid2
                 | _ -> vid)
            | None -> vid
    match tFunc.Kind with
    | TExprVar (name, vid0, _) -> Some (declId 8 name vid0)
    | _ -> None

/// The recorded UnitScheme of a call head: a declared function's, or a lambda's,
/// applied where it is written or through the names it is bound to.
let internal unitSchemeOf (env: TypeEnv) (head: TypedExpr) : UnitScheme option =
    let recorded (id: IRId) =
        match env.Shared.FuncUnitSchemes.TryGetValue id with
        | true, scheme -> Some scheme
        | _ -> None
    let rec ofLambda (fuel: int) (e: TypedExpr) =
        match e.Kind with
        | TExprLambda li when not li.Params.IsEmpty -> recorded li.Params.Head.VarId
        | TExprVar (name, vid, _) when fuel > 0 ->
            (match lookupVar name env with
             | Some { VarId = v; TypedValue = Some value } when v = vid -> ofLambda (fuel - 1) value
             | _ -> None)
        | _ -> None
    calleeDeclId env head |> Option.bind recorded |> Option.orElseWith (fun () -> ofLambda 64 head)

/// `calleeDeclId` for a SURFACE callee name (the partial-application seam
/// sees the call head before it is typed).
let internal declIdOfName (env: TypeEnv) (name: string) : IRId option =
    match lookupVar name env with
    | Some vi -> calleeDeclId env (mkTyped (TExprVar (name, vi.VarId, None)) vi.Type)
    | None -> None

let internal calleeQuantifier (env: TypeEnv) (tFunc: TypedExpr) : (int -> bool) * bool =
    // A `let` ALIAS of a declared function quantifies the declaration's
    // variables (calleeDeclId) -- or calls through the alias would escape
    // the judgment.
    match calleeDeclId env tFunc with
    | Some vid ->
        (match env.Shared.FuncSigVarRange.TryGetValue vid with
         | true, (lo, hi) ->
             (fun v -> v >= lo && v < hi && env.Shared.Subst.IsPolymorphicId v), hi <> System.Int32.MaxValue
         | _ -> (fun _ -> false), false)
    | _ -> (fun _ -> false), false

/// The names an annotation introduces as type VARIABLES, in the order met: a
/// written `T^k` or `T<u>`, and a bare `T` that names no registered type (what
/// prescanTypeVarNames registers for the signature it is part of).
let internal typeVarNamesIn (env: TypeEnv) (annotation: TypeExpr) : string list =
    let rec scan ty : string list =
        match ty with
        // A caret head naming a DECLARED type (`Speed^1`) is that type's
        // array, not a variable (TypeLower.isDeclaredCaretHead).
        | TyVar (name, _) when isDeclaredCaretHead env name -> []
        | TyVar (name, _) -> [ name ]
        // CARET-FREE `T<u>` (owner ruling, 2026-08-09): the same head the
        // `TyAbstractArray` arm below claims, one caret shorter. Registered
        // here and its argument NOT scanned, for that arm's two reasons: the
        // args-empty rule would miss the head, and the argument is a UNIT, not
        // a type -- scanning it used to register `time` itself as a type-var
        // name.
        | TyNamed (name, args) when isUnitCarryingTypeVarHead env name args -> [ name ]
        | TyNamed (name, args) ->
            // F#/OCaml-style implicit type vars: a bare name (no args) that
            // isn't a registered type or builtin scalar is an implicit type
            // variable. The check uses lookupTypeDef against the current
            // env, so types declared earlier in the same module are
            // correctly recognized as concrete (and not registered as vars).
            // Forward references to types declared later remain unsupported
            // in Blade -- same convention as F#/OCaml.
            (if args.IsEmpty
                && not (isBuiltinScalar name)
                && (lookupTypeDef name env).IsNone then [ name ] else [])
            // Recurse into args regardless -- `Array<T like Idx<n>>` has
            // `T` in a nested position.
            @ (args |> List.collect scan)
        // `T<u>^k` (array-expression plan bug #8): the caret makes the head a
        // type VARIABLE even though it carries a unit argument, so the
        // args-empty rule above would miss it. The argument is a UNIT, not a
        // type, so it is deliberately not scanned.
        | TyAbstractArray (TyNamed (name, args), _, _)
                when not args.IsEmpty
                     && not (isBuiltinScalar name)
                     && (lookupTypeDef name env).IsNone -> [ name ]
        | TyAbstractArray (elemTy, _, _) -> scan elemTy
        | TyFunc (args, ret) -> (args |> List.collect scan) @ scan ret
        | TyTuple ts -> ts |> List.collect scan
        | TyArray (elemTy, idxTys) -> scan elemTy @ (idxTys |> List.collect scan)
        | TyPoly inner -> scan inner
        | TyConstrained (inner, _) -> scan inner
        | TyBounded (inner, _, _) -> scan inner
        | _ -> []
    scan annotation

/// Is a lambda parameter's type decided by its uses: unannotated, or annotated
/// with a type that holds a type variable (`v: T`, `v: T^1`, `p: (T, T)`)?
let internal openLambdaParam (env: TypeEnv) (p: LambdaParam) : bool =
    match p.Type with
    | None -> true
    | Some t -> not (typeVarNamesIn env t).IsEmpty

/// Is a lambda parameter annotated with a type variable and nothing else:
/// `v: T`, `v: T^0`, `v: T<u>`?
let internal isBareTypeVarParam (env: TypeEnv) (p: LambdaParam) : bool =
    match p.Type with
    | Some (TyNamed (n, _) | TyVar (n, Some 0) as t) -> typeVarNamesIn env t = [ n ]
    | _ -> false

/// Does a nested function carry this clause to a kernel slot whole
/// (noteNestedFunctionClause)? `comm`, `anticomm` and `omp` it does; `cuda`, an
/// output dimension and a module's own conjunct (`ppl.indep`) are only read off
/// a lambda or a top-level declaration.
let internal clauseRidesNestedFunction (whereClause: WhereClause option) : bool =
    match whereClause with
    | None -> true
    | Some wc -> wc.TDims.IsEmpty && wc.Custom.IsEmpty && wc.Parallel |> List.forall _.IsOmp

/// How many times `e` names NAME as a map's kernel, `... <@> NAME`. (An inner
/// binding of the same name is counted too: a caller that asks for exactly one
/// is then only more careful.)
let internal namedLambdaMapKernelUses (name: string) (e: Expr) : int =
    let mutable n = 0
    Blade.Unfold.mapExprPre (fun x ->
        (match x.Kind with
         | ExprKind.ExprBinOp (_, OpApply, _, { Kind = ExprKind.ExprVar k }) when k = name -> n <- n + 1
         | _ -> ())
        None) e |> ignore
    n

/// Does NAME occur free in `e` anywhere but as a map's kernel, `... <@> NAME`?
/// Scope-aware (collectFreeVars).
let internal namedLambdaUsedOutsideMapKernels (name: string) (bound: Set<string>) (e: Expr) : bool =
    let mapPre = Blade.Unfold.mapExprPre
    let rec dropKernels (x: Expr) : Expr option =
        match x.Kind with
        | ExprKind.ExprBinOp (m, OpApply, l, ({ Kind = ExprKind.ExprVar k } as r)) when k = name ->
            Some (mkExpr x.Span (ExprKind.ExprBinOp (m, OpApply, mapPre dropKernels l, mkExpr r.Span (ExprKind.ExprLit (LitBool true)))))
        | _ -> None
    Set.contains name (collectFreeVars bound (mapPre dropKernels e))

/// What `reynolds(k)` needs of a k that is no lambda: how many parameters it has,
/// and the groups its `comm` and `anticomm` clauses name, by position.
type internal ReynoldsKernelShape = { Arity: int; Comm: int list list; Anticomm: int list list }

/// `reynolds(k)` as a function VALUE (gap G1056): bound to a name, called, handed to
/// a parameter, folded with. It is the lambda that adds k's values over the
/// permutations of its arguments (formalism 5.3), in the order a kernel slot adds
/// them, `Antisymmetric` with each permutation's sign. A clause that licenses k's
/// storage in a kernel slot holds for the sum, so the lambda carries it. `shape`
/// says what a k that is no lambda takes; None is not known. Error: the refusal.
let internal reynoldsLambda (shape: ReynoldsKernelShape option) (e: Expr) : Result<Expr, string> =
    let mk k = mkExpr e.Span k
    // (The terms are as many as the permutations: 720 at six.)
    let maxArity = 6
    let refuse why = Error $"reynolds(..) as a function value is the sum of its kernel over the permutations of its arguments: {why}"
    let symmetrized (parms: LambdaParam list) (clause: WhereClause option) (isAntisym: bool) (local: Stmt list) (kernel: Expr) =
        if parms.Length > maxArity then
            refuse $"a kernel of {parms.Length} parameters has too many of them (at most {maxArity}). Apply it as a kernel, `method_for(..) <@> reynolds(..)`"
        else
            let term (perm: int list) =
                mk (ExprApp (kernel, perm |> List.map (fun i -> mk (ExprVar parms[i].Name))))
            let perms = Blade.ReynoldsCore.permutations [ 0 .. parms.Length - 1 ]
            let sum =
                perms.Tail |> List.fold (fun sofar perm ->
                    let op = if isAntisym && Blade.ReynoldsCore.permSign perm < 0 then OpSub else OpAdd
                    mk (ExprBinOp (Elementwise, op, sofar, term perm))) (term perms.Head)
            Ok (mk (ExprLambda (parms, clause, (if local.IsEmpty then sum else mk (ExprBlock (local, Some sum))))))
    // Names of its own that hide none the kernel reads.
    let named (stem: string) (hidden: Set<string>) =
        Seq.initInfinite (fun i -> if i = 0 then stem else $"{stem}{i}") |> Seq.find (fun n -> not (hidden.Contains n))
    match e.Kind with
    | ExprKind.ExprReynolds ({ Kind = ExprKind.ExprLambda (parms, clause, body) } as kernel, isAntisym) when not parms.IsEmpty ->
        let name = named "kernel" (Set.union (collectFreeVars Set.empty body) (parms |> List.map _.Name |> Set.ofList))
        // (k's own `comm` is a licence for the sum, not a fact about k.)
        let licence =
            clause |> Option.map (fun c ->
                { c with
                    Commutativity = (if isAntisym then [] else c.Commutativity)
                    Antisymmetry = (if isAntisym then c.Antisymmetry else []) })
        let plain = parms |> List.map (fun p -> { p with Default = None })
        let value = { kernel with Kind = ExprKind.ExprLambda (plain, None, body) }
        let local = StmtLet { Pattern = { Kind = PatternKind.PatVar name; Span = kernel.Span }; Type = None; Value = value; Mutability = BindLet }
        symmetrized parms licence isAntisym [ local ] (mk (ExprVar name))
    | ExprKind.ExprReynolds (kernel, isAntisym) ->
        (match shape with
         | Some shape when shape.Arity > 0 ->
             let free = collectFreeVars Set.empty kernel
             let parms = [ for i in 1 .. shape.Arity -> { Name = named $"x{i}" free; Type = None; Default = None; NameSpan = noSpan } : LambdaParam ]
             let written = List.map (List.map (fun i -> parms[i].Name))
             let clause =
                 match (if isAntisym then [] else written shape.Comm), (if isAntisym then written shape.Anticomm else []) with
                 | [], [] -> None
                 | comm, anti -> Some { Commutativity = comm; Antisymmetry = anti; Parallel = []; Repro = false; TDims = []; Custom = [] }
             symmetrized parms clause isAntisym [] kernel
         | _ -> refuse "the number of its kernel's parameters is not known here. Give it a lambda or a function of fixed arity")
    | _ -> Ok e

/// Does a named lambda's body read a FIELD or a tuple COMPONENT of an
/// unannotated parameter? A generic declaration may not (BL3024: the parameter's
/// type is not known), where a lambda that is one value takes it from its first
/// use. Such a lambda keeps the one-value reading wherever its use is more than
/// a direct call -- at top level and in a block alike (G542, the owner's ruling
/// of 2026-12-20: a block-bound lambda behaves exactly as one outside a block,
/// so one that is only called is the declaration, BL3024).
let internal namedLambdaDeclarationGap (parms: LambdaParam list) (body: Expr) : bool =
    let open0 = parms |> List.filter (_.Type.IsNone) |> List.map (_.Name) |> Set.ofList
    let isOpen (x: Expr) = match x.Kind with ExprKind.ExprVar n -> open0.Contains n | _ -> false
    let found = ref false
    Blade.Unfold.mapExprPre (fun x ->
        (match x.Kind with
         | ExprKind.ExprField (o, _) | ExprKind.ExprTupleIndex (o, _) when isOpen o -> found.Value <- true
         | _ -> ())
        None) body |> ignore
    found.Value

/// Is NAME used in `e` other than as the head of a direct call `NAME(args)`
/// (an alias, a kernel, an argument, a tuple member)? Scope-aware.
let internal namedLambdaUsedAsValue (name: string) (bound: Set<string>) (e: Expr) : bool =
    let mapPre = Blade.Unfold.mapExprPre
    let rec dropCalls (x: Expr) : Expr option =
        match x.Kind with
        | ExprKind.ExprApp ({ Kind = ExprKind.ExprVar n }, args)
                when n = name && not args.IsEmpty
                     && args |> List.forall (fun a -> not a.Kind.IsExprWildcard) ->
            Some (mkExpr x.Span (ExprKind.ExprTuple (args |> List.map (mapPre dropCalls))))
        | _ -> None
    Set.contains name (collectFreeVars bound (mapPre dropCalls e))

/// A NESTED generic function: a block's `function`, or a block lambda bound to a
/// name (design-finding note 3: typed as the declaration it abbreviates), whose
/// signature is CLOSED (FuncSigVarRange). A value use of it -- a kernel slot,
/// an argument -- takes an instance, as a top-level function's does, rather
/// than resolving to the one typed lambda and binding its variables.
let internal isNestedGenericFunction (env: TypeEnv) (info: VarInfo) : bool =
    match info.TypedValue, env.Shared.FuncSigVarRange.TryGetValue info.VarId with
    | Some { Kind = TExprLambda _ }, (true, (_, hi)) -> hi <> System.Int32.MaxValue
    | _ -> false

/// DECLARED SCALARS of a signature (design-finding note 5, the owner's ruling of
/// 2026-12-19): a WRITTEN `T^0` on a type VARIABLE declares it rank 0 wherever it
/// is written -- a whole parameter or return, a tuple component, a pack's element,
/// a function-typed parameter's parameter or result. A bare `T` takes any rank, a
/// `T^0` beside it or not (the owner's ruling of 2026-12-25, G1092), unless the body
/// makes the two one variable (noteMergedScalars). Kept per callable as (parameter
/// annotations, return annotation, `T^0` for a letter written so and `T` for one whose
/// bare spelling is a scalar too) -- SharedTables.FuncDeclaredScalars -- and
/// judged against the argument types at each call (declaredScalarArgClash) and
/// against the body's type at the return (declaredScalarReturnClash).
let internal declaredScalarsOf (env: TypeEnv) (paramTys: TypeExpr option list) (retTy: TypeExpr option)
                               : (TypeExpr option list * TypeExpr option * Set<string>) option =
    let isVarName (n: string) =
        not (isConcreteTypeBaseName n) && (lookupTypeDef n env).IsNone && not (Map.containsKey n env.Units)
    let isZero (e: Expr) = match e.Kind with ExprKind.ExprLit (LitInt 0L) -> true | _ -> false
    // Every variable a WRITTEN rank-0 caret names, at any structural depth.
    let rec written (t: TypeExpr) : string list =
        match t with
        | TyVar (n, Some 0) when isVarName n -> [ n + "^0" ]
        | TyAbstractArray (TyVar (n, _), r, _) when isZero r && isVarName n -> [ n + "^0" ]
        | TyAbstractArray (TyNamed (n, args), r, _) when isZero r && isUnitCarryingTypeVarHead env n args -> [ n + "^0" ]
        | TyTuple ts -> ts |> List.collect written
        | TyFunc (args, ret) -> (args |> List.collect written) @ written ret
        | TyPoly inner -> written inner
        | TyBounded (b, _, _) | TyConstrained (b, _) -> written b
        | _ -> []
    let names = (retTy :: paramTys) |> List.choose id |> List.collect written |> Set.ofList
    if names.IsEmpty then None else Some (paramTys, retTy, names)

/// The first position of annotation `t` (a declared-scalar variable: written
/// `^0`, or bare and made one with it by the body) whose counterpart in
/// `ty` is an array: (the variable's name, whether it is the whole of `t`).
let internal declaredZeroClash (env: TypeEnv) (names: Set<string>) (t: TypeExpr) (ty: IRType) : (string * bool) option =
    let isZero (e: Expr) = match e.Kind with ExprKind.ExprLit (LitInt 0L) -> true | _ -> false
    let zeroVar (t: TypeExpr) =
        match t with
        | TyVar (n, Some 0) when names.Contains (n + "^0") -> Some n
        | TyAbstractArray (TyVar (n, _), r, _) when isZero r && names.Contains (n + "^0") -> Some n
        | TyAbstractArray (TyNamed (n, _), r, _) when isZero r && names.Contains (n + "^0") -> Some n
        | TyNamed (n, []) when names.Contains n -> Some n
        | TyNamed (n, args) when names.Contains n && isUnitCarryingTypeVarHead env n args -> Some n
        | _ -> None
    let rec go (top: bool) (t: TypeExpr) (ty: IRType) =
        let rty = IR.stripUnits (env.Shared.Subst.Resolve ty)
        match zeroVar t with
        | Some n -> (match rty with ArrayElem _ -> Some (n, top) | _ -> None)
        | None ->
            match t, rty with
            | TyTuple ts, IRTTuple tys when ts.Length = tys.Length ->
                List.zip ts tys |> List.tryPick (fun (a, b) -> go false a b)
            | TyFunc (args, ret), FuncElem (ps, r) when args.Length = ps.Length ->
                match List.zip args ps |> List.tryPick (fun (a, b) -> go false a b) with
                | Some c -> Some c
                | None -> go false ret r
            | (TyBounded (b, _, _) | TyConstrained (b, _)), _ -> go top b ty
            | _ -> None
    go true t ty

/// The declared scalars of the callable a call head names (FuncDeclaredScalars):
/// a `function` by its declaration binder (an alias followed), a let-bound
/// lambda or nested `function` by its first parameter's id.
let internal declaredScalarsOfCallee (env: TypeEnv) (tFunc: TypedExpr) : (TypeExpr option list * TypeExpr option * Set<string>) option =
    let byDecl =
        calleeDeclId env tFunc
        |> Option.bind (fun id ->
            match env.Shared.FuncDeclaredScalars.TryGetValue id with
            | true, v -> Some v
            | _ -> None)
    match byDecl with
    | Some v -> Some v
    | None ->
        match tFunc.Kind with
        | TExprVar (name, _, _) ->
            (match defaultsKeyOfName env name with
             | Some key ->
                 (match env.Shared.FuncDeclaredScalars.TryGetValue key with
                  | true, v -> Some v
                  | _ -> None)
             | None -> None)
        | TExprLambda li when not li.Params.IsEmpty ->
            (match env.Shared.FuncDeclaredScalars.TryGetValue li.Params.Head.VarId with
             | true, v -> Some v
             | _ -> None)
        | _ -> None

/// The first argument handed an array where the callee declares a scalar: (the
/// argument's position, the variable's name, the argument's rank when the WHOLE
/// parameter is the declared scalar -- else None, a nested position: a tuple
/// component, a pack element, a function argument's parameter or result).
let internal declaredScalarArgClash (env: TypeEnv) (tFunc: TypedExpr) (argTys: IRType list) : (int * string * int option) option =
    match declaredScalarsOfCallee env tFunc with
    | Some (ps, _, names) ->
        let annot (i: int) = if i < ps.Length then ps[i] else None
        // a pack parameter (`Poly<..>`) takes every argument from its position on
        let packAt = ps |> List.tryFindIndex (function Some (TyPoly _) -> true | _ -> false)
        argTys |> List.indexed |> List.tryPick (fun (i, aTy) ->
            let t =
                match packAt with
                | Some k when i >= k -> (match ps[k] with Some (TyPoly inner) -> Some inner | other -> other)
                | _ -> annot i
            match t with
            | Some te ->
                (match declaredZeroClash env names te aTy with
                 | Some (n, true) when packAt.IsNone || i < packAt.Value ->
                     Some (i, n, Some (concreteRankOf env.Shared.Subst aTy |> Option.defaultValue 1))
                 | Some (n, _) -> Some (i, n, None)
                 | None -> None)
            | None -> None)
    | None -> None

/// The declared scalar a body's type breaks at the return: the variable's name.
let internal declaredScalarReturnClash (env: TypeEnv) (decl: (TypeExpr option list * TypeExpr option * Set<string>) option)
                                       (bodyTy: IRType) : string option =
    match decl with
    | Some (_, Some rt, names) -> declaredZeroClash env names rt bodyTy |> Option.map fst
    | _ -> None
/// THE MIXING RULE (formalism 2.4): which operand of a binary arithmetic op
/// or comparison over the elements `le` and `re` would be converted
/// IMPLICITLY -- None when nothing is. Blade converts nothing implicitly:
///   * an integer beside a float or a complex is refused, literal or not
///     (`1` is an integer, `1.0` a float -- the decimal point is the class);
///   * two widths of one class (Float32 / Float64, Int32 / Int64,
///     Complex64 / Complex128) are refused unless one side is a LITERAL,
///     which adapts to its partner's width (`a32 * 1.0` is Float32,
///     `i32 + 1` is Int32);
///   * a real beside a complex is the exact embedding when the real is the
///     complex's component width (Float64 with Complex128, Float32 with
///     Complex64) or a float literal; any other width is refused.
/// `lLit` / `rLit`: the operand is a numeric literal (optionally negated).
/// Answers `Some true` when the LEFT operand is the converted one (the one
/// the refusal is anchored at), `Some false` for the right.
let internal numericMixOffender (le: ElemType) (lLit: bool) (re: ElemType) (rLit: bool) : bool option =
    let cls = function
        | ETInt32 | ETInt64 | ETNat32 | ETNat64 -> Some 0
        | ETFloat32 | ETFloat64 -> Some 1
        | ETComplex64 | ETComplex128 -> Some 2
        | _ -> None
    let narrow = function ETInt32 | ETNat32 | ETFloat32 | ETComplex64 -> true | _ -> false
    if le = re then None
    else
        match cls le, cls re with
        | Some lc, Some rc ->
            if lc = rc then
                if lLit || rLit then None
                // Unsigned beside signed: the signed one is named, so the advice
                // is `Nat64(k)`, or the other operand to its type
                elif isUnsigned le <> isUnsigned re then Some (isUnsigned re)
                else Some (narrow le)
            elif lc = 0 then Some true
            elif rc = 0 then Some false
            else
                // A real beside a complex.
                let realIsLeft = (lc = 1)
                let realE, realLit, cplxE = if realIsLeft then le, lLit, re else re, rLit, le
                let exact = (realE = ETFloat64 && cplxE = ETComplex128) || (realE = ETFloat32 && cplxE = ETComplex64)
                if exact || realLit then None
                elif narrow realE then Some realIsLeft
                else Some (not realIsLeft)
        | _ -> None

/// A numeric literal operand (`2`, `2.5`, `-1`).
/// Round 6: any LITERAL-ONLY operand (`2`, `-1`, `1.0 / 3.0`, `sqrt(2.0)`),
/// read structurally (isLiteralOnly is the typed twin the seams retype with).
let internal isNumericLiteralOperand (e: TypedExpr) : bool =
    let rec go (k: TypedExprKind) =
        match k with
        | TExprLit (LitInt _ | LitFloat _) -> true
        | TExprUnaryOp ((OpNeg | OpMath _), inner) -> go inner.Kind
        | TExprBinOp (Elementwise, (OpAdd | OpSub | OpMul | OpDiv | OpMod | OpCaret | OpMath2 _), l, r) -> go l.Kind && go r.Kind
        | TExprComplexLit (re, im) -> go re.Kind && go im.Kind
        | _ -> false
    go e.Kind

/// Record an unannotated, non-static `let NAME = <integer literal-only>` whose
/// value took the default width Int32 (SharedTables.IntDefaultLets), so a
/// refusal of NAME beside an Int64 can say which binding fixed the width and
/// offer the annotation (design-finding note 6, option 1). Every user let path
/// (top-level, block) calls it once its binder id is known.
let internal noteIntDefaultLet (env: TypeEnv) (binding: Binding) (varId: IRId) (tValue: TypedExpr) =
    match binding.Pattern.Kind, binding.Type, binding.Mutability with
    | PatternKind.PatVar name, None, (BindLet | BindMut) when not (name.StartsWith "__") ->
        if isLiteralOnly env.Shared.Subst tValue
           && IR.stripUnits (env.Shared.Subst.Resolve tValue.Type) = IRTScalar ETInt32 then
            let rec text (k: TypedExprKind) =
                match k with
                | TExprLit (LitInt n) -> Some (string n)
                | TExprUnaryOp (OpNeg, inner) -> text inner.Kind |> Option.map (fun s -> "-" + s)
                | _ -> None
            let keyword = if binding.Mutability = BindMut then "let mut" else "let"
            env.Shared.IntDefaultLets[varId] <- (keyword, text tValue.Kind |> Option.defaultValue "...")
    | _ -> ()

/// The refusal message of the mixing rule, anchored at `offender` (element
/// `oe`) beside a partner of element `pe`. `opName` is the operator as
/// written; the advice names the operand when it is a plain variable.
/// `fixedBy`: the offender is a variable an unannotated integer-literal `let`
/// gave the default width (noteIntDefaultLet) -- its keyword and value.
let internal numericMixMessage (opName: string) (offender: TypedExpr) (oe: ElemType) (offIsArray: bool)
                               (pe: ElemType) (fixedBy: (string * string) option) : string =
    let oS = ppIRType (IRTScalar oe)
    let pS = ppIRType (IRTScalar pe)
    let isInt = function ETInt32 | ETInt64 | ETNat32 | ETNat64 -> true | _ -> false
    let rec litText (k: TypedExprKind) =
        match k with
        | TExprLit (LitInt n) when oe = ETNat64 -> Some (string (uint64 n))
        | TExprLit (LitInt n) -> Some (string n)
        | TExprLit (LitFloat f) -> Some (f.ToString("R", System.Globalization.CultureInfo.InvariantCulture))
        | TExprUnaryOp (OpNeg, inner) -> litText inner.Kind |> Option.map (fun s -> "-" + s)
        | _ -> None
    let operandName =
        match offender.Kind with
        | TExprVar (n, _, _) when not (n.StartsWith "__") -> n
        | _ -> if offIsArray then "xs" else "x"
    let article (s: string) = if s.StartsWith "I" then "an" else "a"
    // An INDEX VALUE (`i: Nat<I>`, a cast `(1 : I)`) is an integer carrying
    // its index type (G289): named as such, never as a literal to respell.
    let tagOf (t: IRType) =
        match IR.stripUnits t with
        | IRTIdxTagged (_, IRefNamed n) -> Some n
        | IRTIdxTagged (_, IRefAnon _) -> Some "an anonymous index type"
        | _ -> None
    let indexTag =
        match IR.stripUnits offender.Type with
        | ArrayElem arr -> tagOf arr.ElemType
        | t -> tagOf t
    let litText (k: TypedExprKind) = if indexTag.IsSome then None else litText k
    let what =
        match indexTag with
        | Some tag when not offIsArray -> $"an index value of {tag} (an {oS})"
        | Some tag -> $"an array of index values of {tag} ({oS} elements)"
        | None ->
        match litText offender.Kind with
        | Some lit -> $"the {oS} literal `{lit}`"
        | None -> if offIsArray then $"an array of {oS} elements" else $"{article oS} {oS} value"
    let head = $"implicit numeric conversion: {what} meets {article pS} {pS} operand in `{opName}`, and Blade converts nothing implicitly"
    match litText offender.Kind with
    | Some lit when isInt oe && not (isInt pe) ->
        let fl = lit + ".0"
        $"{head} -- `{lit}` is an integer literal and `{fl}` the float one: write `{fl}`."
    | Some _ ->
        $"{head}: write the literal in the other operand's type, or convert the other operand with the type in call position, {oS}(...)."
    | None when isInt oe && not (isInt pe) ->
        $"{head} (`1` is an integer, `1.0` a float). Convert it with the type in call position -- {pS}({operandName}) -- or, for integer arithmetic, convert the other operand (Int64(floor(x)))."
    | None when isInt oe && isInt pe && fixedBy.IsSome ->
        // A NAMED integer literal (note 6): the binding fixed the default width.
        let (keyword, value) = fixedBy.Value
        $"{head}. `{operandName}` is {article oS} {oS} because `{keyword} {operandName} = {value}` gives an integer literal the default width, {oS}, when nothing in the binding fixes another. Write `{keyword} {operandName}: {pS} = {value}`, or convert at the use with the type in call position, {pS}({operandName})."
    | None ->
        $"{head}. Convert one of them with the type in call position -- {pS}({operandName}) -- or the other operand to {oS}."

/// Does the operator compute a value from two values: arithmetic, a comparison, a
/// logical operator? (The others build and combine computations.)
let internal isValueOperator (op: BinOp) : bool =
    match op with
    | OpAdd | OpSub | OpMul | OpDiv | OpMod | OpCaret
    | OpEq | OpNeq | OpLt | OpLe | OpGt | OpGe | OpAnd | OpOr -> true
    | _ -> false

/// The operators the mixing rule judges, as written: arithmetic (except `^`,
/// whose exponent is polymorphic) and the comparisons.
let internal binOpMixName (op: BinOp) : string option =
    match op with
    | OpAdd -> Some "+" | OpSub -> Some "-" | OpMul -> Some "*" | OpDiv -> Some "/" | OpMod -> Some "%"
    | OpEq -> Some "==" | OpNeq -> Some "!=" | OpLt -> Some "<" | OpLe -> Some "<="
    | OpGt -> Some ">" | OpGe -> Some ">="
    | _ -> None

/// The ELEMENT an operand contributes to the mixing rule, and whether the
/// operand is an array: a scalar's own type, an array's element, or the
/// target of an element cast whose shape is still open (`Float64(x)` over a
/// generic `x: T` -- its element is known even where its rank is not). None
/// for anything else (an open variable, an index value, a tuple...).
let internal operandMixElem (env: TypeEnv) (t: IRType) : (ElemType * bool) option =
    match IR.stripUnits (env.Shared.Subst.Resolve t) with
    | IRTScalar et -> Some (et, false)
    // A count (`extents(a)`) is an integer, and so is a position of a named
    // index type (a `range<I>` kernel parameter): `Float64(i)` reads it out.
    | IRTNat _ -> Some (ETInt64, false)
    | IRTIdxTagged (inner, _) ->
        (match IR.stripUnits (env.Shared.Subst.Resolve inner) with
         | IRTScalar et -> Some (et, false)
         | _ -> None)
    | ArrayElem arr ->
        (match IR.stripUnits (env.Shared.Subst.Resolve arr.ElemType) with
         | IRTScalar et -> Some (et, true)
         // An array of index values (`range<I>`, a key column) holds integers.
         | IRTIdxTagged (inner, _) ->
             (match IR.stripUnits (env.Shared.Subst.Resolve inner) with
              | IRTScalar et -> Some (et, true)
              | _ -> None)
         | _ -> None)
    | IRTInfer v ->
        (match env.Shared.Subst.GetElemCast v, env.Shared.Subst.GetDerived v with
         | Some (_, tgt), _ -> Some (tgt, false)
         // `real(c)` and `imag(c)` where the kernel's cells are known, `arg(c)` anywhere (Subst.ProjectionVar)
         | None, Some (_, (ComplexPart | ComplexAngle)) -> env.Shared.Subst.GetElemHint v |> Option.map (fun et -> (et, false))
         | _ -> None)
    | _ -> None

/// THE NUMBERS-ONLY RULE (formalism 2.4; the user's ruling of 2026-11-14:
/// "`true` is a boolean and is not compatible without type casting").
/// Arithmetic is defined on numbers only. What a NON-NUMERIC operand is, for
/// the rule: a Bool, a String, the unit value, a struct, a sum-type value, a
/// tuple, a function -- or an array of any of them (`kind` names it, `isArray`
/// says it is an array's element). None for a number, an index-typed value of
/// a numeric representation (the nominal index rules judge those), a Dist (its
/// own refusal), and an operand still OPEN (its variable is judged where it is
/// decided: the post-zonk sweep for a kernel parameter, the call for a generic
/// signature variable).
type internal NonNumericOperand = { NKind: string; NWhat: string; NIsArray: bool }

let rec internal nonNumericOperandOf (env: TypeEnv) (t: IRType) : NonNumericOperand option =
    let rec classify (fuel: int) (isArray: bool) (t: IRType) =
        if fuel <= 0 then None else
        let mk kind what = Some { NKind = kind; NWhat = what; NIsArray = isArray }
        match IR.stripUnits (env.Shared.Subst.Resolve t) with
        | IRTScalar ETBool -> mk "Bool" "a Bool"
        | IRTScalar ETString -> mk "String" "a String"
        | IRTScalar ETUnit -> mk "unit" "the unit value"
        | IRTScalar _ -> None
        // A string-keyed index label (`EnumIdx<["x", "y"]>`) is a String.
        | IRTIdxTagged (_, IRefNamed n)
                when (match lookupTypeDef n env with
                      | Some (TDIEnumIdx (_, _, values, _)) ->
                          not values.IsEmpty && values |> List.forall (function EVString _ -> true | _ -> false)
                      | _ -> false) ->
            mk "label" "a String label"
        | IRTIdxTagged (inner, _) when not isArray -> classify (fuel - 1) false inner
        | ArrayElem arr when not isArray -> classify (fuel - 1) true arr.ElemType
        | IRTNamed n ->
            (match lookupTypeDef n env with
             | Some (TDIStruct _) -> mk "struct" $"a {Blade.Types.TypeOrigins.sourceName n} struct"
             | Some (TDIVariant _) -> mk "variant" $"a {Blade.Types.TypeOrigins.sourceName n} value"
             | _ -> None)
        | IRTTuple _ -> mk "tuple" "a tuple"
        | FuncElem _ when not isArray -> mk "function" "a function"
        | _ -> None
    classify 4 false t

/// What a KNOWN non-Bool operand is, for the logical operators' mirror of the
/// numbers-only rule (`1 && 2`, `!1`): a number (or an array of numbers), or a
/// non-numeric value other than a Bool. None for a Bool (or an array of
/// Bools: `&&` lifts over masks) and for an operand still open.
let internal nonBoolOperandOf (env: TypeEnv) (t: IRType) : string option =
    match operandMixElem env t with
    | Some (et, isArr) when litClassOf et >= 0 ->
        let s = ppIRType (IRTScalar et)
        let art = if s.StartsWith "I" then "an" else "a"
        Some (if isArr then $"an array of {s} elements" else $"{art} {s}")
    | _ ->
        match nonNumericOperandOf env t with
        | Some n when n.NKind <> "Bool" -> Some n.NWhat
        | _ -> None

/// `%` is the remainder of two integers or of two floats of one width (formalism 2.4:
/// C's fmod, the owner's ruling, G843); a complex number has none. What an operand of
/// `%` is when it is a KNOWN complex, or an array of them; None otherwise.
let internal complexOperandOf (env: TypeEnv) (t: IRType) : string option =
    match operandMixElem env t with
    | Some (et, isArr) when litClassOf et >= 2 ->
        let s = ppIRType (IRTScalar et)
        Some (if isArr then $"an array of {s} elements" else $"a {s}")
    | _ -> None

/// The refusal of `%` over complex numbers, `subject` naming what meets them.
let internal complexModuloMessage (subject: string) (what: string) : string =
    $"`%%` is the remainder of two integers or two floats: {subject} {what}, and a complex number has none -- "
    + "take it of a component, `real(z) % m`."

/// The numbers-only rule over one operator node: `Some (leftIsOffender,
/// message)` when an arithmetic operator (`+ - * / % ^`, elementwise or
/// outer) has a non-numeric operand -- `+` between two Strings is
/// concatenation and stays -- or a COMPARISON meets a non-numeric operand
/// beside a NUMBER (`true == 1`, `"a" < 2`: a comparison converts nothing
/// either). Comparisons between two Bools, two Strings, two tuples are
/// untouched. BL3001 (TypeMismatchErr) at both call sites.
let internal judgeNonNumericOperand (env: TypeEnv) (op: BinOp) (l: TypedExpr) (r: TypedExpr) : (bool * string) option =
    let opName =
        match op with
        | OpAdd -> "+" | OpSub -> "-" | OpMul -> "*" | OpDiv -> "/" | OpMod -> "%" | OpCaret -> "^"
        | OpEq -> "==" | OpNeq -> "!=" | OpLt -> "<" | OpLe -> "<=" | OpGt -> ">" | OpGe -> ">="
        | OpAnd -> "&&" | OpOr -> "||"
        | _ -> "this operator"
    let isArith = match op with OpAdd | OpSub | OpMul | OpDiv | OpMod | OpCaret -> true | _ -> false
    let isCmp = match op with OpEq | OpNeq | OpLt | OpLe | OpGt | OpGe -> true | _ -> false
    let numeric (t: IRType) =
        match operandMixElem env t with
        | Some (et, _) -> litClassOf et >= 0
        | None -> false
    let cl = nonNumericOperandOf env l.Type
    let cr = nonNumericOperandOf env r.Type
    let operandName (e: TypedExpr) =
        match e.Kind with
        | TExprVar (n, _, _) when not (n.StartsWith "__") -> Some n
        | _ -> None
    let advice (n: NonNumericOperand) (e: TypedExpr) =
        let nm = operandName e |> Option.defaultValue (if n.NIsArray then "m" else "b")
        match n.NKind with
        | "Bool" when n.NIsArray ->
            $"convert it explicitly with a numeric cast -- `Int64({nm})` / `Float64({nm})` is 1 or 0 cell by cell, and `reduce(Int64({nm}), (+))` counts the true cells"
        | "Bool" -> $"convert it explicitly with a numeric cast -- `Int64({nm})` or `Float64({nm})` is 1 or 0"
        | "String" -> "`+` joins two Strings; no other arithmetic is defined on a String"
        | "struct" -> "apply the operator to its fields (`p.a + q.a`)"
        | "variant" -> "match on it and compute with its payload"
        | "tuple" -> "apply the operator to its components (`t[0] + u[0]`)"
        | "function" -> "call it first"
        | _ -> "compute with a number instead"
    let describe (n: NonNumericOperand) =
        if n.NIsArray then $"an array whose elements are {n.NWhat.Substring(n.NWhat.IndexOf ' ' + 1)}s"
        else n.NWhat
    let refuse (leftOff: bool) (n: NonNumericOperand) (e: TypedExpr) =
        Some (leftOff,
              $"arithmetic is defined on numbers only: `{opName}` meets {describe n}, which is not a number, and "
              + $"Blade converts nothing implicitly -- {advice n e}.")
    // A COMPLEX number has no remainder and no order (G843, G845): g++ has neither
    // operator.
    let complexSide () =
        let isComplex (e: TypedExpr) =
            match operandMixElem env e.Type with
            | Some ((ETComplex64 | ETComplex128), _) -> true
            | _ -> false
        if isComplex l then Some true elif isComplex r then Some false else None
    let complexRefusal =
        match op with
        | OpMod ->
            complexSide () |> Option.map (fun leftOff ->
                (leftOff, "`%` is the remainder of two integers or two floats: a complex number has none -- take it of a component, `real(z) % m`"))
        | OpLt | OpLe | OpGt | OpGe ->
            complexSide () |> Option.map (fun leftOff ->
                (leftOff, $"complex numbers have no order, so `{opName}` does not compare them -- compare a real number of them, `abs(z)` or `real(z)`"))
        | _ -> None
    if complexRefusal.IsSome && cl.IsNone && cr.IsNone then complexRefusal
    elif isArith then
        // A String beside an operand still OPEN (a generic parameter, a kernel
        // parameter) may be concatenation: judged where the operand is decided
        // (the post-zonk sweep; the IRValidate backstop for a generic instance).
        let openOperand (t: IRType) =
            match IR.stripUnits (env.Shared.Subst.Resolve t) with
            | IRTInfer _ -> true
            | ArrayElem arr -> (IR.stripUnits (env.Shared.Subst.Resolve arr.ElemType)).IsIRTInfer
            | _ -> false
        let concat =
            op = OpAdd
            && (match cl, cr with
                | Some { NKind = "String" }, Some { NKind = "String" } -> true
                | Some { NKind = "String" }, None -> openOperand r.Type
                | None, Some { NKind = "String" } -> openOperand l.Type
                | _ -> false)
        if concat then None
        else
            match cl, cr with
            | Some n, _ -> refuse true n l
            | _, Some n -> refuse false n r
            | _ -> None
    elif isCmp then
        let cmpRefuse (leftOff: bool) (n: NonNumericOperand) (e: TypedExpr) (other: TypedExpr) =
            let oS =
                match operandMixElem env other.Type with
                | Some (et, _) -> ppIRType (IRTScalar et)
                | None -> "number"
            let art = if oS.StartsWith "I" then "an" else "a"
            Some (leftOff,
                  $"a comparison converts nothing: `{opName}` meets {describe n} and {art} {oS}, and a "
                  + $"{n.NKind} is not a number -- {advice n e}.")
        match cl, cr with
        | Some n, None when numeric r.Type -> cmpRefuse true n l r
        | None, Some n when numeric l.Type -> cmpRefuse false n r l
        | _ -> None
    elif op = OpAnd || op = OpOr then
        // The rule's mirror (formalism 2.4): a logical operator takes Bools
        // only, as `if 1 then ..` already refuses a number for its condition.
        let refuseLogic (leftOff: bool) (what: string) =
            Some (leftOff,
                  $"a logical operator takes Bools only: `{opName}` meets {what}, which is not a Bool, and Blade "
                  + "converts nothing implicitly -- compare it explicitly (`n != 0`).")
        match nonBoolOperandOf env l.Type, nonBoolOperandOf env r.Type with
        | Some w, _ -> refuseLogic true w
        | _, Some w -> refuseLogic false w
        | _ -> None
    else None

/// The mirror rule for `!` (formalism 2.4): Some message when the operand is
/// known not to be a Bool (`!1`).
let internal judgeNonBoolNot (env: TypeEnv) (operand: TypedExpr) : string option =
    nonBoolOperandOf env operand.Type
    |> Option.map (fun what ->
        $"a logical operator takes Bools only: `!` meets {what}, which is not a Bool, and Blade converts nothing "
        + "implicitly -- compare it explicitly (`n == 0`).")
/// The numbers-only rule for a NEGATION (`-x`, `-xs`): Some message when the
/// operand is not a number.
let internal judgeNonNumericNegation (env: TypeEnv) (operand: TypedExpr) : string option =
    match nonNumericOperandOf env operand.Type with
    | Some n ->
        let what = if n.NIsArray then $"an array whose elements are {n.NWhat.Substring(n.NWhat.IndexOf ' ' + 1)}s" else n.NWhat
        let tail =
            match n.NKind with
            | "Bool" -> "negate a Bool with `!`, or convert it explicitly first (`-Int64(b)`)"
            | "struct" -> "negate its fields"
            | "tuple" -> "negate its components"
            | _ -> "negate a number instead"
        Some $"arithmetic is defined on numbers only: `-` meets {what}, which is not a number, and Blade converts nothing implicitly -- {tail}."
    | None -> None

/// ROUND 6, THE OPERATOR-PARTNER SEAM (formalism 2.4): a literal-only operand
/// takes the width its partner fixes, within its class, widening or narrowing
/// (`x64 * 0.1` computes 0.1 as a Float64, `a32 * 1.0` stays Float32, `i32 + 1`
/// is Int32, `n == 3` over a count is Int64). Beside a still-OPEN partner (a
/// generic signature variable, an unannotated kernel parameter) it takes the
/// class's WIDE width, the representation IRMono.adaptFloatLiteralsModule
/// narrows per instance once the partner is concrete. Two literal-only
/// operands keep their defaults, the narrower widened to the wider (a join,
/// not an adaptation: `1.0 / 3.0` stays defaulted). `^`: the exponent is
/// polymorphic -- an integer exponent never fixes the base and is itself
/// fixed at Int64 (its width carries no meaning); a same-class exponent and
/// base fix each other. Run BEFORE the mixing judgment, so it judges adapted
/// operands. Anything not literal-only is returned unchanged.
let internal adaptLiteralOperands (env: TypeEnv) (op: BinOp) (tL: TypedExpr) (tR: TypedExpr) : TypedExpr * TypedExpr =
    let subst = env.Shared.Subst
    // A defaulted literal does not FIX a synthesized binding's width.
    // Keep both operands on its open width variable so chained arithmetic
    // (`let __b = 1.0 * __a`) stays flexible until a real value fixes it.
    // Join the literal seeds first: an oversized leaf must still refuse a
    // later narrow partner instead of being silently retagged at that width.
    let flexible (t: TypedExpr) =
        match IR.stripUnits (subst.Resolve t.Type) with
        | IRTInfer v when subst.IsWideDefault v ->
            subst.GetLiteralDefault v |> Option.map (fun le -> v, le)
        | _ -> None
    let keepFlexible (v: int) (seed: ElemType) (lit: TypedExpr) (le: ElemType) =
        match widerOfClass seed le with
        | Some w ->
            subst.SetLiteralDefault(v, w)
            retypeLiteralOnly subst w lit
            |> Option.map (typeLiteralOnlyAs (IRTInfer v))
            |> Option.defaultValue lit
        | None -> lit
    let tL, tR =
        if op = OpCaret then tL, tR else
        match flexible tL, flexible tR with
        | Some (lv, le), Some (rv, re) when litClassOf le = litClassOf re ->
            if lv <> rv then unify subst (IRTInfer lv) (IRTInfer rv) |> ignore
            tL, tR
        | Some (v, seed), None ->
            match literalOnlyElem subst tR with
            | Some le when litClassOf seed = litClassOf le -> tL, keepFlexible v seed tR le
            | _ -> tL, tR
        | None, Some (v, seed) ->
            match literalOnlyElem subst tL with
            | Some le when litClassOf seed = litClassOf le -> keepFlexible v seed tL le, tR
            | _ -> tL, tR
        | _ -> tL, tR
    // A fixed non-literal partner supplies the eventual width, including
    // when the flexible operand is an arithmetic result rather than a name.
    let bindFlexible (t: TypedExpr) (partner: TypedExpr) =
        match flexible t with
        | Some (v, _) when (literalOnlyElem subst partner).IsNone ->
            (match subst.GetLiteralDefault v, IR.stripUnits (subst.Resolve partner.Type) with
             | Some le, (IRTScalar pe | ArrayElem { ElemType = IRTScalar pe })
                    when litClassOf pe = litClassOf le ->
                 match unify subst (IRTInfer v) (IRTScalar pe) with
                 | Ok () -> ()
                 | Error _ ->
                     // The seed contains a leaf that cannot fit this width.
                     // Make its own width concrete so the ordinary mixing
                     // judgment refuses the fixed narrow partner below.
                     subst.Bind(v, IRTScalar le)
             | _ -> ())
        | _ -> ()
    (match op with
     | OpCaret -> ()
     | _ ->
         bindFlexible tL tR
         bindFlexible tR tL)
    let loL = literalOnlyElem subst tL
    let loR = literalOnlyElem subst tR
    // What the partner fixes: Some (Choice1Of2 et) a concrete element, Some
    // (Choice2Of2 ()) an open one, None nothing (bool, string, tuple...).
    let partner (t: TypedExpr) : Choice<ElemType, unit> option =
        let ofElem (u: IRType) =
            match IR.stripUnits (subst.Resolve u) with
            | IRTScalar et when litClassOf et >= 0 -> Some (Choice1Of2 et)
            | IRTNat _ -> Some (Choice1Of2 ETInt64)
            | IRTIdxTagged (inner, _) ->
                (match IR.stripUnits (subst.Resolve inner) with
                 | IRTScalar et when litClassOf et >= 0 -> Some (Choice1Of2 et)
                 | IRTNat _ | IRTInfer _ -> Some (Choice1Of2 ETInt64)
                 | _ -> None)
            | IRTInfer v ->
                (match subst.GetElemCast v with
                 | Some (_, tgt) when litClassOf tgt >= 0 -> Some (Choice1Of2 tgt)
                 | Some _ -> None
                 | None when (subst.GetLiteralDefault v).IsNone ->
                     // G114: an open kernel parameter whose map operand's
                     // element is known (an element hint) fixes the width
                     // its literal partners take; its rank stays open.
                     (match subst.GetElemHint v with
                      | Some h -> Some (Choice1Of2 h)
                      | None -> Some (Choice2Of2 ()))
                 | None -> None)
            | _ -> None
        match IR.stripUnits (subst.Resolve t.Type) with
        | ArrayElem arr -> ofElem arr.ElemType
        | u -> ofElem u
    let retype (target: ElemType) (e: TypedExpr) =
        retypeLiteralOnly subst target e |> Option.defaultValue e
    let adaptTo (lo: TypedExpr) (loE: ElemType) (p: Choice<ElemType, unit> option) =
        let cls = litClassOf loE
        match p with
        | Some (Choice1Of2 pe) ->
            if litClassOf pe = cls then retype pe lo
            elif cls = 1 && litClassOf pe = 2 then
                retype (if pe = ETComplex64 then ETFloat32 else ETFloat64) lo
            else lo
        | Some (Choice2Of2 ()) ->
            (match wideOfClass cls with
             | Some w -> retype w lo
             | None -> lo)
        | None -> lo
    match op with
    | OpCaret ->
        // Exponent first: an integer literal-only exponent is fixed at Int64.
        let tR =
            match loR with
            | Some re when litClassOf re = 0 -> retype ETInt64 tR
            | _ -> tR
        let loR = literalOnlyElem subst tR
        (match loL, loR with
         | Some le, Some re when litClassOf re = 0 -> ignore le; (tL, tR)
         | Some le, Some re ->
             (match widerOfClass le re with
              | Some w -> (retype w tL, retype w tR)
              | None -> (tL, tR))
         | Some le, None ->
             (match partner tR with
              | Some (Choice1Of2 pe) when litClassOf pe = litClassOf le -> (adaptTo tL le (partner tR), tR)
              | _ -> (tL, tR))
         | None, Some re -> (tL, adaptTo tR re (partner tL))
         | None, None -> (tL, tR))
    | OpAdd | OpSub | OpMul | OpDiv | OpMod
    | OpEq | OpNeq | OpLt | OpLe | OpGt | OpGe | OpMath2 _ ->
        (match loL, loR with
         | Some le, None -> (adaptTo tL le (partner tR), tR)
         | None, Some re -> (tL, adaptTo tR re (partner tL))
         | Some le, Some re ->
             (match widerOfClass le re with
              | Some w when w <> le || w <> re -> (retype w tL, retype w tR)
              | _ -> (tL, tR))
         | None, None -> (tL, tR))
    | _ -> (tL, tR)

/// G531: an INTEGER `let static` name adapts its width like a literal (formalism
/// 2.4), so beside a partner of the other integer width, or (when it fits both) of
/// a width not known yet, it is the literal it stands for: the literal rules give it the partner's
/// width, refuse a value that does not fit, and settle an open partner later.
/// (Accepted without being retyped, `len - x` over an Int64 x kept the static's
/// Int32 and wrapped.) Beside a literal or a partner of its own width it stays the
/// name. Of two statics the narrower one adapts, and a signed one to an unsigned. A name that a parameter or a local
/// shadows is not in env.StaticValues. The IDE's references are told of the name.
let internal staticOperandsAsLiterals (env: TypeEnv) (op: BinOp) (tL: TypedExpr) (tR: TypedExpr) : TypedExpr * TypedExpr =
    let subst = env.Shared.Subst
    // Some (Some w) = that integer width, Some None = open, None = no integer.
    let rec width (t: IRType) =
        match IR.stripUnits (subst.Resolve t) with
        | IRTScalar ((ETInt32 | ETInt64 | ETNat32 | ETNat64) as et) -> Some (Some et)
        | IRTNat _ -> Some (Some ETInt64)
        | IRTIdxTagged (inner, _) ->
            (match IR.stripUnits (subst.Resolve inner) with
             | IRTScalar ((ETInt32 | ETInt64 | ETNat32 | ETNat64) as et) -> Some (Some et)
             | _ -> Some (Some ETInt64))
        | ArrayElem arr -> width arr.ElemType
        | IRTInfer v when (subst.GetLiteralDefault v).IsNone ->
            (match subst.GetElemCast v, subst.GetElemHint v with
             | Some (_, ((ETInt32 | ETInt64 | ETNat32 | ETNat64) as et)), _ | None, Some ((ETInt32 | ETInt64 | ETNat32 | ETNat64) as et) -> Some (Some et)
             | None, None -> Some None
             | _ -> None)
        | _ -> None
    let constant (e: TypedExpr) =
        match e.Kind, IR.stripUnits (subst.Resolve e.Type) with
        | TExprVar (n, id, _), IRTScalar ((ETInt32 | ETInt64 | ETNat32 | ETNat64) as et) ->
            (match Map.tryFind n env.StaticValues |> Option.map StaticEval.normalizeStatic with
             | Some (StaticEval.SVInt v) -> Some (et, id, v, false)
             // (from 2^63 up: the 64 bits of a literal past Int64's range)
             | Some (StaticEval.SVNat64 v) -> Some (et, id, int64 v, true)
             | _ -> None)
        | _ -> None
    let against (e: TypedExpr) (partner: TypedExpr) =
        match constant e with
        | Some (own, id, v, wide) when (literalOnlyElem subst partner).IsNone
                                       && (match width partner.Type with
                                           | Some (Some w) ->
                                               w <> own && (own = ETInt32 || (constant partner).IsNone
                                                            || (isUnsigned w && (own = ETNat32 || own = ETInt64)))
                                           // (a value only Int64 holds fixes an open partner at Int64)
                                           | Some None -> not wide && LiteralDefaults.intFits ETInt32 v
                                           | None -> false) ->
            IdeDeductions.addStaticUse id e.Span
            if wide then
                let span = { e.Span with StartLine = e.Span.StartLine }
                WideIntLiterals.record span
                { e with Kind = TExprLit (LitInt v); Span = span }
            else
            let lit n = { e with Kind = TExprLit (LitInt n) }
            if v < 0L && v > System.Int64.MinValue then { e with Kind = TExprUnaryOp (OpNeg, lit -v) } else lit v
        | _ -> e
    match op with
    | OpAdd | OpSub | OpMul | OpDiv | OpMod
    | OpEq | OpNeq | OpLt | OpLe | OpGt | OpGe -> against tL tR, against tR tL
    | _ -> tL, tR

/// ROUND 6 (lead ruling): a literal adapts to its partner's width ONLY when
/// its value fits that width -- `i32 + 3000000000`, or a float literal beside a
/// Float32 that would overflow it or round a nonzero value to zero or a
/// subnormal, is refused (the BL3020 family), never answered by widening the
/// variable. `Some (literalIsLeft, message)` for such an operator.
let internal literalFitRefusal (env: TypeEnv) (op: BinOp) (tL: TypedExpr) (tR: TypedExpr) : (bool * string) option =
    let subst = env.Shared.Subst
    let partnerElem (t: TypedExpr) =
        match IR.stripUnits (subst.Resolve t.Type) with
        | ArrayElem a ->
            (match IR.stripUnits (subst.Resolve a.ElemType) with
             | IRTScalar et -> Some et
             | _ -> None)
        | IRTScalar et -> Some et
        // G114: a hinted open kernel parameter fixes its literal partners'
        // width (adaptLiteralOperands), so a literal that does not fit it is
        // refused exactly as beside the concrete width (Codex review round 1).
        | IRTInfer v when (subst.GetElemCast v).IsNone && (subst.GetLiteralDefault v).IsNone -> subst.GetElemHint v
        | _ -> None
    let judge (lo: TypedExpr) (partner: TypedExpr) =
        match literalOnlyElem subst lo, partnerElem partner with
        | Some le, Some pe when (literalOnlyElem subst partner).IsNone ->
            let target =
                if litClassOf pe = litClassOf le then Some pe
                elif litClassOf le = 1 && litClassOf pe = 2 then Some (if pe = ETComplex64 then ETFloat32 else ETFloat64)
                else None
            (match target with
             | Some w when (retypeLiteralOnly subst w lo).IsNone ->
                 let opName =
                     match op with
                     | OpAdd -> "+" | OpSub -> "-" | OpMul -> "*" | OpDiv -> "/" | OpMod -> "%"
                     | OpEq -> "==" | OpNeq -> "!=" | OpLt -> "<" | OpLe -> "<=" | OpGt -> ">" | OpGe -> ">="
                     | OpCaret -> "^" | OpMath2 n -> n | _ -> "this operator"
                 let wS = ppIRType (IRTScalar w)
                 Some ($"implicit numeric conversion: a literal that does not fit {wS} meets a {ppIRType (IRTScalar pe)} operand in `{opName}` -- "
                       + $"a literal takes its partner's width only when its value fits that width, and Blade never widens the partner implicitly: "
                       + "convert the partner with the wider type in call position, or write a literal that fits.")
             | _ -> None)
        | _ -> None
    match op with
    | OpCaret ->
        // Only the BASE adapts to a same-class exponent; an integer exponent
        // fixes nothing.
        (match judge tL tR with
         | Some m when (match partnerElem tR with Some pe -> litClassOf pe <> 0 | None -> false) -> Some (true, m)
         | _ -> None)
    | OpAdd | OpSub | OpMul | OpDiv | OpMod | OpEq | OpNeq | OpLt | OpLe | OpGt | OpGe | OpMath2 _ ->
        (match judge tL tR with
         | Some m -> Some (true, m)
         | None -> judge tR tL |> Option.map (fun m -> (false, m)))
    | _ -> None

/// ROUND 6, THE PEER SEAM (formalism 2.4): values that must share one type --
/// the branches of an `if` / the arms of a `match`, the elements of an array
/// literal -- fix each other's WIDTH within a class. A literal-only peer takes
/// the width of the first non-literal SCALAR peer of its class (`if c then
/// x64 else 0.0` is Float64); literal-only peers with no such partner join to
/// the widest of their defaults (a join: nothing fixed them, they stay
/// defaulted). The class never changes here, and nothing else is touched --
/// the unification that follows judges the result.
let internal adaptLiteralPeers (env: TypeEnv) (peers: TypedExpr list) : TypedExpr list =
    let subst = env.Shared.Subst
    let los = peers |> List.map (literalOnlyElem subst)
    if los |> List.forall Option.isNone then peers
    else
    let scalarElem (e: TypedExpr) =
        match IR.stripUnits (subst.Resolve e.Type) with
        | IRTScalar et when litClassOf et >= 0 -> Some et
        | _ -> None
    let fixedOf =
        perNumericClass (fun cls ->
            List.zip peers los |> List.tryPick (fun (p, lo) ->
                match lo with
                | None -> scalarElem p |> Option.filter (fun et -> litClassOf et = cls)
                | Some _ -> None))
    let openPeer =
        List.zip peers los |> List.exists (fun (p, lo) ->
            lo.IsNone
            && (match IR.stripUnits (subst.Resolve p.Type) with
                | IRTInfer v -> (subst.GetLiteralDefault v).IsNone && (subst.GetElemCast v).IsNone
                | _ -> false))
    let joinOf =
        perNumericClass (fun cls ->
            los |> List.choose id |> List.filter (fun et -> litClassOf et = cls)
            |> List.fold (fun acc et ->
                match acc with
                | None -> Some et
                | Some a -> widerOfClass a et) None)
    List.zip peers los |> List.map (fun (p, lo) ->
        match lo with
        | None -> p
        | Some le ->
            let cls = litClassOf le
            match fixedOf cls with
            | Some w -> retypeLiteralOnly subst w p |> Option.defaultValue p
            | None when openPeer ->
                // Beside a still-OPEN peer (a kernel parameter before its
                // apply site binds it): the class's wide width, as an operator
                // partner gives it (adaptLiteralOperands) -- or, G114, the
                // width its map operand hints for it.
                let hinted =
                    List.zip peers los |> List.tryPick (fun (p, lo) ->
                        match lo, IR.stripUnits (subst.Resolve p.Type) with
                        | None, IRTInfer v -> subst.GetElemHint v |> Option.filter (fun h -> litClassOf h = cls)
                        | _ -> None)
                (match hinted |> Option.orElse (wideOfClass cls) with
                 | Some w -> retypeLiteralOnly subst w p |> Option.defaultValue p
                 | None -> p)
            | None ->
                match joinOf cls with
                | Some w when w <> le -> retypeLiteralOnly subst w p |> Option.defaultValue p
                | _ -> p)

/// R19: the first leaf of a literal-only tree that does not fit the narrow
/// width `target` (Int32, Float32, or Complex64's Float32 components) -- the
/// literal's text, a negated literal judged whole (`-2147483648` fits Int32).
/// None when every leaf fits or the tree is not literal-only of that class.
let literalOnlyMisfit (subst: Subst) (target: ElemType) (e: TypedExpr) : string option =
    let cls = litClassOf target
    let rec go (e: TypedExpr) =
        match e.Kind with
        | TExprLit (LitInt _) when target = ETNat64 -> None
        | TExprLit (LitInt n) when WideIntLiterals.isWide e.Span -> Some (LiteralDefaults.intTextAt n e.Span)
        | TExprLit (LitInt n) when cls = 0 ->
            if LiteralDefaults.intFits target n then None else Some (LiteralDefaults.intText n)
        | TExprLit (LitFloat f) when cls >= 1 ->
            let comp = if target = ETComplex64 then ETFloat32 elif target = ETComplex128 then ETFloat64 else target
            if LiteralDefaults.floatLiteralFits comp f e.Span then None else Some (LiteralDefaults.floatTextAt f e.Span)
        | TNegIntLit n when cls = 0 ->
            if LiteralDefaults.intFits target (-n) then None else Some ("-" + LiteralDefaults.intText n)
        | TExprUnaryOp (OpNeg, ({ Kind = TExprLit (LitFloat _) } as x)) -> go x |> Option.map (fun t -> "-" + t)
        | TExprUnaryOp (_, x) -> go x
        | TExprBinOp (Elementwise, OpCaret, l, _) when cls = 0 -> go l
        | TExprBinOp (_, _, l, r) -> go l |> Option.orElseWith (fun () -> go r)
        | TExprComplexLit (re, im) -> go re |> Option.orElseWith (fun () -> go im)
        | _ -> None
    match target with
    | ETInt32 | ETNat32 | ETNat64 | ETFloat32 | ETComplex64 ->
        (match literalOnlyElem subst e with
         | Some le when litClassOf le = cls || (cls = 2 && litClassOf le = 1) ->
             // an unsigned type also judges the expression's VALUE: `0 - 5` has two
             // fitting literals, and no unsigned type has -5
             go e |> Option.orElseWith (fun () ->
                 match literalOnlyValue e with
                 | Some (Choice1Of2 v) when leavesUnsigned target e -> Some (string v)
                 | _ -> None)
         | _ -> None)
    // (Int64 holds every literal but one past its range)
    | ETInt64 when literalOnlyElem subst e = Some ETNat64 -> go e
    | _ -> None

/// R29, THE ONE PEER JUDGMENT (formalism 2.4): the branches of an `if`, the
/// arms of a `match` and the cells of an array literal fix each other's
/// width (adaptLiteralPeers); a literal-only peer whose class has a fixed
/// non-literal scalar width it does not FIT is refused here, BL3020 at the
/// literal, by the same predicate and message every literal site uses
/// (literalOnlyMisfit, LiteralDefaults.misfitMessage) -- not left at its own
/// width for the join to widen (a `match`) or refuse as a bare mismatch.
let internal peerLiteralMisfit (env: TypeEnv) (target: ElemType) (peer: TypedExpr) : TypeError option =
    match literalOnlyMisfit env.Shared.Subst target peer with
    | Some text ->
        if peer.Span.StartLine > 0 then setCurrentExprSpan peer.Span
        Some (ImplicitNumericMix (LiteralDefaults.misfitMessage target text))
    | None -> None

/// The element types a kernel parameter is HINTED with (Subst.SetElemHint: the
/// element of the operand it meets, known before the kernel's body is typed). Not
/// Int64: it is what an open integer partner already gives, and a position's type.
let internal hintableElem (et: ElemType) : bool =
    match et with
    | ETInt32 | ETNat32 | ETNat64 | ETFloat32 | ETFloat64 | ETComplex64 | ETComplex128 -> true
    | _ -> false

/// Is the parameter hinted with an element narrower than its class's default? A literal
/// beside it has taken that width already; one beside any other open value is wide.
let internal hasNarrowHint (subst: Subst) (v: int) : bool =
    match subst.GetElemHint v with
    | Some (ETInt32 | ETNat32 | ETNat64 | ETFloat32 | ETComplex64) -> true
    | _ -> false

/// Is arithmetic between a value whose element is `h` and `partner`, a real scalar,
/// typed as that value (formalism 2.4)? The same width, a float literal, which takes
/// the width of what it meets, or a real beside a complex: its own component width
/// keeps the element, and any other is the mixing rule's to refuse (BL3020).
let internal partnerKeepsElem (subst: Subst) (h: ElemType) (partner: TypedExpr) : bool =
    match literalOnlyElem subst partner with
    | Some le -> litClassOf le = 1 && litClassOf h >= 1 || litClassOf le = 0 && litClassOf h = 0
    | None ->
        match IR.stripUnits (subst.Resolve partner.Type) with
        | IRTScalar p -> p = h || (litClassOf p = 1 && litClassOf h = 2)
        | _ -> false

/// A FLOAT literal at a place where it must be of ONE TYPE with a value still
/// open in a generic body (`if x > 0.0 then x else 0.0` over `x: T`, the seed of
/// a fold over `row: T^1`): typed as that value's variable, which every instance
/// decides; left at a width of its own it fixed the variable at Float64 for
/// every call. The call judges the instance (GOLiteralJoin) and
/// IRMono.adaptFloatLiteralsModule gives the literal its width. A kernel's own
/// parameter is open in the same way until its operand decides it: what it
/// became is judged once every type is known (joinedLiteralClash). None where the
/// value is not such a variable.
let internal joinLiteralToOpen (env: TypeEnv) (openTy: IRType) (literal: TypedExpr) : TypedExpr option =
    let subst = env.Shared.Subst
    match literalOnlyElem subst literal, IR.stripUnits (subst.Resolve openTy) with
    | Some le, (IRTInfer v as var)
        when litClassOf le = 1
             && (if subst.IsPolymorphicId v then env.CurrentGenericObligations.IsSome
                 else env.InLambdaBody && not (hasNarrowHint subst v) && not (subst.IsIndexDefault v))
             && (subst.GetLiteralDefault v).IsNone && (subst.GetElemCast v).IsNone
             && (subst.GetArityConstraint v).IsNone && (subst.GetRankLowerBound v).IsNone ->
        retypeLiteralOnly subst ETFloat64 literal
        |> Option.map (fun wide ->
            // (it is of one type with a scalar: an array instance is refused)
            subst.PinScalar v
            env.CurrentGenericObligations |> Option.iter (fun acc -> acc.Add(GOLiteralJoin (v, wide)))
            { wide with Type = var })
    | _ -> None

/// A float literal joined to an open value (joinLiteralToOpen) that the body or
/// the operand decided since: the refusal where that value is no float the
/// literal fits. None where it is still open (a call judges it, GOLiteralJoin)
/// or `e` is no float literal.
let internal joinedLiteralClash (env: TypeEnv) (e: TypedExpr) : TypeError option =
    let subst = env.Shared.Subst
    let rec floatLed (e: TypedExpr) =
        match e.Kind with
        | TExprLit (LitFloat _) -> true
        | TExprUnaryOp ((OpNeg | OpMath _), x) | TExprBinOp (Elementwise, _, x, _) -> floatLed x
        | _ -> false
    if not (floatLed e) then None else
    match IR.stripUnits (subst.Resolve e.Type) with
    | IRTInfer _ -> None
    | IRTScalar ((ETFloat32 | ETFloat64) as et) ->
        literalOnlyMisfit subst et e |> Option.map (fun text -> ImplicitNumericMix (LiteralDefaults.misfitMessage et text))
    | t when (literalOnlyElem subst { e with Type = IRTScalar ETFloat64 }).IsSome ->
        Some (TypeMismatchErr ($"a float literal and a value of type {ppIRType t} are of one type here (the arms of an `if` or a "
                               + "`match`, the cells of an array literal, or a fold and its seed), and Blade converts nothing implicitly "
                               + "(`1` is an integer, `1.0` a float)"))
    | _ -> None

/// `joinLiteralToOpen` over peers: every float literal takes the variable of the
/// first open value among them, when no value of a known float width is there.
let private joinPeersToOpen (env: TypeEnv) (peers: TypedExpr list) : TypedExpr list =
    let subst = env.Shared.Subst
    let isLiteral (p: TypedExpr) = (literalOnlyElem subst p).IsSome
    let known =
        peers |> List.exists (fun p ->
            not (isLiteral p)
            && (match IR.stripUnits (subst.Resolve p.Type) with IRTScalar _ -> true | _ -> false))
    let openPeer =
        peers |> List.tryFind (fun p ->
            not (isLiteral p) && (match IR.stripUnits (subst.Resolve p.Type) with IRTInfer _ -> true | _ -> false))
    match openPeer with
    | Some o when not known ->
        peers |> List.map (fun p -> if isLiteral p then joinLiteralToOpen env o.Type p |> Option.defaultValue p else p)
    | _ -> peers

let internal adaptLiteralPeersChecked (env: TypeEnv) (peers: TypedExpr list) : TypeResult<TypedExpr list> =
    let peers = joinPeersToOpen env peers
    let subst = env.Shared.Subst
    let los = peers |> List.map (literalOnlyElem subst)
    let fixedOf =
        perNumericClass (fun cls ->
            List.zip peers los |> List.tryPick (fun (p, lo) ->
                match lo, IR.stripUnits (subst.Resolve p.Type) with
                | None, IRTScalar et when litClassOf et = cls -> Some et
                | _ -> None))
    let misfit =
        List.zip peers los |> List.tryPick (fun (p, lo) ->
            match lo with
            | Some le ->
                (match fixedOf (litClassOf le) with
                 | Some w -> peerLiteralMisfit env w p
                 | None -> None)
            | None -> None)
    match misfit with
    | Some e -> Error e
    | None -> Ok (adaptLiteralPeers env peers)

/// THE VALUES A CONDITIONAL MAY HAVE (gap G631): the arms of an `if` or a
/// `match` and the final expression of a block with statements, with the node
/// rebuilt around replacements for them (typed as its first arm). An ascribed one
/// is a value of the type its ascription names, and a statement-less block is a
/// literal an ascription fixed (`fixedLiteral`): neither is opened.
[<return: Struct>]
let internal (|SelectArms|_|) (e: TypedExpr) : struct (TypedExpr list * (TypedExpr list -> TypedExpr)) voption =
    if e.IdentityBoundary then ValueNone else
    match e.Kind with
    | TExprIf (c, t, f) ->
        ValueSome (struct ([ t; f ], fun arms ->
            match arms with
            | [ t; f ] -> { e with Kind = TExprIf (c, t, f); Type = t.Type }
            | _ -> e))
    | TExprMatch (scrutinee, cases) when not cases.IsEmpty ->
        ValueSome (struct (cases |> List.map _.Body, fun arms ->
            { e with Kind = TExprMatch (scrutinee, List.map2 (fun (c: TypedMatchCase) b -> { c with Body = b }) cases arms)
                     Type = arms.Head.Type }))
    | TExprBlock ((_ :: _ as stmts), Some final) ->
        ValueSome (struct ([ final ], fun arms ->
            match arms with
            | [ v ] -> { e with Kind = TExprBlock (stmts, Some v); Type = v.Type }
            | _ -> e))
    | _ -> ValueNone

/// The values a (nested) conditional ends in, in source order.
let rec internal selectLeaves (e: TypedExpr) : TypedExpr list =
    StackGuard.check "type checking" e.Span
    match e with
    | SelectArms (struct (arms, _)) -> arms |> List.collect selectLeaves
    | _ -> [ e ]

let rec internal mapSelectLeaves (f: TypedExpr -> TypedExpr) (e: TypedExpr) : TypedExpr =
    match e with
    | SelectArms (struct (arms, rebuild)) -> rebuild (arms |> List.map (mapSelectLeaves f))
    | _ -> f e

/// The peer rule for the ARRAY LITERALS among the arms of an `if` or a `match`
/// (gaps G631, G647; the arms are each other's context, formalism 2.4): a bracket
/// literal whose cells are all literals takes the element width of the first
/// branch whose width is fixed (`if c then xs64 else [1.0, 2.0]`), and with no
/// such branch the widest of the literals' defaults. A cell that does not fit is
/// BL3020 at the cell. Class never changes, and the unification that follows
/// judges the result.
let internal adaptArrayLiteralPeers (env: TypeEnv) (peers: TypedExpr list) : TypeResult<TypedExpr list> =
    let subst = env.Shared.Subst
    let rec elemOf (t: IRType) =
        match IR.stripUnits (subst.Resolve t) with
        | ArrayElem a -> elemOf a.ElemType
        | IRTScalar et when litClassOf et >= 0 -> Some et
        | _ -> None
    let rec cellsOf (e: TypedExpr) =
        match e.Kind with
        | TExprArrayLit (cells, _) when isBracketRow e -> cells |> List.collect cellsOf
        | _ -> [ e ]
    let isLiteral (e: TypedExpr) =
        isBracketRow e && cellsOf e |> List.forall (fun c -> (literalOnlyElem subst c).IsSome)
    let isArray (e: TypedExpr) = match IR.stripUnits (subst.Resolve e.Type) with ArrayElem _ -> true | _ -> false
    let leaves = peers |> List.collect selectLeaves
    let (literals, fixedOnes) = leaves |> List.partition isLiteral
    if literals.IsEmpty || not (leaves |> List.forall isArray) then Ok peers
    else
        let width =
            match fixedOnes with
            | _ :: _ -> fixedOnes |> List.tryPick (fun e -> elemOf e.Type)
            | [] ->
                literals |> List.map (fun e -> elemOf e.Type)
                |> List.reduce (fun a b -> Option.map2 widerOfClass a b |> Option.flatten)
        match width with
        | Some w when literals |> List.exists (fun e -> elemOf e.Type <> Some w) ->
            match literals |> List.collect cellsOf |> List.tryPick (peerLiteralMisfit env w) with
            | Some e -> Error e
            | None ->
                Ok (peers |> List.map (mapSelectLeaves (fun e ->
                    if isLiteral e then retypeArrayLiteralNest subst w e |> Option.defaultValue e else e)))
        | _ -> Ok peers

/// R29, the NON-LITERAL half (R11: nothing converts implicitly): two joined
/// values of one numeric class at different CONCRETE widths are a mismatch,
/// as the branches of an `if` already were (unify refuses two concrete
/// scalars). A `match` unifies each arm with a fresh result variable, which
/// unify's promotion path may rebind to the wider width (`| 1 -> a32 | _ ->
/// b64` was an Int64): this is the `if`'s judgment for that join.
let internal concreteScalarClash (subst: Subst) (expected: IRType) (actual: IRType) : TypeError option =
    match IR.stripUnits (subst.Resolve expected), IR.stripUnits (subst.Resolve actual) with
    | IRTScalar a, IRTScalar b when a <> b && litClassOf a >= 0 && litClassOf b >= 0 ->
        Some (TypeMismatch (IRTScalar a, IRTScalar b))
    | _ -> None

/// ROUND 6, the seam for a value position whose width comes from OTHER
/// types (a fold seed: the kernel's accumulator, else the operand's element):
/// a literal-only `te` takes the first CONCRETE same-class width among the candidates
/// (an array candidate contributes its element); an OPEN candidate gives the
/// class's wide width (the representation IRMono narrows per instance).
/// Anything else is returned unchanged.
let internal adaptLiteralToFirst (env: TypeEnv) (candidates: IRType list) (te: TypedExpr) : TypedExpr =
    let subst = env.Shared.Subst
    match literalOnlyElem subst te with
    | None -> te
    | Some le ->
        let cls = litClassOf le
        let pick (t: IRType) : Choice<ElemType, unit> option =
            let ofElem (u: IRType) =
                match IR.stripUnits (subst.Resolve u) with
                | IRTScalar et when litClassOf et = cls -> Some (Choice1Of2 et)
                | IRTScalar et when cls = 1 && litClassOf et = 2 -> None
                | IRTInfer v when (subst.GetLiteralDefault v).IsNone && (subst.GetElemCast v).IsNone ->
                    // G114: a hinted open candidate (a kernel parameter whose
                    // map operand's element is known) gives that width.
                    (match subst.GetElemHint v with
                     | Some h when litClassOf h = cls -> Some (Choice1Of2 h)
                     | _ -> Some (Choice2Of2 ()))
                | _ -> None
            match IR.stripUnits (subst.Resolve t) with
            | ArrayElem a -> ofElem a.ElemType
            | u -> ofElem u
        let picks = candidates |> List.choose pick
        let concrete = picks |> List.tryPick (function Choice1Of2 et -> Some et | _ -> None)
        match concrete, picks with
        | Some et, _ -> retypeLiteralOnly subst et te |> Option.defaultValue te
        | None, _ :: _ ->
            (match wideOfClass cls with
             | Some w -> retypeLiteralOnly subst w te |> Option.defaultValue te
             | None -> te)
        | None, [] -> te

/// The mixing rule's GENERIC half: an operand whose element is a signature
/// variable of the declaration being checked (`x: T`, a `row: T^1`'s cells,
/// `reduce(row, (+))`) meets a CONCRETE numeric partner. The element class is
/// the instance's, so the judgment is recorded (GOPromotion) and made at
/// every call against the element the call gives the variable
/// (judgeGenericObligations). Nothing is recorded outside a generic body.
let internal recordGenericMixObligation (env: TypeEnv) (op: BinOp) (tL: TypedExpr) (tR: TypedExpr) : unit =
    match env.CurrentGenericObligations, binOpMixName op with
    | Some acc, Some opName ->
        let genericElemVar (t: IRType) =
            let polyVar (u: IRType) =
                match IR.stripUnits (env.Shared.Subst.Resolve u) with
                | IRTInfer v when env.Shared.Subst.IsPolymorphicId v
                                  && (env.Shared.Subst.GetLiteralDefault v).IsNone
                                  && (env.Shared.Subst.GetElemCast v).IsNone -> Some v
                | _ -> None
            match IR.stripUnits (env.Shared.Subst.Resolve t) with
            | ArrayElem arr -> polyVar arr.ElemType
            | u -> polyVar u
        let concretePartner (te: TypedExpr) =
            match operandMixElem env te.Type with
            | Some (et, _) when et <> ETBool && et <> ETString && et <> ETUnit -> Some et
            | _ -> None
        // A math intrinsic over a generic value (`exp(x)`, `sqrt(x)`) is typed
        // as `T` but computes in double at an integer instance (its own
        // obligation, GOFractionalMath, guards where that reaches a T-typed
        // result), so its comparison or arithmetic with a float is no mix.
        let fractional (te: TypedExpr) =
            match te.Kind with
            // abs keeps its operand's width (the real counterpart, Subst.RealPartVar): no fraction, so its mix with a
            // float of another width is the ordinary demand (G466).
            | TExprUnaryOp (OpMath "abs", _) -> false
            | TExprUnaryOp (OpMath _, _) | TExprBinOp (_, OpMath2 _, _, _) -> true
            | _ -> false
        let genericElemVarOf (te: TypedExpr) = if fractional te then None else genericElemVar te.Type
        let record v pe partner =
            acc.Add(GOPromotion (v, opName, pe, isNumericLiteralOperand partner))
            if (literalOnlyElem env.Shared.Subst partner).IsSome then
                acc.Add(GOLiteralFit (v, opName, partner))
        match genericElemVarOf tL, concretePartner tR, genericElemVarOf tR, concretePartner tL with
        | Some v, Some pe, _, _ -> record v pe tR
        | _, _, Some v, Some pe -> record v pe tL
        | _ -> ()
    | _ -> ()

/// The numbers-only rule's GENERIC half: an arithmetic operand (or a
/// comparison operand beside a number) whose element is a signature variable
/// of the declaration being checked -- `x + 1`, `x + y`, `x < 2` over `x: T`,
/// a `row: T^1`'s cells -- must be a number at every instance
/// (GONumericOperand, judged at each call). Nothing outside a generic body.
let internal recordGenericNumericObligation (env: TypeEnv) (op: BinOp) (tL: TypedExpr) (tR: TypedExpr) : unit =
    match env.CurrentGenericObligations with
    | Some acc ->
        let isArith = match op with OpAdd | OpSub | OpMul | OpDiv | OpMod | OpCaret -> true | _ -> false
        let isCmp = match op with OpEq | OpNeq | OpLt | OpLe | OpGt | OpGe -> true | _ -> false
        let opName =
            match op with
            | OpAdd -> "+" | OpSub -> "-" | OpMul -> "*" | OpDiv -> "/" | OpMod -> "%" | OpCaret -> "^"
            | OpEq -> "==" | OpNeq -> "!=" | OpLt -> "<" | OpLe -> "<=" | OpGt -> ">" | OpGe -> ">="
            | _ -> ""
        let genericElemVar (t: IRType) =
            let polyVar (u: IRType) =
                match IR.stripUnits (env.Shared.Subst.Resolve u) with
                | IRTInfer v when env.Shared.Subst.IsPolymorphicId v
                                  && (env.Shared.Subst.GetLiteralDefault v).IsNone
                                  && (env.Shared.Subst.GetElemCast v).IsNone -> Some v
                | _ -> None
            match IR.stripUnits (env.Shared.Subst.Resolve t) with
            | ArrayElem arr -> polyVar arr.ElemType
            | u -> polyVar u
        let numericPartner (te: TypedExpr) =
            match operandMixElem env te.Type with
            | Some (et, _) -> litClassOf et >= 0
            | None -> false
        if isArith || isCmp then
            let one (te: TypedExpr) (partner: TypedExpr) =
                match genericElemVar te.Type with
                | Some v when isArith || numericPartner partner ->
                    // `+` with no numeric partner is concatenation at a String
                    // instance (`a + b` over two Strings), which stays legal.
                    acc.Add(GONumericOperand (v, opName, op = OpAdd && not (numericPartner partner)))
                // R3: an ORDERING between two generic values (`a < b`) has no
                // numeric partner, so no number is demanded -- but it orders the
                // values, which at an integer EnumIdx instance are KEYS
                // (GOKeyObserve; `==` / `!=` between two of them stays exact on
                // the positions, a bijection).
                | Some v when (match op with OpLt | OpLe | OpGt | OpGe -> true | _ -> false) ->
                    acc.Add(GOKeyObserve (v, opName))
                | _ -> ()
            one tL tR
            one tR tL
        elif op = OpAnd || op = OpOr then
            let nm = if op = OpAnd then "&&" else "||"
            [ tL; tR ] |> List.iter (fun te ->
                genericElemVar te.Type |> Option.iter (fun v -> acc.Add(GOBoolOperand (v, nm))))
    | None -> ()

/// The numbers-only rule's DEFERRED half: an operand that is a plain open
/// variable (not a declaration's signature variable, not a literal's) -- a
/// lambda parameter its body leaves open -- has its demand remembered by
/// variable id (SharedTables.OpenNumericDemands). A direct call binds the parameter
/// to a concrete argument and the post-zonk sweep judges it then; a call that
/// hands it an enclosing generic declaration's variable moves the demand onto
/// that variable (the call judgment, `openParamDemandTransfer`).
let internal recordOpenNumericDemand (env: TypeEnv) (opName: string) (stringOk: bool) (te: TypedExpr) : unit =
    let plainOpen (u: IRType) =
        match IR.stripUnits (env.Shared.Subst.Resolve u) with
        | IRTInfer v when not (env.Shared.Subst.IsPolymorphicId v)
                          && (env.Shared.Subst.GetLiteralDefault v).IsNone
                          && (env.Shared.Subst.GetElemCast v).IsNone -> Some v
        | _ -> None
    let v =
        match IR.stripUnits (env.Shared.Subst.Resolve te.Type) with
        | ArrayElem arr -> plainOpen arr.ElemType
        | u -> plainOpen u
    match v with
    | Some v ->
        // A later NUMERIC-ONLY demand tightens an earlier String-compatible one
        // (x + x then x * x): the stricter demand is kept.
        (match env.Shared.OpenNumericDemands.TryGetValue v with
         | true, (_, true) when not stringOk -> env.Shared.OpenNumericDemands[v] <- (opName, stringOk)
         | true, _ -> ()
         | _ -> env.Shared.OpenNumericDemands[v] <- (opName, stringOk))
    | _ -> ()

/// The deferred demands of one binary operator node (see recordOpenNumericDemand).
let internal recordOpenNumericDemands (env: TypeEnv) (op: BinOp) (tL: TypedExpr) (tR: TypedExpr) : unit =
    let isArith = match op with OpAdd | OpSub | OpMul | OpDiv | OpMod | OpCaret -> true | _ -> false
    let isCmp = match op with OpEq | OpNeq | OpLt | OpLe | OpGt | OpGe -> true | _ -> false
    let opName =
        match op with
        | OpAdd -> "+" | OpSub -> "-" | OpMul -> "*" | OpDiv -> "/" | OpMod -> "%" | OpCaret -> "^"
        | OpEq -> "==" | OpNeq -> "!=" | OpLt -> "<" | OpLe -> "<=" | OpGt -> ">" | OpGe -> ">="
        | _ -> ""
    let numericPartner (te: TypedExpr) =
        match operandMixElem env te.Type with
        | Some (et, _) -> litClassOf et >= 0
        | None -> false
    if isArith || isCmp then
        let one (te: TypedExpr) (partner: TypedExpr) =
            if isArith || numericPartner partner then
                recordOpenNumericDemand env opName (op = OpAdd && not (numericPartner partner)) te
        one tL tR
        one tR tL

/// The numbers-only rule's generic half for a NEGATION (`-x` over `x: T`).
let internal recordGenericNegationObligation (env: TypeEnv) (operand: TypedExpr) : unit =
    match env.CurrentGenericObligations with
    | Some acc ->
        let polyVar (u: IRType) =
            match IR.stripUnits (env.Shared.Subst.Resolve u) with
            | IRTInfer v when env.Shared.Subst.IsPolymorphicId v
                              && (env.Shared.Subst.GetLiteralDefault v).IsNone
                              && (env.Shared.Subst.GetElemCast v).IsNone -> Some v
            | _ -> None
        let v =
            match IR.stripUnits (env.Shared.Subst.Resolve operand.Type) with
            | ArrayElem arr -> polyVar arr.ElemType
            | u -> polyVar u
        v |> Option.iter (fun v -> acc.Add(GONumericOperand (v, "-", false)))
    | None -> ()

/// The mirror's generic half for !x over `x: T`, or over an array of `T` cells.
let internal recordGenericNotObligation (env: TypeEnv) (operand: TypedExpr) : unit =
    match env.CurrentGenericObligations with
    | Some acc ->
        let bare (t: IRType) = IR.stripUnits (env.Shared.Subst.Resolve t)
        let cell = match bare operand.Type with ArrayElem arr -> bare arr.ElemType | t -> t
        match cell with
        | IRTInfer v when env.Shared.Subst.IsPolymorphicId v
                          && (env.Shared.Subst.GetLiteralDefault v).IsNone
                          && (env.Shared.Subst.GetElemCast v).IsNone -> acc.Add(GOBoolOperand (v, "!"))
        | _ -> ()
    | None -> ()

/// THE MIXING RULE over one typed operator node: `Some (leftIsOffender,
/// message)` when it would convert an operand implicitly. The arithmetic
/// operators and comparisons go through `numericMixOffender`; `^` keeps its
/// polymorphic exponent (any integer exponent is legal with any base) but an
/// INTEGER BASE beneath a float or complex exponent (`2 ^ 0.5`, `n ^ 0.5`)
/// would be converted, so it is refused at the base like `2 + 0.5`.
let internal judgeNumericMix (env: TypeEnv) (op: BinOp) (l: TypedExpr) (r: TypedExpr) : (bool * string) option =
    // The checked index conversion's own range guard (`0 <= v < n`,
    // checkedIndexConversion) is the compiler's: a non-integer operand there
    // is the conversion's class refusal (BL3001, the subscript sweep), not a mix.
    let idxCastVar (e: TypedExpr) =
        match e.Kind with
        | TExprVar (n, _, _) -> n.StartsWith indexCastBindingPrefix && env.Shared.Builder.IsCompilerName n
        | _ -> false
    if idxCastVar l || idxCastVar r then None else
    match op with
    | OpCaret ->
        (match operandMixElem env l.Type, operandMixElem env r.Type with
         | Some ((ETInt32 | ETInt64 | ETNat32 | ETNat64) as be, bArr), Some ((ETFloat32 | ETFloat64 | ETComplex64 | ETComplex128) as ee, _) ->
             let bS = ppIRType (IRTScalar be)
             let eS = ppIRType (IRTScalar ee)
             let advice =
                 match l.Kind with
                 | TExprLit (LitInt n) -> $"write the base as a float literal, `{n}.0 ^ ...`"
                 | TExprVar (n, _, _) when not (n.StartsWith "__") -> $"convert the base with the type in call position, `{eS}({n}) ^ ...`"
                 | _ -> $"convert the base with the type in call position, `{eS}(...) ^ ...`"
             let what = if bArr then $"an array of {bS} elements" else $"an {bS} base"
             Some (true, $"implicit numeric conversion: {what} is raised to a {eS} exponent in `^`, which would convert the base, and Blade converts nothing implicitly (an INTEGER exponent is legal with any base; a {eS} one needs a {eS} base) -- {advice}.")
         | _ -> None)
    | _ ->
        match binOpMixName op with
        | None -> None
        | Some opName ->
            match operandMixElem env l.Type, operandMixElem env r.Type with
            | Some (le, lArr), Some (re, rArr) ->
                // A compile-time constant (`let static CAP = 10`) adapts its
                // WIDTH like the literal it folds to: `i32 < CAP` over an
                // `Int32` is no conversion. Its class never adapts.
                // Round 6 (lead ruling A4): only an INTEGER static adapts its
                // width (an Int32 value widens exactly); a Float32 static beside
                // a Float64 value is a width mismatch like any variable.
                let constLike (e: TypedExpr) =
                    isNumericLiteralOperand e
                    || (match e.Kind with
                        | TExprVar (n, _, _) ->
                            Map.containsKey n env.StaticValues
                            && (match operandMixElem env e.Type with
                                | Some ((ETInt32 | ETInt64 | ETNat32 | ETNat64), _) -> true
                                | _ -> false)
                        | _ -> false)
                // The message names an index value as one (its type resolved).
                let resolved (e: TypedExpr) = { e with Type = env.Shared.Subst.Resolve e.Type }
                let fixedBy (e: TypedExpr) =
                    match e.Kind with
                    | TExprVar (_, vid, _) ->
                        (match env.Shared.IntDefaultLets.TryGetValue vid with
                         | true, v -> Some v
                         | _ -> None)
                    | _ -> None
                (match numericMixOffender le (constLike l) re (constLike r) with
                 | Some true -> Some (true, numericMixMessage opName (resolved l) le lArr re (fixedBy l))
                 | Some false -> Some (false, numericMixMessage opName (resolved r) re rArr le (fixedBy r))
                 | None -> None)
            | _ -> None

/// The numeric CAST legality rule (formalism 2.4), over a concrete source
/// element: None = legal, Some message = the BL3019 refusal. The shared rule
/// behind the generic-cast judgments (a cast whose operand is a declaration's
/// signature variable is judged per instance, not at the declaration).
let internal castLegality (name: string) (target: ElemType) (src: ElemType) (rounded: bool) : string option =
    let isInt = function ETInt32 | ETInt64 | ETNat32 | ETNat64 -> true | _ -> false
    let isFloat = function ETFloat32 | ETFloat64 -> true | _ -> false
    let isComplex = function ETComplex64 | ETComplex128 -> true | _ -> false
    match src with
    // A Bool converts to 1 / 0 (the owner's ruling of 2026-11-14: a Bool is not a
    // number, and the numeric cast is the explicit conversion).
    | ETBool -> None
    | ETString | ETUnit ->
        Some $"{name}() expects a numeric operand; got {ppIRType (IRTScalar src)}."
    | _ when isComplex src && not (isComplex target) ->
        Some ($"{name}() cannot cast a complex value: project a real component first -- "
              + "real(z), imag(z), abs(z), or arg(z).")
    | _ when isFloat src && isInt target && not rounded ->
        Some ($"{name}() would truncate a float: spell the rounding at the cast site -- "
              + $"{name}(floor(x)) or {name}(ceil(x)).")
    | _ -> None

/// A numeric cast (`Int64(i)`) of a label of a String EnumIdx, or of an array
/// of labels: its BL3019 refusal. A cast observes the WRITTEN value (formalism
/// 3.10), which is text here, and the position behind it is never visible. A
/// generic callee's cast is GOCast's, judged at the label's String.
let internal textLabelCastRefusal (env: TypeEnv) (name: string) (t: IRType) : TypeError option =
    let refuse (what: string) (t: IRType) =
        match IR.stripUnits (env.Shared.Subst.Resolve t) with
        | IRTIdxTagged (_, IRefNamed tag) when (textEnumLabelsOfTag env tag).IsSome ->
            Some (InvalidCast (
                $"{name}() converts a number, and this operand is {what} of '{tag}', an EnumIdx of String labels: "
                + "a label is text, and its position is never visible. Compare the label with a text literal, subscript an "
                + $"array over '{tag}' by it, or iterate a plain `Idx<n>` where a position is wanted."))
        | _ -> None
    match IR.stripUnits (env.Shared.Subst.Resolve t) with
    | ArrayElem at -> refuse "an array of labels" at.ElemType
    | scalar -> refuse "a label" scalar

/// The declaration variable an obligation is filed under (GOElemAgree's
/// first; its second is read by the judgment itself).
let internal genericObligationVar (ob: GenericObligation) : int =
    match ob with
    | GOCast (v, _, _, _) | GOFractionalMath (v, _) | GOPromotion (v, _, _, _) | GOElemAgree (v, _, _) | GOElemMeets (v, _, _) | GOElemIs (v, _) | GOComplexPart (v, _)
    | GOLiteralFit (v, _, _) | GOLiteralJoin (v, _)
    | GOBroadcastElem (v, _, _, _) | GOPowExponent (v, _) | GOPowBase (v, _) -> v
    | GONumericOperand (v, _, _) -> v
    | GOBoolOperand (v, _) -> v
    | GOKeyObserve (v, _) -> v
    | GOSubscript (v, _) -> v
    | GOFloatInstanceCast (v, _) -> v

/// `^`'s exponent rule (formalism 2.4): the power is typed as the BASE, which
/// is exact for any integer exponent (repeated squaring in the base's type)
/// and for a floating or complex exponent the base already promotes into.
/// None = exact; Some msg = the reason the base-typed result would not hold it.
let internal powExponentClash (baseElem: ElemType) (expElem: ElemType) : string option =
    match expElem with
    | ETInt32 | ETInt64 | ETNat32 | ETNat64 -> None
    | _ ->
        match IR.promoteElemType baseElem expElem with
        | Some r when r = baseElem -> None
        | r ->
            let bS = ppIRType (IRTScalar baseElem)
            let eS = ppIRType (IRTScalar expElem)
            match r with
            | Some r ->
                Some $"{bS} ^ {eS} is a {ppIRType (IRTScalar r)} power, which the {bS}-typed result would truncate"
            | None -> Some $"^ is not defined between {bS} and {eS}"

/// The element a (resolved) type carries, when it is concrete -- an array's
/// own element included: a generic obligation on `x: T` judges the ELEMENT an
/// array instance gives `T` (`sqrt(xs)` over Int64 elements truncates just as
/// `sqrt(n)` does).
let internal concreteElemOf (subst: Subst) (t: IRType) : ElemType option =
    let rec go (t: IRType) =
        match IR.stripUnits (subst.Resolve t) with
        | IRTScalar et -> Some et
        | IRTIdxTagged (inner, _) ->
            (match IR.stripUnits (subst.Resolve inner) with IRTScalar et -> Some et | _ -> None)
        | ArrayElem arr -> go arr.ElemType
        | _ -> None
    go t

/// The element of a type a call hands a parameter: `concreteElemOf`, and a literal's
/// default where nothing has given it a width yet.
let internal argumentElemOf (subst: Subst) (t: IRType) : ElemType option =
    match concreteElemOf subst t, IR.stripUnits (subst.Resolve t) with
    | None, IRTInfer v -> subst.GetLiteralDefault v
    | e, _ -> e

/// How the demand that one letter's spellings have one element type is named (GOElemAgree).
let internal letterDemand = "the letter"

/// The GENERIC OBLIGATIONS of a callee (TypeEnv.GenericObligation), judged
/// against one instance: `instanceOf v` is the concrete element the call
/// gives declaration variable `v` (None = still open: not judged here).
let internal judgeGenericObligationsCore (env: TypeEnv) (fname: string) (obligations: GenericObligation list)
                                     (instanceOf: int -> ElemType option) : TypeError option =
    let rootOf (vid: int) =
        match env.Shared.Subst.Resolve (IRTInfer vid) |> IR.stripUnits with
        | IRTInfer r -> Some r
        | _ -> None
    let isInt = function ETInt32 | ETInt64 | ETNat32 | ETNat64 -> true | _ -> false
    // A derived variable no signature names is judged at its source's instance: a real counterpart (`abs(x)` over
    // `x: T`) made real (D4), an element (Subst.ElementVar) as it is, `instanceOf` answering an array's element.
    let rec instanceVia (r: int) =
        match instanceOf r with
        | Some e -> Some e
        | None ->
            match env.Shared.Subst.GetDerived r with
            | Some (s, kind) ->
                rootOf s |> Option.filter (fun s -> s <> r) |> Option.bind instanceVia
                |> Option.map (derivedElem kind)
            | None -> None
    // Two values whose elements arithmetic makes one type, `src` and `src2` at this call.
    let elementsMeet (src: ElemType) (src2: ElemType option) (opName: string) =
        match src2 with
        | Some src2 when src2 <> src ->
            let s1 = ppIRType (IRTScalar src)
            let s2 = ppIRType (IRTScalar src2)
            let conv =
                match IR.promoteElemType src src2 with
                | Some t when t = src || t = src2 ->
                    let from = if t = src then s2 else s1
                    let tn = ppIRType (IRTScalar t)
                    $"convert the {from} argument with the type in call position, {tn}(xs) for an array "
                    + $"(elementwise) or {tn}(x) for a scalar."
                | _ -> "convert one of them with the type in call position, Float64(xs)."
            if opName = letterDemand then
                Some (LetterElementErr ($"'{fname}' has one letter for the element type of two arguments, itself or in a function it calls (`T`, "
                                     + $"`T^0` and `T^k` differ in rank alone), and this call gives it two, {s1} and {s2}: no argument is converted implicitly, and a "
                                     + "literal's CLASS is its spelling (`1` is an integer, `1.0` a float). To compute in one type, " + conv))
            else
            // BL3019, the generic-obligation family's code (GOPromotion's).
            Some (InvalidCast ($"'{fname}' applies {opName} between values of two of its generic parameter types, "
                               + $"and this call gives their elements two types, {s1} and {s2}: arguments whose "
                               + "elements meet through arithmetic must agree EXACTLY -- no argument is converted "
                               + "implicitly, and a literal's CLASS is its spelling (`1` is an integer, `1.0` a "
                               + "float). To compute in one type, " + conv))
        | _ -> None
    obligations |> List.tryPick (fun ob ->
        let vid = genericObligationVar ob
        match rootOf vid |> Option.bind instanceVia with
        | None -> None
        | Some src ->
            match ob with
            | GOCast (_, name, target, rounded) ->
                castLegality name target src rounded
                |> Option.map (fun msg ->
                    InvalidCast ($"'{fname}' casts a value of its generic parameter type, and this call makes "
                                 + $"that type {ppIRType (IRTScalar src)}: " + msg))
            | GOFractionalMath (_, name) when isInt src ->
                Some (InvalidCast ($"'{fname}' applies {name}() to a value of its generic parameter type and "
                                   + $"returns it as that type, and this call makes that type {ppIRType (IRTScalar src)}: "
                                   + $"{name} of an integer is a Float64, which an {ppIRType (IRTScalar src)} result "
                                   + "would truncate. Convert the argument first -- Float64(x), or Float64(xs) "
                                   + "for an array."))
            // A real-only intrinsic (floor, ceil, log10, ...) at a complex
            // instance: no std::complex overload, as for a complex scalar.
            | GOFractionalMath (_, name) when (src = ETComplex64 || src = ETComplex128)
                                              && not (Blade.Grad.isComplexMathIntrinsic name) ->
                Some (InvalidCast ($"'{fname}' applies {name}() to a value of its generic parameter type, and this "
                                   + $"call makes that type {ppIRType (IRTScalar src)}: {name} is defined on real "
                                   + "numbers only. Pass a real value -- project a component first, real(z) or abs(z)."))
            | GOFractionalMath _ -> None
            | GOLiteralFit (_, opName, literal) ->
                let target =
                    match literalOnlyElem env.Shared.Subst literal with
                    | Some le when litClassOf le = litClassOf src -> Some src
                    | Some le when litClassOf le = 1 && litClassOf src = 2 ->
                        Some (if src = ETComplex64 then ETFloat32 else ETFloat64)
                    | _ -> None // The class-mixing obligation diagnoses this case.
                match target with
                | Some et when (retypeLiteralOnly env.Shared.Subst et literal).IsNone ->
                    Some (ImplicitNumericMix ($"'{fname}' uses a literal that does not fit {ppIRType (IRTScalar et)} in `{opName}` at this call -- "
                                              + "a literal takes its partner's width only when its value fits; convert the argument to a wider type or write a literal that fits."))
                | _ -> None
            | GOLiteralJoin (_, literal) ->
                (match src with
                 | ETFloat32 | ETFloat64 ->
                     literalOnlyMisfit env.Shared.Subst src literal
                     |> Option.map (fun text -> ImplicitNumericMix (LiteralDefaults.misfitMessage src text))
                 | _ ->
                     let srcS = ppIRType (IRTScalar src)
                     Some (InvalidCast ($"'{fname}' joins a float literal with a value of its generic parameter type (the arms of an "
                                        + "`if` or a `match`, the cells of an array literal, or a fold and its seed, which are one type), "
                                        + $"and this call makes that type {srcS}: Blade converts nothing implicitly "
                                        + "(`1` is an integer, `1.0` a float). Convert the argument first -- Float64(x), or Float64(xs) for an array.")))
            | GOPromotion (_, opName, partner, literal) ->
                // THE MIXING RULE (formalism 2.4) at the instance: the
                // instance's element meets the partner exactly, or the
                // partner is a LITERAL of the element's class (which adapts:
                // `x32 + 1.0` is Float32, `i32 + 1` Int32), or a float meets
                // a complex at its component width. Anything else would be an
                // implicit conversion -- an integer instance beside 0.5, a
                // Float64 instance beside the integer literal 2.
                match numericMixOffender src false partner literal with
                | None -> None
                | Some _ ->
                    let srcS = ppIRType (IRTScalar src)
                    let partS = ppIRType (IRTScalar partner)
                    let partDesc = if literal then $"{partS} literal" else partS
                    let what =
                        match IR.promoteElemType src partner with
                        | Some r -> $"{srcS} {opName} {partS} is {ppIRType (IRTScalar r)}, an implicit conversion"
                        | None -> $"{opName} is not defined between {srcS} and {partS}"
                    let advice =
                        match src, partner with
                        | (ETInt32 | ETInt64 | ETNat32 | ETNat64), _ ->
                            "Convert the argument first -- Float64(x), or Float64(xs) for an array."
                        | _, (ETInt32 | ETInt64 | ETNat32 | ETNat64) when literal ->
                            "Write the literal in the body with a decimal point (`2.0`), or pass an integer argument."
                        | _, (ETInt32 | ETInt64 | ETNat32 | ETNat64) ->
                            $"Convert the integer operand in the body with the type in call position -- "
                            + $"{srcS}(extents(row)), say -- or pass an integer argument."
                        | _ ->
                            $"Convert the argument first -- {partS}(x), or {partS}(xs) for an array."
                    let article = if partDesc.StartsWith "I" then "an" else "a"
                    Some (InvalidCast ($"'{fname}' applies {opName} between a value of its generic parameter type and {article} "
                                       + $"{partDesc}, and this call makes that type {srcS}: {what}, and Blade converts "
                                       + $"nothing implicitly (`1` is an integer, `1.0` a float). {advice}"))
            | GOBroadcastElem (_, opName, partner, result) ->
                (match IR.promoteElemType src partner with
                 | Some r when r = result -> None
                 | r ->
                    let srcS = ppIRType (IRTScalar src)
                    let resS = ppIRType (IRTScalar result)
                    let what =
                        match r with
                        | Some r -> $"{srcS} {opName} {ppIRType (IRTScalar partner)} is {ppIRType (IRTScalar r)}, which the result's {resS} cells cannot hold"
                        | None -> $"{opName} is not defined between {srcS} and {ppIRType (IRTScalar partner)}"
                    let advice =
                        if src = ETComplex64 || src = ETComplex128 then
                            "Pass a real array -- project a real component first, real(zs) or abs(zs) -- or write a separate complex function."
                        else
                            $"Convert the argument at the call, {resS}(xs), or give the scalar the element's type."
                    Some (InvalidCast ($"'{fname}' applies {opName} between the elements of its generic array parameter and a "
                                       + $"{ppIRType (IRTScalar partner)}, typing the result's elements {resS}, and this call makes "
                                       + $"the parameter's element type {srcS}: {what}. {advice}")))
            | GOPowExponent (_, exponent) ->
                (match rootOf exponent |> Option.bind instanceOf with
                 | Some expElem ->
                     powExponentClash src expElem
                     |> Option.map (fun what ->
                         let bS = ppIRType (IRTScalar src)
                         InvalidCast ($"'{fname}' raises a value of one generic parameter type to a power of another's, "
                                      + $"typing the power as the base's type, and this call makes the base {bS} and the "
                                      + $"exponent {ppIRType (IRTScalar expElem)}: {what}. An integer exponent keeps the "
                                      + "base's type; a floating exponent needs a base of its class -- convert the base "
                                      + "argument with the type in call position, Float64(x) (Float64(xs) for an array), "
                                      + "or write a float literal (`2.0`, not `2`)."))
                 | None -> None)
            | GOPowBase (_, baseElem) ->
                powExponentClash baseElem src
                |> Option.map (fun what ->
                    InvalidCast ($"'{fname}' raises its {ppIRType (IRTScalar baseElem)} base to a power of its generic parameter "
                                 + $"type, typing the power as the base's type, and this call makes the exponent "
                                 + $"{ppIRType (IRTScalar src)}: {what}. An integer exponent keeps the base's type; "
                                 + "for a floating power give the base that class (a float literal, `2.0`, or "
                                 + "Float64(...) in the body)."))
            // A math intrinsic's operand (`sin(x)` over `x: T`): BL3007, as
            // `sin(true)` is at a concrete call.
            | GONumericOperand (_, opName, _) when opName.EndsWith "()" ->
                (match src with
                 | ETBool | ETString | ETUnit ->
                     Some (BuiltinArgErr ($"'{fname}' applies {opName} to a value of its generic parameter type, and this "
                                          + $"call makes that type {ppIRType (IRTScalar src)}: {opName.TrimEnd('(', ')')} expects a "
                                          + "numeric operand, and Blade converts nothing implicitly. Pass a number."))
                 | _ -> None)
            | GONumericOperand (_, "%", _) when src = ETComplex64 || src = ETComplex128 ->
                Some (TypeMismatchErr ($"'{fname}' applies `%%` to a value of its generic parameter type, and this call makes "
                                       + $"that type {ppIRType (IRTScalar src)}: `%%` is the remainder of two integers or two "
                                       + "floats, and a complex number has none"))
            | GONumericOperand (_, opName, stringOk) ->
                (match src with
                 | ETBool | ETUnit ->
                     let srcS = ppIRType (IRTScalar src)
                     let advice =
                         if src = ETBool then
                             "Convert the argument explicitly at the call with a numeric cast -- `Int64(b)` or `Float64(b)` is 1 or 0."
                         else "Pass a number."
                     Some (TypeMismatchErr ($"'{fname}' applies `{opName}` to a value of its generic parameter type, and "
                                            + $"this call makes that type {srcS}: arithmetic is defined on numbers only, "
                                            + $"a {srcS} is not a number, and Blade converts nothing implicitly. {advice}"))
                 | ETString when not stringOk ->
                     Some (TypeMismatchErr ($"'{fname}' applies `{opName}` to a value of its generic parameter type, and "
                                            + "this call makes that type String: arithmetic is defined on numbers only "
                                            + "(`+` between two Strings joins them; no other operator applies to a String). "
                                            + "Pass a number."))
                 | _ when (opName = "%" || opName = "(%)") && litClassOf src >= 2 ->
                     Some (TypeMismatchErr (complexModuloMessage $"'{fname}' applies it to a value of its generic parameter type, and this call makes that type" (ppIRType (IRTScalar src))))
                 | _ -> None)
            | GOBoolOperand (_, opName) when src <> ETBool ->
                Some (TypeMismatchErr ($"'{fname}' applies `{opName}` to a value of its generic parameter type, and "
                                       + $"this call makes that type {ppIRType (IRTScalar src)}: a logical operator takes Bools only, "
                                       + "and Blade converts nothing implicitly. Compare the argument explicitly at the call (`n != 0`)."))
            | GOBoolOperand _ -> None
            | GOKeyObserve _ -> None
            // A call that hands a label of the axis itself is an instance's
            // (subscriptInstanceOf): text that reaches here indexes no axis.
            | GOSubscript (_, Some axis) when (textEnumLabelsOfTag env axis).IsSome || (intEnumKeysOfTag env axis).IsSome ->
                enumSubscriptError env axis (IRTScalar src)
            | GOSubscript _ ->
                (match src with
                 | ETInt32 | ETInt64 | ETNat32 | ETNat64 -> None
                 | _ -> Some (SubscriptNotIntegral $"{ppIRType (IRTScalar src)} (what this call gives a parameter '{fname}' subscripts with)"))
            | GOFloatInstanceCast (_, head) ->
                (match src with
                 | ETFloat32 | ETFloat64 | ETComplex64 | ETComplex128 -> None
                 | _ ->
                     let srcS = ppIRType (IRTScalar src)
                     Some (InvalidCast ($"'{fname}' converts a value to its type variable ({head}(x): the instance's element type), which is defined for floating-point instances only -- Float32, Float64, Complex64, Complex128 -- and this call makes {head}'s element {srcS}. Convert the argument at the call: {fname}(Float64(xs)) (Float64(x) for a scalar).")))
            | GOComplexPart (_, element) when derivedElem ComplexPart src = element -> None
            | GOComplexPart (_, element) ->
                let srcS, partS, want = ppIRType (IRTScalar src), ppIRType (IRTScalar (derivedElem ComplexPart src)), ppIRType (IRTScalar element)
                Some (InvalidCast ($"'{fname}' uses the real or the imaginary part of its argument as a {want}, and this call makes "
                                   + $"the argument {srcS}, whose parts are {partS}: Blade converts nothing implicitly. Convert the part "
                                   + $"in the body, {want}(real(z)), or pass an argument of the other width."))
            | GOElemIs (_, element) when src = element -> None
            | GOElemIs (_, element) ->
                let srcS = ppIRType (IRTScalar src)
                let elemS = ppIRType (IRTScalar element)
                Some (InvalidCast ($"'{fname}' passes a value of its generic parameter type to a generic function and fixes "
                                   + $"the result as {elemS}, and this call makes that type {srcS}: the result would be "
                                   + $"{srcS}, and Blade converts nothing implicitly. Convert the argument first -- "
                                   + $"{elemS}(xs) -- or leave the type of that result to the call."))
            | GOElemAgree (_, other, opName) -> elementsMeet src (rootOf other |> Option.bind instanceVia) opName
            | GOElemMeets (_, other, opName) -> elementsMeet src (argumentElemOf env.Shared.Subst other) opName)

/// judgeGenericObligationsCore, one obligation at a time (the first refusal).
let internal judgeGenericObligations (env: TypeEnv) (fname: string) (obligations: GenericObligation list)
                                     (instanceOf: int -> ElemType option) : TypeError option =
    obligations |> List.tryPick (fun ob -> judgeGenericObligationsCore env fname [ ob ] instanceOf)

/// GENERIC OBLIGATIONS at a call, judged against the call judgment's
/// instantiation: `mapping` is its declaration-variable -> copy map, and a
/// copy the arguments made concrete is judged. A copy still open (an
/// argument open at the call, an eta-wrapped kernel) is left to the
/// post-zonk sweep (TypeCheckValidate.collectGenericObligationErrors) and,
/// for casts, the post-monomorphization one (IRValidate).
///
/// Located at the ARGUMENT whose parameter carries the refused obligation's
/// variable (`paramTys`, the declaration's own parameter types): in
/// `g(c, x) = c(0) + x` the instance `g([1.0, 2.0], 7)` is refused at the `7`
/// that made `x` an Int64, not at the first argument.
let internal genericObligationClash (env: TypeEnv) (tFunc: TypedExpr) (paramTys: IRType list)
                                    (mapping: Map<int, int>) : (int * TypeError) option =
    match calleeDeclId env tFunc with
    | None -> None
    | Some fid ->
        match env.Shared.FuncGenericObligations.TryGetValue fid with
        | true, obs ->
            let fname = match tFunc.Kind with TExprVar (n, _, _) -> n | _ -> "the callee"
            let instanceOf r =
                Map.tryFind r mapping |> Option.bind (fun copy -> concreteElemOf env.Shared.Subst (IRTInfer copy))
            // The SHAPE half of `^`'s judgment: the power is typed as its
            // base, so an exponent the call makes an ARRAY beside a SCALAR
            // base (`2.0 ^ n` at `n = [1, 2]`) has no shape to land in --
            // refused here rather than emitted as a scalar the body computes
            // as an array (BL9002). An array base lifts and is fine.
            let instShape (vid: int) =
                match env.Shared.Subst.Resolve (IRTInfer vid) |> IR.stripUnits with
                | IRTInfer r ->
                    Map.tryFind r mapping
                    |> Option.map (fun copy -> env.Shared.Subst.Resolve (IRTInfer copy) |> IR.stripUnits)
                | t -> Some t
            let isArr t = match t with Some (ArrayElem _) -> true | _ -> false
            let isScalarTy t = match t with Some (IRTScalar _) -> true | _ -> false
            let powShapeClash (ob: GenericObligation) =
                let refuse () =
                    InvalidCast ($"'{fname}' raises a scalar base to a power of its generic parameter type, and this "
                                 + "call makes that exponent an ARRAY: the power is typed as its base (the exponent of `^` "
                                 + "never decides its type), so there is no array for the cells to land in. Make the "
                                 + "base an array, or map the call over the exponents.")
                match ob with
                | GOPowBase (v, _) when isArr (instShape v) -> Some (refuse ())
                | GOPowExponent (b, e) when isArr (instShape e) && isScalarTy (instShape b) -> Some (refuse ())
                // A nested function called with a SCALAR reads this value beside it, and
                // its result is typed as its own argument (ownBesideEnclosing).
                | GOElemMeets (v, other, opName) when (opName = "+" || opName = "-" || opName = "*" || opName = "/" || opName = "%")
                                                      && isArr (instShape v)
                                                      && (match env.Shared.Subst.Resolve other |> IR.stripUnits with
                                                          | IRTScalar _ | IRTInfer _ -> true
                                                          | _ -> false) ->
                    Some (InvalidCast ($"a function nested in '{fname}' applies {opName} between its own scalar argument and a value of '{fname}'s "
                                       + "generic parameter type, and this call makes that type an ARRAY: the nested function's result is typed "
                                       + "as its own argument, so there is no array for the cells to land in. Hand it the array as an argument."))
                | _ -> None
            // The numbers-only rule at an instance with NO ELEMENT CLASS -- a
            // struct, a sum-type value, a tuple, a function (`outer(lambda(x) ->
            // x)` into `outer(b) = { let dbl = lambda(x) -> x + x; dbl(b) }`):
            // judged on the instance's full type, as concreteElemOf cannot.
            // (A float literal joined to such a value: IRValidate.numbersOnlyClashes.)
            let aggregateNumbersClash (ob: GenericObligation) =
                match ob with
                | GONumericOperand (v, opName, _) ->
                    (match instShape v with
                     | Some t when (match t with
                                    | ArrayElem _ -> false
                                    | IRTTuple _ | FuncElem _ -> true
                                    | IRTNamed n ->
                                        (match lookupTypeDef n env with
                                         | Some (TDIStruct _) | Some (TDIVariant _) -> true
                                         | _ -> false)
                                    | _ -> false) ->
                        if opName.EndsWith "()" then
                            // A math intrinsic's operand: BL3007, as at a scalar instance.
                            Some (BuiltinArgErr ($"'{fname}' applies {opName} to a value of its generic parameter type, and this "
                                                 + $"call makes that type {ppIRType t}: {opName.TrimEnd('(', ')')} expects a numeric "
                                                 + "operand, and Blade converts nothing implicitly. Pass a number."))
                        else
                            Some (TypeMismatchErr ($"'{fname}' applies `{opName}` to a value of its generic parameter type, and "
                                                   + $"this call makes that type {ppIRType t}: arithmetic is defined on numbers only, "
                                                   + "and Blade converts nothing implicitly. Pass a number."))
                     | _ -> None)
                | _ -> None
            obs |> List.tryPick (fun ob ->
                judgeGenericObligations env fname [ob] instanceOf
                |> Option.orElseWith (fun () -> aggregateNumbersClash ob)
                |> Option.orElseWith (fun () -> powShapeClash ob)
                |> Option.map (fun e ->
                    let posOf vid =
                        match env.Shared.Subst.Resolve (IRTInfer vid) |> IR.stripUnits with
                        | IRTInfer root ->
                            paramTys
                            |> List.tryFindIndex (fun p -> (freeInferVars env.Shared.Subst (env.Shared.Subst.Resolve p)).Contains root)
                            |> Option.defaultValue 0
                        | _ -> 0
                    // Two variables meeting: the LATER argument is the one
                    // that disagrees with what the earlier one decided.
                    let pos =
                        match ob with
                        | GOElemAgree (a, b, _) -> max (posOf a) (posOf b)
                        // The array-exponent refusal is the EXPONENT's.
                        | GOPowExponent (b, e2) when isArr (instShape e2) && isScalarTy (instShape b) -> posOf e2
                        | _ -> posOf (genericObligationVar ob)
                    (pos, e)))
        | _ -> None

/// A declared generic function named as a VALUE -- an argument to a
/// higher-order parameter (`apply(toint, 2.5)`), a composition operand (`sq
/// >> toint`) -- is used at the type its position fixes, and IR
/// monomorphization specializes it there (IRMono.hmValueRefRewrite). Its
/// GENERIC OBLIGATIONS are judged against that use, as at a call: a cast of
/// the signature variable that the use makes a float-to-integer truncation
/// (or a complex projection) is BL3019 here, at the reference, rather than the
/// IR validator's unlocated backstop after monomorphization. Side-effect free:
/// the instance is read off the declaration's type against `useTy` one-sidedly
/// (the declaration's variables are never bound by a use).
let internal genericValueObligationClash (env: TypeEnv) (fnRef: TypedExpr) (useTy: IRType) : TypeError option =
    match fnRef.Kind, calleeDeclId env fnRef with
    | TExprVar (fname, _, _), Some fid ->
        (match env.Shared.FuncGenericObligations.TryGetValue fid with
         | true, obs when not obs.IsEmpty ->
             let rec learn (p: IRType) (a: IRType) (m: Map<int, IRType>) =
                 match IR.stripUnits (env.Shared.Subst.Resolve p), IR.stripUnits (env.Shared.Subst.Resolve a) with
                 | IRTInfer r, at -> if m.ContainsKey r then m else Map.add r at m
                 | ArrayElem pa, ArrayElem aa -> learn pa.ElemType aa.ElemType m
                 | IRTTuple pts, IRTTuple ats when pts.Length = ats.Length ->
                     List.fold2 (fun m pt at -> learn pt at m) m pts ats
                 | FuncElem (pps, pr), FuncElem (aps, ar) when pps.Length = aps.Length ->
                     learn pr ar (List.fold2 (fun m pt at -> learn pt at m) m pps aps)
                 | _ -> m
             // Read against the DECLARATION's signature, not the reference's
             // own type: a value use is typed at an instantiated copy
             // (instantiateGenericValueUse) whose fresh variables the
             // obligations, recorded against the declaration's, never name.
             let declTy =
                 match lookupVar fname env with
                 | Some vi -> vi.Type
                 | None -> fnRef.Type
             let inst = learn declTy useTy Map.empty
             judgeGenericObligations env fname obs (fun r ->
                 Map.tryFind r inst |> Option.bind (concreteElemOf env.Shared.Subst))
         | _ -> None)
    | _ -> None

/// A declared GENERIC function named as a VALUE (not called): the reference is
/// typed at an INSTANTIATED copy of its signature, so the position it sits in
/// fixes one instance instead of binding the declaration's own variables (which
/// would pin the function to its first value use for every later caller). IR
/// monomorphization specializes the reference at that instance
/// (IRMono.hmValueRefRewrite). Any other expression -- a lambda, a parameter,
/// a recursive reference inside the unfinished declaration -- is returned
/// unchanged.
let internal instantiateGenericValueUse (env: TypeEnv) (a: TypedExpr) : TypedExpr =
    match a.Kind, a.Type with
    | TExprVar _, FuncElem (paramTys, retTy) ->
        let quantified, closed = calleeQuantifier env a
        // (A `Poly` pack's width is its call's to give: the name stays the
        // declaration, which monomorphization specializes at the pack.)
        if not closed || paramTys |> List.exists (fun p -> (env.Shared.Subst.Resolve p).IsIRTPoly) then a
        else
            match instantiateOpenVarsWithMap env.Shared.Subst quantified (paramTys @ [ retTy ]) with
            | copied, ids, copyOf when not (Set.isEmpty ids) ->
                let copy = mkFuncArrow (List.truncate paramTys.Length copied) (List.last copied)
                // (G275: the copy's variables belong to THIS use -- a fixed
                // numeric argument of a call through it decides them,
                // dispatchAppOrIndex; SharedTables.GenericUseCopyVars)
                for v in freeInferVars env.Shared.Subst copy do env.Shared.GenericUseCopyVars.Add v |> ignore
                let node = { a with Type = copy }
                env.Shared.GenericValueUses.Add
                    { Node = node; Decl = a; CopyOf = copyOf; Settled = false
                      Within = env.CurrentSignature :: env.EnclosingSignatures }
                node
            | _ -> a
    | _ -> a

/// Does an open variable belong to a generic declaration's VALUE USE (its copy
/// of the signature)? Whatever the use meets decides it.
let internal isValueUseVar (env: TypeEnv) (v: int) : bool =
    env.Shared.GenericUseCopyVars.Contains v
    || env.Shared.GenericUseCopyVars |> Seq.exists (fun c ->
        match env.Shared.Subst.Resolve (IRTInfer c) |> IR.stripUnits with
        | IRTInfer r -> r = v
        | _ -> false)

/// The generic variables of the declarations being checked that a value use does not
/// stand under: in `let t = (dbl, 1)`, `function outer(x) = t[0](x)`, the type of `x`.
/// Each call of `outer` has another one, and the held instance has one type.
let internal genericVarsOutside (env: TypeEnv) (u: GenericValueUse) : Set<int> =
    let varsOf (signatures: IRType list list) =
        signatures |> List.concat
        |> List.map (fun t -> freeInferVars env.Shared.Subst (env.Shared.Subst.Resolve t))
        |> Set.unionMany
        |> Set.filter env.Shared.Subst.IsPolymorphicId
    match varsOf (env.CurrentSignature :: env.EnclosingSignatures) with
    | own when own.IsEmpty -> own
    | own -> Set.difference own (varsOf u.Within)

/// The value uses that stand outside the declaration being checked and took one of its
/// generic variables all the same (`ap(t[0], x)`, a kernel slot over a generic array),
/// each refused at the reference (gap G927). `from`: the uses of this declaration's own body begin there.
let internal outsideUsesMadeGeneric (env: TypeEnv) (from: int) : (Span * TypeError) list =
    [ for i in 0 .. from - 1 do
        let u = env.Shared.GenericValueUses[i]
        if not u.Settled then
            let taken = freeInferVars env.Shared.Subst (env.Shared.Subst.Resolve u.Node.Type)
            if not (Set.intersect taken (genericVarsOutside env u)).IsEmpty then
                let name = match u.Decl.Kind with TExprVar (n, _, _) -> n | _ -> "the function"
                yield (u.Node.Span,
                       GenericVarErr ($"'{name}' is held here as one value, and a generic function uses that value at its own type variable, "
                                      + "which each of its calls decides: one value has one type (formalism 4.3). "
                                      + $"Name '{name}' itself in the generic function, or annotate the parameter there with a concrete type.")) ]

/// A generic body calling a generic callee with its OWN signature variables:
/// the callee's obligations are then the caller's too (`function r2(x: T^0)
/// -> T^0 = r(x)` over `r(x: T^0) -> T^0 = sqrt(x)`), since whatever instance
/// reaches the caller reaches the callee. The call judgment cannot decide
/// them here (the instance is open), so they are re-recorded against the
/// caller's variable -- read off the declared parameters against the
/// arguments, as monomorphization will -- and judged at the caller's calls.
let internal propagateGenericObligations (env: TypeEnv) (tFunc: TypedExpr)
                                         (paramTys: IRType list) (tArgs: TypedExpr list) : unit =
    match env.CurrentGenericObligations, calleeDeclId env tFunc with
    | Some acc, Some fid ->
        (match env.Shared.FuncGenericObligations.TryGetValue fid with
         | true, obs ->
             let rec learn (p: IRType) (a: IRType) (m: Map<int, IRType>) =
                 match IR.stripUnits (env.Shared.Subst.Resolve p), IR.stripUnits (env.Shared.Subst.Resolve a) with
                 | IRTInfer r, at -> if m.ContainsKey r then m else Map.add r at m
                 | ArrayElem pa, ArrayElem aa -> learn pa.ElemType aa.ElemType m
                 // A callee parameter its body SHAPED (`reduce(row, ..)`
                 // made `row: T^1` an array whose element carries the
                 // obligation), handed the caller's own `T^k` it only
                 // forwards -- still its arity-k variable, never shaped
                 // here (see the call judgment's linkOwn). The element
                 // obligation is the caller's, filed under that variable:
                 // the judgment reads an array instance's ELEMENT
                 // (concreteElemOf). It used to be dropped, so
                 // `outer(q: T^1) = halfsum(q)` over a complex row reached
                 // g++ (BL9002) where `halfsum(zs)` is BL3019.
                 | ArrayElem pa, (IRTInfer c as at)
                         when (env.Shared.Subst.GetArityConstraint c) |> Option.exists (fun k -> k = pa.IndexTypes.Length) ->
                     learn pa.ElemType at m
                 | IRTTuple pts, IRTTuple ats when pts.Length = ats.Length ->
                     List.fold2 (fun m pt at -> learn pt at m) m pts ats
                 | _ -> m
             let n = min paramTys.Length tArgs.Length
             let inst =
                 List.fold2 (fun m p (a: TypedExpr) -> learn p a.Type m) Map.empty
                     (List.truncate n paramTys) (List.truncate n tArgs)
             let callerVar (v: int) =
                 match env.Shared.Subst.Resolve (IRTInfer v) |> IR.stripUnits with
                 | IRTInfer r ->
                     (match Map.tryFind r inst |> Option.map IR.stripUnits with
                      | Some (IRTInfer c) when env.Shared.Subst.IsPolymorphicId c && c <> r -> Some c
                      | _ -> None)
                 | _ -> None
             // The caller's variable for one of the callee's, or the type the call gives it.
             // A nested function's obligation may also name a variable of a declaration
             // around it, which no call maps.
             let side (x: int) : Choice<int, IRType> option =
                 match callerVar x, env.Shared.Subst.Resolve (IRTInfer x) |> IR.stripUnits with
                 | Some c, _ -> Some (Choice1Of2 c)
                 | None, IRTInfer r ->
                     (match Map.tryFind r inst with
                      | Some t -> if (argumentElemOf env.Shared.Subst t).IsSome then Some (Choice2Of2 t) else None
                      | None ->
                          if env.CurrentSignature :: env.EnclosingSignatures |> List.concat
                             |> List.exists (fun t -> (freeInferVars env.Shared.Subst (env.Shared.Subst.Resolve t)).Contains r)
                          then Some (Choice1Of2 r) else None)
                 | None, _ -> None
             for ob in obs do
                 match ob with
                 | GOCast (v, h, t, rd) ->
                     callerVar v |> Option.iter (fun c -> acc.Add(GOCast (c, h, t, rd)))
                 | GOFractionalMath (v, nm) ->
                     callerVar v |> Option.iter (fun c -> acc.Add(GOFractionalMath (c, nm)))
                 | GOPromotion (v, o, p, lit) ->
                     callerVar v |> Option.iter (fun c -> acc.Add(GOPromotion (c, o, p, lit)))
                 | GOLiteralFit (v, o, lit) ->
                     callerVar v |> Option.iter (fun c -> acc.Add(GOLiteralFit (c, o, lit)))
                 | GOLiteralJoin (v, lit) ->
                     callerVar v |> Option.iter (fun c -> acc.Add(GOLiteralJoin (c, lit)))
                 | GOBroadcastElem (v, o, p, r) ->
                     callerVar v |> Option.iter (fun c -> acc.Add(GOBroadcastElem (c, o, p, r)))
                 | GONumericOperand (v, o, s) ->
                     callerVar v |> Option.iter (fun c -> acc.Add(GONumericOperand (c, o, s)))
                 | GOBoolOperand (v, o) ->
                     callerVar v |> Option.iter (fun c -> acc.Add(GOBoolOperand (c, o)))
                 | GOKeyObserve (v, o) ->
                     callerVar v |> Option.iter (fun c -> acc.Add(GOKeyObserve (c, o)))
                 | GOSubscript (v, axis) ->
                     callerVar v |> Option.iter (fun c -> acc.Add(GOSubscript (c, axis)))
                 | GOPowBase (v, b) ->
                     callerVar v |> Option.iter (fun c -> acc.Add(GOPowBase (c, b)))
                 | GOFloatInstanceCast (v, h) ->
                     callerVar v |> Option.iter (fun c -> acc.Add(GOFloatInstanceCast (c, h)))
                 | GOPowExponent (v, w) ->
                     // Each side the caller passes its own variable to stays
                     // an obligation; a side it passes a concrete element
                     // decides that half here.
                     let concrete (x: int) =
                         match env.Shared.Subst.Resolve (IRTInfer x) |> IR.stripUnits with
                         | IRTInfer r -> Map.tryFind r inst |> Option.bind (concreteElemOf env.Shared.Subst)
                         | _ -> None
                     (match callerVar v, callerVar w with
                      | Some c, Some d when c <> d -> acc.Add(GOPowExponent (c, d))
                      | None, Some d -> concrete v |> Option.iter (fun be -> acc.Add(GOPowBase (d, be)))
                      | Some c, None ->
                          // A concrete exponent: only a floating one demands
                          // anything of the base (GOPromotion's rule).
                          (match concrete w with
                           | Some ((ETFloat32 | ETFloat64) as p) -> acc.Add(GOPromotion (c, "^", p, false))
                           | Some ((ETComplex64 | ETComplex128) as p) -> acc.Add(GOPromotion (c, "^", p, false))
                           | _ -> ())
                      | _ -> ())
                 | GOElemIs (v, e) ->
                     callerVar v |> Option.iter (fun c -> acc.Add(GOElemIs (c, e)))
                 | GOComplexPart (v, e) ->
                     callerVar v |> Option.iter (fun c -> acc.Add(GOComplexPart (c, e)))
                 | GOElemAgree (v, w, o) ->
                     // Each side is the caller's variable for it, or a type: what the call
                     // hands a parameter.
                     (match side v, side w with
                      | Some (Choice1Of2 c), Some (Choice1Of2 d) when c <> d -> acc.Add(GOElemAgree (c, d, o))
                      | Some (Choice1Of2 c), Some (Choice2Of2 t) | Some (Choice2Of2 t), Some (Choice1Of2 c) ->
                          acc.Add(GOElemMeets (c, t, o))
                      | _ -> ())
                 | GOElemMeets (v, t, o) ->
                     match side v with
                     | Some (Choice1Of2 c) -> acc.Add(GOElemMeets (c, t, o))
                     | _ -> ()
         | _ -> ())
    | _ -> ()

/// Strip unit annotations at every depth (array elements, tuple components,
/// function slots). The call judgment compares SHAPES with units removed --
/// units are judged by their own rule (`unitClash`), and letting unify's
/// unit arm see them would bind a generic `T` to `Float<m>`, giving
/// `variance` an `m` result where its recorded transform says `m^2`.
let rec internal stripUnitsDeep (subst: Subst) (ty: IRType) : IRType =
    let go = stripUnitsDeep subst
    match subst.Resolve ty with
    | IRTUnitAnnotated (inner, _) -> go inner
    | IRTTuple ts -> IRTTuple (ts |> List.map go)
    | IRTArrow (slots, ret, identity) ->
        let slot = function
            | SVal t -> SVal (go t)
            | s -> s
        IRTArrow (slots |> List.map slot, go ret, identity)
    | IRTIdxTagged (inner, r) -> IRTIdxTagged (go inner, r)
    | IRTComputation t -> IRTComputation (go t)
    | IRTDist (order, elem, axes) -> IRTDist (order, go elem, axes)
    | t -> t

/// THE TUPLE LITERALS AMONG THE ELEMENTS OF AN ARRAY LITERAL adapt component by
/// component (formalism 2.4, gap G630): `[(1, 2.0), (x, y)]` takes the widths of
/// `x` and `y`, and `[(1, 2.0), (5000000000, 4.0)]` the wider default, by the
/// peer rule scalar elements have. Widths only: a component of another class,
/// and a column with a value whose type is still open, are left for the
/// element unification to judge.
let rec internal adaptTuplePeers (env: TypeEnv) (elems: TypedExpr list) : TypeResult<TypedExpr list> =
    let subst = env.Shared.Subst
    let componentTypes (e: TypedExpr) =
        match IR.stripUnits (subst.Resolve e.Type) with
        | IRTTuple ts -> ts
        | _ -> []
    let arity = match elems with e :: _ -> (componentTypes e).Length | [] -> 0
    let ownComponents (e: TypedExpr) =
        match e.Kind with
        | TExprTuple cs when not e.IdentityBoundary && cs.Length = arity -> Some cs
        | _ -> None
    if arity = 0
       || not (elems |> List.forall (fun e -> (componentTypes e).Length = arity))
       || not (elems |> List.exists (fun e -> (ownComponents e).IsSome)) then Ok elems
    else
        let isOpen (e: TypedExpr) =
            match IR.stripUnits (subst.Resolve e.Type) with
            | IRTInfer _ -> true
            | _ -> false
        let column (peers: TypedExpr list) =
            if peers |> List.exists isOpen then Ok peers
            elif peers |> List.exists (fun c -> (literalOnlyElem subst c).IsSome) then adaptLiteralPeersChecked env peers
            // (a column of arrays, an array literal among them: gap G814)
            elif peers |> List.exists isBracketRow then adaptArrayLiteralPeers env peers
            else adaptTuplePeers env peers
        elems
        |> List.map (fun e ->
            match ownComponents e with
            | Some cs -> cs
            // A tuple that is already a value stands for its components.
            | None -> componentTypes e |> List.map (fun t -> fixedLiteral { e with Type = t }))
        |> List.transpose
        |> List.map column
        |> sequenceResults
        |> Result.map (fun columns ->
            List.map2 (fun (e: TypedExpr) (cs: TypedExpr list) ->
                match ownComponents e with
                | Some _ -> { e with Kind = TExprTuple cs; Type = IRTTuple (cs |> List.map (_.Type)) }
                | None -> e) elems (List.transpose columns))

/// The cells of a row in source order: a bracket nest's own, and one value of its
/// cell type standing for a row that is already an array.
let private nestedCellsOf (subst: Subst) (row: TypedExpr) : TypedExpr list =
    let rec cellType (t: IRType) =
        match subst.Resolve t with
        | ArrayElem at -> cellType at.ElemType
        | _ -> t
    let rec go (e: TypedExpr) : TypedExpr list =
        match e.Kind, subst.Resolve e.Type with
        | TExprArrayLit (cells, _), _ when isBracketRow e -> List.collect go cells
        | _, ArrayElem _ -> [ fixedLiteral { e with Type = cellType e.Type } ]
        | _ -> [ e ]
    go row

/// `row` with the cells `nestedCellsOf` gave replaced by the first of `cells`,
/// and the cells left over. A row that is already an array stays as it is.
let rec private putNestedCells (subst: Subst) (cells: TypedExpr list) (row: TypedExpr) : TypedExpr * TypedExpr list =
    match row.Kind, cells with
    | TExprArrayLit (own, rowTy), _ when isBracketRow row ->
        let own, left = List.mapFold (putNestedCells subst) cells own
        ({ row with Kind = TExprArrayLit (own, rowTy) }, left)
    | _, cell :: left ->
        ((match subst.Resolve row.Type with ArrayElem _ -> row | _ -> cell), left)
    | _, [] -> (row, [])

/// The elements of one array literal, agreed on ONE type: literal widths
/// adapted, then every element unified with the first.
let internal agreeElements (env: TypeEnv) (tElems: TypedExpr list) : TypeResult<TypedExpr list> =
    // ROUND 6: literal-only elements take the width of a non-literal
    // element of their class, else join to the widest default
    // (adaptLiteralPeers); the class join below is unchanged.
    adaptLiteralPeersChecked env tElems
    |> Result.bind (adaptTuplePeers env)
    |> Result.bind (fun tElems ->
    // Numeric LITERALS adopt the literal's joined element type (they
    // have no committed type of their own: `[1, 2.5, 3]` is Float64,
    // exactly as `let x: Float64 = 1` is). A non-literal VALUE never
    // widens implicitly -- it meets the unification below as it is.
    let tElems =
        let isNumLit (e: TypedExpr) =
            match e.Kind with
            | TExprLit (LitInt _ | LitFloat _) -> true
            | TExprUnaryOp (OpNeg, { Kind = TExprLit (LitInt _ | LitFloat _) }) -> true
            | _ -> false
        let prims =
            tElems |> List.map (fun e ->
                match env.Shared.Subst.Resolve e.Type with
                | IRTScalar et -> Some et
                | _ -> None)
        if tElems.Length >= 2 && prims |> List.forall Option.isSome && tElems |> List.exists isNumLit then
            let joined =
                prims |> List.map Option.get
                |> List.reduce (fun a b -> match IR.promoteElemType a b with Some p -> p | None -> a)
            let rec retype (e: TypedExpr) =
                match e.Kind with
                | TExprUnaryOp (OpNeg, inner) -> { e with Kind = TExprUnaryOp (OpNeg, retype inner); Type = IRTScalar joined }
                | _ -> { e with Type = IRTScalar joined }
            tElems |> List.map (fun e ->
                if isNumLit e && (match env.Shared.Subst.Resolve e.Type with IRTScalar et -> et <> joined | _ -> false)
                   && (match joined with ETFloat32 | ETFloat64 | ETComplex64 | ETComplex128 | ETInt32 | ETInt64 | ETNat32 | ETNat64 -> true | _ -> false)
                then retype e
                else e)
        else tElems
    // ONE ELEMENT TYPE. The literal's type is read off its FIRST element
    // (inferArrayLitType), so every other element must agree with it:
    // unified (numeric literals still widen together -- `[1, 2.5]` is
    // Float64 -- through the literal-variable rules) with units judged
    // on their own, like every other seam. Before this the rest were
    // never looked at: `[a_m, b_s]` took meters, `[1.5, true]` printed
    // [1.5, 1], two differently tagged rows stacked, and mixed Int/Float
    // or mixed rank died in g++.
    let unitsOf (t: IRType) =
        match env.Shared.Subst.Resolve t with
        | ArrayElem at -> IR.getUnits (env.Shared.Subst.Resolve at.ElemType)
        | r -> IR.getUnits r
    let disagreement =
        match tElems with
        | first :: rest ->
            rest |> List.tryPick (fun e ->
                // Two nested SUB-LITERALS (rows written in brackets)
                // are the literal's own shape, which the ragged /
                // compact-simplex inference owns: `[[1, 2, 3], [4, 5],
                // [6]]` has rows of different types on purpose.
                let bothSubLiterals = first.Kind.IsTExprArrayLit && e.Kind.IsTExprArrayLit
                if bothSubLiterals then None else
                match unitsOf first.Type, unitsOf e.Type with
                | Some a, Some b when not (unitCompatible a b) || not (unitSameScale a b) ->
                    Some (e, UnitMismatch ("the elements of an array literal", ppUnitSig a, ppUnitSig b))
                | _ ->
                    match unify env.Shared.Subst (stripUnitsDeep env.Shared.Subst first.Type) (stripUnitsDeep env.Shared.Subst e.Type) with
                    | Ok () -> None
                    | Error _ ->
                        Some (e, TypeMismatch (env.Shared.Subst.Resolve first.Type, env.Shared.Subst.Resolve e.Type)))
        | [] -> None
    match disagreement with
    | Some (e, err) ->
        if e.Span.StartLine > 0 then setCurrentExprSpan e.Span
        Error err
    | None -> Ok tElems)

/// A numeric LITERAL argument (optionally negated). A literal synthesizes its
/// natural type (`3` is Int64) but, like at every other checking seam, adapts
/// to the scalar it is written against -- `f(3)` into an `Int32` or a
/// `Float32` parameter is the literal meaning that type, not a narrowing.
let internal numericLiteralKind (a: TypedExpr) : ElemType option =
    let rec go (e: TypedExpr) =
        match e.Kind with
        | TExprLit (LitInt _) -> Some ETInt64
        | TExprLit (LitFloat _) -> Some ETFloat64
        | TExprUnaryOp (OpNeg, inner) -> go inner
        | _ -> None
    go a

/// The LITERAL SHAPE of an argument: a numeric literal leaf, a tuple of
/// shapes (a tuple literal's components adapt one by one: `h((1.5, 2.0))` into
/// `(Float32, Float32)` is two literals meaning Float32, not a narrowing of a
/// `(Float64, Float64)` value), or nothing.
type internal ArgLit =
    | ALNone
    | ALLeaf of ElemType
    | ALTuple of ArgLit list

let rec internal argLiteralShape (a: TypedExpr) : ArgLit =
    match a.Kind with
    | TExprTuple es -> ALTuple (es |> List.map argLiteralShape)
    | _ ->
        match numericLiteralKind a with
        | Some et -> ALLeaf et
        | None -> ALNone

/// Coarse head kind of a RESOLVED type, for the judgment's fallback: two
/// different known kinds never agree; `None` (an open, deferred or otherwise
/// unmodelled head) stands down.
let internal headKindOf (t: IRType) : string option =
    match t with
    | IRTScalar _ -> Some "scalar"
    | ArrayElem _ -> Some "array"
    | FuncElem _ -> Some "function"
    | IRTTuple _ -> Some "tuple"
    | IRTNamed _ -> Some "named"
    | IRTDist _ -> Some "dist"
    | _ -> None

/// THE PER-ARGUMENT JUDGMENT: does an argument of type `a` meet a parameter
/// of (instantiated) type `p`? `None` = agrees; `Some e` = refused, with the
/// most specific error unify produced (the caller wraps it).
///
/// Unification with exactly the coercions the emitted C++ call performs and
/// the language licenses at a call:
///   * UNITS are transparent (stripped; `unitClash` owns them);
///   * a concrete SCALAR argument WIDENS into a concrete scalar parameter it
///     promotes to (`Int64` -> `Float64`; never narrowing, and never inside
///     an array or a function type, where no element conversion exists) --
///     and a numeric literal adapts to any numeric parameter of its kind;
///   * an UNTAGGED integer meets a `Nat<I>` parameter (the cast / bounds
///     story belongs to the index seam, not here); a DIFFERENT tag refuses --
///     `Nat<Lon>` into `Nat<Lat>` is the nominal rule kernel application
///     already enforces;
///   * the virtual/stored character of an array is not compared (a range
///     passed to an array parameter is materialized by the call).
///
/// ONLY THE COPIES BIND. `copies` is the set of instantiated variables -- the
/// callee's, and those of a generic function passed as an argument; the
/// judgment binds nothing else -- not the declaration (never instantiated
/// into this call), not a variable the callee shares with its environment
/// (a lambda's or a function-typed parameter's), and not the CALLER's: an
/// argument that is still OPEN at a position is not judged there (binding a
/// caller's variable from a callee's signature is inference this seam has
/// never done; the post-zonk sweep judges it once it is closed), and a
/// fallback unify is attempted only on a closed argument.
let rec internal argPairClash (subst: Subst) (copies: Set<int>) (widen: bool) (litKind: ArgLit)
                              (p: IRType) (a: IRType) : TypeError option =
    // A copy an EARLIER argument already taught: this argument must meet
    // what the first one taught, by the same judgment -- tags, element types
    // (no widening inside an array) and, via the extent pass over the
    // resolved copies in the caller, static extents. The monomorph is built
    // from the FIRST teaching, so a later argument that disagrees on any of
    // them is handed to a specialization of the wrong shape: `second(B5, A3)`
    // over `(a: T^1, b: T^1) -> T^1 = b` typed a 3-cell value Idx<5>, and
    // `second0((1 : Lat), (4 : Lon))` made a Lat index of 4.
    // (`firstAbstractVarConflict` still runs first and keeps its wording for
    // the rank / narrowing conflicts it models.)
    // (`y: T` beside `x: T^1`, once x's argument is known: its cells' type, bound by resolving it)
    (match p with
     | IRTInfer pid when not (subst.GetDerivedSources pid).IsEmpty -> subst.Resolve p |> ignore
     | _ -> ())
    match p with
    | IRTInfer pid when copies.Contains pid && (subst.TryFind pid).IsSome ->
        argPairClash subst copies widen litKind (subst.Resolve p) a
    | _ ->
    // Resolve the parameter's HEAD only, so its children still show which
    // positions are copies (the check above, one level down).
    let rec headResolve (t: IRType) =
        match t with
        | IRTInfer id ->
            (match subst.TryFind id with
             | Some t' -> headResolve t'
             | None -> t)
        | _ -> t
    let p = headResolve p
    let a = subst.Resolve a
    let recur = argPairClash subst copies
    let mismatch () = Some (TypeMismatch (p, a))
    let viaUnify (x: IRType) (y: IRType) =
        match unify subst x y with
        | Ok () -> None
        | Error e -> Some e
    match p, a with
    | IRTUnitAnnotated (pi, _), _ -> recur widen litKind pi a
    | _, IRTUnitAnnotated (ai, _) -> recur widen litKind p ai
    // Deferred / variadic forms have their own seams (a loop object reaching
    // an array parameter is materialized at the call; a pack is
    // monomorphization's).
    | _, (IRTLoop _ | IRTPoly _) | IRTPoly _, _ -> None
    | _, IRTComputation ai -> recur widen litKind p ai
    | IRTComputation pi, _ -> recur widen litKind pi a
    // A generic function passed as a value brings copies of its own variables,
    // which this call decides as it decides the callee's (genericUseCopiesOf).
    | IRTInfer pid, IRTInfer aid when copies.Contains pid && copies.Contains aid ->
        if pid = aid then None else viaUnify p a
    | _, IRTInfer aid when copies.Contains aid && not p.IsIRTInfer -> viaUnify a (stripUnitsDeep subst p)
    | _, IRTInfer _ -> None
    // An instantiated signature variable binds to the argument's shape --
    // which is what makes two positions sharing one variable agree. Any other
    // open parameter variable is not this call's to bind.
    | IRTInfer pid, _ when copies.Contains pid ->
        match subst.GetArityConstraint pid, a with
        // A caret claims RANK; unify's pin counts index SLOTS. A compact
        // group (`SymIdx<2, n>`) is one slot of rank 2, so a packed array
        // meets a `T^2` parameter by rank only. REFUSED (G435): the variable
        // was accepted here without binding, so nothing told the body about
        // the packing, and its one instance is compiled for dense storage --
        // `function sq(a: T^2) = a * a` over a SymIdx array allocated and read
        // the result as dense cells and printed uninitialized memory. A body
        // that looks at the parameter's shape already refused the argument.
        | Some k, ArrayElem aa when aa.IndexTypes.Length <> k && concreteRankOf subst a = Some k -> mismatch ()
        | _ -> viaUnify p (stripUnitsDeep subst a)
    | IRTInfer _, _ -> None
    // (`Nat<_>` takes a bare or unit-carrying unsigned integer as it takes an Int64:
    // coerceIndexArgs converts it)
    | IRTIdxTagged (pi, IRefAny), _
        when (match IR.stripUnits (subst.Resolve a) with IRTScalar (ETNat32 | ETNat64) -> true | _ -> false) && IR.stripUnits (subst.Resolve pi) = IRTScalar ETInt64 -> None
    | IRTIdxTagged (pi, IRefAny), _ -> recur widen litKind pi (stripTagAnnotation a)
    | IRTIdxTagged (pi, r1), IRTIdxTagged (ai, r2) ->
        let same =
            match r1, r2 with
            | IRefNamed n1, IRefNamed n2 -> n1 = n2
            | IRefAnon (i1, _), IRefAnon (i2, _) -> i1 = i2
            | _ -> false
        // (a `Nat<_>` argument is a plain integer, as in the next arm:
        // coerceIndexArgs converts it at the same checked door)
        if same || r2 = IRefAny then recur widen litKind pi ai else mismatch ()
    | IRTIdxTagged (pi, _), _ -> recur widen litKind pi a
    | _, IRTIdxTagged (ai, _) -> recur widen litKind p ai
    | IRTScalar pe, IRTScalar ae ->
        let isInt e = (e = ETInt32 || e = ETInt64 || isUnsigned e)
        let isNumeric e = (e <> ETBool && e <> ETString && e <> ETUnit)
        if pe = ae then None
        // THE MIXING RULE at a call (formalism 2.4): an integer -- a literal
        // included -- never meets a float or complex parameter; the caller
        // converts with the type in call position.
        elif widen && isInt ae && isNumeric pe && not (isInt pe) then
            let what =
                match litKind with
                | ALLeaf _ -> "an integer literal"
                | _ -> $"an {ppIRType (IRTScalar ae)} value"
            let advice =
                match litKind with
                | ALLeaf _ -> "write the literal with a decimal point (`2.0`, not `2`)"
                | _ -> $"convert it with the type in call position, {ppIRType (IRTScalar pe)}(n)"
            Some (ImplicitNumericMix
                      ($"implicit numeric conversion: {what} is passed where a {ppIRType (IRTScalar pe)} is expected, "
                       + $"and Blade converts nothing implicitly -- {advice}."))
        else
            match litKind, pe with
            // A LITERAL adapts to its parameter within its class (R19 judges
            // its value against the width: literalArgMisfit / IRMono).
            | ALLeaf ETInt64, (ETInt32 | ETInt64 | ETNat32 | ETNat64) when widen -> None
            | ALLeaf ETFloat64, (ETFloat32 | ETFloat64) when widen -> None
            // A literal adapts only within its own CLASS (formalism 2.4): a
            // float literal is no complex argument (the operator embedding
            // `2.0 * z` is the mixing rule's, not a call's).
            | ALLeaf ETFloat64, (ETComplex64 | ETComplex128) when widen ->
                Some (ImplicitNumericMix
                          ($"implicit numeric conversion: a float literal is passed where a {ppIRType (IRTScalar pe)} is expected, "
                           + $"and a literal adapts only within its own class -- write the complex value, complex(x, 0.0)."))
            // An Int64 into an Int32 parameter: Lowering's narrowing proof
            // (refuseArgumentConversions, fitsInt32) admits a statically
            // proven value and refuses any other one (BL3020) -- the checker
            // leaves it to that judgment.
            | _ when widen && pe = ETInt32 && ae = ETInt64 -> None
            // G275 (formalism 2.4): a FIXED non-literal argument meets its
            // parameter without conversion -- Float32 into Float64, Int32
            // into Int64, Complex64 into Complex128 and real into complex
            // all need an explicit cast at the call.
            // (an unsigned and a signed integer: neither holds the other)
            | _ when widen && isNumeric ae && isNumeric pe
                     && (promoteElemType ae pe = Some pe || (isInt ae && isInt pe && (isUnsigned ae || isUnsigned pe))) ->
                let aS = ppIRType (IRTScalar ae)
                let pS = ppIRType (IRTScalar pe)
                let article (s: string) = if s.StartsWith "I" then "an" else "a"
                Some (ImplicitNumericMix
                          ($"implicit numeric conversion: {article aS} {aS} value is passed where {article pS} {pS} is expected, "
                           + $"and Blade converts nothing implicitly -- convert it with the type in call position, {pS}(x)."))
            | _ -> mismatch ()
    | ArrayElem pa, ArrayElem aa ->
        if pa.IndexTypes.Length <> aa.IndexTypes.Length then mismatch ()
        else
            let bad =
                List.zip pa.IndexTypes aa.IndexTypes
                |> List.indexed
                |> List.tryFind (fun (_, (pi, ai)) -> indexPairIncompatible pi ai)
            match bad with
            // Tree identity has its own, more precise refusal (BL4003, the
            // post-zonk `collectAppTreeErrors` sweep names both tree types
            // and why equal leaf counts do not make them one space).
            | Some (_, (pi, ai)) when (match pi.Tag, ai.Tag with
                                      | Some (TreeTag _), _ | _, Some (TreeTag _) -> true
                                      | _ -> false) -> None
            | Some (slot, (pi, ai)) when indexRankDiffers pi ai ->
                Some (IndexRankMismatch ($"index slot {slot}",
                                         ppIndexType pi, max 1 pi.Rank,
                                         ppIndexType ai, max 1 ai.Rank))
            | Some _ -> mismatch ()
            | None -> recur false ALNone pa.ElemType aa.ElemType
    | IRTTuple ps, IRTTuple args ->
        if ps.Length <> args.Length then mismatch ()
        else
            let comps =
                match litKind with
                | ALTuple ls when ls.Length = ps.Length -> ls
                | _ -> List.replicate ps.Length ALNone
            List.zip3 ps args comps |> List.tryPick (fun (x, y, l) -> recur widen l x y)
    | FuncElem (pps, pr), FuncElem (aps, ar) ->
        if pps.Length <> aps.Length then mismatch ()
        else
            (List.zip pps aps |> List.tryPick (fun (x, y) -> recur false ALNone x y))
            |> Option.orElseWith (fun () -> recur false ALNone pr ar)
    | IRTNamed n1, IRTNamed n2 -> if n1 = n2 then None else mismatch ()
    | _ ->
        match headKindOf p, headKindOf a with
        | Some k1, Some k2 when k1 <> k2 -> mismatch ()
        // Two Dists: order and axes have their own seams (the ppl formers);
        // the call keeps the class-only judgment it always had.
        | Some "dist", Some "dist" -> None
        | Some _, Some _ when Set.isEmpty (freeInferVars subst a) -> viaUnify p a
        | _ -> None

/// G276 (1): a per-cell kernel slot (a sort key, a mask predicate) filled by
/// a CALLABLE REFERENCE -- a let-bound lambda named, an alias of one, a
/// function name -- meets the cells it is handed exactly as a lambda written
/// there does: the slot's parameter is the reference's OWN type (its binder's,
/// an instance of a declaration's scheme), so a parameter its body left open
/// is decided by the cells (the first use of one value decides, formalism
/// 4.3), and a decided or declared one is judged against them by the call
/// judgment -- no implicit conversion (formalism 2.4), so a Float64 predicate
/// over Float32 cells is refused instead of converting every cell. An open
/// SIGNATURE variable (a declaration's own, never instantiated here) is not
/// this slot's to bind.
let internal callableRefParamMeetsCells (env: TypeEnv) (k: TypedExpr) (cell: IRType) : Result<unit, TypeError> =
    match k.Kind with
    | TExprVar _ ->
        (match IR.stripUnits (env.Shared.Subst.Resolve k.Type) with
         | FuncElem ([ p ], _) ->
             (match IR.stripUnits (env.Shared.Subst.Resolve p) with
              | IRTInfer v when env.Shared.Subst.IsPolymorphicId v -> Ok ()
              | IRTInfer _ -> unify env.Shared.Subst p cell
              // (a kernel slot has no call-site narrowing proof: an Int64 cell
              // into an Int32 parameter wraps, and is refused)
              | IRTScalar ETInt32 when (match IR.stripUnits (env.Shared.Subst.Resolve cell) with
                                        | IRTScalar ETInt64 -> true
                                        | IRTIdxTagged (inner, _) -> IR.stripUnits (env.Shared.Subst.Resolve inner) = IRTScalar ETInt64
                                        | _ -> false) ->
                  Error (ImplicitNumericMix
                             ("implicit numeric conversion: this kernel's parameter is an Int32, and the cells it is handed are Int64 -- "
                              + "the slot would wrap each cell into the narrower integer, and Blade converts nothing implicitly; "
                              + "declare the parameter Int64, or convert the array first (Int32(xs))."))
              | _ ->
                  match argPairClash env.Shared.Subst Set.empty true ALNone p cell with
                  | None -> Ok ()
                  | Some e -> Error e)
         | _ -> Ok ())
    | _ -> Ok ()

/// An unannotated kernel parameter has the unit of the cells it receives, for the
/// unit walks, where its type says another: the body pinned it to a bare number
/// (`lambda(x) -> 0.0 - x`), or to an array of them, or it shares its variable with
/// another parameter (SharedTables.PinnedParamUnits; G769, G945). `kernel` has met
/// its cells already.
let internal notePinnedParamUnits (env: TypeEnv) (kernel: TypedExpr) (cells: IRType list) : unit =
    match kernel.Kind with
    | TExprLambda info when info.Params.Length = cells.Length ->
        // The type of the numbers a parameter or an operand holds, a row's cells'.
        let number (t: IRType) =
            match env.Shared.Subst.Resolve t with
            | ArrayElem at -> env.Shared.Subst.Resolve at.ElemType
            | r -> r
        List.iter2 (fun (p: TypedParam) cell ->
            let isOpen = match p.Type with IRTInfer _ -> true | ArrayElem at -> at.ElemType.IsIRTInfer | _ -> false
            let own, units = carriedUnits env p.Type, carriedUnits env cell
            let isScalar (t: IRType) = (IR.stripUnits (number t)).IsIRTScalar
            // (it shares its variable with a parameter over cells with a unit, and its own cells are open: so is their unit)
            if isOpen && own.IsSome && units.IsNone && isScalar p.Type && (number cell).IsIRTInfer then
                env.Shared.PinnedParamUnits[p.VarId] <- Some unitOpen
            else
            // (An open unit is the caller's caller's to give: nothing is known here.)
            if isOpen && not (units |> Option.exists _.Open)
               && ((own.IsNone && units.IsSome) || (isScalar p.Type && isScalar cell)) then
                if own = units then env.Shared.PinnedParamUnits.Remove p.VarId |> ignore
                else env.Shared.PinnedParamUnits[p.VarId] <- units) info.Params cells
    | _ -> ()

/// The one parameter of a `mask` predicate or a `sort` key meets the cells it is
/// handed. A lambda's takes the cell type (an unannotated one learns it) -- but
/// one declared `Int64` takes an index value as a map kernel's does: the index
/// type drops, and an integer EnumIdx's value is read as written (Zonk.observeKernel).
let internal cellParamMeets (env: TypeEnv) (k: TypedExpr) (cell: IRType) : Result<unit, TypeError> =
    match k.Kind with
    | TExprLambda info when info.Params.Length = 1 ->
        let p = info.Params[0].Type
        (match IR.stripUnits (env.Shared.Subst.Resolve p), IR.stripUnits (env.Shared.Subst.Resolve cell) with
         | IRTScalar ETInt64, IRTIdxTagged (inner, _) when IR.stripUnits (env.Shared.Subst.Resolve inner) = IRTScalar ETInt64
                                                          && IR.getUnits (env.Shared.Subst.Resolve p) = IR.getUnits (env.Shared.Subst.Resolve cell) -> Ok ()
         | _ -> unify env.Shared.Subst p cell |> Result.map (fun () -> notePinnedParamUnits env k [ cell ]))
    | _ -> callableRefParamMeetsCells env k cell

/// SHARED STATIC-EXTENT REFINEMENT. Extents are deliberately NOT part of type
/// identity (unify never compares them -- extents are shape-monomorphized at
/// codegen instead), so agreement is a refinement checked AFTER a successful
/// unify, and it is checked by this one predicate at every seam where a value
/// meets a declared shape: call arguments (BL3016 `ExtentArgMismatch`) and
/// ascriptions -- `let`, annotated returns, match arms and block finals --
/// plus `if`/`match` branches against each other (BL3016
/// `ExtentAscribeMismatch`).
///
/// Codegen treats a LITERAL extent as ground truth: it bakes it into
/// subscripts, loop bounds and allocations (`copy_n` of the declared count),
/// so a disagreement is a memory error, not a naming quarrel. Literal vs
/// literal only (through `tryEvalIntIR`), equal slot counts only (a rank clash
/// is unify's); a symbolic, ragged or runtime extent reads `.extents[d]` and
/// stands down. Returns (0-based slot, expected extent, actual extent).
let internal staticExtentClash (subst: Subst) (expected: IRType) (actual: IRType)
                               : (int * int64 * int64) option =
    match subst.Resolve expected, subst.Resolve actual with
    | ArrayElem ea, ArrayElem aa when ea.IndexTypes.Length = aa.IndexTypes.Length ->
        List.zip ea.IndexTypes aa.IndexTypes
        |> List.indexed
        |> List.tryPick (fun (d, (ei, ai)) ->
            match tryEvalIntIR ei.Extent, tryEvalIntIR ai.Extent with
            | Some e, Some a when e <> a -> Some (d, e, a)
            | _ -> None)
    | _ -> None

/// Is an axis one whose length is a single number (no packed group, no ragged,
/// compound or grouped axis)?
let private isPlainAxis (ix: IRIndexType) : bool = ix.IxKind = IxKPlain && ix.Symmetry = SymNone && ix.Rank = 1

/// The literal lengths a type states on its plain axes (Types.StatedLength),
/// those of a tuple's components included.
let internal statedLengthsOf (subst: Subst) (ty: IRType) : StatedLength list =
    let rec go (path: int list) (t: IRType) =
        match IR.stripUnits (subst.Resolve t) with
        | ArrayElem at ->
            at.IndexTypes |> List.indexed |> List.choose (fun (axis, ix) ->
                if isPlainAxis ix then tryEvalIntIR ix.Extent |> Option.map (fun n -> { Path = List.rev path; Axis = axis; Length = n })
                else None)
        | IRTTuple ts -> ts |> List.mapi (fun i t -> go (i :: path) t) |> List.concat
        | IRTPoly (b, _) -> go path b
        | _ -> []
    go [] ty

/// The other half of staticExtentClash's rule: the lengths `expected` states
/// where `actual` has a length only the run knows. (One named axis on both
/// sides is one axis: its length is the name's.)
let internal unmetStatedLengths (subst: Subst) (expected: IRType) (actual: IRType) : StatedLength list =
    let rec axesAt (path: int list) (t: IRType) =
        match path, IR.stripUnits (subst.Resolve t) with
        | [], ArrayElem at -> Some at.IndexTypes
        | i :: rest, IRTTuple ts when i < ts.Length -> axesAt rest ts[i]
        | _ -> None
    statedLengthsOf subst expected |> List.filter (fun s ->
        match axesAt s.Path expected, axesAt s.Path actual with
        | Some es, Some xs when es.Length = xs.Length ->
            let e, a = es[s.Axis], xs[s.Axis]
            // (the axis of the groups is one: a cell per group, stored densely)
            (isPlainAxis a || (a.IxKind = IxKGroupOuter && a.Symmetry = SymNone && a.Rank = 1))
            && (tryEvalIntIR a.Extent).IsNone
            && not (e.Tag.IsSome && e.Tag = a.Tag && not (e.Tag.Value.StartsWith "__"))
        | _ -> false)

/// A parameter with the lengths its type states: an argument whose length only
/// the run knows is compared with them (Lowering.compareDeclaredLengths, BL8011;
/// gap G560).
let internal withStatedLengths (subst: Subst) (p: TypedParam) : TypedParam =
    { p with Stated = statedLengthsOf subst p.Type }

/// The name a value is held under while its lengths are compared.
let private lengthHolderPrefix = "__len_"

let private lengthMismatch (what: string) (s: StatedLength) : string =
    let part = match s.Path with [] -> "" | path -> " (component " + (path |> List.map (fun i -> string (i + 1)) |> String.concat ".") + ")"
    $"extent mismatch: {what} length {s.Length} on axis {s.Axis + 1}{part}, and this array has another length"

/// `subject`'s lengths compared with the stated ones, one check each.
let private lengthChecks (subst: Subst) (what: string) (stated: StatedLength list) (subject: TypedExpr) (span: Span) : TypedExpr list =
    let mk kind ty = mkTypedSpan kind ty span
    let intTy = IRTScalar ETInt64
    stated |> List.map (fun s ->
        let arr =
            s.Path |> List.fold (fun (e: TypedExpr) i ->
                let ty = match IR.stripUnits (subst.Resolve e.Type) with IRTTuple ts -> ts[i] | t -> t
                mk (TExprTupleIndex (e, mk (TExprLit (LitInt (int64 i))) intTy)) ty) subject
        let rank = match IR.stripUnits (subst.Resolve arr.Type) with ArrayElem at -> at.IndexTypes.Length | _ -> 1
        let extent =
            if rank = 1 then mk (TExprExtents arr) intTy
            else mk (TExprTupleIndex (mk (TExprExtents arr) (IRTTuple (List.replicate rank intTy)),
                                      mk (TExprLit (LitInt (int64 s.Axis))) intTy)) intTy
        let same = mk (TExprBinOp (Elementwise, OpEq, extent, mk (TExprLit (LitInt s.Length)) intTy)) (IRTScalar ETBool)
        mk (TExprConstraintCheck (same, "BL8011", lengthMismatch what s)) IRTUnit)

/// A VALUE MEETS A TYPE THAT STATES A LENGTH THE CHECKER CANNOT COMPARE (gap
/// G720): the value, held under a name, its lengths compared (BL8011), then the
/// value at the stated type. The value itself when nothing is left to compare.
/// An instance where the length is known drops the check again
/// (Lowering.settleLengthChecks); a `let` takes the checks over
/// (`takeLengthChecks`).
/// A FUNCTION handed over as one whose result has a stated length is compared where
/// it returns: in the lambda's body, or in a wrapper's around a named function.
let rec internal compareStatedLengths (env: TypeEnv) (what: string) (expected: IRType) (value: TypedExpr) : TypedExpr =
    match IR.stripUnits (env.Shared.Subst.Resolve expected), IR.stripUnits (env.Shared.Subst.Resolve value.Type) with
    | FuncElem (_, statedRet), FuncElem (ps, ret) when not (unmetStatedLengths env.Shared.Subst statedRet ret).IsEmpty ->
        let handed (li: TypedLambdaInfo) =
            { value with
                Kind = TExprLambda { li with Body = compareStatedLengths env "the declared result of this function has" statedRet li.Body; ReturnType = statedRet }
                Type = mkFuncArrow ps statedRet }
        (match value.Kind with
         | TExprLambda li -> handed li
         | TExprVar (name, id, identity) ->
            let parms : TypedParam list =
                ps |> List.mapi (fun i p ->
                    let vid = env.Shared.Builder.FreshId()
                    { Name = $"{lengthHolderPrefix}{vid}"; Type = p; Index = i; VarId = vid; Default = None; Stated = []; NameSpan = value.Span })
            let captures : TypedVarInfo list =
                if env.Shared.DeclaredFuncIds.Contains id then []
                else [ { Name = name; Type = value.Type; Identity = identity; IsMutable = false; VarId = id } ]
            handed { Params = parms
                     Body = mkTypedSpan (TExprApp (value, parms |> List.map (fun p -> mkTypedSpan (TExprVar (p.Name, p.VarId, None)) p.Type value.Span))) ret value.Span
                     ReturnType = ret; CommGroups = []; AntisymGroups = []; SignParities = []; Captures = captures
                     IsCommutative = false; Parallel = []; SelfBinding = None }
         | _ -> value)
    | _ ->
    match unmetStatedLengths env.Shared.Subst expected value.Type with
    | [] -> value
    | stated ->
        let span = value.Span
        let ty = env.Shared.Subst.Resolve expected
        // (a name too: it may be a map that waits, which is computed under the let)
        let id = env.Shared.Builder.FreshId()
        let name = $"{lengthHolderPrefix}{id}"
        let tb : TypedBinding = {
            Name = name; VarId = id; Type = ty
            Identity = None; IsMutable = false; IsLetMut = false; Ascribed = false; Value = { value with Type = ty }
            SubBindings = []; Destructure = DSPositional; PostChecks = []; ErasedType = None }
        // (the checks read the name at the value's own type)
        let held t = mkTypedSpan (TExprVar (name, id, None)) t span
        let checks = lengthChecks env.Shared.Subst what stated (held value.Type) span |> List.map TStmtExpr
        mkTypedSpan (TExprBlock (TStmtLet tb :: checks, Some (held ty))) ty span

/// A value against a type that was only unified with its own: the literal lengths
/// of the two (BL3016), and what is left for the run (compareStatedLengths).
let internal meetStatedLengths (env: TypeEnv) (what: string) (expected: IRType) (value: TypedExpr) : TypeResult<TypedExpr> =
    match staticExtentClash env.Shared.Subst expected value.Type with
    | Some (d, e, a) ->
        if value.Span.StartLine > 0 then setCurrentExprSpan value.Span
        Error (ExtentAscribeMismatch ("this value, against its declared type", d + 1, e, a))
    | None -> Ok (compareStatedLengths env what expected value)

/// The value compareStatedLengths wrapped, at its own type; None = it wrapped nothing.
let internal comparedValue (value: TypedExpr) : TypedExpr option =
    // the name a length check reads, at the value's own type (lengthChecks); default = the node itself
    let rec subjectOf (e: TypedExpr) =
        match e.Kind with
        | TExprBinOp (_, OpEq, l, _) -> subjectOf l
        | TExprTupleIndex (x, _) | TExprExtents x -> subjectOf x
        | _ -> e
    match value.Kind with
    | TExprBlock (TStmtLet b :: TStmtExpr { Kind = TExprConstraintCheck (cond, "BL8011", _) } :: _, Some { Kind = TExprVar (n, _, _) })
        when b.Name = n && n.StartsWith lengthHolderPrefix -> Some { b.Value with Type = (subjectOf cond).Type }
    | _ -> None

/// A `let` IS the name compareStatedLengths would hold its value under: the
/// value back as it was written, and the lengths to compare once it is bound.
/// A value that is a NAME may be copied at the stated length, and such a copy has
/// that length whatever it was made from: the check reads the source, under ids
/// below the binding's, so that it runs before the copy (TypedBinding.PostChecks).
let internal takeLengthChecks (env: TypeEnv) (value: TypedExpr) : TypedExpr * (string -> IRId -> (IRId * TypedExpr) list) =
    match comparedValue value with
    | None -> value, (fun _ _ -> [])
    | Some inner ->
        let early = if inner.Kind.IsTExprVar then unmetStatedLengths env.Shared.Subst value.Type inner.Type |> List.map (fun _ -> env.Shared.Builder.FreshId()) else []
        { inner with Type = value.Type },
        fun (name: string) (id: IRId) ->
            let subject = if inner.Kind.IsTExprVar then inner else mkTypedSpan (TExprVar (name, id, None)) inner.Type value.Span
            lengthChecks env.Shared.Subst $"'{name}' is declared with" (unmetStatedLengths env.Shared.Subst value.Type inner.Type) subject value.Span
            |> List.mapi (fun i c -> ((match List.tryItem i early with Some e -> e | None -> env.Shared.Builder.FreshId()), c))

/// A value that CHOOSES (an `if`, a `match`) compares the array it chose, once,
/// and not each arm its own: the arms stay as they were written, whatever computes
/// them. The value is read at a type whose compared axes are open, so the length is
/// the chosen array's.
let internal compareChosenLengths (env: TypeEnv) (what: string) (chosen: TypedExpr) : TypedExpr =
    let subst = env.Shared.Subst
    // the value position of a block and a tuple's components; the default is an arm that compares nothing
    let rec bare (arm: TypedExpr) : TypedExpr option =
        StackGuard.check "stated lengths" arm.Span
        match comparedValue arm, arm.Kind with
        | Some inner, _ -> Some inner
        | None, TExprBlock (stmts, Some final) -> bare final |> Option.map (fun f -> { arm with Kind = TExprBlock (stmts, Some f); Type = f.Type })
        | None, TExprTuple es ->
            (match es |> List.map bare with
             | bs when List.forall Option.isNone bs -> None
             | bs ->
                let es' = List.map2 (fun e b -> defaultArg b e) es bs
                Some { arm with Kind = TExprTuple es'; Type = IRTTuple (es' |> List.map _.Type) })
        | _ -> None
    let arms, rebuild =
        match chosen.Kind with
        | TExprIf (c, a, b) -> [ a; b ], (fun (xs: TypedExpr list) -> TExprIf (c, xs[0], xs[1]))
        | TExprMatch (s, cases) -> cases |> List.map _.Body, (fun xs -> TExprMatch (s, List.map2 (fun (c: TypedMatchCase) x -> { c with Body = x }) cases xs))
        | k -> [], (fun _ -> k)
    match arms |> List.map bare with
    | bares when List.forall Option.isNone bares -> chosen
    | bares ->
        let arms' = List.map2 (fun arm b -> defaultArg b arm) arms bares
        let stated = arms' |> List.collect (fun a -> unmetStatedLengths subst chosen.Type a.Type) |> List.distinct
        let rec opened (path: int list) (t: IRType) : IRType =
            match IR.stripUnits (subst.Resolve t) with
            | ArrayElem at ->
                let isOpen axis = stated |> List.exists (fun s -> s.Path = List.rev path && s.Axis = axis)
                mkArrayLike { at with IndexTypes = at.IndexTypes |> List.mapi (fun k ix -> if isOpen k then { ix with Extent = IRParam ("?", 0, IRTNat None); Tag = None } else ix) }
            | IRTTuple ts -> IRTTuple (ts |> List.mapi (fun i t -> opened (i :: path) t))
            | _ -> t
        compareStatedLengths env what chosen.Type { chosen with Kind = rebuild arms'; Type = opened [] chosen.Type }

/// A filtered array (compound, sparse) where the type states a dense one: unify
/// does not compare axis kinds, and the filtered buffer was read at the dense
/// length, past its end. `written`: only where that axis has a literal length (a
/// parameter's; an open one may belong to a generic function).
let internal filteredIntoDense (subst: Subst) (written: bool) (stated: IRType) (actual: IRType) : bool =
    let rec go (s: IRType) (a: IRType) =
        match IR.stripUnits (subst.Resolve s), IR.stripUnits (subst.Resolve a) with
        | IRTTuple ss, IRTTuple xs when ss.Length = xs.Length -> List.exists2 go ss xs
        | ArrayElem sa, ArrayElem aa when sa.IndexTypes.Length = aa.IndexTypes.Length ->
            List.forall2 (fun (si: IRIndexType) (ai: IRIndexType) -> si.IxKind = IxKPlain || si.IxKind = ai.IxKind) sa.IndexTypes aa.IndexTypes
            && List.exists2 (fun (si: IRIndexType) (ai: IRIndexType) ->
                si.IxKind = IxKPlain && (not written || (tryEvalIntIR si.Extent).IsSome)
                && (match ai.IxKind with IxKCompound | IxKCompoundDynamic | IxKSparse -> true | _ -> false)) sa.IndexTypes aa.IndexTypes
        | _ -> false
    go stated actual

/// ... of a call's arguments: the first that is one (gap G1053). Asked where the
/// call is judged, so every lane refuses it.
let internal filteredArgument (env: TypeEnv) (paramTys: IRType list) (args: TypedExpr list) : (int * TypeError) option =
    let n = min paramTys.Length args.Length
    List.zip (List.truncate n paramTys) (List.truncate n args)
    |> List.tryFindIndex (fun (p, a) -> filteredIntoDense env.Shared.Subst true p a.Type)
    |> Option.map (fun i ->
        (i, TypeMismatchErr ($"argument {i + 1} is a filtered array, which holds only the cells its mask or its keys select, and the parameter declares a dense array "
                             + "of a fixed length, with a cell for every index. Map over the filtered array, or name the filtered axis in the parameter's type (`CompoundIdx<mask>`)")))

/// A FUNCTION ASSIGNED to a name (gap G944) is recorded beside the one the name was
/// bound to: a call through the name may reach any of them, and its unit is read
/// off them (SharedTables.AssignedFunctions).
let private noteAssignedFunction (env: TypeEnv) (target: TypedExpr) (value: TypedExpr) : unit =
    let rec holdsFunction (t: IRType) =
        match env.Shared.Subst.Resolve t with
        | FuncElem _ -> true
        | IRTTuple parts -> parts |> List.exists holdsFunction
        | ArrayElem at -> holdsFunction at.ElemType
        | _ -> false
    // A lambda assigned to a name was checked against the name's type, and took
    // from it a width the uses had settled (`lambda(v) -> v * v` a Float64 `v`).
    // For units that is no written `Float64`, which takes a bare number: the
    // parameter is as open as that of the function the name held first.
    let rec asOpenAs (first: TypedExpr) (given: TypedExpr) : TypedExpr =
        match first.Kind, given.Kind with
        | TExprTuple xs, TExprTuple ys when xs.Length = ys.Length -> { given with Kind = TExprTuple (List.map2 asOpenAs xs ys) }
        | TExprArrayLit (x :: _, _), TExprArrayLit (ys, t) -> { given with Kind = TExprArrayLit (ys |> List.map (asOpenAs x), t) }
        | _, TExprLambda li ->
            let firstParams =
                match first.Kind, first.Type with
                | TExprLambda l, _ -> l.Params |> List.map _.Type
                | _, FuncElem (ps, _) -> ps
                | _ -> []
            if firstParams.Length <> li.Params.Length then given
            else
                let opened =
                    List.map2 (fun (t: IRType) (p: TypedParam) ->
                        match t with
                        | IRTInfer _ -> { p with Type = t }
                        | ArrayElem at when at.ElemType.IsIRTInfer -> { p with Type = t }
                        | _ -> p) firstParams li.Params
                { given with Kind = TExprLambda { li with Params = opened } }
        | _ -> given
    match target.Kind with
    | TExprVar (name, vid, _) when holdsFunction value.Type ->
        let value =
            match lookupVar name env |> Option.bind _.TypedValue with
            | Some first -> asOpenAs first value
            | None -> value
        let given = env.Shared.AssignedFunctions
        if not (given.ContainsKey vid) then given[vid] <- ResizeArray ()
        given[vid].Add { Scope = env; Known = Map.empty; Function = value }
    // (A member or an element: which one is not followed, so the name's functions
    // are out of reach -- the target reads them off the name itself.)
    | _ when holdsFunction value.Type ->
        let rec root (e: TypedExpr) =
            match e.Kind with
            | TExprVar (_, vid, _) -> Some vid
            | TExprIndex (x, _, _) | TExprTupleIndex (x, _) | TExprField (x, _, _) -> root x
            | _ -> None
        root target |> Option.iter (fun vid ->
            let given = env.Shared.AssignedFunctions
            if not (given.ContainsKey vid) then given[vid] <- ResizeArray ()
            given[vid].Add { Scope = env; Known = Map.empty; Function = target })
    | _ -> ()

/// `target = value` where the target's type states lengths, a field's or an
/// element's as well as a name's: the comparison first, and then the assignment of
/// the name itself or of the name the value was given. ONE statement where there is
/// nothing to compare: the assignment as it stands.
let internal assignStated (env: TypeEnv) (target: TypedExpr) (value: TypedExpr) : TypedStmt list =
    noteAssignedFunction env target value
    let what = if target.Kind.IsTExprVar then "the assigned name has" else "the target of this assignment has"
    let subst = env.Shared.Subst
    match unmetStatedLengths subst target.Type value.Type with
    | [] -> [ TStmtAssign (target, value) ]
    | stated when value.Kind.IsTExprVar ->
        (lengthChecks subst what stated value value.Span |> List.map TStmtExpr)
        @ [ TStmtAssign (target, { value with Type = subst.Resolve target.Type }) ]
    | _ ->
        match (compareStatedLengths env what target.Type value).Kind with
        | TExprBlock (checks, Some held) -> checks @ [ TStmtAssign (target, held) ]
        | _ -> [ TStmtAssign (target, value) ]

/// The FUNCTIONS among a call's arguments, held to the result lengths their
/// parameters' types state (compareStatedLengths). Asked once the call is JUDGED: a
/// generic function's result is open before that, and one of another width must
/// stay the judgment's refusal. (An array handed over is compared in the callee, or
/// by the type of the function value called: Lowering.compareDeclaredLengths.)
let internal compareHandedFunctions (env: TypeEnv) (ps: IRType list) (args: TypedExpr list) : TypedExpr list =
    args |> List.mapi (fun i a ->
        match List.tryItem i ps with
        | Some p when (match IR.stripUnits (env.Shared.Subst.Resolve p) with FuncElem _ -> true | _ -> false) ->
            compareStatedLengths env $"argument {i + 1} has" p a
        | _ -> a)

/// THE CELLS OF A BRACKETED LITERAL ARE ONE LIST (formalism 2.4; gaps G572 and
/// G596), at any depth and in any order: they are judged as the elements of the
/// rank-1 literal of the same cells -- the same width adaptation, the same
/// refusals (agreeElements) -- and every level then has the one element type.
/// Two bracketed rows are never compared with each other (agreeElements: they
/// are the literal's own shape) and the literal takes its first row's type
/// (inferArrayLitType), so `[[1, 2], [x, y]]` over Int64 names used to store
/// them through an Int32. A row that is already an array (a name, a call, a
/// cast, an ascribed literal) stands for its cells and fixes their width too;
/// its rank is agreeElements' question. Cells of one plain scalar type agree as
/// they are: a literal like that keeps the reading it always had.
let internal agreeNestedCells (env: TypeEnv) (rows: TypedExpr list) : TypeResult<TypedExpr list> =
    let subst = env.Shared.Subst
    let isArray (e: TypedExpr) = match subst.Resolve e.Type with ArrayElem _ -> true | _ -> false
    if not (List.exists isBracketRow rows) then Ok rows else
    let isRow (e: TypedExpr) = isBracketRow e || isArray e
    let cells = rows |> List.filter isRow |> List.collect (nestedCellsOf subst)
    let plainElem (e: TypedExpr) = match subst.Resolve e.Type with IRTScalar et -> Some et | _ -> None
    match cells with
    | [] -> Ok rows
    | first :: rest when (plainElem first).IsSome && rest |> List.forall (fun c -> plainElem c = plainElem first) ->
        Ok (rows |> List.map (withNestElem first.Type))
    | _ ->
        agreeElements env cells |> Result.map (fun agreed ->
            // The agreed cells go back where they came from, in the same order.
            rows
            |> List.mapFold (fun left row -> if isRow row then putNestedCells subst left row else (row, left)) agreed
            |> fst
            |> List.map (withNestElem agreed.Head.Type))

/// The numeric widths of two types are the same wherever both are scalars, through
/// arrays and tuples.
let rec private sameWidths (subst: Subst) (a: IRType) (b: IRType) : bool =
    match IR.stripUnits (subst.Resolve a), IR.stripUnits (subst.Resolve b) with
    | IRTTuple xs, IRTTuple ys when xs.Length = ys.Length -> List.forall2 (sameWidths subst) xs ys
    | ArrayElem x, ArrayElem y -> sameWidths subst x.ElemType y.ElemType
    | IRTScalar x, IRTScalar y -> x = y
    | _ -> true

/// The peer rule for the TUPLE LITERALS among the arms of an `if` or a `match`,
/// and for the array literals whose cells are tuple literals (gap G647;
/// formalism 2.4): each component takes the width the other arms fix, as the
/// tuples of one array literal do (adaptTuplePeers). An array literal takes the
/// new widths in all its cells or not at all: a cell with a value of another
/// width leaves it as it is, for the unification that follows to refuse. Arms
/// whose widths already agree are returned as they are.
let private adaptTupleArmPeers (env: TypeEnv) (peers: TypedExpr list) : TypeResult<TypedExpr list> =
    let subst = env.Shared.Subst
    let isTupleLit (e: TypedExpr) = e.Kind.IsTExprTuple && not e.IdentityBoundary
    let isArray (e: TypedExpr) = match IR.stripUnits (subst.Resolve e.Type) with ArrayElem _ -> true | _ -> false
    let leaves = peers |> List.collect selectLeaves
    let adapted : TypeResult<TypedExpr list> =
        if leaves |> List.exists isTupleLit then adaptTuplePeers env leaves
        elif leaves |> List.forall isArray
             && leaves |> List.exists (fun e -> isBracketRow e && nestedCellsOf subst e |> List.exists isTupleLit) then
            adaptTuplePeers env (leaves |> List.collect (nestedCellsOf subst))
            |> Result.map (fun cells ->
                leaves
                |> List.mapFold (fun (left: TypedExpr list) leaf ->
                    let leaf', left' = putNestedCells subst left leaf
                    let own = List.take (left.Length - left'.Length) left
                    let kept =
                        match own with
                        | first :: rest when isBracketRow leaf
                                             && rest |> List.forall (fun c -> sameWidths subst first.Type c.Type) ->
                            withNestElem first.Type leaf'
                        | _ -> leaf
                    kept, left') cells
                |> fst)
        else Ok leaves
    adapted |> Result.map (fun news ->
        if List.forall2 (fun (o: TypedExpr) (n: TypedExpr) -> sameWidths subst o.Type n.Type) leaves news then peers
        else
            let rec put (left: TypedExpr list) (e: TypedExpr) : TypedExpr * TypedExpr list =
                match e with
                | SelectArms (struct (arms, rebuild)) ->
                    let arms', left' = List.mapFold put left arms
                    rebuild arms', left'
                | _ -> left.Head, left.Tail
            peers |> List.mapFold put news |> fst)

/// THE ARMS OF A CONDITIONAL FIX EACH OTHER'S WIDTHS (formalism 2.4): scalars,
/// array literals, tuple literals and array literals of tuples. An arm that is a
/// conditional of its own takes the new widths in every arm or in none: beside
/// `xs32`, the literal of `if c then [1.0] else xs32` keeps the width `xs32` gave
/// it, and the outer unification refuses the pair.
let internal adaptArmPeers (env: TypeEnv) (peers: TypedExpr list) : TypeResult<TypedExpr list> =
    adaptLiteralPeersChecked env peers
    |> Result.bind (adaptArrayLiteralPeers env)
    |> Result.bind (adaptTupleArmPeers env)
    |> Result.map (List.map2 (fun (before: TypedExpr) (after: TypedExpr) ->
        if obj.ReferenceEquals (before, after) then after
        else
            match selectLeaves after with
            | first :: rest when rest |> List.exists (fun e -> not (sameWidths env.Shared.Subst first.Type e.Type)) -> before
            | _ -> after) peers)

/// Does an arm end in an array or tuple literal, whose widths the other arms may
/// fix? (`inferMatch` holds such an arm back as it does a scalar literal's.)
let internal endsInStructuredLiteral (arm: TypedExpr) : bool =
    selectLeaves arm |> List.exists (fun e -> (e.Kind.IsTExprArrayLit || e.Kind.IsTExprTuple) && not e.IdentityBoundary)

/// A BRACKETED ROW BESIDE A ROW THAT IS ALREADY AN ARRAY, of another static
/// length, in a literal read as rectangular (`[xs, [1.0, 2.0]]` with a
/// three-cell `xs`): the bracket's cells are stored one by one, so a short row
/// would leave cells no one wrote. The row at fault and the refusal (BL3016),
/// or None. Rows that are all arrays meet the copy's run-time check (BL8006).
let internal namedRowExtentClash (env: TypeEnv) (arrTy: IRArrayType) (rows: TypedExpr list) : (TypedExpr * TypeError) option =
    let subst = env.Shared.Subst
    let isNamedRow (e: TypedExpr) =
        (tryLiteralArrayElements e).IsNone
        && (match subst.Resolve e.Type with ArrayElem _ -> true | _ -> false)
    let rectangular =
        arrTy.IndexTypes |> List.forall (fun ix -> ix.IxKind = IxKPlain && ix.Rank = 1 && ix.Symmetry = SymNone)
    if arrTy.IndexTypes.Length < 2 || not rectangular
       || not (List.exists isBracketRow rows && List.exists isNamedRow rows) then None
    else
        let rowTy = mkArrayLike { arrTy with IndexTypes = arrTy.IndexTypes.Tail }
        rows |> List.tryPick (fun row ->
            staticExtentClash subst rowTy row.Type
            |> Option.map (fun (d, e, a) ->
                (row, ExtentAscribeMismatch ("this row of the array literal (against its first row)", d + 1, e, a))))

/// staticExtentClash's other half, for a type VARIABLE two arguments share
/// (G534): does `expected` (what the variable holds) state a LITERAL length on
/// a plain axis where `actual` has one only the run knows? For a declared
/// extent that is the declaration's claim; for a shared variable it is only
/// the first argument's length.
let private literalMeetsRunTimeExtent (subst: Subst) (expected: IRType) (actual: IRType) : bool =
    let plain (ix: IRIndexType) = ix.Rank = 1 && ix.Symmetry = SymNone && ix.IxKind = IxKPlain
    match IR.stripUnits (subst.Resolve expected), IR.stripUnits (subst.Resolve actual) with
    | ArrayElem ea, ArrayElem aa when ea.IndexTypes.Length = aa.IndexTypes.Length ->
        List.exists2 (fun (ei: IRIndexType) (ai: IRIndexType) ->
                         plain ei && plain ai
                         && (tryEvalIntIR ei.Extent).IsSome && (tryEvalIntIR ai.Extent).IsNone)
                     ea.IndexTypes aa.IndexTypes
    | _ -> false

/// APPLYING A VALUE THAT TAKES NO ARGUMENTS: the head's RESOLVED type, when it
/// is a scalar, a plain Nat, or an index value under a USER-named tag, and the
/// head is a user-written, spanned variable. Such a head was routed to the
/// dispatcher's fresh-var catch-all (it may be an open var that later becomes
/// an array or a function), and codegen emitted `x(0L)` on a `double` -- a g++
/// error. Narrow on purpose: an index value under a COMPILER tag is callable by
/// design (a halo window `w(1)`, `Nat<__halowin|..>`), and a synthesized head's
/// stamp is its desugarer's contract. Judged where the head is concrete: here
/// at the call, and after a kernel's parameters meet their operands
/// (buildApplyInfo) -- never post-zonk, where a zonk-DEFAULTED Float64 (an
/// unreadable provider store's placeholder) would be a false refusal.
let internal nonCallableHead (env: TypeEnv) (f: TypedExpr) : IRType option =
    let subst = env.Shared.Subst
    let userHead =
        f.Span.StartLine > 0
        && (match f.Kind with
            | TExprVar (nm, _, _) -> not (env.Shared.Builder.IsCompilerName nm)
            | _ -> false)
    if not userHead then None
    else
        let t = IR.stripUnits (subst.Resolve f.Type)
        match t with
        | IRTScalar _ | IRTNat _ -> Some t
        | IRTIdxTagged (_, IRefNamed tag) when not (tag.StartsWith "__") -> Some t
        | _ -> None

/// What discharging a body's co-iteration obligations found wrong. Positions
/// are DECLARED parameter positions, 0-based.
type internal CoIterVerdict =
    /// Two parameters' literal extents disagree on the shared axis.
    | CoIterExtentArgs of posA: int * posB: int * extA: int64 * extB: int64
    /// A parameter's literal extent disagrees with an array the body fixes.
    | CoIterExtentBody of pos: int * ext: int64 * bodyExt: int64
    /// Two parameters are handed fibers over different NAMED index types.
    | CoIterNameArgs of posA: int * posB: int * headA: IRIndexType * headB: IRIndexType
    /// A parameter's fiber is named differently from an array the body fixes.
    | CoIterNameBody of pos: int * head: IRIndexType * bodyHead: IRIndexType

/// Discharge `FuncCoIterObligations` entries against the types the
/// parameters are actually handed -- a call's arguments, or (buildApplyInfo)
/// the fibers a kernel application binds. ONE judgment for both seams, so a
/// body over `T^1` parameters refuses `cov(R(0), H(0))` and
/// `method_for(R, H) <@> cov` for the same reason.
///
/// The two halves mirror `TypeLower.zipHeadClash`, the check the same zip
/// gets when its operands are concrete where it is written, in its order:
/// a literal-vs-literal EXTENT disagreement first (BL3016: the walk is out of
/// bounds), then NOMINAL identity on the leading record
/// (`indexNamesCoIterable`, BL3027: in bounds, but two different index
/// spaces walked as one). Every obligation's extent half is judged before any
/// name half, so the memory error is the one reported when both exist. A
/// position whose type is not (yet) an array is not judged -- the status quo,
/// never an invented refusal.
/// G265 (d): THE MASK-PROVENANCE AGREEMENT of a co-iteration over compounds
/// (BL3016, the index-identity half of the extent agreement). Two compound
/// head records whose masks are DIFFERENT bindings (`SharedTables.CompoundMaskTokens`)
/// walk different index spaces -- each the present cells of its own mask --
/// even at equal cardinality, so pairing them by position is refused here
/// (the lead ruling of round 4 wave 10). One mask binding (`compound(x, keep)`
/// beside `compound(y, keep)`, or beside `compound(y, k2)` with `let k2 = keep`
/// a never-written plain alias of the mask -- the token is the mask's ROOT
/// binder), a compound with itself, a compound ALIAS (its record is copied) or
/// a map that keeps the index co-iterate. A record with no token (a provider
/// compound, a residual, a dynamic compound) is not judged here: its
/// cardinality is compared at run time (BL8011); the token-bearing operands
/// are still judged against each other (wave-end review F3).
let internal compoundMaskProvenanceClash (env: TypeEnv) (arrayTypes: IRArrayType list) : TypeError option =
    let tokenOf (at: IRArrayType) =
        match at.IndexTypes with
        | h :: _ when h.IxKind = IxKCompound ->
            (match env.Shared.CompoundMaskTokens.TryGetValue h.Id with
             | true, t -> Some (h.Id, t)
             | _ -> None)
        | _ -> None
    let tokens = arrayTypes |> List.map tokenOf |> List.indexed |> List.choose (fun (i, o) -> o |> Option.map (fun t -> (i, t)))
    match tokens with
    | (p0, (id0, t0)) :: rest ->
        rest |> List.tryPick (fun (i, (id, t)) ->
            if id <> id0 && t <> t0 then
                Some (ExtentErr (sprintf "co-iteration over compounds of DIFFERENT masks: operand %d and operand %d are compounds over two different mask bindings. A compound's index is its mask's present cells, so two masks -- even of equal cardinality -- are two index spaces, and pairing their cells by position would match unrelated cells. Build both compounds over ONE mask binding (`let keep = mask(..)`, then `compound(x, keep)` and `compound(y, keep)`), or co-iterate the dense arrays and apply the mask once" (p0 + 1) (i + 1)))
            else None)
    | [] -> None

let internal coIterVerdict (env: TypeEnv) (obs: CoIterObligation list)
                           (typeAt: int -> IRType option) : CoIterVerdict option =
    let recordAt (i: int, axis: int) =
        typeAt i |> Option.bind (fun t ->
            match env.Shared.Subst.Resolve t with
            | ArrayElem aa -> List.tryItem axis aa.IndexTypes
            | _ -> None)
    let extentVerdict (ob: CoIterObligation) =
        let known =
            ob.Axes |> List.choose (fun (i, axis) ->
                recordAt (i, axis) |> Option.bind (fun h -> tryEvalIntIR h.Extent) |> Option.map (fun e -> (i, e)))
        match known with
        | [] -> None
        | (i0, e0) :: rest ->
            // Argument vs ARGUMENT first: both sides are call-site positions,
            // the more actionable report.
            match rest |> List.tryFind (fun (_, e) -> e <> e0) with
            | Some (j, ej) -> Some (CoIterExtentArgs (i0, j, e0, ej))
            | None ->
                ob.BodyExtents |> List.tryFind (fun l -> l <> e0)
                |> Option.map (fun l -> CoIterExtentBody (i0, e0, l))
    let nameVerdict (ob: CoIterObligation) =
        let heads = ob.Axes |> List.choose (fun (i, axis) -> recordAt (i, axis) |> Option.map (fun h -> (i, h)))
        // EVERY pair, not each against the first: an unnamed first argument
        // co-iterates with either name, which says nothing about the other two.
        let pairs =
            heads |> List.mapi (fun k (i, hi) ->
                heads |> List.skip (k + 1) |> List.map (fun (j, hj) -> (i, hi, j, hj)))
            |> List.concat
        match pairs |> List.tryFind (fun (_, hi, _, hj) -> not (indexNamesCoIterable hi hj)) with
        | Some (i, hi, j, hj) -> Some (CoIterNameArgs (i, j, hi, hj))
        | None ->
            heads |> List.tryPick (fun (i, h) ->
                ob.BodyHeads
                |> List.tryFind (fun b -> not (indexNamesCoIterable h b))
                |> Option.map (fun b -> CoIterNameBody (i, h, b)))
    match obs |> List.tryPick extentVerdict with
    | Some v -> Some v
    | None -> obs |> List.tryPick nameVerdict

/// The display name of a leading record in a co-iteration refusal (the same
/// decoding `zipHeadClash` prints with).
let internal coIterHeadName (h: IRIndexType) : string =
    displayTagName (defaultArg h.Tag "<unnamed>")

// ---------------------------------------------------------------------------
// ARROW APPLICATIONS -- applying a still-open variable (TypeEnv.ArrowApplication)
// ---------------------------------------------------------------------------

/// Is the variable `vid` one of the parameters of the declaration whose body is
/// being checked (TypeEnv.CurrentSignature), or of one around it?
let internal isCurrentDeclParam (env: TypeEnv) (vid: int) : bool =
    env.CurrentSignature :: env.EnclosingSignatures
    |> List.exists (fun signature ->
        match List.rev signature with
        | _ret :: ps ->
            ps |> List.exists (fun p ->
                match env.Shared.Subst.Resolve p with
                | IRTInfer pid -> pid = vid
                | _ -> false)
        | [] -> false)

/// Two open variables that meet in a NESTED function's body, one its own and one of a
/// declaration around it (`z + q` in `{ let n = lambda(z) -> z + q; .. }`): the own one.
/// The enclosing variable has one type for every call of the nested function, and the own
/// one is each call's to decide -- an array beside a scalar `q` -- so the two are not one
/// variable, and the result has the own one's shape. None for any other pair. Their
/// elements meet as any two do: recordOwnBesideEnclosing.
let private ownOfNested (env: TypeEnv) (a: int) (b: int) : int option =
    if env.EnclosingSignatures.IsEmpty then None
    else
        let subst = env.Shared.Subst
        let varsOf (ts: IRType list) = ts |> List.map (subst.Resolve >> freeInferVars subst) |> Set.unionMany
        let own = varsOf (currentParamTypes env)
        let enclosing = Set.difference (varsOf (List.concat env.EnclosingSignatures)) own
        // (an element cast's variable, `Float64(z)`, belongs where its source does)
        let rec within (fuel: int) (vars: Set<int>) (v: int) =
            vars.Contains v
            || (fuel > 0 && subst.GetElemCastSources v @ subst.GetDerivedSources v
                            |> List.exists (fun s ->
                                match IR.stripUnits (subst.Resolve (IRTInfer s)) with
                                | IRTInfer leaf -> within (fuel - 1) vars leaf
                                | _ -> false))
        let isOwn = within 16 own
        let isEnclosing v = within 16 enclosing v && not (isOwn v)
        if isOwn a && isEnclosing b then Some a
        elif isOwn b && isEnclosing a then Some b
        else None

/// A bare `T`, of any rank, that meets a cell of its letter in a declaration's body (`x(0) + y` over `x: T^1, y: T`): the
/// bare one, whose shape the result has, as a scalar beside an array. Not in a kernel, where a cell of the map would then
/// be an array: there the two are one variable, a scalar.
let private rankFreeBesideCell (env: TypeEnv) (a: int) (b: int) : int option =
    if env.InLambdaBody then None
    else
        let letters = env.Shared.Subst.LettersInScope
        let leaf (t: IRType) = match IR.stripUnits (env.Shared.Subst.Resolve t) with IRTInfer v -> Some v | _ -> None
        letters |> List.tryPick (fun (name, arity, var) ->
            if arity <> Subst.BareLetter then None
            else
                match leaf var, letters |> List.tryPick (fun (n, k, cell) -> if n = name && k = 0 then leaf cell else None) with
                | Some free, Some cell when free <> cell && (a = free && b = cell || a = cell && b = free) -> Some free
                | _ -> None)

/// The one of two variables met by arithmetic whose shape the result has, where they stay two: a nested function's own
/// beside one around it (ownOfNested), a letter's rank-free `T` beside its cell.
let internal ownBesideEnclosing (env: TypeEnv) (a: int) (b: int) : int option =
    ownOfNested env a b |> Option.orElseWith (fun () -> rankFreeBesideCell env a b)

/// Do `a` and `b` meet as ownBesideEnclosing says? Then their elements must be one type at
/// every instance, as two variables that arithmetic makes one are: recorded against the
/// nested function (GOElemAgree), judged where its call or the enclosing one decides both.
let internal recordOwnBesideEnclosing (env: TypeEnv) (op: BinOp) (a: int) (b: int) : bool =
    let own =
        match op with
        | OpAdd | OpSub | OpMul | OpDiv | OpMod -> ownBesideEnclosing env a b
        | _ -> ownOfNested env a b
    match own, binOpMixName op, env.CurrentGenericObligations with
    | None, _, _ -> false
    | Some own, Some opName, Some acc ->
        let other = if own = a then b else a
        let target (v: int) = env.Shared.Subst.GetElemCast v |> Option.map snd
        (match target own, target other with
         | None, None -> acc.Add(GOElemAgree (own, other, opName))
         | Some t, None -> acc.Add(GOElemMeets (other, IRTScalar t, opName))
         | None, Some t -> acc.Add(GOElemMeets (own, IRTScalar t, opName))
         | Some _, Some _ -> ())
        true
    | Some _, _, _ -> true

/// Could this argument be an INDEX -- an integer, an index value, `_`, or a
/// still-open variable (a parameter used only as a subscript is an index,
/// pinSubscriptParams)? An application whose arguments all could is an ARROW
/// application: the head may be an array or a function. Any other argument
/// (a Float, a tuple, an array, a function) can only be a function's.
let internal arrowArgIndexLike (env: TypeEnv) (a: TypedExpr) : bool =
    let isIntElem (et: ElemType) =
        match et with
        | ETInt32 | ETInt64 | ETNat32 | ETNat64 -> true
        | _ -> false
    match a.Kind with
    | TExprWildcard -> true
    | _ ->
        match IR.stripUnits (env.Shared.Subst.Resolve a.Type) with
        | IRTScalar et -> isIntElem et
        | IRTIdxTagged _ | IRTNat _ -> true
        | IRTInfer aid ->
            (match env.Shared.Subst.GetLiteralDefault aid with
             | Some et -> isIntElem et
             | None -> true)
        | _ -> false

/// Is this (argument) type INT-VALUED -- an integer, an index value, or an
/// integer literal still open? Such an argument is a subscript in an array
/// reading, and in a function reading needs a slot that takes an integer.
let internal arrowIntValued (subst: Subst) (t: IRType) : bool =
    let isInt (t: IRType) =
        match IR.stripUnits t with
        | IRTScalar (ETInt32 | ETInt64 | ETNat32 | ETNat64) -> true
        | _ -> false
    match IR.stripUnits (subst.Resolve t) with
    | IRTScalar (ETInt32 | ETInt64 | ETNat32 | ETNat64) -> true
    | IRTIdxTagged (inner, _) -> isInt inner
    | IRTNat _ -> true
    | IRTInfer aid ->
        (match subst.GetLiteralDefault aid with
         | Some (ETInt32 | ETInt64 | ETNat32 | ETNat64) -> true
         | _ -> false)
    | _ -> false

/// The FUNCTION reading of an arrow application: "`c` can be either, as long as
/// its argument is int-valued". Each int-valued argument needs a slot that takes
/// an integer: an OPEN slot (an unannotated lambda parameter) is made one --
/// the argument's own integer type, Int64 for a literal -- and a slot of any
/// other concrete type is refused: a function of a Float64 is not an arrow over
/// an index, and the call would silently convert. Returns the offending
/// argument position and the slot's type.
let internal arrowFuncSlotClash (subst: Subst) (slots: IRType list) (argTys: IRType list) : (int * IRType) option =
    List.zip slots argTys
    |> List.indexed
    |> List.tryPick (fun (j, (slot, argTy)) ->
        if not (arrowIntValued subst argTy) then None
        else
            match IR.stripUnits (subst.Resolve slot) with
            | IRTInfer _ ->
                let target =
                    match IR.stripUnits (subst.Resolve argTy) with
                    | IRTInfer _ -> IRTScalar ETInt64
                    | t -> t
                (match unify subst slot target with
                 | Ok () -> None
                 | Error _ -> Some (j, subst.Resolve slot))
            | t when arrowIntValued subst t -> None
            | t -> Some (j, t))

/// The wording of what an arrow parameter must be, for a refusal at the call.
let internal arrowExpectation (n: int) : string =
    let args = if n = 1 then "an integer index" else $"{n} integer indices"
    $"an array of rank {n} or a function of {args} (the body applies it to {args})"

/// The same, for a CHAIN of applications (`c(i)(j)`: `groups` = the argument
/// count of each application, outermost head first). Dimensional currying makes
/// `A(i)(j)` the read `A(i, j)`, so the array reading's rank is the total; the
/// function reading is a function returning a function, one per application.
let internal arrowChainExpectation (groups: int list) : string =
    match groups with
    | [n] -> arrowExpectation n
    | _ ->
        let total = List.sum groups
        let fn k = if k = 1 then "a function of an integer index" else $"a function of {k} integer indices"
        let funcs = groups |> List.map fn |> String.concat " returning "
        $"an array of rank {total} or {funcs} (the body applies it {groups.Length} times in a row, "
        + $"to {total} integer indices in all, and reads a single value)"

/// The records an array has left after a CHAINED arrow application reads `n`
/// leading coordinates of it (`c(i)` in `c(i)(j)`): the view the next
/// application reads -- the same accounting as dispatch's partial read (a
/// compact group spans its rank in coordinates, and a count landing inside one
/// has no residual). None when the reading is not that simple partial read: a
/// record other than a plain or compact one (compound, sparse, ragged, ...), or
/// a count inside a compact group, or no record left.
let internal arrowChainView (a: IRArrayType) (n: int) : IRType option =
    let rec walk (coords: int) (recs: IRIndexType list) =
        match recs with
        | _ when coords = 0 -> Some recs
        | [] -> None
        | ix :: rest ->
            let span =
                match ix.Symmetry with
                | SymSymmetric | SymAntisymmetric | SymHermitian when ix.Rank >= 2 -> ix.Rank
                | _ -> 1
            if coords >= span then walk (coords - span) rest else None
    if a.IndexTypes |> List.exists (fun ix -> ix.IxKind <> IxKPlain) then None
    else
        match walk n a.IndexTypes with
        | Some (_ :: _ as remaining) -> Some (mkArrayLike { a with IndexTypes = remaining })
        | _ -> None

/// The pending arrow applications whose head is the RESULT of `app` (`c(i)(j)`:
/// the application `(..)(j)` whose head is `c(i)`) -- the rest of the chain.
let internal arrowChainChildren (env: TypeEnv) (app: ArrowApplication) : ArrowApplication list =
    match IR.stripUnits (env.Shared.Subst.Resolve app.Result) with
    | IRTInfer r ->
        env.Shared.PendingArrowApps
        |> Seq.filter (fun a ->
            not (obj.ReferenceEquals(a, app))
            && (match IR.stripUnits (env.Shared.Subst.Resolve a.Head.Type) with
                | IRTInfer h -> h = r
                | _ -> false))
        |> List.ofSeq
    | _ -> []

/// The argument counts of an arrow application and the chain below it
/// (arrowChainChildren, first child each step), outermost first.
let internal arrowChainGroups (env: TypeEnv) (app: ArrowApplication) : int list =
    let rec go depth (a: ArrowApplication) =
        a.Args.Length
        :: (if depth >= 16 then []
            else
                match arrowChainChildren env a with
                | c :: _ -> go (depth + 1) c
                | [] -> [])
    go 0 app

/// Is the open variable `vid` the RESULT of a written arrow application whose
/// head is (through any chain of such applications) a parameter of the
/// declaration being checked? `c(0)(1)` in `function cc(c) = c(0)(1)`: the
/// second application's head is `c(0)`, whose result is that variable -- it is
/// part of `c`'s arrow obligation, not a value of its own.
let rec internal isOwnArrowChainResult (env: TypeEnv) (depth: int) (vid: int) : bool =
    depth < 16
    && env.Shared.PendingArrowApps |> Seq.exists (fun a ->
        a.Written
        && (match IR.stripUnits (env.Shared.Subst.Resolve a.Result) with
            | IRTInfer r -> r = vid
            | _ -> false)
        && (match IR.stripUnits (env.Shared.Subst.Resolve a.Head.Type) with
            | IRTInfer h -> h <> vid && (isCurrentDeclParam env h || isOwnArrowChainResult env (depth + 1) h)
            | _ -> false))

/// Structural child enumerator for a typed expression: the immediate
/// sub-expressions of a node, total over TExpr kinds. Shared by the
/// tag-check revalidation walk and the wildcard-escape scan so the two
/// never drift.
// Public: Ide.fs walks the zonked typed tree with this to collect builtin
// call-site instantiations (calls[] in `ide check --json`).
let typedExprChildren (expr: TypedExpr) : TypedExpr list =
        match expr.Kind with
        | TExprLit _ | TExprVar _ | TExprQualified _ | TExprSection _
        | TExprWildcard
        | TExprZero | TExprRange _ | TExprReverse _ | TExprArity _ -> []
        | TExprUnaryOp (_, e) -> [e]
        | TExprBinOp (_, _, l, r) -> [l; r]
        | TExprApp (f, args) -> f :: args
        | TExprTupleIndex (t, i) -> [t; i]
        | TExprPolyTail (p, _) -> [p]
        | TExprField (e, _, _) -> [e]
        | TExprLambda info -> [info.Body]
        | TExprLet (_, _, v, b) -> [v; b]
        | TExprMatch (s, cases) ->
            s :: (cases |> List.collect (fun c ->
                c.Body :: (Option.toList c.Guard)))
        | TExprIf (c, t, e) -> [c; t; e]
        | TExprTuple es | TExprArrayLit (es, _) | TExprZip es | TExprStack es
        | TExprSequence es -> es
        | TExprJoin (es, _) -> es
        | TExprSubset (a, _, _, _) -> [a]
        | TExprComplexLit (re, im) -> [re; im]
        | TExprFma (a, b, c) -> [a; b; c]
        | TExprMethodFor info -> info.Arrays
        | TExprObjectFor info -> [info.Kernel]
        | TExprApply info -> info.Loop :: info.Kernel :: info.Arrays
        | TExprBind (a, b) | TExprParallel (a, b) | TExprFusion (a, b)
        | TExprChoice (a, b) -> [a; b]
        | TExprFallback (a, b) -> [a; b]
        | TExprFunctorMap (f, c) -> [f; c]
        | TExprCompose (_, l, r) -> [l; r]
        | TExprDotDot (lo, hi) -> [lo; hi]
        | TExprPure e | TExprCompute e | TExprRead e | TExprFillRandom e | TExprRank e
        | TExprExtents e | TExprReynolds (e, _) -> [e]
        | TExprRandGen (_, key, pars, weights, address, _, _) -> (key :: pars) @ (address |> Option.map (fun (s, o) -> [s; o]) |> Option.defaultValue []) @ (weights |> Option.map fst |> Option.toList)
        | TExprGuard (c, b) -> [c; b]
        | TExprMask (a, p) | TExprIntersect (a, p) | TExprUnion (a, p)
        | TExprGroupBy (a, p) | TExprSort (a, p)
        | TExprCompound (a, p) | TExprSparse (a, p) -> [a; p]
        | TExprReduce (a, p, i) -> [a; p] @ Option.toList i
        | TExprProdSum args -> args
        | TExprUnique a -> [a]
        | TExprTranspose (a, _, _) -> [a]
        | TExprDecompact (a, _) -> [a]
        | TExprGram (l, r, _) -> [l; r]
        | TExprGramApply (l, r, x) -> [l; r; x]
        | TExprMatmul (l, r) -> [l; r]
        | TExprEigh a -> [a]
        | TExprLu a -> [a]
        | TExprLuSolve (l, p, b, _) -> [l; p; b]
        | TExprSolve (a, b) -> [a; b]
        | TExprArrayNegate a -> [a]
        | TExprArrayConjugate a -> [a]
        | TExprContains (a, v) -> [a; v]
        | TExprDisplayEmit (_, _, d, _, idOpt) -> d :: Option.toList idOpt
        | TExprDisplayJson (_, d) -> [d]
        | TExprDisplayNum d -> [d]
        | TExprDisplayStr d -> [d]
        | TExprGroupKeys keys -> keys
        | TExprGroupBucket gk -> [gk]
        | TExprSegments _ -> []
        | TExprUngroup (g, _) -> [g]
        | TExprUngroupRows (rows, _, _) -> rows
        | TExprSegmentsGrid _ -> []
        | TExprUngroupGrid (g, _, _) -> [g]
        | TExprStruct (_, fields) -> fields |> List.map snd
        | TExprIndex (arr, idxs, _) -> arr :: idxs
        | TExprBlock (stmts, final) ->
            let rec stmtExprsOf (s: TypedStmt) : TypedExpr list =
                match s with
                | TStmtLet b -> [b.Value]
                | TStmtAssign (l, r) -> [l; r]
                | TStmtExpr e -> [e]
                | TStmtForIn (_, _, lo, hi, body) ->
                    lo :: hi :: (body |> List.collect stmtExprsOf)
            (stmts |> List.collect stmtExprsOf) @ Option.toList final
        | TExprAssign (l, r) -> [l; r]
        | TExprConstraintCheck (c, _, _) -> [c]
        | TExprBreakIf c -> [c]
        | TExprReplicate (c, b) -> [c; b]
        | TExprAlign (es, _) -> es
        | TExprPartialApp (_, a, _) -> [a]

/// Inside a callable's body: is the value's unit one that only a later
/// application decides -- does it depend on a parameter declared without a type?
/// A type that carries a unit answers by itself (UnitSig.Open). A bare type does
/// not: a parameter an earlier use pinned to a number (`0.0 - x`) is still open in
/// its unit, and so is what was computed from it. A program without units never asks.
let internal unitsStillOpen (env: TypeEnv) (e: TypedExpr) : bool =
    // Each node and each let's value is looked at once: an apply holds its
    // operands twice, and a chain of lets shares its history.
    let nodes = System.Collections.Generic.HashSet<obj>(System.Collections.Generic.ReferenceEqualityComparer.Instance)
    let rec isOpen (x: TypedExpr) : bool =
        // TAILCALLS-OFF: recurses over one expression; guarded by StackGuard.
        StackGuard.check "type checking" x.Span
        let elem =
            match env.Shared.Subst.Resolve x.Type with
            | ArrayElem at -> env.Shared.Subst.Resolve at.ElemType
            | t -> t
        match elem with
        | _ when not (nodes.Add x) -> false
        | IRTUnitAnnotated (_, u) -> u.Open
        | IRTScalar (ETBool | ETString) -> false
        | IRTInfer v when (env.Shared.Subst.GetLiteralDefault v).IsSome -> false
        | _ ->
        match x.Kind with
        | TExprLit _ | TExprZero | TExprExtents _ -> false
        | TExprVar (name, vid, _) ->
            (match lookupVar name env with
             | Some { VarId = id; TypedValue = Some value } when id = vid -> isOpen value
             | Some info when info.VarId = vid -> info.Type.IsIRTInfer
             | _ -> elem.IsIRTInfer)
        // (what these answer has no unit, whatever they are given)
        | TExprUnaryOp ((OpNot | OpArg), _) | TExprBinOp (_, OpMath2 _, _, _) -> false
        | TExprUnaryOp (OpMath name, _) when name <> "abs" && name <> "sqrt" -> false
        | _ when elem.IsIRTInfer -> true
        | TExprIndex (arr, _, _) | TExprReduce (arr, _, _) -> isOpen arr
        | TExprIf (_, a, b) -> isOpen a || isOpen b
        | _ -> typedExprChildren x |> List.exists isOpen
    env.InCallableBody && not (Map.isEmpty env.Units) && isOpen e

/// The unit of a call's argument for a UnitScheme: its type's, or unitOpen while
/// only the caller's own caller decides it.
let internal argumentUnit (env: TypeEnv) (arg: TypedExpr) : UnitSig option =
    carriedUnits env arg.Type |> Option.orElseWith (fun () -> if unitsStillOpen env arg then Some unitOpen else None)

/// The rebuilding twin of `typedExprChildren`: the node with `f` applied to each
/// immediate sub-expression, in evaluation order. Total over TExpr kinds; types
/// and patterns are left as they are.
let typedExprMapChildren (f: TypedExpr -> TypedExpr) (expr: TypedExpr) : TypedExpr =
    let fs = List.map f
    let kind =
        match expr.Kind with
        | TExprLit _ | TExprVar _ | TExprQualified _ | TExprSection _
        | TExprWildcard
        | TExprZero | TExprRange _ | TExprReverse _ | TExprArity _
        | TExprSegments _ | TExprSegmentsGrid _ -> expr.Kind
        | TExprUnaryOp (op, e) -> TExprUnaryOp (op, f e)
        | TExprBinOp (m, op, l, r) -> let l = f l in TExprBinOp (m, op, l, f r)
        | TExprApp (g, args) -> let g = f g in TExprApp (g, fs args)
        | TExprTupleIndex (t, i) -> let t = f t in TExprTupleIndex (t, f i)
        | TExprPolyTail (p, drop) -> TExprPolyTail (f p, drop)
        | TExprField (e, name, i) -> TExprField (f e, name, i)
        | TExprLambda info -> TExprLambda { info with Body = f info.Body }
        | TExprLet (n, id, v, b) -> let v = f v in TExprLet (n, id, v, f b)
        | TExprMatch (s, cases) ->
            let s = f s
            TExprMatch (s, cases |> List.map (fun c -> { c with Guard = Option.map f c.Guard; Body = f c.Body }))
        | TExprIf (c, t, e) -> let c = f c in let t = f t in TExprIf (c, t, f e)
        | TExprTuple es -> TExprTuple (fs es)
        | TExprArrayLit (es, at) -> TExprArrayLit (fs es, at)
        | TExprZip es -> TExprZip (fs es)
        | TExprStack es -> TExprStack (fs es)
        | TExprSequence es -> TExprSequence (fs es)
        | TExprJoin (es, d) -> TExprJoin (fs es, d)
        | TExprSubset (a, d, lo, n) -> TExprSubset (f a, d, lo, n)
        | TExprComplexLit (re, im) -> let re = f re in TExprComplexLit (re, f im)
        | TExprFma (a, b, c) -> let a = f a in let b = f b in TExprFma (a, b, f c)
        | TExprMethodFor info -> TExprMethodFor { info with Arrays = fs info.Arrays }
        | TExprObjectFor info -> TExprObjectFor { info with Kernel = f info.Kernel }
        | TExprApply info ->
            let loop = f info.Loop
            let kernel = f info.Kernel
            TExprApply { info with Loop = loop; Kernel = kernel; Arrays = fs info.Arrays }
        | TExprBind (a, b) -> let a = f a in TExprBind (a, f b)
        | TExprParallel (a, b) -> let a = f a in TExprParallel (a, f b)
        | TExprFusion (a, b) -> let a = f a in TExprFusion (a, f b)
        | TExprChoice (a, b) -> let a = f a in TExprChoice (a, f b)
        | TExprFallback (a, b) -> let a = f a in TExprFallback (a, f b)
        | TExprFunctorMap (g, c) -> let g = f g in TExprFunctorMap (g, f c)
        | TExprCompose (op, l, r) -> let l = f l in TExprCompose (op, l, f r)
        | TExprDotDot (lo, hi) -> let lo = f lo in TExprDotDot (lo, f hi)
        | TExprPure e -> TExprPure (f e)
        | TExprCompute e -> TExprCompute (f e)
        | TExprRead e -> TExprRead (f e)
        | TExprFillRandom e -> TExprFillRandom (f e)
        | TExprRank e -> TExprRank (f e)
        | TExprExtents e -> TExprExtents (f e)
        | TExprReynolds (e, a) -> TExprReynolds (f e, a)
        | TExprRandGen (k, key, pars, weights, address, dims, inl) ->
            let key = f key
            let pars = fs pars
            let address = address |> Option.map (fun (s, o) -> let s = f s in (s, f o))
            TExprRandGen (k, key, pars, weights |> Option.map (fun (w, n) -> (f w, n)), address, dims, Option.map f inl)
        | TExprGuard (c, b) -> let c = f c in TExprGuard (c, f b)
        | TExprMask (a, p) -> let a = f a in TExprMask (a, f p)
        | TExprIntersect (a, b) -> let a = f a in TExprIntersect (a, f b)
        | TExprUnion (a, b) -> let a = f a in TExprUnion (a, f b)
        | TExprGroupBy (a, k) -> let a = f a in TExprGroupBy (a, f k)
        | TExprSort (a, k) -> let a = f a in TExprSort (a, f k)
        | TExprCompound (a, m) -> let a = f a in TExprCompound (a, f m)
        | TExprSparse (v, k) -> let v = f v in TExprSparse (v, f k)
        | TExprReduce (a, k, i) -> let a = f a in let k = f k in TExprReduce (a, k, Option.map f i)
        | TExprProdSum args -> TExprProdSum (fs args)
        | TExprUnique a -> TExprUnique (f a)
        | TExprTranspose (a, d1, d2) -> TExprTranspose (f a, d1, d2)
        | TExprDecompact (a, d) -> TExprDecompact (f a, d)
        | TExprGram (l, r, s) -> let l = f l in TExprGram (l, f r, s)
        | TExprGramApply (l, r, x) -> let l = f l in let r = f r in TExprGramApply (l, r, f x)
        | TExprMatmul (l, r) -> let l = f l in TExprMatmul (l, f r)
        | TExprEigh a -> TExprEigh (f a)
        | TExprLu a -> TExprLu (f a)
        | TExprLuSolve (l, p, b, t) -> let l = f l in let p = f p in TExprLuSolve (l, p, f b, t)
        | TExprSolve (a, b) -> let a = f a in TExprSolve (a, f b)
        | TExprArrayNegate a -> TExprArrayNegate (f a)
        | TExprArrayConjugate a -> TExprArrayConjugate (f a)
        | TExprContains (a, v) -> let a = f a in TExprContains (a, f v)
        | TExprDisplayEmit (h, q, d, m, idOpt) -> let d = f d in TExprDisplayEmit (h, q, d, m, Option.map f idOpt)
        | TExprDisplayJson (r, d) -> TExprDisplayJson (r, f d)
        | TExprDisplayNum d -> TExprDisplayNum (f d)
        | TExprDisplayStr d -> TExprDisplayStr (f d)
        | TExprGroupKeys keys -> TExprGroupKeys (fs keys)
        | TExprGroupBucket gk -> TExprGroupBucket (f gk)
        | TExprUngroup (g, src) -> TExprUngroup (f g, src)
        | TExprUngroupRows (rows, offs, src) -> TExprUngroupRows (fs rows, offs, src)
        | TExprUngroupGrid (g, srcs, b) -> TExprUngroupGrid (f g, srcs, b)
        | TExprStruct (n, fields) -> TExprStruct (n, fields |> List.map (fun (fieldName, e) -> (fieldName, f e)))
        | TExprIndex (arr, idxs, id) -> let arr = f arr in TExprIndex (arr, fs idxs, id)
        | TExprBlock (stmts, final) ->
            let rec stmt (s: TypedStmt) : TypedStmt =
                match s with
                | TStmtLet b -> TStmtLet { b with Value = f b.Value }
                | TStmtAssign (l, r) -> let l = f l in TStmtAssign (l, f r)
                | TStmtExpr e -> TStmtExpr (f e)
                | TStmtForIn (n, id, lo, hi, body) ->
                    let lo = f lo
                    let hi = f hi
                    TStmtForIn (n, id, lo, hi, List.map stmt body)
            let stmts = List.map stmt stmts
            TExprBlock (stmts, Option.map f final)
        | TExprAssign (l, r) -> let l = f l in TExprAssign (l, f r)
        | TExprConstraintCheck (c, code, msg) -> TExprConstraintCheck (f c, code, msg)
        | TExprBreakIf c -> TExprBreakIf (f c)
        | TExprReplicate (c, b) -> let c = f c in TExprReplicate (c, f b)
        | TExprAlign (es, sp) -> TExprAlign (fs es, sp)
        | TExprPartialApp (op, a, isLeft) -> TExprPartialApp (op, f a, isLeft)
    { expr with Kind = kind }

/// The refusal (BL3018) of a field read `v.field` whose object's type is KNOWN
/// and has no fields: a number, a Bool, a String, a complex, an index value, an
/// array, a tuple, a function, a sum type. None for a struct (its own field list
/// answers), for a type still open and for one no declaration here describes.
let internal fieldlessReceiverError (env: TypeEnv) (receiver: IRType) (field: string) : TypeError option =
    let show (t: IRType) = ppIRType (env.Shared.Subst.Resolve t)
    let refuse what advice = Some (FieldOfNonStruct (field, what, advice))
    let isStruct (t: IRType) =
        match IR.stripUnits (env.Shared.Subst.Resolve t) with
        | IRTNamed n -> (match lookupTypeDef n env with Some (TDIStruct _) -> true | _ -> false)
        | _ -> false
    match IR.stripUnits (env.Shared.Subst.Resolve receiver) with
    | IRTScalar (ETComplex64 | ETComplex128) ->
        refuse $"a value of type {show receiver}" "; the parts of a complex number are `real(z)` and `imag(z)`"
    | IRTScalar _ | IRTNat _ | IRTIdxTagged _ -> refuse $"a value of type {show receiver}" ""
    | ArrayElem arr when isStruct arr.ElemType ->
        refuse $"an array, {show receiver}," $"; read one cell's (`a(i).{field}`) or map over the cells (`method_for(a) <@> lambda(p) -> p.{field}`)"
    | ArrayElem _ -> refuse $"an array, {show receiver}," ""
    | IRTTuple _ -> refuse $"a tuple, {show receiver}," "; a tuple's components are read by position, `t[0]`"
    | FuncElem _ -> refuse $"a function, {show receiver}," ""
    | IRTNamed n ->
        (match lookupTypeDef n env with
         | Some (TDIVariant _) ->
             refuse $"a value of the sum type {Blade.Types.TypeOrigins.sourceName n}" "; read a constructor's payload with `match`"
         | _ -> None)
    | _ -> None

/// F2 (floor round, 2026-11-19): a FIELD read `q.x` or a literal TUPLE
/// projection `p[k]` of a value whose type was still OPEN when the read was
/// typed -- an unannotated kernel parameter, typed before its slot unified it
/// with the operand's cells -- answered a FRESH variable (ExprField,
/// inferTupleIndex: nothing more was known then), and nothing ever linked it
/// to the field. A map's output cells then fell back to the INPUT cell type
/// (`method_for(ps) <@> lambda(q) -> q.x` was typed `Array<Point>`) while every
/// lane computes the field (IR typeOf reconstructs it), and R11's kernel-result
/// judgment refused the program for a conversion nobody wrote. Once the
/// object's type is known, the read's type IS the field's / the component's:
/// called at every seam that has just unified a kernel's parameters (and at a
/// direct application), it binds each such read whose own variable is still
/// unresolved, innermost first (`q.a.b`). Nothing is converted: a read whose
/// variable another constraint already resolved keeps it (the class judgments
/// downstream see the reconstructed types). A field read whose object turns out
/// to have no such field is this declaration's error (TypeErrorRaised), before a
/// later judgment refuses the program for the type the read never had.
let rec internal settleOpenProjections (env: TypeEnv) (expr: TypedExpr) : unit =
    for child in typedExprChildren expr do settleOpenProjections env child
    let openVar (t: IRType) =
        match env.Shared.Subst.Resolve t with
        | IRTInfer v -> not (env.Shared.Subst.IsPolymorphicId v)
        | _ -> false
    let raiseAt (at: TypedExpr) (err: TypeError) : unit =
        if at.Span.StartLine > 0 then setCurrentExprSpan at.Span
        raise (TypeErrorRaised (err, None))
    match expr.Kind with
    | TExprField (obj, field, _) when openVar expr.Type ->
        (match IR.stripUnits (env.Shared.Subst.Resolve obj.Type) with
         | IRTNamed typeName ->
             (match lookupTypeDef typeName env with
              | Some (TDIStruct (_, _, fields, _)) ->
                  (match fields |> List.tryFind (fun (n, _) -> n = field) with
                   | Some (_, fieldTy) -> unify env.Shared.Subst expr.Type fieldTy |> ignore
                   | None -> raiseAt expr (StructFieldUnknown (typeName, field, fields |> List.map fst, "")))
              | _ -> fieldlessReceiverError env obj.Type field |> Option.iter (raiseAt expr))
         | _ -> fieldlessReceiverError env obj.Type field |> Option.iter (raiseAt expr))
    | TExprTupleIndex (tuple, { Kind = TExprLit (LitInt k) }) when openVar expr.Type ->
        (match IR.stripUnits (env.Shared.Subst.Resolve tuple.Type) with
         | IRTTuple ts when k >= 0L && int k < ts.Length -> unify env.Shared.Subst expr.Type (ts[int k]) |> ignore
         | _ -> ())
    | _ -> ()

/// The LAMBDA an argument is -- a literal, or a `let`-bound one named by the
/// argument (the binding the name RESOLVES to) -- if it is one.
let internal argLambdaInfo (env: TypeEnv) (arg: TypedExpr) : TypedLambdaInfo option =
    match arg.Kind with
    | TExprLambda li -> Some li
    | TExprVar (name, vid, _) ->
        match lookupVar name env with
        | Some vi when vi.VarId = vid ->
            (match vi.TypedValue with
             | Some { Kind = TExprLambda li } -> Some li
             | _ -> None)
        | _ -> None
    | _ -> None

/// Does a lambda body use the parameter `pv` ONLY as the head of an
/// application (`v(0)`, recorded while it was open -- TypeEnv.ArrowApplication),
/// or not at all? Such a parameter can still become an array or a function: the
/// applications are typed when it is bound. Any other use (`v * 2.0`, `v` as an
/// argument or the result) was typed while it was open as a single VALUE, and
/// the body would not be re-typed.
let internal lambdaParamOnlyApplied (pv: IRId) (body: TypedExpr) : bool =
    let rec ok (e: TypedExpr) =
        match e.Kind with
        | TExprApp ({ Kind = TExprVar (_, id, _) }, args) when id = pv -> args |> List.forall ok
        | TExprVar (_, id, _) when id = pv -> false
        | _ -> typedExprChildren e |> List.forall ok
    ok body

/// AN ARROW PARAMETER AT A CALL: the callee's ArrowObligations
/// (SharedTables.FuncArrowObligations), typed against the call judgment's
/// instantiation (`copyMap`, declaration variable -> copy). The argument decides
/// the arrow's kind:
///   * an ARRAY whose coordinate count is the argument count (the body reads an
///     element -- a call site neither broadcasts nor reduces rank), subscripted
///     by int-valued instances: the application's result is its element;
///   * a FUNCTION of that many arguments, each int-valued argument met by a slot
///     that takes an integer (arrowFuncSlotClash): the result is its return;
///   * still OPEN (the caller's own parameter, a kernel's eta parameter): the
///     application is re-recorded on it (PendingArrowApps), so whatever reaches
///     the caller's variable decides -- and a caller's parameter becomes an arrow
///     parameter of the caller in turn;
///   * anything else (a scalar, a tuple, ...) is refused at the argument.
/// Variables of the obligations the signature does not mention (the
/// application's result, when the body consumes it) get copies of their own;
/// a declaration variable that is not generic (an integer literal's) is read at
/// its default, never bound by a call. Returns the refusal's argument position.
/// The number of subscripts that read ONE element of an array: one per slot,
/// except a rank-k compact group (SymIdx / AntisymIdx / HermitianIdx), which
/// takes its k flat coordinates.
let internal arrayCoordCount (a: IRArrayType) : int =
    a.IndexTypes |> List.sumBy (fun ix ->
        match ix.Symmetry with
        | SymSymmetric | SymAntisymmetric | SymHermitian when ix.Rank >= 2 -> ix.Rank
        | _ -> 1)

/// COORDINATES, NOT RECORDS. A compact group (`SymIdx<2, n>`, AntisymIdx,
/// HermitianIdx) is ONE record spanning `Rank` coordinates, so `n` subscripts
/// are walked through the records in flat coordinate order rather than one per
/// record (`S(1)` over a rank-2 symmetric result used to count one argument
/// against one record, answer "scalar", and emit a row pointer as a double).
/// Ok = the records after the supplied coordinates (the read's view). Refused:
///   * a count that lands INSIDE a group -- a partially-read compact group has
///     no residual class (the wildcard arm's refusal);
///   * a count that COMPLETES a group but leaves later records unread
///     (`S(i, j, k)` of `SymIdx<3, n>, Idx<m>`). The group's cell is folded
///     per read -- canonicalized, and for an antisymmetric or Hermitian group
///     sign- or conjugate-transformed -- so what stands behind it is not a
///     slice of storage either back end can hand out as a view (the C++ lane
///     emitted a raw row pointer where an array was bound, BL9002).
/// Records before a group (`S(i)` of `Idx<m>, SymIdx<2, n>`) stay a view: the
/// group survives whole. Only a compact group spans several coordinates here;
/// every other record takes one (a wreath group has its own arm).
let internal compactCoordWalk (a: IRArrayType) (n: int) : Result<IRIndexType list, TypeError> =
    let isCompact (ix: IRIndexType) =
        ix.Rank >= 2 &&
        (match ix.Symmetry with
         | SymSymmetric | SymAntisymmetric | SymHermitian -> true
         | SymNone | SymWreath -> false)
    let rec walk (coords: int) (recs: IRIndexType list) (consumed: IRIndexType option)
                 : Result<IRIndexType list * IRIndexType option, IRIndexType * int> =
        match recs with
        | [] -> Ok ([], consumed)
        | _ when coords = 0 -> Ok (recs, consumed)
        | ix :: rest ->
            let span = if isCompact ix then ix.Rank else 1
            if coords >= span then
                walk (coords - span) rest (if isCompact ix then Some ix else consumed)
            else Error (ix, coords)
    match walk n a.IndexTypes None with
    | Error (ix, inside) ->
        Error (CompactStorageErr (sprintf "a partial read of a compact (SymIdx / AntisymIdx / HermitianIdx) group has no residual class: the subscripts supply %d of the group's %d coordinates. Supply every coordinate of the group, or decompact(A, d) first and read the freed axis there." inside ix.Rank))
    | Ok (remaining, Some group) when not remaining.IsEmpty ->
        Error (CompactStorageErr (sprintf "a read that completes a compact (SymIdx / AntisymIdx / HermitianIdx) group but leaves the %d index slot(s) after it unread has no view: the group's cell is folded per read (canonicalized, and sign- or conjugate-transformed for an antisymmetric or Hermitian group), so the rest of the array behind it is not a slice of storage. Supply all %d coordinates (the group takes %d), or decompact(A, d) first." remaining.Length (arrayCoordCount a) group.Rank))
    | Ok (remaining, _) -> Ok remaining

/// An ANTISYMMETRIC group's cell is negated when the pair is read the other way
/// round, so a full read of `n` coordinates needs cells with a negative: text
/// and structs have none (ledger G502).
let internal signlessAntisymRead (resolve: IRType -> IRType) (a: IRArrayType) (n: int) : TypeError option =
    let rec withoutNegative (t: IRType) =
        match IR.stripUnits (resolve t) with
        | IRTScalar ETString -> Some "text"
        | IRTNamed name -> Some $"the struct `{name}`"
        | IRTTuple ts -> ts |> List.tryPick withoutNegative
        | _ -> None
    if n = arrayCoordCount a && a.IndexTypes |> List.exists (fun ix -> ix.Rank >= 2 && ix.Symmetry = SymAntisymmetric) then
        withoutNegative a.ElemType
        |> Option.map (fun what ->
            CompactStorageErr $"a cell read or `decompact` of an antisymmetric (AntisymIdx / `where anticomm`) table whose cells hold {what}: reading the pair the other way round negates the cell, and {what} has no negative. Use symmetric storage (SymIdx, `where comm`) or a dense table.")
    else None

let internal arrowObligationClash (env: TypeEnv) (tFunc: TypedExpr) (paramTys: IRType list)
                                  (tArgs: TypedExpr list) (quantified: int -> bool)
                                  (copyMap: Map<int, int>) : (int * TypeError) option =
    match calleeDeclId env tFunc with
    | None -> None
    | Some fid ->
    match env.Shared.FuncArrowObligations.TryGetValue fid with
    | true, obs when not obs.IsEmpty ->
        let subst = env.Shared.Subst
        let calleeDesc =
            match tFunc.Kind with
            | TExprVar (name, _, _) -> $"'{name}'"
            | _ -> "this function"
        let mutable mapping = copyMap |> Map.map (fun _ c -> IRTInfer c)
        let obVars =
            obs
            |> List.collect (fun ob -> IRTInfer ob.Head :: ob.Result :: ob.Args)
            |> List.map (freeInferVars subst)
            |> Set.unionMany
            |> Set.filter quantified
        for v in obVars do
            if not (mapping.ContainsKey v) then
                match (subst.Fresh() : IRType) with
                | IRTInfer c ->
                    subst.CopyArityConstraint(v, c)
                    subst.CopyRankLowerBound(v, c)
                    subst.CopyLiteralDefault(v, c)
                    mapping <- Map.add v (IRTInfer c) mapping
                | _ -> ()
        let remapVar (s: int) =
            match Map.tryFind s mapping with
            | Some (IRTInfer c) -> c
            | _ -> s
        for KeyValue (v, c) in mapping do
            match c with
            | IRTInfer cid ->
                subst.CopyElemCast(v, cid, remapVar)
                subst.CopyDerived(v, cid, remapVar)
            | _ -> ()
        let inst (t: IRType) = substInferVars mapping (subst.Resolve t)
        // An instance argument still open as a declaration literal: read at its
        // default (an integer literal subscript is an Int64).
        let atDefault (t: IRType) =
            match IR.stripUnits (subst.Resolve t) with
            | IRTInfer aid ->
                (match subst.GetLiteralDefault aid with
                 | Some et -> IRTScalar et
                 | None -> subst.Resolve t)
            | r -> r
        let rootOf (t: IRType) =
            match subst.Resolve t with
            | IRTInfer r -> Some r
            | _ -> None
        // CHAINS: `c(i)(j)` is two obligations, the second's head the first's
        // result (settleDeclArrowApps keeps them parent first). The argument
        // is judged against the whole chain -- dimensional currying, formalism
        // 4.3: an array of the chain's total rank, read a view at a time, or a
        // function returning a function -- and every refusal names the
        // parameter at the chain's root and what the whole chain needs.
        let resRoot (ob: ArrowObligation) = rootOf ob.Result
        let headRootOf (ob: ArrowObligation) = rootOf (IRTInfer ob.Head)
        let childrenOf (ob: ArrowObligation) =
            match resRoot ob with
            | Some r -> obs |> List.filter (fun o -> not (obj.ReferenceEquals(o, ob)) && headRootOf o = Some r)
            | None -> []
        let parentOf (ob: ArrowObligation) =
            match headRootOf ob with
            | Some h -> obs |> List.tryFind (fun o -> not (obj.ReferenceEquals(o, ob)) && resRoot o = Some h)
            | None -> None
        let rec chainRoot depth (ob: ArrowObligation) =
            match parentOf ob with
            | Some p when depth < 16 -> chainRoot (depth + 1) p
            | _ -> ob
        let rec groupsOf depth (ob: ArrowObligation) =
            ob.Args.Length
            :: (match childrenOf ob with
                | c :: _ when depth < 16 -> groupsOf (depth + 1) c
                | _ -> [])
        obs |> List.tryPick (fun ob ->
            let rootOb = chainRoot 0 ob
            let isRoot = obj.ReferenceEquals(rootOb, ob)
            let chained = not (childrenOf ob).IsEmpty
            let headRoot = rootOf (IRTInfer rootOb.Head)
            let pos =
                paramTys
                |> List.tryFindIndex (fun p -> headRoot.IsSome && rootOf p = headRoot)
                |> Option.defaultValue 0
            let n = ob.Args.Length
            let groups = groupsOf 0 rootOb
            let headInst = inst (IRTInfer ob.Head)
            let rootInst = inst (IRTInfer rootOb.Head)
            let argInsts = ob.Args |> List.map inst
            let resInst = inst ob.Result
            let refuse (_: IRType) =
                Some (pos, ArgTypeMismatch (pos + 1, calleeDesc, arrowChainExpectation groups, ppIRType (subst.Resolve rootInst)))
            match IR.stripUnits (subst.Resolve headInst) with
            | IRTInfer aid ->
                // Open at the call. Link the copy to the argument that reaches it
                // and leave the application pending on it. (A link of a chain
                // is headed by the previous link's result, not by an argument:
                // it is re-recorded as it is, the rest of the caller's chain.)
                (if isRoot && pos < tArgs.Length then
                     match subst.Resolve (List.item pos tArgs).Type with
                     | IRTInfer argId when argId <> aid ->
                         if isCurrentDeclParam env argId then subst.MarkPolymorphic argId
                         unify subst (IRTInfer aid) (IRTInfer argId) |> ignore
                     | _ -> ())
                // A forwarded application of the caller's own arrow is as
                // generic as a direct c(0). Mark its result before the rest
                // of the body sees it: a following literal operation must
                // retain this cell's width, not choose a concrete result
                // before settleDeclArrowApps records the obligation.
                match subst.Resolve headInst, subst.Resolve resInst with
                | IRTInfer h, IRTInfer r
                    when isCurrentDeclParam env h || isOwnArrowChainResult env 0 h ->
                    subst.MarkPolymorphic r
                | _ -> ()
                let span = if pos < tArgs.Length then (List.item pos tArgs).Span else tFunc.Span
                let synth (name: string) (t: IRType) = mkTypedSpan (TExprVar (name, 0, None)) t span
                env.Shared.PendingArrowApps.Add
                    { Head = synth "__arrow" headInst
                      Args = List.map2 (fun ty literal ->
                          match literal with
                          | Some e -> { e with Type = ty }
                          | None -> synth "__arrow_arg" ty) argInsts ob.LiteralArgs
                      Result = resInst
                      Span = span
                      Written = false }
                None
            // (A RECURSIVE nested function has no array instance: TypeEnv.NestedInstanceSources.)
            | ArrayElem _ when env.Shared.RecursiveNestedFunctions.Contains fid ->
                Some (pos, ArgTypeMismatch (pos + 1, calleeDesc,
                                            $"a function of {n} argument(s): {calleeDesc} is a function of a block that calls itself, "
                                            + "and such a function is not instantiated for an array it applies -- declare it at the top level",
                                            ppIRType (subst.Resolve rootInst)))
            | ArrayElem a ->
                let coords = arrayCoordCount a
                // A link with more of the chain below it reads a VIEW (the
                // records after its coordinates) for the next link; the chain
                // as a whole reads one element.
                let chainTotal = List.sum (groupsOf 0 ob)
                let view = if chained then arrowChainView a n else None
                if coords <> chainTotal then
                    if isRoot then
                        let reading =
                            if groups.Length = 1 then $"read element-wise by the body, which applies it to {n} index argument(s)"
                            else $"read element-wise by the body, which applies it {groups.Length} times in a row, to {chainTotal} index arguments in all"
                        Some (pos, ArgRankMismatch (pos + 1, chainTotal, coords, reading, ppIRType (subst.Resolve headInst)))
                    else refuse headInst
                elif chained && view.IsNone then refuse headInst
                else
                    // Each subscript must be an index: an integer (any open
                    // instance is read so), and a NAMED index value only into
                    // an axis of that name (the nominal rule, formalism 3.10).
                    let plainAxes =
                        a.IndexTypes |> List.forall (fun ix -> ix.Rank <= 1)
                    let badArg =
                        argInsts |> List.indexed |> List.tryPick (fun (j, t) ->
                            match IR.stripUnits (subst.Resolve t) with
                            | IRTInfer _ -> None
                            // a label, into the axis of its own labels
                            | (IRTScalar ETString | IRTIdxTagged (IRTScalar ETString, _)) as label when plainAxes ->
                                (match (List.item j a.IndexTypes).Tag, label with
                                 | Some tag, IRTIdxTagged (_, IRefNamed nm) when nm <> tag -> Some t
                                 | Some tag, _ when (textEnumLabelsOfTag env tag).IsSome -> None
                                 | _ -> Some t)
                            | IRTIdxTagged (_, IRefNamed nm) when plainAxes && not (nm.StartsWith "__") ->
                                (match (List.item j a.IndexTypes).Tag with
                                 | Some tag when not (tag.StartsWith "__") && tag <> nm -> Some t
                                 | _ -> None)
                            | _ when not (arrowIntValued subst t) -> Some t
                            | _ -> None)
                    // (an integer into an axis of text labels, G1001: at the
                    // argument the body subscripts with)
                    let notItsValue =
                        if not plainAxes || a.IndexTypes.Length < argInsts.Length then None else
                        List.zip argInsts (List.truncate argInsts.Length a.IndexTypes) |> List.indexed |> List.tryPick (fun (j, (t, ix)) ->
                            ix.Tag |> Option.bind (fun tag -> if (textEnumLabelsOfTag env tag).IsSome then enumSubscriptError env tag t else None)
                            |> Option.map (fun e ->
                                let r = rootOf (List.item j ob.Args)
                                (paramTys |> List.tryFindIndex (fun p -> r.IsSome && rootOf p = r) |> Option.defaultValue pos, e)))
                    match badArg with
                    | _ when notItsValue.IsSome -> notItsValue
                    | Some bad ->
                        Some (pos, ArgTypeMismatch (pos + 1, calleeDesc,
                                                    $"an array the body can subscript with what it passes at this call ({ppIRType (subst.Resolve bad)}) -- "
                                                    + "a subscript is an integer index, and a named index value only indexes an axis of its own name",
                                                    ppIRType (subst.Resolve rootInst)))
                    | None ->
                        match unify subst resInst (defaultArg view a.ElemType) with
                        | Ok () -> None
                        | Error e -> Some (pos, e)
            | FuncElem (slots, ret) ->
                if slots.Length <> n then refuse headInst
                else
                    match arrowFuncSlotClash subst slots argInsts with
                    | Some _ -> refuse headInst
                    | None ->
                        // Index context supplies the default width, but a concrete
                        // callable slot still fixes a literal's width, as f(0) does.
                        // Preserve the value tree to enforce fit; variables retain
                        // their declared type, including through forwarded calls.
                        let argInsts =
                            List.map3 (fun slot argTy literal ->
                                match literal, IR.stripUnits (subst.Resolve slot) with
                                | Some e, IRTScalar et ->
                                    retypeLiteralOnly subst et e
                                    |> Option.map (_.Type)
                                    |> Option.defaultValue argTy
                                | _ -> argTy) slots argInsts ob.LiteralArgs
                        let copyIds =
                            mapping |> Map.toSeq |> Seq.choose (fun (_, t) -> match t with IRTInfer c -> Some c | _ -> None) |> Set.ofSeq
                        // (The passed lambda is the function at the chain's
                        // ROOT; a later link's function is what it returns.)
                        let lambdaArg =
                            if isRoot && pos < tArgs.Length then argLambdaInfo env (List.item pos tArgs) else None
                        let slotErr =
                            List.zip slots argInsts |> List.indexed |> List.tryPick (fun (j, (slot, argTy)) ->
                                match IR.stripUnits (subst.Resolve argTy) with
                                // Neither this call's copy nor a literal: the
                                // declaration's own, never bound by a call.
                                | IRTInfer aid when (subst.GetLiteralDefault aid).IsNone && not (copyIds.Contains aid) -> None
                                // An OPEN slot (an unannotated lambda parameter)
                                // is made an array or a function here only when
                                // the lambda's body used it as nothing but an
                                // application head (lambdaParamOnlyApplied): its
                                // applications are still pending and are typed
                                // against it once it is bound. Any other use was
                                // typed while it was open, as a value, and would
                                // not be re-typed.
                                | ArrayElem _ | IRTArrow _ as a when (match IR.stripUnits (subst.Resolve slot) with
                                                                      | IRTInfer _ -> true
                                                                      | _ -> false) ->
                                    let onlyApplied =
                                        lambdaArg |> Option.exists (fun li ->
                                            match List.tryItem j li.Params with
                                            | Some p ->
                                                subst.Resolve p.Type = subst.Resolve slot
                                                && lambdaParamOnlyApplied p.VarId li.Body
                                            | None -> false)
                                    // Bound at its SHAPE, as arrowBindErr binds a
                                    // lambda's arrow parameter: an unnamed literal
                                    // axis becomes an unknown one.
                                    let shape =
                                        match a with
                                        | ArrayElem at ->
                                            mkArrayLike { at with
                                                            IndexTypes =
                                                                at.IndexTypes |> List.map (fun ix ->
                                                                    match ix.Tag, ix.Extent with
                                                                    | None, IRLit (IRLitInt _) when ix.IxKind = IxKPlain && ix.Symmetry = SymNone ->
                                                                        { ix with Extent = mkAbstractAxisExtent (env.Shared.Builder.FreshId()) }
                                                                    | _ -> ix) }
                                        | t -> t
                                    // (A generic declaration named as the argument is an instance at whatever it meets.)
                                    let valueUse = freeInferVars subst slot |> Set.exists (isValueUseVar env)
                                    if (onlyApplied || valueUse) && Result.isOk (unify subst (IR.stripUnits (subst.Resolve slot)) shape) then None
                                    else
                                    Some ($"a function whose parameter is declared {ppIRType a} (it is applied to "
                                          + $"one here; annotate the passed function's parameter -- an unannotated one is typed as a single value)")
                                | _ ->
                                    match unify subst (IR.stripUnits (subst.Resolve slot)) (IR.stripUnits (atDefault argTy)) with
                                    | Ok () -> None
                                    | Error _ ->
                                        if argInsts |> List.forall (arrowIntValued subst) then Some (arrowExpectation n)
                                        else
                                            let passed = argInsts |> List.map (atDefault >> ppIRType) |> String.concat ", "
                                            Some $"a function taking what the body passes it at this call ({passed})")
                        match slotErr with
                        | Some _ when not isRoot -> refuse headInst
                        | Some expectation ->
                            Some (pos, ArgTypeMismatch (pos + 1, calleeDesc, expectation, ppIRType (subst.Resolve headInst)))
                        | None ->
                            match unify subst resInst ret with
                            | Error _ when chained -> refuse headInst
                            | Error e -> Some (pos, e)
                            // A link with more of the chain below it returns the
                            // function the next link applies.
                            | Ok () when chained -> None
                            | Ok () ->
                                // The body was typed reading ONE VALUE from the
                                // application -- an array instance's element --
                                // and is emitted once per instance with that
                                // reading (its arithmetic on the result is
                                // scalar). A function returning an array or a
                                // function would hand that body a different
                                // shape: refused, exactly as the array reading
                                // refuses a rank above the argument count.
                                match IR.stripUnits (subst.Resolve resInst) with
                                | ArrayElem _ | IRTArrow _ when not isRoot -> refuse headInst
                                | ArrayElem _ | IRTArrow _ ->
                                    Some (pos, ArgTypeMismatch (pos + 1, calleeDesc,
                                                                $"a function returning a single value (the body reads one value from it, as from an array of rank {n})",
                                                                ppIRType (subst.Resolve headInst)))
                                | _ -> None
            | t -> refuse t)
        |> Option.orElseWith (fun () ->
            // What an application answers, used as a subscript (`x(c(0))`): the
            // instance is known only now that the argument has decided it.
            match env.Shared.FuncGenericObligations.TryGetValue fid, tFunc.Kind with
            | (true, generic), TExprVar (fname, _, _) ->
                generic |> List.tryPick (function
                    | GOSubscript (v, _) as sub ->
                        (match rootOf (IRTInfer v) with
                         | Some r when mapping.ContainsKey r && not (copyMap.ContainsKey r) ->
                             judgeGenericObligations env fname [ sub ] (fun r -> Map.tryFind r mapping |> Option.bind (concreteElemOf subst))
                             |> Option.map (fun e ->
                                 let head = obs |> List.tryFind (fun ob -> resRoot ob = Some r) |> Option.bind (chainRoot 0 >> headRootOf)
                                 (paramTys |> List.tryFindIndex (fun p -> head.IsSome && rootOf p = head) |> Option.defaultValue 0, e))
                         | _ -> None)
                    | _ -> None)
            | _ -> None)
    | _ -> None

// The two judgments of a STORED root (TypeCheckSupport.recordStoredAliasMember,
// whose doc comment states the rule; structuralRootStability below reads the
// same two, so a structural view's root is stored exactly as an alias's is).
let internal storedAliasableType (env: TypeEnv) (t: IRType) : bool =
    match IR.stripUnits (env.Shared.Subst.Resolve t) with
    | ArrayElem at ->
        not at.IsVirtual
        && not at.IndexTypes.IsEmpty
        && at.IndexTypes |> List.forall (fun ix ->
            ix.IxKind = IxKPlain
            && (match ix.Symmetry with SymNone | SymSymmetric | SymAntisymmetric | SymHermitian -> true | _ -> false))
    | _ -> false

/// How a top-level binding's value is stored at its own site, and whether its
/// cells may be SHARED with what the value names (a call's result -- the
/// callee may hand back an argument's or a captured array's storage -- or a
/// `|> compute` of anything but a map, which can be the identity on a stored
/// name, view or call: formalism 10.2): the never-written proof then also
/// covers everything the root's declaration reaches (Codex review of this
/// rule, finding 1: `id1(X) |> compute` shares X). FRESH, with no reach, only:
/// an array literal and a `|> compute` of an apply combinator (a map's pool).
let internal storedRootForm (env: TypeEnv) (tValue: TypedExpr) : (string * bool) option =
    match tValue.Kind with
    | TExprArrayLit _ -> Some ("an array literal", false)
    | TExprCompute inner ->
        match inner.Kind with
        // `X |> compute` of a NAMED value is not proved a fresh pool (the
        // read-only alias plan's freshRootForm refuses it too).
        | TExprVar _ -> None
        | TExprApply _ -> Some ("a `|> compute` of a map (a fresh pool)", false)
        | _ -> Some ("a `|> compute` (its reach is never written either: it may share what it names)", true)
    | TExprApp (h, _) ->
        let rec head (e: TypedExpr) =
            match e.Kind with
            | TExprApp (f, _) -> head f
            | TExprVar (_, fid, _) -> Some fid
            | _ -> None
        match head h with
        | Some fid when env.Shared.DeclaredFuncIds.Contains fid -> Some ("a call of a declared function (the callee forces its result)", true)
        | _ -> None
    | _ -> None

/// The ROOT of an identity-transparent alias, when the class is visible as
/// proved at this use: a non-root member of a top-level pure deferred alias
/// class (recordDeferredAliasMember) or of a stored alias class
/// (recordStoredAliasMember), used at module level (not in a lambda or
/// function body), in the class's own module, spelled unqualified, and the
/// root's name still resolving to the root binder (so no shadowing or import
/// can make two different arrays share a name-keyed identity). None for
/// everything else, the root itself included.
let aliasRootOf (env: TypeEnv) (name: string) (vid: IRId) : (string * IRId) option =
    let viaTable (table: System.Collections.Generic.Dictionary<IRId, string * IRId * string option>) =
        match table.TryGetValue vid with
        | true, (rootName, rootVid, qual)
            when rootVid <> vid
                 && not env.InCallableBody
                 && qual = env.ModuleQualifier
                 && not (name.Contains ".")
                 && (match Map.tryFind rootName env.Variables with
                     | Some vi -> vi.VarId = rootVid
                     | None -> false) ->
            Some (rootName, rootVid)
        | _ -> None
    match viaTable env.Shared.DeferredAliasRoots with
    | Some r -> Some r
    | None -> viaTable env.Shared.StoredAliasRoots

/// THE identity of a loop former's VARIABLE operand (every TypeCheckInfer
/// site that used to mint `AIDVariable name` from the operand's spelling).
/// A proved identity-transparent alias (aliasRootOf: a non-root member of a
/// top-level pure deferred alias class, or of a never-written stored alias
/// class) is `AIDAlias (AIDVariable root, name)` -- the root's identity, the
/// operand's spelling kept for the decision record. Everything else -- the
/// root itself included -- is `AIDVariable name`, exactly as before.
///
/// Two more keys come first (docs/plans/plan-identity-transpose-compute.md
/// 2.2 / 2.3; formalism 8.3):
///   * under a DENSE ASCRIPTION's re-check (TypeEnv.DenseAscription) every
///     operand is a FRESH identity (`AIDAlias (AIDLiteral fresh, name)`, equal
///     to nothing else), so the value forms no identity group;
///   * inside a SHARING INSTANCE a relevant parameter is its partition class's
///     identity (SharedTables.SharingParamIdentities), provided the name still
///     resolves to the parameter's binder.
/// Every caller keys on what this returns, so a new kind of key flows through
/// unchanged -- the sharing partition of a call (sharingPartitionOf) is
/// computed from these very identities. ONE definition: the wave-2 merge
/// found two (the sharing one here, the stored-alias one beside
/// witnessArrayKey), and the later would have shadowed the earlier for every
/// inference site typed after it.
///
/// This is the identity of the NAME. `loopOperandIdentity` below, which every
/// former calls, first reads a named structural view through to the array it
/// holds. The guards are modelled (proof link name-identity).
let private nameOperandIdentity (env: TypeEnv) (name: string) (vid: IRId) : ArrayIdentity =
    if env.DenseAscription then AIDAlias (AIDLiteral (env.Shared.Builder.FreshId()), name) else
    match env.Shared.SharingParamIdentities.TryGetValue vid with
    | true, shared when (match Map.tryFind name env.Variables with
                         | Some vi -> vi.VarId = vid
                         | None -> false) -> shared
    | _ ->
    match aliasRootOf env name vid with
    | Some (rootName, _) -> AIDAlias (AIDVariable rootName, name)
    | None -> AIDVariable name

// ---------------------------------------------------------------------------
// STRUCTURAL OPERAND IDENTITY (docs/plans/plan-identity-transpose-compute.md,
// "What to implement in Blade" step 1; formalism 8.3 "Structural views";
// proof link structural-identity; rule `structural-identity v1`)
//
// An operand that is a CHAIN of transposes, whole-array negations and
// conjugations over a bare variable reads ONE array through a coordinate
// permutation and a payload action. Its identity is the chain's SUMMARY over
// the root (StructuralTransform.summarize, the algebra the transpose normal
// form already uses), never its spelling:
//   * a NEUTRAL chain (identity permutation, no residual action --
//     `transpose(transpose(Q, [0, 1]), [0, 1])`, `-(-Q)`) IS the root, so it
//     joins the root's class in every identity group and sharing partition;
//   * two chains with the SAME permutation and action over one root are one
//     array (`f(transpose(Q, [0, 1]), transpose(Q, [0, 1]))`);
//   * anything else is a different view (`Q` against `transpose(Q, [0, 1])`,
//     `Q` against `-Q`): its own class, exactly as before.
// LANGUAGE RULE, no knob: the decision is made here, at typecheck, so it is
// the same with every optimizer gate on or off and in every lane -- each lane
// still evaluates the operand as written (two equal values), or reads the
// root when the transpose normal form has removed the chain.
//
// The summary speaks of ONE VERSION of the root, so the root must be STABLE
// (structuralRootStability): a pure deferred map (a registered deferred class
// member) or a stored class member that nothing in the program can write (the
// module's never-written proof, the one stored aliases rest on). A chain is a
// snapshot taken where the operand is evaluated; were the root written
// between that and the consumer's reads, the snapshot and the root would
// differ. Fails closed -- a fresh identity, today's meaning -- for every
// other root, in a callable body, and under a dense ascription.
//
// NAMED VIEWS. A module-level plain `let C = transpose(M, [0, 1])` over a
// stable root, itself never written, holds that view of M for its whole
// lifetime (recordStructuralViewMember). `C` keeps the identity it always had
// (its own name), and the VIEW takes C's: a chain operand with C's summary
// over M is `C` (`f(C, transpose(M, [0, 1]))` shares), and a chain written
// over `C` is a chain over M (`transpose(C, [0, 1])` is M).
// ---------------------------------------------------------------------------

/// `[structural-identity v1]` -- the rule name of every record below.
let internal structuralIdentityRule = "structural-identity"

/// A chain spelled over its root for a record (the operations as elaborated:
/// an antisymmetric array's transpose is its negation).
let internal structuralChainText (name: string) (ops: Blade.StructuralTransform.TnfOp list) : string =
    ops |> List.fold (fun (acc: string) op ->
        match op with
        | Blade.StructuralTransform.TnfSwap (x, y) -> $"transpose({acc}, [{x}, {y}])"
        | Blade.StructuralTransform.TnfNeg -> if acc.StartsWith "-" then $"-({acc})" else $"-{acc}"
        | Blade.StructuralTransform.TnfConj -> $"conj({acc})") name

/// A typed operand read as a chain over a ROOT variable.
type internal StructuralChain =
    { /// The variable the chain reads: the base as written, or the root of
      /// the named view the base is.
      Root: string
      RootId: IRId
      /// The LOGICAL dimension count of the root's array type.
      Rank: int
      /// The operations over the ROOT, innermost first.
      Ops: Blade.StructuralTransform.TnfOp list
      /// The root's CLASS binder: the root of the identity-transparent alias
      /// class the root variable belongs to (aliasRootOf), or RootId itself.
      /// Views are keyed by this, so `-Q` and `-B` with `let B = Q` are one
      /// view whether or not a binding names it (Codex review of the rule).
      ClassId: IRId
      /// The operand as written (the record's spelling).
      Text: string
      /// `C = <its view>` when the written base is a named view.
      Through: string option
      ThroughId: IRId option }

/// The (root, summary) key of StructuralViewNames.
let internal structuralViewKey (rootId: IRId) (p: int[]) (a: Blade.StructuralTransform.Action) : struct (IRId * string) =
    struct (rootId, (p |> Array.map string |> String.concat ",") + (if a.Negated then "|n" else "|") + (if a.Conjugated then "c" else ""))

/// A typed operand as a view of a variable: a chain over it, or -- the EMPTY
/// chain -- the variable itself (a bare named view reads through to its
/// root, so `N` with `let N = -Q` is the chain `-Q`). None for a base that is
/// not a variable or not a stored-shape array. A base that is a NAMED VIEW
/// visible here (StructuralViewBinders: module level, this module,
/// unqualified, both names resolving to their binders) is read through to its
/// root. A conjugation over an element type known to be REAL is the identity
/// on every cell and is dropped; over an open or complex element it stays.
let rec internal structuralOperandOf (env: TypeEnv) (te: TypedExpr) : StructuralChain option =
    structuralViewOf env true te

/// A typed operand as a CHAIN over a variable: structuralOperandOf, None for
/// a bare variable (no chain is written, so the operand's identity is its
/// name's).
and internal structuralChainOf (env: TypeEnv) (te: TypedExpr) : StructuralChain option =
    structuralViewOf env false te

and private structuralViewOf (env: TypeEnv) (allowBare: bool) (te: TypedExpr) : StructuralChain option =
    let rec peel (acc: Blade.StructuralTransform.TnfOp list) (e: TypedExpr) =
        if e.IdentityBoundary then (acc, e) else
        match e.Kind with
        | TExprTranspose (inner, d1, d2) -> peel (Blade.StructuralTransform.TnfSwap (d1, d2) :: acc) inner
        | TExprArrayNegate inner -> peel (Blade.StructuralTransform.TnfNeg :: acc) inner
        | TExprArrayConjugate inner -> peel (Blade.StructuralTransform.TnfConj :: acc) inner
        | _ -> (acc, e)
    match peel [] te with
    | [], _ when not allowBare -> None
    | ops, ({ Kind = TExprVar (name, vid, _); IdentityBoundary = false } as b) ->
        (match IR.stripUnits (env.Shared.Subst.Resolve b.Type) with
         | ArrayElem at when not at.IsVirtual && not at.IndexTypes.IsEmpty ->
             let rank = at.IndexTypes |> List.sumBy (fun ix -> max 1 ix.Rank)
             let realElem =
                 match IR.stripUnits (env.Shared.Subst.Resolve at.ElemType) with
                 | IRTScalar (ETComplex64 | ETComplex128) -> false
                 | IRTScalar _ -> true
                 | _ -> false
             let text = structuralChainText name ops
             let resolves (n: string) (v: IRId) =
                 match Map.tryFind n env.Variables with
                 | Some vi -> vi.VarId = v
                 | None -> false
             let root, rootId, ops, through =
                 match env.Shared.StructuralViewBinders.TryGetValue vid with
                 | true, (rootName, rootVid, qual, viewOps)
                     when not env.InCallableBody && qual = env.ModuleQualifier
                          && not (name.Contains ".") && resolves name vid && resolves rootName rootVid ->
                     let combined = if ops.IsEmpty then viewOps else viewOps @ ops
                     (rootName, rootVid, combined, Some $"`{name}` = {structuralChainText rootName viewOps}")
                 | _ -> (name, vid, ops, None)
             let ops = if realElem then ops |> List.filter (fun o -> o <> Blade.StructuralTransform.TnfConj) else ops
             let inRange = ops |> List.forall (function
                                               | Blade.StructuralTransform.TnfSwap (x, y) -> x >= 0 && y >= 0 && x < rank && y < rank
                                               | _ -> true)
             let classId =
                 match aliasRootOf env root rootId with
                 | Some (_, classVid) -> classVid
                 | None -> rootId
             if inRange then Some { Root = root; RootId = rootId; ClassId = classId; Rank = rank; Ops = ops; Text = text; Through = through; ThroughId = Option.map (fun _ -> vid) through } else None
         | _ -> None)
    | _ -> None

/// Is every read of the variable `name`, anywhere in the program, a read of
/// the SAME cells? Ok evidence | Error first failed condition. Module level
/// only (a callable body's parameter may be a caller's array that the callee
/// of the very call being judged writes through a captured name; v1 does not
/// judge callee effects here), unqualified, the name resolving to its binder,
/// and the binder a member of
///   * a pure deferred alias class (recordDeferredAliasMember: repeatable,
///     write-free, its outside reads transitively admissible), or
///   * a stored alias class (recordStoredAliasMember) whose root's value is
///     stored at its own site and for which the module's never-written proof
///     holds over the root and this name.
let internal structuralRootStability (env: TypeEnv) (name: string) (vid: IRId) : Result<string, string> =
    let resolves (n: string) (v: IRId) =
        match Map.tryFind n env.Variables with
        | Some vi -> vi.VarId = v
        | None -> false
    if env.InCallableBody then
        Error $"`{name}` is read in a callable body (v1 proves a root stable at module level only)"
    elif name.Contains "." then
        Error $"`{name}` is a qualified name (another module's declarations are not judged here)"
    elif not (resolves name vid) then
        Error $"`{name}` does not resolve to its binder here"
    else
    match env.Shared.DeferredAliasRoots.TryGetValue vid with
    | true, (rootName, rootVid, qual) when qual = env.ModuleQualifier && resolves rootName rootVid ->
        Ok $"`{rootName}` is a pure deferred map: repeatable and write-free, so every evaluation reads the same cells"
    | _ ->
    match env.Shared.StoredAliasRoots.TryGetValue vid with
    | true, (rootName, rootVid, qual) when qual = env.ModuleQualifier && resolves rootName rootVid ->
        (match env.Shared.StructuralRootStability.TryGetValue vid with
         | true, r -> r
         | _ ->
             let rootValue =
                 match Map.tryFind rootName env.Variables with
                 | Some vi -> vi.TypedValue
                 | None -> None
             let r =
                 match rootValue |> Option.bind (storedRootForm env) with
                 | None -> Error $"`{rootName}` no longer resolves to its stored root"
                 | Some (how, isCall) ->
                     env.Shared.StoredAliasNeverWritten.Value rootName isCall (List.distinct [ rootName; name ])
                     |> Result.map (fun why -> $"storage of `{rootName}`: {how}; {why}")
             env.Shared.StructuralRootStability[vid] <- r
             r)
    | _ ->
        Error $"`{name}` is not a module array v1 proves stable (a pure deferred map, or a stored array -- an array literal, a `|> compute`, a declared function's call result -- that nothing in the program writes)"

/// THE identity of a loop former's VARIABLE operand. A bare variable that is
/// a NAMED STRUCTURAL VIEW (StructuralViewBinders: `let C = -(-v)`, `let E =
/// -v`) is keyed exactly as a chain written over it is (structuralChainIdentity
/// reads `-(-C)` through `C` to `v`), so a neutral chain over a name is that
/// name whatever the name holds: a neutral view is its ROOT, and a later
/// binding of a view an earlier name already holds is that FIRST name
/// (`let D = -v; let E = -v`: `E` is `D`). Before this the bare name kept its
/// own identity while the chain went to the root, and `method_for(C, -(-C))`
/// was dense where `method_for(C, C)` was packed (ChatGPT review of 7c232bd6,
/// finding 2). The view's own first name, a name that is no view, and a root
/// not proved stable here keep the name's identity (nameOperandIdentity), as
/// do a dense ascription's re-check and a callable body, where no chain is
/// read through either. Records nothing: the chain rule records chains.
let loopOperandIdentity (env: TypeEnv) (name: string) (vid: IRId) : ArrayIdentity =
    let own () = nameOperandIdentity env name vid
    let resolves (n: string) (v: IRId) =
        match Map.tryFind n env.Variables with
        | Some vi -> vi.VarId = v
        | None -> false
    if env.DenseAscription || env.InCallableBody || name.Contains "." then own () else
    match env.Shared.StructuralViewBinders.TryGetValue vid with
    | true, (rootName, rootVid, qual, viewOps) when qual = env.ModuleQualifier && resolves name vid && resolves rootName rootVid ->
        let arrayType =
            Map.tryFind name env.Variables
            |> Option.bind (fun vi ->
                match IR.stripUnits (env.Shared.Subst.Resolve vi.Type) with
                | ArrayElem at when not at.IsVirtual && not at.IndexTypes.IsEmpty -> Some at
                | _ -> None)
        (match arrayType, structuralRootStability env rootName rootVid with
         | Some at, Ok _ ->
             let rank = at.IndexTypes |> List.sumBy (fun ix -> max 1 ix.Rank)
             let realElem =
                 match IR.stripUnits (env.Shared.Subst.Resolve at.ElemType) with
                 | IRTScalar (ETComplex64 | ETComplex128) -> false
                 | IRTScalar _ -> true
                 | _ -> false
             let ops = if realElem then viewOps |> List.filter (fun o -> o <> Blade.StructuralTransform.TnfConj) else viewOps
             let p, a = Blade.StructuralTransform.summarize rank ops
             let classId =
                 match aliasRootOf env rootName rootVid with
                 | Some (_, classVid) -> classVid
                 | None -> rootVid
             if p = Array.init rank id && not a.Negated && not a.Conjugated then
                 AIDAlias (nameOperandIdentity env rootName rootVid, name)
             else
                 match env.Shared.StructuralViewNames.TryGetValue (structuralViewKey classId p a) with
                 | true, (_, viewVid) when viewVid = vid -> own ()
                 | true, (viewName, viewVid) when resolves viewName viewVid ->
                     AIDAlias (nameOperandIdentity env viewName viewVid, name)
                 | _ -> AIDAlias (AIDMapped (nameOperandIdentity env rootName rootVid, List.ofArray p, a.Negated, a.Conjugated), name)
         | _ -> own ())
    | _ -> own ()

let private selectedView (env: TypeEnv) id =
    let _, _, _, steps = env.Shared.StructuralViewBinders[id]
    Blade.StructuralReplay.Named (id, steps)

// Retain the chosen identity independently of the optional diagnostic log.
let private captureIdentity (env: TypeEnv) (chain: StructuralChain) resultType subject binding p a selected =
    let resolve t =
        match IR.stripUnits (env.Shared.Subst.Resolve t) with
        | ArrayElem at -> mkArrayLike { at with ElemType = env.Shared.Subst.Resolve at.ElemType }
        | t -> t
    let rootType =
        match env.Variables.TryFind chain.Root with
        | Some vi when vi.VarId = chain.RootId -> resolve vi.Type
        | _ -> IRTUnit
    env.Shared.StructuralIdentities.Add (
        Blade.StructuralReplay.propose subject chain.ClassId chain.RootId rootType (resolve resultType)
            chain.Ops p a binding chain.ThroughId selected)

/// THE identity of a CHAIN operand (structuralChainOf), or None when the
/// operand is no chain or its root is not proved stable (the caller then
/// mints the fresh identity it always has). Records the decision either way.
let internal structuralChainIdentity (env: TypeEnv) (te: TypedExpr) : ArrayIdentity option =
    if env.DenseAscription then None else
    match structuralChainOf env te with
    | None -> None
    | Some ({ Root = name; RootId = vid; ClassId = classId; Rank = rank; Ops = ops; Text = text; Through = through } as chain) ->
        let through = through |> Option.map (fun t -> $"read through the named view {t}") |> Option.toList
        let record (outcome: Blade.Effects.DecisionOutcome) (evidence: string list) =
            if Blade.Effects.Decisions.active () then
                let span = if te.Span.StartLine > 0 then te.Span else currentExprSpan ()
                Blade.Effects.Decisions.record
                    { Rule = structuralIdentityRule; Version = 1; Span = span; Subject = text
                      Outcome = outcome; Evidence = evidence }
        let applied (stable: string) (what: string) =
            record Blade.Effects.Applied (what :: through @ [ stable; Blade.ProofLinks.evidence "structural-identity" ])
        match structuralRootStability env name vid with
        | Error why ->
            record (Blade.Effects.Declined why) [ "the operand is its own array for the identity groups and the sharing partition" ]
            None
        | Ok stable ->
            let p, a = Blade.StructuralTransform.summarize rank ops
            let rootId = loopOperandIdentity env name vid
            let neutral = p = Array.init rank id && not a.Negated && not a.Conjugated
            let capture = captureIdentity env chain te.Type text None p a
            if neutral then
                capture Blade.StructuralReplay.Root
                applied stable
                    $"the chain is neutral (identity permutation, no residual action): the operand IS `{name}` for the identity groups and the sharing partition"
                Some (AIDAlias (rootId, text))
            else
                let mapped = AIDMapped (rootId, List.ofArray p, a.Negated, a.Conjugated)
                // The view's NAME, when a module binding holds it and still
                // resolves here: that binder's own identity.
                let named =
                    match env.Shared.StructuralViewNames.TryGetValue (structuralViewKey classId p a) with
                    | true, (viewName, viewVid)
                        when (match Map.tryFind viewName env.Variables with
                              | Some vi -> vi.VarId = viewVid
                              | None -> false) -> Some (viewName, viewVid)
                    | _ -> None
                match named with
                | Some (viewName, viewVid) ->
                    capture (selectedView env viewVid)
                    applied stable
                        $"a view of `{name}`: {identityText mapped}; the module binding `{viewName}` holds this view and is never written, so the operand IS `{viewName}`"
                    Some (AIDAlias (loopOperandIdentity env viewName viewVid, text))
                | None ->
                    capture Blade.StructuralReplay.Mapped
                    applied stable
                        $"a view of `{name}`: {identityText mapped}; one array with every operand of the same root, permutation and action"
                    Some (AIDAlias (mapped, text))

/// NAMED STRUCTURAL VIEWS, the checker's half (the header above). Called by
/// checkDecl for every module-level `let` with a plain-variable pattern,
/// BEFORE the name is bound. Registers, fail closed, a plain `let` (not
/// `mut`) with no type ascription whose typed value is a chain over a root
/// proved stable (structuralRootStability; a chain over an earlier named view
/// is a chain over that view's root) and for which the module's never-written
/// proof holds over the new name itself -- the binding is a stored copy of
/// the view, equal to it for as long as neither is written. The first view
/// with a given summary over a root names that view (StructuralViewNames); a
/// later binding joins that first name, including a plain alias of the view.
/// A plain alias adds no operations (proof link view-alias). A NEUTRAL chain
/// names nothing (its summary is the root's own). Records the verdict as
/// `[structural-identity v1]`.
let recordStructuralViewMember (env: TypeEnv) (mutability: BindingMut) (hasAscription: bool)
                               (surfaceVar: string option) (nameSpan: Blade.Ast.Span) (varId: IRId)
                               (name: string) (tValue: TypedExpr) : unit =
    if not env.InCallableBody && not env.DenseAscription then
        // An empty word is meaningful here only over an already certified
        // view. Ordinary aliases and expressions simplified to variables
        // must still go through their original admission rules.
        let candidate =
            match tValue.Kind, surfaceVar with
            | TExprVar (src, vid, _), Some surf when src = surf && env.Shared.StructuralViewBinders.ContainsKey vid ->
                structuralOperandOf env tValue |> Option.filter (fun c -> c.Through.IsSome)
            | _ -> structuralChainOf env tValue
        match candidate with
        | None -> ()
        | Some chain ->
            let record (outcome: Blade.Effects.DecisionOutcome) (evidence: string list) =
                if Blade.Effects.Decisions.active () then
                    Blade.Effects.Decisions.record
                        { Rule = structuralIdentityRule; Version = 1; Span = nameSpan; Subject = name
                          Outcome = outcome; Evidence = evidence }
            let verdict =
                if mutability <> BindLet then Error $"`{name}` is not a plain `let` (an assignable copy by declaration)"
                elif hasAscription then Error $"`{name}` carries a type ascription (a declared type fixes its own elaboration)"
                else
                    match structuralRootStability env chain.Root chain.RootId with
                    | Error why -> Error why
                    | Ok stable ->
                        match env.Shared.StoredAliasNeverWritten.Value name false [ name ] with
                        | Error why -> Error why
                        | Ok why -> Ok [ stable; $"`{name}`: {why}" ]
            match verdict with
            | Error why ->
                record (Blade.Effects.Declined why)
                    [ $"`{name}` = {chain.Text} names no view: a chain over `{name}` is its own array for the identity groups" ]
            | Ok evidence ->
                let p, a = Blade.StructuralTransform.summarize chain.Rank chain.Ops
                let neutral = p = Array.init chain.Rank id && not a.Negated && not a.Conjugated
                env.Shared.StructuralViewBinders[varId] <- (chain.Root, chain.RootId, env.ModuleQualifier, chain.Ops)
                let key = structuralViewKey chain.ClassId p a
                let naming =
                    if neutral then $"the chain is neutral: `{name}` holds `{chain.Root}`'s cells, and a chain over `{name}` is a chain over `{chain.Root}`"
                    elif env.Shared.StructuralViewNames.ContainsKey key then
                        let (first, _) = env.Shared.StructuralViewNames[key]
                        $"`{first}` already names this view of `{chain.Root}`; a chain over `{name}` is still a chain over `{chain.Root}`"
                    else
                        env.Shared.StructuralViewNames[key] <- (name, varId)
                        $"`{name}` names the view {identityText (AIDMapped (AIDVariable chain.Root, List.ofArray p, a.Negated, a.Conjugated))}: every operand with that summary is `{name}`"
                let selected =
                    if neutral then Blade.StructuralReplay.Root
                    else selectedView env (snd env.Shared.StructuralViewNames[key])
                captureIdentity env chain tValue.Type name (Some varId) p a selected
                record Blade.Effects.Applied ([ $"`{name}` = {chain.Text}"; naming ] @ evidence)

/// THE identity of an OPERAND EXPRESSION whenever it has one: a bare variable
/// (loopOperandIdentity) or a chain over a stable root
/// (structuralChainIdentity). ONE recognizer for the loop formers, `gram` and
/// the sharing partition of a call.
let internal operandIdentityOpt (env: TypeEnv) (te: TypedExpr) : ArrayIdentity option =
    match te.Kind with
    | TExprVar (name, vid, _) when not te.IdentityBoundary -> Some (loopOperandIdentity env name vid)
    | _ -> structuralChainIdentity env te

/// Unknown occurrences never share, even when the typed node is reused by
/// tuple expansion. Calls leave the same slot unknown to their classifier.
let internal operandIdentity env te =
    match operandIdentityOpt env te with
    | Some id -> id
    | None -> AIDLiteral (env.Shared.Builder.FreshId())

// ---------------------------------------------------------------------------
// SHARING-PARTITION INSTANCES (docs/plans/plan-identity-transpose-compute.md
// 2.2; formalism 8.3 "Sharing-partition instances")
//
// A call's argument TYPES do not say whether two arguments are the same
// array, but the identity groups of 8.3 do -- `method_for(x, y) <@> k` under
// a comm kernel is packed exactly when x and y are one array. So an
// IDENTITY-SENSITIVE declaration (noteSharingRelevance) is specialized on the
// NORMALIZED SHARING PARTITION of its relevant arguments, beside its ordinary
// type key: `f(A, A)` is the call of the instance over [0,0], whose relevant
// parameters carry one identity (SharedTables.SharingParamIdentities), and
// `f(A, B)` keeps the generic declaration, which elaborates every parameter
// as a distinct array (today's meaning, the all-distinct partition). Only
// ENCOUNTERED partitions are made (at most Bell(k) for k relevant
// parameters); the key is the partition, never a root id or a caller's name.
// Fail closed (the generic declaration) whenever sharing is not proved: a
// non-variable argument is its own class, and an ineligible declaration
// (SharedTables.SharingDeclSources) declines with its reason on `blade plan`.
// ---------------------------------------------------------------------------

/// The checker of sharing instances (TypeCheckInfer.checkSharingVariant): given
/// the callee binder and the partition (relevant position -> class), the head
/// naming the instance. Installed by TypeCheck.checkModule.
let internal sharingVariantHook : (TypeEnv -> IRId -> Map<int, int> -> TypeResult<TypedExpr>) ref =
    ref (fun _ _ _ -> Error (InternalErr "internal: the sharing-instance checker is not installed (TypeCheck.checkModule installs it)"))

/// `[sharing-partition v1]` -- the rule name of every record below.
let internal sharingRule = "sharing-partition"

/// A partition spelled for the record: `[0,0]` over the relevant positions.
let internal sharingPartitionText (relevant: int list) (cls: Map<int, int>) : string =
    let classes = relevant |> List.map (fun p -> string (Map.tryFind p cls |> Option.defaultValue -1))
    "[" + String.concat "," classes + "]"

let internal sharingRecord (decl: FunctionDecl) (outcome: Blade.Effects.DecisionOutcome) (evidence: string list) : unit =
    Blade.Effects.Decisions.record
        { Rule = sharingRule; Version = 1; Span = decl.NameSpan; Subject = decl.Name
          Outcome = outcome; Evidence = evidence }

/// The RELEVANT parameters of a declaration whose body has just been typed,
/// and whether it may be specialized at all (SharedTables.SharingDeclSources).
/// Relevant: the array parameters that, as BARE operands, fill two or more
/// operand positions of one identity-sensitive site together with ANOTHER
/// parameter --
///   * an application (`<@>`, not a co-iteration) whose kernel declares
///     `comm` / `anticomm` groups, is a `reynolds` kernel, or is not a lambda
///     literal (a named kernel: kept, conservatively), or whose `object_for`
///     declares comm groups;
///   * a `gram(x, y)`;
///   * a call of an ELIGIBLE identity-sensitive declaration (resolved through
///     calleeDeclId; a callback, a lambda parameter or any other head
///     contributes nothing), at its relevant positions.
/// Ineligible, first condition wins: a synthesized declaration (a name
/// containing `__`, or a generated decl with no source name span: AD
/// transforms, elaborator output -- plan 2.4: a differentiated body keeps
/// independent argument slots), `static`, `mpi` / `cuda`, a parameter pack,
/// array instances (SharedTables.ArrowDeclSources), recursion, a DECLARED return
/// type other than a scalar (plan 2.3: the annotation fixes the layout and the
/// elaboration at that boundary), or a relevant parameter that is `mut` or
/// assigned in the body. Called for generic declarations only.
let internal noteSharingRelevance (env: TypeEnv) (srcEnv: TypeEnv) (funcVarId: IRId) (funcDecl: FunctionDecl)
                                  (parms: TypedParam list) (retType: IRType) (body: TypedExpr) : unit =
    env.Shared.SharingDeclSources.Remove funcVarId |> ignore
    let byVar = parms |> List.map (fun p -> (p.VarId, p.Index)) |> Map.ofList
    let isArrayParam (i: int) =
        match parms |> List.tryFind (fun p -> p.Index = i) with
        | Some p ->
            (match IR.stripUnits (env.Shared.Subst.Resolve p.Type) with
             | ArrayElem _ -> true
             | IRTInfer v -> env.Shared.Subst.GetArityConstraint v |> Option.exists (fun k -> k >= 1)
             | _ -> false)
        | None -> false
    let paramOf (e: TypedExpr) =
        match e.Kind with
        | TExprVar (_, vid, _) when not e.IdentityBoundary -> Map.tryFind vid byVar
        | _ -> None
    let relevant = System.Collections.Generic.HashSet<int>()
    let noteGroup (ps: int list) =
        let ps = ps |> List.distinct |> List.filter isArrayParam
        if ps.Length >= 2 then for p in ps do relevant.Add p |> ignore
    let sensitiveKernel (info: TypedApplyInfo) =
        info.HasReynolds
        || (match info.Loop.Kind with
            | TExprObjectFor oi -> not oi.CommGroups.IsEmpty
            | _ -> false)
        || (match info.Kernel.Kind with
            | TExprLambda li -> not li.CommGroups.IsEmpty || not li.AntisymGroups.IsEmpty || li.IsCommutative
            | TExprReynolds _ -> true
            // A declared function kernel: sensitive exactly when it declares
            // comm / anticomm groups (a deduced swap law licenses no storage).
            | TExprVar (_, kid, _) when env.Shared.DeclaredFuncIds.Contains kid ->
                let declares (d: System.Collections.Generic.Dictionary<IRId, int list list>) =
                    match d.TryGetValue kid with
                    | true, g -> not g.IsEmpty
                    | _ -> false
                declares env.Shared.FuncCommGroups || declares env.Shared.FuncAntisymGroups
            // Anything else (a let-bound lambda, a composed kernel): kept.
            | _ -> true)
    let mutable recursive = false
    let assigned = System.Collections.Generic.HashSet<int>()
    let rec assignRoot (e: TypedExpr) =
        match e.Kind with
        | TExprVar (_, vid, _) -> Map.tryFind vid byVar
        | TExprIndex (a, _, _) -> assignRoot a
        | _ -> None
    let rec walk (e: TypedExpr) =
        (match e.Kind with
         | TExprVar (_, vid, _) when vid = funcVarId -> recursive <- true
         | TExprApply info when not info.IsCoIteration && sensitiveKernel info ->
             noteGroup (info.Arrays |> List.choose paramOf)
         | TExprGram (l, r, _) ->
             noteGroup ([ l; r ] |> List.choose paramOf)
         | TExprApp (f, args) ->
             (match f.Kind, calleeDeclId env f with
              | TExprVar (_, hv, _), Some fid when hv = fid && fid <> funcVarId ->
                  (match env.Shared.SharingDeclSources.TryGetValue fid with
                   | true, (_, _, rel, None) ->
                       noteGroup (rel |> List.choose (fun p -> List.tryItem p args |> Option.bind paramOf))
                   | _ -> ())
              | _ -> ())
         | TExprAssign (lhs, _) ->
             (match assignRoot lhs with Some i -> assigned.Add i |> ignore | None -> ())
         | TExprBlock (stmts, _) ->
             let rec stmtAssigns (s: TypedStmt) =
                 match s with
                 | TStmtAssign (lhs, _) ->
                     (match assignRoot lhs with Some i -> assigned.Add i |> ignore | None -> ())
                 | TStmtForIn (_, _, _, _, body) -> List.iter stmtAssigns body
                 | _ -> ()
             List.iter stmtAssigns stmts
         | _ -> ())
        typedExprChildren e |> List.iter walk
    walk body
    if relevant.Count >= 2 then
        let rel = relevant |> Seq.sort |> List.ofSeq
        // A declared ARRAY return (a concrete array, a `T^k` caret with k >= 1,
        // a tuple holding one): the annotation is the boundary's layout. A
        // declared scalar or element variable (`-> Float64`, `-> T`) fixes
        // no layout, so the body's internal elaboration stays free.
        let declaredNonScalar =
            let isArrayTy (t: IRType) =
                match IR.stripUnits (env.Shared.Subst.Resolve t) with
                | ArrayElem _ -> true
                | IRTInfer v -> env.Shared.Subst.GetArityConstraint v |> Option.exists (fun k -> k >= 1)
                | _ -> false
            match funcDecl.ReturnType with
            | None -> false
            | Some _ ->
                match IR.stripUnits (env.Shared.Subst.Resolve retType) with
                | IRTTuple ts -> ts |> List.exists isArrayTy
                | t -> isArrayTy t
        let hasParallel (pred: ParallelStrategy -> bool) =
            funcDecl.WhereClause |> Option.exists (fun w -> w.Parallel |> List.exists pred)
        let relName (i: int) = (List.item i funcDecl.Params).Name
        // An instance at an axis of labels is taken before the sharing one
        // (applyFunction), so it does not stand in its way.
        let onlyLabelInstances =
            env.Shared.FuncAxisLabelParams.ContainsKey funcVarId
            && not (env.Shared.FuncArrowObligations.ContainsKey funcVarId
                    || env.Shared.FuncAxisSubscriptParams.ContainsKey funcVarId
                    || env.Shared.FuncRankGenericParams.ContainsKey funcVarId
                    || funcDecl.Params |> List.exists (fun p -> match p.Type with Some (Blade.Ast.TyTupleWidth _) -> true | _ -> false))
        let ineligible =
            if funcDecl.Name.Contains "__" || funcDecl.NameSpan.StartLine <= 0 then
                Some "a compiler-synthesized declaration (an AD transform or elaborator output) keeps independent argument slots (plan 2.4)"
            elif funcDecl.IsStatic then Some "a `static function` evaluates at compile time"
            elif hasParallel (fun s -> match s with Mpi -> true | _ -> false) then Some "an `mpi` callable is decomposed per rank"
            elif hasParallel (fun s -> match s with Cuda _ -> true | _ -> false) then Some "a `cuda` callable is a device kernel"
            elif parms |> List.exists (fun p -> (env.Shared.Subst.Resolve p.Type).IsIRTPoly) then Some "a parameter pack spans several arguments"
            elif env.Shared.ArrowDeclSources.ContainsKey funcVarId && not onlyLabelInstances then Some "the declaration has array instances (an arrow parameter, a computed read of an unnamed axis, or a symbolic rank)"
            elif recursive then Some "a recursive declaration"
            elif declaredNonScalar then Some "the declared return type fixes the layout and the elaboration at this boundary (plan 2.3)"
            else
                match rel |> List.tryFind (fun i -> (List.item i funcDecl.Params).Mutability = Mutable) with
                | Some i -> Some $"the relevant parameter `{relName i}` is `mut` (its writes alias the caller's array)"
                | None ->
                match rel |> List.tryFind assigned.Contains with
                | Some i -> Some $"the relevant parameter `{relName i}` is assigned in the body"
                | None -> None
        env.Shared.SharingDeclSources[funcVarId] <- (funcDecl, srcEnv, rel, ineligible)

/// THE SHARING PARTITION of a call: when the callee is identity-sensitive
/// (SharedTables.SharingDeclSources) and two of its relevant arguments share an
/// identity (loopOperandIdentity of a bare-variable argument; anything else
/// is its own class), the head of the instance over that partition
/// (sharingVariantHook) -- or, the callee being ineligible or the call under a
/// dense ascription, None with the decline on `blade plan`. None also for the
/// all-distinct partition (the generic declaration IS that elaboration).
/// (The classes: proof link sharing-partition.)
let internal sharingInstanceHead (env: TypeEnv) (tFunc: TypedExpr) (tArgs: TypedExpr list) : TypeResult<TypedExpr> option =
    // The head must NAME the declaration itself: a `let k = f` alias can be
    // reassigned in its scope (`k = g`), and calleeDeclId follows the alias's
    // first value, so a call through one keeps the generic dispatch (Codex
    // review, finding 1).
    let directDecl =
        match tFunc.Kind, calleeDeclId env tFunc with
        | TExprVar (_, hv, _), Some fid when hv = fid -> Some fid
        | _ -> None
    match directDecl with
    | None -> None
    | Some fid ->
    match env.Shared.SharingDeclSources.TryGetValue fid with
    | false, _ -> None
    | true, (decl, _, rel, ineligible) ->
    if rel |> List.exists (fun p -> p >= tArgs.Length) then None else
    // The arguments' own identities (a dense ascription's fresh-operand rule
    // is for the operands it re-checks, not for telling this call's sharing).
    let idEnv = if env.DenseAscription then { env with DenseAscription = false } else env
    let idOf (p: int) = operandIdentityOpt idEnv (List.item p tArgs)
    // Classes in first-occurrence order over the relevant positions.
    let reps = ResizeArray<ArrayIdentity>()
    let cls =
        rel |> List.map (fun p ->
            match idOf p with
            | Some id ->
                (match reps |> Seq.tryFindIndex (fun r -> sameIdentity r id) with
                 | Some c -> (p, c)
                 | None -> reps.Add id; (p, reps.Count - 1))
            // Its own class: a placeholder equal to no other (compared only
            // within this call; no id is minted, so the emission's numbering
            // is untouched).
            | None -> reps.Add (AIDLiteral (-1 - p)); (p, reps.Count - 1))
        |> Map.ofList
    let shared = (cls |> Map.toList |> List.map snd |> List.distinct |> List.length) < rel.Length
    let names = rel |> List.map (fun p -> (List.item p decl.Params).Name) |> String.concat ", "
    let text = $"partition {sharingPartitionText rel cls} of ({names})"
    if not shared then None
    elif env.DenseAscription then
        sharingRecord decl (Blade.Effects.Declined "a dense ascription fixes the layout and the elaboration at this boundary (plan 2.3)")
            [ text; "the generic declaration elaborates every parameter as a distinct array" ]
        None
    else
    match ineligible with
    | Some why ->
        sharingRecord decl (Blade.Effects.Declined why) [ text; "the generic declaration elaborates every parameter as a distinct array" ]
        None
    | None ->
        // An instance that does not check under the shared identities (a
        // refusal only the shared elaboration meets -- a returned wreath, a
        // deduction the body cannot honour) keeps the generic declaration:
        // the all-distinct elaboration is always available.
        match sharingVariantHook.Value env fid cls with
        | Ok head -> Some (Ok head)
        | Error e ->
            sharingRecord decl (Blade.Effects.Declined ("the instance does not check under the shared identities: " + formatTypeError e))
                [ text; "the generic declaration elaborates every parameter as a distinct array" ]
            None

// ---------------------------------------------------------------------------
// ARRAY INSTANCES of arrow parameters (TypeEnv.ArrowVariant)
//
// arrowObligationClash judges a call against the GENERIC declaration, whose
// application of an arrow parameter is a call. When the call hands that
// parameter an ARRAY, the call is re-targeted at an ARRAY INSTANCE: the same
// declaration checked again with the parameter typed as that array, so the
// application is an ordinary subscript in it -- typed as one (pinSubscriptParams
// pins an index parameter to the array's index type), guarded as one by zonk
// (an unproven position into a named axis, a literal past an unknown extent:
// BL8006), judged as one by the post-zonk sweeps, lowered as one. Nothing is
// rewritten after zonk. A function, or a still-open argument, keeps the generic
// declaration.
// ---------------------------------------------------------------------------

/// The checker of array instances (TypeCheckInfer.checkArrowVariant): given the
/// callee binder and the parameter types a call fixes, the head naming the
/// instance. A forward reference -- an instance is a declaration re-checked,
/// which the checker's rec-chain owns -- installed by TypeCheck.checkModule
/// before any declaration is checked.
let internal arrowVariantHook : (TypeEnv -> IRId -> Map<int, IRType> -> TypeResult<TypedExpr>) ref =
    ref (fun _ _ _ -> Error (InternalErr "internal: the arrow-instance checker is not installed (TypeCheck.checkModule installs it)"))

/// R3: the typed `Int64(a)` of an array of integer EnumIdx values (each
/// cell's key; TypeCheckInfer.enumKeyArgTyped), for the call judgment's
/// observation of such an array at a generic parameter. A forward reference
/// installed by TypeCheck.checkModule, like arrowVariantHook.
let internal enumKeyArgHook : (TypeEnv -> TypedExpr -> TypeResult<TypedExpr>) ref =
    ref (fun _ _ -> Error (InternalErr "internal: the EnumIdx key observer is not installed (TypeCheck.checkModule installs it)"))

/// An array argument's type as an ARRAY INSTANCE's parameter type: the
/// argument's own type -- its element, index names and extents, so a literal
/// subscript is judged at compile time against a known extent exactly as in
/// the IR specialization it replaces -- except that an UNKNOWN axis (an
/// abstract annotation's, mkAbstractAxisExtent) is a fresh unknown of the
/// instance's own: the caller's axis identity names the CALLER's axis, and
/// one instance serves every caller. `identity` mints the fresh identities.
let rec internal arrowInstanceParamType (identity: unit -> int) (t: IRType) : IRType =
    match t with
    | IRTUnitAnnotated (inner, u) -> IRTUnitAnnotated (arrowInstanceParamType identity inner, u)
    | ArrayElem at ->
        let ixs =
            at.IndexTypes |> List.map (fun ix ->
                if isAbstractAxisExtent ix.Extent then { ix with Extent = mkAbstractAxisExtent (identity ()) }
                else ix)
        mkArrayLike { at with IndexTypes = ixs }
    | t -> t

/// The key an array instance is cached under (SharedTables.ArrowVariants): the
/// origin binder and each fixed parameter's type, with every unknown axis and
/// every generic variable of the caller's spelled alike -- the instance is
/// generic in them (checkArrowVariant re-mints them as its own).
let internal arrowInstanceKey (subst: Subst) (origin: IRId) (fixedTys: Map<int, IRType>) : string =
    let norm (t: IRType) =
        let t = subst.Resolve t
        let mapping =
            freeInferVars subst t |> Set.toList
            |> List.choose (fun v -> if subst.IsPolymorphicId v then Some (v, IRTInfer -1) else None)
            |> Map.ofList
        // An unnamed axis's own identity names the ARGUMENT's axis, not a
        // shape: two arrays of one shape share an instance.
        let rec anonAxes (t: IRType) =
            match t with
            | IRTUnitAnnotated (inner, u) -> IRTUnitAnnotated (anonAxes inner, u)
            | ArrayElem at ->
                mkArrayLike { at with
                                IndexTypes = at.IndexTypes |> List.map (fun ix -> if ix.Tag.IsNone then { ix with Id = 0 } else ix) }
            | t -> t
        substInferVars mapping t |> arrowInstanceParamType (fun () -> 0) |> anonAxes
    let parts = fixedTys |> Map.toList |> List.map (fun (i, t) -> $"{i}={Blade.StableKey.text (norm t)}")
    $"""{origin}|{String.concat ";" parts}"""

/// A slot of a user-NAMED plain index type: the slots whose computed
/// subscripts zonk guards (formalism 3.10).
let internal namedPlainAxis (ix: IRIndexType) =
    match ix.Tag with
    | Some t -> not (t.StartsWith "__") && ix.IxKind = IxKPlain && ix.Symmetry = SymNone && ix.Rank <= 1
    | None -> false

/// The axes of a kernel's row parameter beside those of the operand's rows it is
/// handed (the operand's innermost ones); empty when it is handed no rows.
let internal rowAxes (subst: Subst) (param: IRType) (operand: IRType) : IRIndexType list * IRIndexType list =
    let rec arrayOf (t: IRType) =
        match IR.stripUnits (subst.Resolve t) with
        | IRTComputation inner -> arrayOf inner
        | ArrayElem at -> at.IndexTypes
        | _ -> []
    let mine, its = arrayOf param, arrayOf operand
    if mine.IsEmpty || mine.Length > its.Length then [], []
    else mine, List.skip (its.Length - mine.Length) its

/// The ARRAY PARAMETERS of a declaration whose UNNAMED axes its body reads at
/// a COMPUTED position (SharedTables.FuncAxisSubscriptParams), recorded once the
/// body is typed. Inside the generic body such a read is into an anonymous
/// axis -- `function g(m: T^1, k: Int64) = m(k)` -- which nothing guards;
/// the IR specializations that later give the axis a caller's NAME do not
/// place guards. So a call handing that parameter an array with a named axis
/// is the call of an ARRAY INSTANCE (arrowArrayArgs), the declaration checked
/// again with the parameter typed as that array: the read is then a subscript
/// into the named axis, proven or guarded (BL8006) like any other. A
/// parameter is recorded when
///   * the body subscripts it (or a partial read of it) at an unnamed plain
///     slot with anything but a literal or a wildcard -- a literal is already
///     checked against the array's own extent at run time (formalism 3.10
///     rule 3), and a proven position stays proven in the instance, where
///     zonk places no guard on it;
///   * the body hands it (or a partial read of it) to a parameter of another
///     declaration that is recorded so -- the instance of THIS declaration
///     then makes that call with a named array, which makes the callee's
///     instance in turn.
/// Positions the body applies as ARROWS are FuncArrowObligations' business.
let internal noteAxisSubscriptParams (env: TypeEnv) (funcVarId: IRId) (parms: TypedParam list) (body: TypedExpr) : unit =
    let byVar = parms |> List.map (fun p -> (p.VarId, p.Index)) |> Map.ofList
    let rec rootParam (e: TypedExpr) =
        match e.Kind with
        | TExprVar (_, vid, _) -> Map.tryFind vid byVar
        | TExprIndex (a, _, _) -> rootParam a
        | _ -> None
    let found = System.Collections.Generic.HashSet<int>()
    // The parameters read by a subscript of any kind (FuncAxisLabelParams), told by
    // the axis read: a row, a view and a map's result keep the parameter's own.
    let labelled = System.Collections.Generic.HashSet<int>()
    let unnamedPlain (ix: IRIndexType) = ix.Tag.IsNone && ix.IxKind = IxKPlain && ix.Symmetry = SymNone
    let rec axesOf (t: IRType) =
        match IR.stripUnits (env.Shared.Subst.Resolve t) with
        | ArrayElem at -> at.IndexTypes |> List.filter unnamedPlain
        // (a pack's elements share its element type: labelReadClash)
        | IRTPoly (element, _) -> axesOf element
        | _ -> []
    let paramAxes = parms |> List.collect (fun p -> axesOf p.Type |> List.map (fun ix -> (ix, p.Index)))
    // A kernel's row parameter has axes of its own (`method_for(x) <@> lambda(r: T^1)
    // -> r(k)`): each stands for the operand's it is handed.
    let handed = System.Collections.Generic.Dictionary<IRId, IRIndexType>()
    let rec noteFeeds (e: TypedExpr) =
        (match e.Kind with
         | TExprApply info ->
             Blade.Zonk.operandFeeds info |> Option.iter (List.iter (fun (a, ps, tags) ->
                 match ps, tags with
                 | [ p ], None -> List.iter2 (fun (mine: IRIndexType) its -> if mine.Id <> its.Id then handed[mine.Id] <- its) <|| rowAxes env.Shared.Subst p.Type a.Type
                 | _ -> ()))
         | _ -> ())
        typedExprChildren e |> List.iter noteFeeds
    noteFeeds body
    let noteAxis (ix: IRIndexType) =
        // (one axis: the same record, or the same unknown extent)
        let sameAxis (ix: IRIndexType) (axis: IRIndexType) =
            ix.Id = axis.Id || (ix.Extent = axis.Extent && not ix.Extent.IsIRLit)
        let rec note (fuel: int) (ix: IRIndexType) =
            for (axis, i) in paramAxes do
                if unnamedPlain ix && sameAxis ix axis then labelled.Add i |> ignore
            match handed.TryGetValue ix.Id with
            | true, its when fuel > 0 -> note (fuel - 1) its
            | _ -> ()
        note 16 ix
    let isLiteral (a: TypedExpr) =
        match a.Kind with
        | TExprLit (Blade.Ast.LitInt _) -> true
        | TNegIntLit _ -> true
        | _ -> false
    let rec walk (e: TypedExpr) =
        (match e.Kind with
         | TExprIndex (arr, idxs, _) | TExprApp (arr, idxs) ->
             (match env.Shared.Subst.Resolve arr.Type with
              | ArrayElem at when not (idxs |> List.exists _.Kind.IsTExprTuple) ->
                  subscriptSlotPairs env at idxs |> List.iter (fun (a, ix) -> if not a.Kind.IsTExprWildcard then noteAxis ix)
              | _ -> ())
         | _ -> ())
        (match e.Kind with
         | TExprIndex (arr, idxs, _) ->
             (match rootParam arr, env.Shared.Subst.Resolve arr.Type with
              | Some i, ArrayElem at when not (idxs |> List.exists _.Kind.IsTExprTuple) ->
                  let computedIntoUnnamed =
                      subscriptSlotPairs env at idxs
                      |> List.exists (fun (a, ix) ->
                          ix.Tag.IsNone && ix.IxKind = IxKPlain && ix.Symmetry = SymNone
                          && not (isLiteral a) && not a.Kind.IsTExprWildcard)
                  if computedIntoUnnamed then found.Add i |> ignore
              | _ -> ())
         | TExprApp (f, args) ->
             (match calleeDeclId env f with
              | Some fid ->
                  (match env.Shared.FuncAxisSubscriptParams.TryGetValue fid with
                   | true, ps ->
                       args |> List.iteri (fun j a ->
                           if ps.Contains j then
                               match rootParam a with
                               | Some i -> found.Add i |> ignore
                               | None -> ())
                   | _ -> ())
                  (match env.Shared.FuncAxisLabelParams.TryGetValue fid with
                   | true, ps ->
                       args |> List.iteri (fun j a ->
                           if ps.Contains j then
                               rootParam a |> Option.iter (labelled.Add >> ignore)
                               axesOf a.Type |> List.iter noteAxis)
                   | _ -> ())
              | None -> ())
         | _ -> ())
        typedExprChildren e |> List.iter walk
    walk body
    // Only a parameter that is an ARRAY with an unnamed plain axis can meet a
    // named one at a call -- or a `T^k` caret the body never shaped itself
    // (it only forwards it), still its arity-k variable.
    let recorded =
        found |> Seq.filter (fun i ->
            match parms |> List.tryFind (fun p -> p.Index = i) with
            | Some p ->
                (match IR.stripUnits (env.Shared.Subst.Resolve p.Type) with
                 | ArrayElem at ->
                     at.IndexTypes |> List.exists (fun ix ->
                         ix.Tag.IsNone && ix.IxKind = IxKPlain && ix.Symmetry = SymNone)
                 | IRTInfer vid -> env.Shared.Subst.GetArityConstraint vid |> Option.exists (fun k -> k >= 1)
                 | _ -> false)
            | None -> false)
        |> Set.ofSeq
    env.Shared.FuncAxisSubscriptParams.Remove funcVarId |> ignore
    if not recorded.IsEmpty then
        env.Shared.FuncAxisSubscriptParams[funcVarId] <- recorded
    env.Shared.FuncAxisLabelParams.Remove funcVarId |> ignore
    if labelled.Count > 0 then
        env.Shared.FuncAxisLabelParams[funcVarId] <- Set.ofSeq labelled

/// Is a parameter's written type one cell (`T^0`)? An array is refused there.
let private writtenCell (t: TypeExpr option) =
    match t with
    | Some (TyVar (_, Some 0)) -> true
    | Some (TyAbstractArray (_, r, _)) -> (match r.Kind with ExprKind.ExprLit (LitInt 0L) -> true | _ -> false)
    | _ -> false

/// The letter of a bare type variable's spelling (`T`, `T<u>`), which takes a value of any rank.
let internal bareLetterOf (t: TypeExpr) : string option =
    match t with
    | TyVar (n, None) | TyNamed (n, _) -> Some n
    | _ -> None

/// The bare letters under which an instance fixes parameters at two ranks, each with the
/// element the array among them has (their one element type).
let internal lettersOfTwoRanks (decl: FunctionDecl) (fixedTys: Map<int, IRType>) : Map<string, IRType> =
    fixedTys |> Map.toList
    |> List.choose (fun (i, t) ->
        List.tryItem i decl.Params |> Option.bind _.Type |> Option.bind bareLetterOf |> Option.map (fun l -> (l, IR.stripUnits t)))
    |> List.groupBy fst
    |> List.choose (fun (letter, fixedHere) ->
        let rank (t: IRType) = match t with ArrayElem at -> at.IndexTypes.Length | _ -> 0
        let types = List.map snd fixedHere
        if (types |> List.map rank |> List.distinct).Length < 2 then None
        else types |> List.tryPick (fun t -> match t with ArrayElem at -> Some (letter, IR.stripUnits at.ElemType) | _ -> None))
    |> Map.ofList

/// The clause of an instance: a `comm` / `anticomm` group whose parameters the instance
/// fixes at different ranks claims nothing of it -- their exchange is another call's
/// instance --, so only the parameters of one rank stay together. The declaration's own
/// check judged the claim as written.
let internal instanceClause (decl: FunctionDecl) (fixedTys: Map<int, IRType>) : WhereClause option =
    let rankOf (name: string) =
        decl.Params |> List.tryFindIndex (fun p -> p.Name = name)
        |> Option.bind (fun i -> Map.tryFind i fixedTys)
        |> Option.map (fun t -> match IR.stripUnits t with ArrayElem at -> at.IndexTypes.Length | _ -> 0)
    let ofOneRank (groups: string list list) =
        groups |> List.collect (fun g ->
            if (g |> List.choose rankOf |> List.distinct).Length < 2 then [ g ]
            else g |> List.groupBy rankOf |> List.map snd |> List.filter (fun part -> part.Length > 1))
    decl.WhereClause |> Option.map (fun w ->
        { w with Commutativity = ofOneRank w.Commutativity; Antisymmetry = ofOneRank w.Antisymmetry })

/// Record a finished declaration's FuncMixedRankParams (G1119). The generic body
/// gives an operator over two open values ONE of their types, and a comparison of
/// them a Bool; inside a lambda nothing re-types it at a call (instantiatedReturn
/// re-types only what the declaration returns). So a parameter is recorded where
///   * a lambda computes `v op p` or `p op v` with p a parameter of a bare variable's
///     type, and the result has not p's type; or calls a generic function with p and
///     another open value;
///   * a lambda computes `v op p` with p of a written rank (`T^1`) and v open: p is an
///     array at every call;
///   * an operator outside a lambda meets p with an array of written rank k: right at
///     rank k (the elementwise reading) and for a scalar;
///   * a map hands its kernel the whole of an array of written rank;
///   * the body hands p to a recorded parameter of another declaration.
/// Two bare parameters that an operator or a generic call outside a lambda joins are
/// recorded as a pair (FuncMixedRankPairs): right where the two have one rank.
let internal noteMixedRankParams (env: TypeEnv) (funcVarId: IRId) (written: TypeExpr option list) (parms: (int * IRType) list) (body: TypedExpr) : unit =
    let subst = env.Shared.Subst
    env.Shared.FuncMixedRankParams.Remove funcVarId |> ignore
    env.Shared.FuncMixedRankPairs.Remove funcVarId |> ignore
    let resolved (t: IRType) =
        match IR.stripUnits (subst.Resolve t) with
        | IRTComputation inner -> IR.stripUnits (subst.Resolve inner)
        | t -> t
    // An open value of no known rank, or an array (its rank).
    let openVar (t: IRType) =
        match resolved t with
        | IRTInfer v when (subst.GetArityConstraint v |> Option.forall (fun k -> k < 1))
                          && (subst.GetRankLowerBound v |> Option.forall (fun k -> k < 1))
                          && (subst.GetLiteralDefault v).IsNone -> Some v
        | _ -> None
    let rankOf (t: IRType) =
        match resolved t with
        | ArrayElem at -> Some at.IndexTypes.Length
        | IRTInfer v ->
            subst.GetArityConstraint v |> Option.orElse (subst.GetRankLowerBound v) |> Option.filter (fun k -> k >= 1)
        | _ -> None
    let parms = List.zip written parms |> List.filter (fst >> writtenCell >> not) |> List.map snd
    let bare = parms |> List.choose (fun (i, t) -> openVar t |> Option.map (fun v -> (v, i)))
    let bareAt (v: int) = bare |> List.filter (fst >> (=) v) |> List.map snd
    let arrays = parms |> List.filter (fun (_, t) -> (rankOf t).IsSome && not (Set.isEmpty (freeInferVars subst t)))
    if not (bare.IsEmpty && arrays.IsEmpty) then
        let found = System.Collections.Generic.Dictionary<int, int>()
        // (Two readings that need different ranks leave the scalar.)
        let note (rank: int) (i: int) =
            match found.TryGetValue i with
            | true, k when k <> rank -> found[i] <- 0
            | _ -> found[i] <- rank
        let arraysOf (t: IRType) =
            let vars = freeInferVars subst (subst.Resolve t)
            arrays |> List.choose (fun (i, p) ->
                if Set.isEmpty (Set.intersect vars (freeInferVars subst p)) then None else Some i)
        let joined = System.Collections.Generic.HashSet<int * int>()
        let join (a: int) (b: int) =
            if a <> b then
                for i in bareAt a do
                    for j in bareAt b do joined.Add ((min i j, max i j)) |> ignore
        let meets (inLambda: bool) (result: IRType) (l: IRType) (r: IRType) =
            if inLambda then
                // The operator's result follows the operand whose variable it has.
                let follows (v: int) =
                    match resolved result with
                    | IRTInfer u -> u = v || (openVar l).IsNone || (openVar r).IsNone
                    | _ -> false
                for side in [ l; r ] do
                    openVar side |> Option.iter (fun v -> if not (follows v) then bareAt v |> List.iter (note 0))
                match openVar l, openVar r with
                | Some a, None when (rankOf r).IsSome ->
                    bareAt a |> List.iter (note 0)
                    arraysOf r |> List.iter (note 0)
                | None, Some b when (rankOf l).IsSome ->
                    bareAt b |> List.iter (note 0)
                    if resolved result <> resolved l then arraysOf l |> List.iter (note 0)
                | _ -> ()
            else
                match openVar l, openVar r with
                | Some a, Some b -> join a b
                | Some a, None -> rankOf r |> Option.iter (fun k -> bareAt a |> List.iter (note k))
                | None, Some b -> rankOf l |> Option.iter (fun k -> bareAt b |> List.iter (note k))
                | _ -> ()
        let rec walk (inLambda: bool) (e: TypedExpr) =
            StackGuard.check "type checking" e.Span
            (match e.Kind with
             | TExprBinOp (Elementwise, _, l, r) -> meets inLambda e.Type l.Type r.Type
             // A kernel parameter of its operand's whole rank iterates nothing: a demand of
             // the body (`reduce(a * y, (+))`) gave it a rank y's is as good a reason for.
             | TExprApply info ->
                 Blade.Zonk.operandFeeds info |> Option.iter (List.iter (fun (a, ps, tags) ->
                     match ps, tags with
                     | [ p ], None when (rankOf p.Type).IsSome && rankOf p.Type = rankOf a.Type -> arraysOf a.Type |> List.iter (note 0)
                     | _ -> ()))
             | TExprFma (a, b, c) ->
                 meets inLambda e.Type a.Type b.Type
                 meets inLambda e.Type a.Type c.Type
             | TExprApp (f, args) ->
                 (match calleeDeclId env f with
                  | Some fid when fid <> funcVarId ->
                      (match env.Shared.FuncMixedRankParams.TryGetValue fid with
                       | true, recorded ->
                           for KeyValue (j, rank) in recorded do
                               match List.tryItem j args with
                               | Some a ->
                                   (match openVar a.Type, rankOf a.Type with
                                    | Some v, _ -> bareAt v |> List.iter (note rank)
                                    | None, Some k when k <> rank -> arraysOf a.Type |> List.iter (note 0)
                                    | _ -> ())
                               | None -> ()
                       | _ -> ())
                      // Two parameters of the callee that are one variable, or a recorded pair,
                      // handed values that may have two ranks.
                      let calleeTys = match IR.stripUnits (subst.Resolve f.Type) with FuncElem (ps, _) -> ps | _ -> []
                      let calleePairs = match env.Shared.FuncMixedRankPairs.TryGetValue fid with | true, ps -> ps | _ -> []
                      let n = min calleeTys.Length args.Length
                      for i in 0 .. n - 1 do
                          for j in i + 1 .. n - 1 do
                              let onePlace =
                                  (match openVar calleeTys[i], openVar calleeTys[j] with
                                   | Some a, Some b -> a = b || List.contains (i, j) calleePairs
                                   | _ -> false)
                              if onePlace then
                                  let one (a: TypedExpr) (b: TypedExpr) =
                                      match openVar a.Type, rankOf b.Type with
                                      | Some v, Some _ ->
                                          bareAt v |> List.iter (note 0)
                                          arraysOf b.Type |> List.iter (note 0)
                                      | Some v, None ->
                                          (match openVar b.Type with
                                           | None -> bareAt v |> List.iter (note 0)
                                           | Some w when inLambda && w <> v -> bareAt v |> List.iter (note 0)
                                           | Some w -> join v w)
                                      | _ -> ()
                                  one args[i] args[j]
                                  one args[j] args[i]
                      // A generic call's result is typed at the open arguments too.
                      if (openVar e.Type).IsSome then
                          let vars = args |> List.choose (fun a -> openVar a.Type) |> List.distinct
                          if vars.Length > 1 then
                              if inLambda then vars |> List.collect bareAt |> List.iter (note 0)
                              else List.allPairs vars vars |> List.iter (fun (a, b) -> join a b)
                  | _ -> ())
             | _ -> ())
            let inside = inLambda || e.Kind.IsTExprLambda
            for c in typedExprChildren e do walk inside c
        walk false body
        if found.Count > 0 then
            env.Shared.FuncMixedRankParams[funcVarId] <- found |> Seq.map (|KeyValue|) |> Map.ofSeq
        if joined.Count > 0 then env.Shared.FuncMixedRankPairs[funcVarId] <- List.ofSeq joined

/// The positions of `fid` a TUPLE argument decides: its width-only `Tuple<N>`
/// parameters (with N), and those its body hands to such a parameter
/// (SharedTables.FuncTupleInstanceParams, None).
let private tupleDecidedParams (env: TypeEnv) (fid: IRId) : (int * int option) list =
    match env.Shared.ArrowDeclSources.TryGetValue fid with
    | true, (srcDecl, _, _, _) ->
        let handed = match env.Shared.FuncTupleInstanceParams.TryGetValue fid with | true, s -> s | _ -> Set.empty
        srcDecl.Params |> List.indexed |> List.choose (fun (i, p) ->
            match p.Type with
            | Some (Blade.Ast.TyTupleWidth n) -> Some (i, Some n)
            | _ when handed.Contains i -> Some (i, None)
            | _ -> None)
    | _ -> []

/// The type of the argument at such a position, when it decides the call's
/// instance. A literal component takes its default width: a width-only slot
/// fixes no width (formalism 2.4), and the instance is keyed and checked at the
/// tuple's decided type -- an open literal variable would be shared by every
/// call that hits the instance. (An argument handed ON decides one whatever it
/// is, a number beside a tuple among them; an open one decides none.)
let private tupleDecidedArg (env: TypeEnv) (tArgs: TypedExpr list) (i: int, width: int option) : (int * IRType) option =
    let subst = env.Shared.Subst
    if i >= tArgs.Length then None
    else
        let t = subst.Resolve (List.item i tArgs).Type
        let decides =
            match IR.stripUnits t, width with
            | IRTTuple cs, Some n -> cs.Length = n
            | _, Some _ -> false
            | IRTInfer v, None -> (subst.GetLiteralDefault v).IsSome
            | (FuncElem _ | IRTPoly _), None -> false
            | _, None -> true
        if not decides then None
        else
            for v in freeInferVars subst t do
                if not (subst.IsPolymorphicId v) then
                    match subst.GetLiteralDefault v with
                    | Some et -> unify subst (IRTInfer v) (IRTScalar et) |> ignore
                    | None -> ()
            Some (i, subst.Resolve t)

/// Record a finished declaration's FuncTupleInstanceParams: the parameters
/// (`parms`: position, type) whose type variables occur in an argument its body
/// hands to a position a tuple decides.
let internal noteTupleInstanceParams (env: TypeEnv) (funcVarId: IRId) (parms: (int * IRType) list) (body: TypedExpr) : unit =
    env.Shared.FuncTupleInstanceParams.Remove funcVarId |> ignore
    // (no width-only parameter in the program so far: nothing to find)
    if env.Shared.TupleWidthSlotVars.Count > 0 then
        let handed = System.Collections.Generic.HashSet<int>()
        let rec walk (e: TypedExpr) =
            (match e.Kind with
             | TExprApp (f, args) ->
                 (match calleeDeclId env f with
                  | Some fid when fid <> funcVarId ->
                      for (i, _) in tupleDecidedParams env fid do
                          if i < args.Length then
                              handed.UnionWith (freeInferVars env.Shared.Subst (env.Shared.Subst.Resolve (List.item i args).Type)
                                                |> Set.filter env.Shared.Subst.IsPolymorphicId)
                  | _ -> ())
             | _ -> ())
            typedExprChildren e |> List.iter walk
        walk body
        let recorded =
            parms |> List.choose (fun (i, t) ->
                if freeInferVars env.Shared.Subst (env.Shared.Subst.Resolve t) |> Set.exists handed.Contains then Some i else None)
        if not recorded.IsEmpty then env.Shared.FuncTupleInstanceParams[funcVarId] <- Set.ofList recorded

/// The ARRAY INSTANCE a call needs: the callee's arrow parameters
/// (SharedTables.FuncArrowObligations) this call hands an ARRAY, each with its
/// argument's type. None when there is none, or -- with `settled` -- when such
/// an argument still holds a variable that is neither the caller's generic one
/// nor an open literal's: what binds it later decides the instance, and the
/// module-end pass (TypeCheck.checkModule) re-targets the call then.
let internal arrowArrayArgs (env: TypeEnv) (tFunc: TypedExpr) (tArgs: TypedExpr list) (settled: bool)
                            : (IRId * Map<int, IRType>) option =
    match calleeDeclId env tFunc with
    | None -> None
    | Some fid when not (env.Shared.ArrowDeclSources.ContainsKey fid) -> None
    | Some fid ->
    let obs = match env.Shared.FuncArrowObligations.TryGetValue fid with | true, obs -> obs | _ -> []
    let axisParams = match env.Shared.FuncAxisSubscriptParams.TryGetValue fid with | true, s -> s | _ -> Set.empty
    // A parameter a tuple decides (tupleDecidedParams): every tuple handed to it
    // makes the call that of the instance at the tuple's own type, so its
    // components are known where the body reads them.
    let tupleParams = tupleDecidedParams env fid
    let labelParams = match env.Shared.FuncAxisLabelParams.TryGetValue fid with | true, s -> s | _ -> Set.empty
    if obs.IsEmpty && axisParams.IsEmpty && labelParams.IsEmpty && tupleParams.IsEmpty then None
    else
        let subst = env.Shared.Subst
        let rootOf (t: IRType) =
            match subst.Resolve t with
            | IRTInfer r -> Some r
            | _ -> None
        let paramTys =
            match IR.stripUnits (subst.Resolve tFunc.Type) with
            | FuncElem (ps, _) -> ps
            | _ -> []
        let positions =
            obs
            |> List.choose (fun ob ->
                let h = rootOf (IRTInfer ob.Head)
                paramTys |> List.tryFindIndex (fun p -> h.IsSome && rootOf p = h))
            |> List.distinct
            |> List.filter (fun i -> i < tArgs.Length)
        let arrowArrays =
            positions |> List.choose (fun i ->
                let t = subst.Resolve (List.item i tArgs).Type
                match IR.stripUnits t with
                | ArrayElem _ -> Some (i, t)
                | _ -> None)
        // An array parameter whose unnamed axis the body subscripts at a
        // computed position (FuncAxisSubscriptParams), handed an array with a
        // NAMED axis: only such an argument needs the instance -- an
        // anonymous one keeps the generic declaration, whose read is checked
        // against the array's own extent. (An argument the body subscripts BY is
        // subscriptInstanceOf's.)
        // One whose unnamed axis is read by any subscript (FuncAxisLabelParams)
        // needs it for an axis of labels: every subscript there is one.
        let axisArrays =
            Set.union axisParams labelParams |> Set.toList
            |> List.filter (fun i -> i < tArgs.Length && not (List.contains i positions))
            |> List.choose (fun i ->
                let t = subst.Resolve (List.item i tArgs).Type
                let needs (ix: IRIndexType) = namedPlainAxis ix && (axisParams.Contains i || slotIsEnumIdx env ix)
                match IR.stripUnits t with
                | ArrayElem at when at.IndexTypes |> List.exists needs -> Some (i, t)
                | _ -> None)
        let tupleArgs =
            tupleParams
            |> List.filter (fun (i, _) -> not (List.contains i positions))
            |> List.choose (tupleDecidedArg env tArgs)
        let arrays = arrowArrays @ axisArrays @ tupleArgs
        let unsettled =
            settled
            && arrays |> List.exists (fun (_, t) ->
                freeInferVars subst t
                |> Set.exists (fun v -> not (subst.IsPolymorphicId v) && (subst.GetLiteralDefault v).IsNone))
        // The callee may already BE the instance this call needs: an instance
        // registers as a declaration source too, and its body still reads an
        // axis the argument leaves unnamed -- `z(0, j)` into the anonymous
        // column of an array whose ROW is named -- so it records the same
        // parameter again. Re-targeting it fetched itself from the cache, and
        // the dispatch re-targeted that head forever (a stack overflow after
        // minutes). The instance's own key is the cache-hit condition.
        let alreadyThisInstance =
            match env.Shared.ArrowDeclSources.TryGetValue fid with
            | true, (_, _, baseFixed, origin) when not (Map.isEmpty baseFixed) ->
                let wanted =
                    arrays |> List.fold (fun acc (i, t) ->
                        Map.add i (arrowInstanceParamType (fun () -> 0) (subst.Resolve t)) acc) baseFixed
                arrowInstanceKey subst origin wanted = arrowInstanceKey subst origin baseFixed
            | _ -> false
        if arrays.IsEmpty || unsettled || alreadyThisInstance then None
        else Some (fid, Map.ofList arrays)

/// THE INSTANCE OF A CALL WHOSE ARGUMENT SUBSCRIPTS (GOSubscript; gaps G785,
/// G788). `function at(x: T^1, i: S) = x(i)` is judged once, where `i` is open and
/// the read is checked as an integer's. Two kinds of argument settle more than
/// that, so the call is that of the declaration checked again with the parameter
/// typed as the argument: a LABEL of a String EnumIdx axis the read reaches, which
/// is looked up; and a value of an index type, which proves the read of its own axis
/// and is refused at another one, as the written read is (`true` in the answer:
/// an instance that fails for another reason is not needed, and the generic body
/// keeps its check). The axes a read reaches are those the body names and those of
/// the arrays the call passes where the body reads an unnamed axis.
let internal subscriptInstanceOf (env: TypeEnv) (tFunc: TypedExpr) (tArgs: TypedExpr list) (settled: bool)
                                 : (IRId * Map<int, IRType> * bool) option =
    let subst = env.Shared.Subst
    let rootOf (t: IRType) =
        match IR.stripUnits (subst.Resolve t) with
        | IRTInfer r -> Some r
        | _ -> None
    match calleeDeclId env tFunc with
    | Some fid when env.Shared.ArrowDeclSources.ContainsKey fid ->
        let subscripts =
            match env.Shared.FuncGenericObligations.TryGetValue fid with
            | true, obs -> obs |> List.choose (function GOSubscript (v, axis) -> rootOf (IRTInfer v) |> Option.map (fun r -> (r, axis)) | _ -> None)
            | _ -> []
        if subscripts.IsEmpty then None else
        let paramTys = match IR.stripUnits (subst.Resolve tFunc.Type) with FuncElem (ps, _) -> ps | _ -> []
        if paramTys.Length <> tArgs.Length then None else
        let passedAxes =
            match env.Shared.FuncAxisSubscriptParams.TryGetValue fid, env.Shared.ArrowDeclSources.TryGetValue fid with
            | (hasAxes, axisParams), (_, (_, _, fixedTys, _)) ->
                tArgs |> List.indexed |> List.collect (fun (i, a) ->
                    if not ((hasAxes && axisParams.Contains i) || fixedTys.ContainsKey i) then [] else
                    match IR.stripUnits (subst.Resolve a.Type) with
                    | ArrayElem at -> at.IndexTypes |> List.collect coordinateTags |> List.choose id
                    | _ -> [])
        let reached (v: int) =
            passedAxes @ (subscripts |> List.choose (fun (r, axis) -> if r = v then axis else None))
            |> List.filter (fun axis -> not (axis.StartsWith "__"))
        let isText (axis: string) = (textEnumLabelsOfTag env axis).IsSome
        let settles (p: IRType) (a: IRType) : bool option =
            let label (v: int) (cell: IRType) =
                match IR.stripUnits (subst.Resolve cell) with
                | IRTScalar ETString | IRTIdxTagged (IRTScalar ETString, _) -> List.exists isText (reached v)
                | _ -> false
            let subscriptVar t = rootOf t |> Option.filter (fun r -> subscripts |> List.exists (fun (v, _) -> v = r))
            match IR.stripUnits (subst.Resolve p), IR.stripUnits (subst.Resolve a) with
            | ArrayElem pa, ArrayElem aa ->
                subscriptVar pa.ElemType |> Option.bind (fun v ->
                    if label v aa.ElemType then Some false else
                    // (cells prove nothing, so those of the axis itself need no instance)
                    match IR.stripUnits (subst.Resolve aa.ElemType) with
                    | IRTIdxTagged (IRTScalar (ETInt32 | ETInt64), IRefNamed tag)
                        when (intEnumKeysOfTag env tag).IsNone && not (tag.StartsWith "__") ->
                        let axes = reached v
                        if axes.IsEmpty || List.contains tag axes then None else Some true
                    | _ -> None)
            | _, a ->
                subscriptVar p |> Option.bind (fun v ->
                    match a with
                    | IRTIdxTagged (IRTScalar (ETInt32 | ETInt64), IRefNamed tag) when not (tag.StartsWith "__") ->
                        if (reached v).IsEmpty then None else Some true
                    | _ -> if label v a then Some false else None)
        // An array of labels fixes the parameter's CELLS; its axes stay the
        // declaration's, for a result shaped by another parameter.
        let fixedType (p: IRType) (a: IRType) =
            match IR.stripUnits (subst.Resolve p), IR.stripUnits (subst.Resolve a) with
            | ArrayElem pa, ArrayElem aa -> mkArrayLike { pa with ElemType = subst.Resolve aa.ElemType }
            | _ -> subst.Resolve a
        let fixedHere =
            List.zip paramTys tArgs |> List.indexed |> List.choose (fun (i, (p, a)) ->
                settles p a.Type |> Option.map (fun proof -> (i, fixedType p a.Type, proof)))
        if fixedHere.IsEmpty then None
        else
            let arrays = match arrowArrayArgs env tFunc tArgs settled with Some (_, m) -> m | None -> Map.empty
            let all = fixedHere |> List.fold (fun m (i, t, _) -> Map.add i t m) arrays
            Some (fid, all, fixedHere |> List.forall (fun (_, _, proof) -> proof))
    | _ -> None

/// The call of a declaration's instance at an argument that subscripts
/// (subscriptInstanceOf), or None: `call` types it through the instance's head.
let internal subscriptInstanceCall (env: TypeEnv) (tFunc: TypedExpr) (tArgs: TypedExpr list) (settled: bool)
                                   (call: TypedExpr -> TypeResult<TypedExpr>) : TypeResult<TypedExpr> option =
    match subscriptInstanceOf env tFunc tArgs settled with
    | None -> None
    | Some (fid, fixedTys, proofOnly) ->
        match arrowVariantHook.Value env fid fixedTys |> Result.bind (fun head -> call { head with Span = tFunc.Span }) with
        | Error (IndexTagMismatchNamed _ | IndexTagMismatchAnon _ | SubscriptNotIntegral _ | EnumKeyObserved _) as refused -> Some refused
        | Error _ when proofOnly -> None
        | r -> Some r

/// The type of a halo WINDOW READ `w(o)` over a DENSE inner index: a position
/// of that index (Lowering emits it as `w + o`, and BndShrink keeps it in
/// bounds), so `Nat<I>` for a named inner `I` -- usable wherever a position of
/// `I` is, a subscript `a(w(o))` or an argument `f(w(o))` -- and a plain
/// Int64 for an anonymous one. Over a masked (CompoundIdx) inner the read is the
/// present cell's COORDINATE (IRHaloUnhash), a position of the mask's axis; None
/// where that axis has no name, and the read keeps the type it was given while open.
/// A `Chunked` alias names the halo but IS its source axis (TypeLower
/// haloSlotsOf), so the position is the source's: its user tag, or untagged.
let internal haloWindowReadType (env: TypeEnv) (tag: string) : IRType option =
    let positionOf (name: string) =
        if name = "" || name.StartsWith "__" then IRTScalar ETInt64
        elif (textEnumLabelsOfTag env name).IsSome then IRTIdxTagged (IRTScalar ETString, IRefNamed name)
        else IRTIdxTagged (IRTScalar ETInt64, IRefNamed name)
    match tag with
    | HaloWinTag (false, inner, _) ->
        match segmentationOf env inner with
        | Some (_, seg) -> Some (positionOf (defaultArg seg.Source.Tag ""))
        | None -> Some (positionOf inner)
    | HaloWinTag (true, inner, _) when inner <> "" -> Some (positionOf inner)
    | _ -> None

/// The rank a type states: an array's or a scalar's own, or the `k` of an open `T^k`.
let private writtenRankOf (env: TypeEnv) (t: IRType) : int option =
    match IR.stripUnits (env.Shared.Subst.Resolve t) with
    | IRTInfer v -> env.Shared.Subst.GetArityConstraint v
    | r -> concreteRankOf env.Shared.Subst r

/// The call shape of a function with a `Poly<T^k>` pack parameter: the
/// parameter each argument meets (so the positional checks pair a trailing
/// argument with its own parameter), or the refusal and the argument it is
/// located at (-1: the call). The shapes are the ones monomorphization reads
/// (IRMono.computePolyArity):
///   * a lone pack: every argument is an element (`f(a, b, c)`);
///   * ONE pack beside fixed parameters: as many arguments as parameters,
///     the pack slot holding a parenthesized group or a lone element
///     (`pk((a, b), k)`, `pk(a, k)`), or more, the pack's elements written
///     flat in its place (`pk(a, b, k)`: the surplus is the pack);
///   * several packs: one argument per parameter, each pack a group or a
///     lone element (with two packs, a flat list has no split).
/// A pack NAMED by a tuple-typed variable (`let t = (a, b); pk(t, k)`) is the
/// group it names (formalism 2.8; monomorphization projects its elements). A
/// pack slot holding any other tuple-typed value (a call's result) has no
/// elements monomorphization can see, and a group among flat elements is
/// both spellings at once; both are refused. Anything else reached
/// monomorphization unread and surfaced as an internal BL6001.
let internal polyCallShape (env: TypeEnv) (tFunc: TypedExpr) (paramTys: IRType list) (tArgs: TypedExpr list)
                           : Result<IRType list, int * TypeError> =
    let isPoly (t: IRType) = (env.Shared.Subst.Resolve t).IsIRTPoly
    let polyIdx = paramTys |> List.indexed |> List.filter (snd >> isPoly) |> List.map fst
    let nP = paramTys.Length
    let name = match tFunc.Kind with TExprVar (n, _, _) -> $"'{n}'" | _ -> "this function"
    let isTupleValue (a: TypedExpr) = (env.Shared.Subst.Resolve a.Type).IsIRTTuple
    // A pack slot's argument: a written group, a tuple-typed VARIABLE naming
    // one (`let p = (a, b); pk(p, k)` is `pk((a, b), k)`, formalism 2.8:
    // monomorphization projects its elements, IRMono.tupleVarPackElems), or
    // a lone (non-tuple) element. Any other tuple-typed value (a call's
    // result, a projection) has no elements monomorphization can read.
    let groupSlotError (i: int) =
        let a = List.item i tArgs
        if isTupleValue a && not a.Kind.IsTExprTuple && not a.Kind.IsTExprVar then
            Some (i, KernelPackArity $"argument {i + 1} of {name} fills a Poly pack with a tuple-typed value: a pack's elements are written at the call, as a parenthesized group in the pack's place or (for a lone pack beside fixed parameters) flat, so monomorphization can see each one. Write the group out, as in ((a, b), ...).")
        else None
    match polyIdx with
    | [] -> Ok paramTys
    | [ _ ] when nP = 1 ->
        // A lone pack takes each argument as one element, so a tuple is an
        // element, which an element type of a written rank (`Poly<T^1>`) is
        // not (gap G805: `first((y, y))` answered the tuple as a `T^1`).
        let ranked =
            match env.Shared.Subst.Resolve paramTys.Head with
            | IRTPoly (inner, _) -> writtenRankOf env inner |> Option.filter (fun k -> k > 0)
            | _ -> None
        (match ranked, tArgs |> List.tryFindIndex isTupleValue with
         | Some k, Some i ->
             Error (i, KernelPackArity $"argument {i + 1} of {name} is a tuple, {ppIRType (env.Shared.Subst.Resolve (List.item i tArgs).Type)}, and a lone Poly pack takes each argument as one element, here an array of rank {k}. Pass the elements as separate arguments: {name.Trim('\'')}(a, b), not {name.Trim('\'')}((a, b)).")
         | _ -> Ok paramTys)
    | [ p ] ->
        let fixedCount = nP - 1
        if tArgs.Length < nP then
            Error (-1, KernelPackArity $"too few arguments: {name} takes a Poly pack and {fixedCount} more parameter(s), so a call passes at least {nP} argument(s) -- the pack (its elements, or one parenthesized group) plus one per remaining parameter -- but {tArgs.Length} were supplied.")
        elif tArgs.Length = nP then
            match groupSlotError p with
            | Some err -> Error err
            | None -> Ok paramTys
        else
            let packLen = tArgs.Length - fixedCount
            let flatTuple =
                tArgs |> List.indexed |> List.skip p |> List.truncate packLen
                |> List.tryFind (fun (_, a) -> isTupleValue a)
            match flatTuple with
            | Some (i, _) ->
                Error (i, KernelPackArity $"argument {i + 1} of {name} is a tuple among the Poly pack's flat elements: the pack is written EITHER as one parenthesized group in its place or as plain elements, not both.")
            | None ->
                Ok (List.truncate p paramTys
                    @ List.replicate packLen (List.item p paramTys)
                    @ List.skip (p + 1) paramTys)
    | _ ->
        if tArgs.Length <> nP then
            Error ((if tArgs.Length > nP then nP else -1),
                   KernelPackArity $"{name} declares {polyIdx.Length} Poly packs, so each pack is written as ONE parenthesized group in its own place (as in f((a, b), (c, d))) and a call passes exactly {nP} argument(s); {tArgs.Length} were supplied.")
        else
            match polyIdx |> List.tryPick groupSlotError with
            | Some err -> Error err
            | None -> Ok paramTys

/// Each value a variadic call passes, a pack's elements one by one, beside the declared type it meets:
/// (argument position, declared type, value). `argParamTys` is polyCallShape's.
let internal polyArgPairs (env: TypeEnv) (argParamTys: IRType list) (tArgs: TypedExpr list) : (int * IRType * TypedExpr) list =
    let slots =
        match argParamTys with
        | [p] when (env.Shared.Subst.Resolve p).IsIRTPoly -> List.replicate tArgs.Length p
        | ps -> ps
    let rec elements (p: IRType) (a: TypedExpr) =
        match env.Shared.Subst.Resolve p, env.Shared.Subst.Resolve a.Type with
        | IRTPoly (_, _), IRTTuple ats ->
            ats |> List.collect (fun at -> elements p { a with Type = at })
        | IRTPoly (inner, _), IRTPoly (at, _) -> [(inner, { a with Type = at })]
        | IRTPoly (inner, _), _ -> [(inner, a)]
        | _ -> [(p, a)]
    List.zip (List.truncate tArgs.Length slots) (List.truncate slots.Length tArgs)
    |> List.mapi (fun i (p, a) -> elements p a |> List.map (fun (pt, at) -> i, pt, at))
    |> List.concat

/// The first argument of a variadic call whose rank is not the one its position writes: `second(y, m)` over
/// `args: Poly<T^1>` handed a matrix to a specialization that reads rows (BL9002). firstArgRankClash for the call shape a
/// pack makes.
let internal polyArgRankClash (env: TypeEnv) (argParamTys: IRType list) (tArgs: TypedExpr list) : (int * TypeError) option =
    polyArgPairs env argParamTys tArgs |> List.tryPick (fun (i, p, a) ->
        match writtenRankOf env p, writtenRankOf env a.Type with
        | Some pr, Some ar when pr <> ar ->
            Some (i, ArgRankMismatch (i + 1, pr, ar, ppIRType (env.Shared.Subst.Resolve p), ppIRType (env.Shared.Subst.Resolve a.Type)))
        | _ -> None)

/// A variadic call bypasses ordinary arrow instantiation, but its concrete
/// pack elements still have to satisfy the body's numeric obligations. Read
/// each element against the declared pack element without binding the generic
/// declaration: arity and shape specialization remain monomorphization's job.
let internal polyGenericObligationClash (env: TypeEnv) (tFunc: TypedExpr)
                                       (argParamTys: IRType list) (tArgs: TypedExpr list) : (int * TypeError) option =
    let pairs = polyArgPairs env argParamTys tArgs
    // Forward each element's obligations too: an open Poly caller must not
    // lose them merely because its own concrete arguments arrive later.
    for (_, p, a) in pairs do propagateGenericObligations env tFunc [p] [a]
    match calleeDeclId env tFunc with
    | None -> None
    | Some fid ->
        match env.Shared.FuncGenericObligations.TryGetValue fid with
        | false, _ -> None
        | true, obs ->
            let fname = match tFunc.Kind with TExprVar (n, _, _) -> n | _ -> "the callee"
            let rec learn p a m =
                match IR.stripUnits (env.Shared.Subst.Resolve p), IR.stripUnits (env.Shared.Subst.Resolve a) with
                | IRTInfer v, at -> Map.add v at m
                | ArrayElem pa, ArrayElem aa -> learn pa.ElemType aa.ElemType m
                | ArrayElem pa, (IRTInfer c as at)
                    when env.Shared.Subst.GetArityConstraint c = Some pa.IndexTypes.Length -> learn pa.ElemType at m
                | IRTTuple ps, IRTTuple ats when ps.Length = ats.Length -> List.fold2 (fun m p a -> learn p a m) m ps ats
                | _ -> m
            let baseMap = pairs |> List.fold (fun m (_, p, a) -> learn p a.Type m) Map.empty
            pairs |> List.tryPick (fun (i, p, a) ->
                let mapping = learn p a.Type baseMap
                let instanceOf v = Map.tryFind v mapping |> Option.bind (concreteElemOf env.Shared.Subst)
                judgeGenericObligations env fname obs instanceOf |> Option.map (fun err -> i, err))

/// AN AXIS OF LABELS READ WHERE NO INSTANCE CAN READ IT. An array over an integer
/// EnumIdx is read by labels (formalism 3.10), which a declaration does in the
/// instance typed at the array (arrowArrayArgs). A parameter PACK whose elements
/// the body subscripts (`P[0](k)`) and a `static function` have none: such a call
/// is refused, where it read a position.
let internal labelReadClash (env: TypeEnv) (tFunc: TypedExpr) (paramTys: IRType list)
                            (argParamTys: IRType list) (tArgs: TypedExpr list) : (int * TypeError) option =
    let isPack (t: IRType) = (env.Shared.Subst.Resolve t).IsIRTPoly
    match calleeDeclId env tFunc with
    | None -> None
    | Some fid ->
    match env.Shared.FuncAxisLabelParams.TryGetValue fid with
    | false, _ -> None
    | true, labelled ->
    let packs = labelled |> Set.exists (fun i -> List.tryItem i paramTys |> Option.exists isPack)
    let hasInstances = env.Shared.ArrowDeclSources.ContainsKey fid
    if hasInstances && not packs then None else
    let rec labelAxis (t: IRType) =
        match IR.stripUnits (env.Shared.Subst.Resolve t) with
        | ArrayElem at -> at.IndexTypes |> List.tryFind (slotIsEnumIdx env) |> Option.bind _.Tag
        | IRTTuple ts -> List.tryPick labelAxis ts
        | _ -> None
    let slots = match argParamTys with [ p ] when isPack p -> List.replicate tArgs.Length p | ps -> ps
    let fname = match tFunc.Kind with TExprVar (n, _, _) -> $"'{n}'" | _ -> "the callee"
    List.zip (List.truncate tArgs.Length slots) (List.truncate slots.Length tArgs)
    |> List.indexed
    |> List.tryPick (fun (i, (p, a)) ->
        let what =
            if isPack p then (if packs then Some ("the elements of its parameter pack", "a pack's body") else None)
            elif not hasInstances && labelled.Contains i then Some ("this parameter", "a static function")
            else None
        match what, labelAxis a.Type with
        | Some (what, who), Some tag ->
            Some (i, EnumKeyObserved
                        ($"{fname} reads {what} by subscript, and this argument is an array over the EnumIdx type '{tag}': a subscript there is one of its written values, "
                         + $"which {who} cannot look up. Read the array in an ordinary `function` with a parameter of its own for it (`x: T^1`), which is checked at each call."))
        | _ -> None)

/// The product frame a COMPACT record carries (`IR.productFrameFactorsOf`:
/// `SymIdx<k, <I1, ..., Id>>`, the compound-symmetric output of a comm group
/// over a multi-dimensional array), with each NAMED factor's static extent
/// refined from its declaration when the tag did not record a literal --
/// what the per-dimension read's literal range rule and zonk's fold need.
let internal productFrameFactors (env: TypeEnv) (ix: IRIndexType) : IRIndexType list option =
    productFrameFactorsOf ix
    |> Option.map (List.map (fun f ->
        match f.Extent, f.Tag with
        | IRParam _, Some tag ->
            (match Map.tryFind tag env.TypeDefs with
             | Some (TDIIndexType (_, idx, _)) ->
                 (match tryEvalIntIR idx.Extent with
                  | Some n -> { f with Extent = IRLit (IRLitInt n) }
                  | None -> f)
             | _ -> f)
        | _ -> f))

/// The declared type each argument of a call meets, a `Poly` pack taken apart where its elements are written:
/// an element meets the pack's element type, a parenthesized group a tuple of them. Without a pack these are the
/// parameters. Empty for a call whose shape polyCallShape refuses.
let private writtenArgSlots (env: TypeEnv) (paramTys: IRType list) (tArgs: TypedExpr list) : IRType list =
    if not (paramTys |> List.exists (fun t -> (env.Shared.Subst.Resolve t).IsIRTPoly)) then paramTys
    else
        let lonePack = paramTys.Length = 1
        let callee = mkTyped (TExprVar ("", 0, None)) (IRTScalar ETUnit)
        match polyCallShape env callee paramTys tArgs with
        | Error _ -> []
        | Ok slots ->
            let slots = if lonePack then List.replicate tArgs.Length slots.Head else slots
            List.zip (List.truncate tArgs.Length slots) (List.truncate slots.Length tArgs)
            |> List.map (fun (p, a) ->
                match env.Shared.Subst.Resolve p, a.Kind with
                | IRTPoly (inner, _), TExprTuple cs when not lonePack -> IRTTuple (List.replicate cs.Length inner)
                | IRTPoly (inner, _), _ -> inner
                | _ -> p)

/// ROUND 6, THE PARAMETER / SUBSCRIPT SEAM (formalism 2.4, rules 5-6). Before a
/// call or a subscript is judged, every LITERAL-ONLY argument takes the width
/// its position fixes:
///   * a SUBSCRIPT is an index: an integer literal-only coordinate is an Int64
///     (tuple coordinates included);
///   * a declared CONCRETE parameter fixes it (`f(0.1)` over `x: Float64`);
///   * a parameter that is one of the callee's GENERIC variables takes the
///     element the NON-literal arguments teach that variable (`scale(data64,
///     2.0)` instantiates at Float64) -- the same teaching walk
///     firstAbstractVarConflict runs, over the non-literal arguments only, and
///     nothing is bound; untaught, the literal arguments of one variable join to
///     the widest of their defaults (`twice(1.0, 1e300)`).
/// Class never changes (`scale(data64, 2)` stays the mixing refusal).
let internal adaptLiteralArgs (env: TypeEnv) (headTy: IRType) (tArgs: TypedExpr list) : TypedExpr list =
    let subst = env.Shared.Subst
    let isLO (a: TypedExpr) = (literalOnlyElem subst a).IsSome
    let rec hasLiteral (a: TypedExpr) =
        isLO a || a.Kind.IsTExprArrayLit
        || (match a with
            | { Kind = TExprTuple cs } -> cs |> List.exists hasLiteral
            | SelectArms _ -> selectLeaves a |> List.exists hasLiteral
            | _ -> false)
    if not (tArgs |> List.exists hasLiteral) then tArgs
    else
    let retypeTo (et: ElemType) (a: TypedExpr) =
        retypeLiteralOnly subst et a |> Option.defaultValue a
    match headTy with
    // A subscript, or a halo window's signed offset (`w(-1)`): index-like.
    | ArrayElem _ | IRTIdxTagged _ ->
        let coord (a: TypedExpr) =
            match literalOnlyElem subst a with
            | Some le when litClassOf le = 0 -> retypeTo ETInt64 a
            | _ -> a
        tArgs |> List.map (fun a ->
            match a.Kind with
            | TExprTuple comps ->
                let comps' = comps |> List.map coord
                { a with Kind = TExprTuple comps'; Type = IRTTuple (comps' |> List.map (_.Type)) }
            | _ -> coord a)
    | FuncElem (paramTys, _) ->
        let paramTys = writtenArgSlots env paramTys tArgs
        let pairs = List.zip (List.truncate tArgs.Length paramTys) (List.truncate paramTys.Length tArgs)
        // Tuple literals carry the same contextual slots as separate arguments.
        // Learn and join at their leaves, then rebuild the actual argument tree
        // so arithmetic executes at the contextual width.
        let rec leaves (p, a: TypedExpr) =
            match subst.Resolve p, a.Kind with
            | IRTTuple ps, TExprTuple cs when ps.Length = cs.Length ->
                List.zip ps cs |> List.collect leaves
            | _ -> [(p, a)]
        let leafPairs = pairs |> List.collect leaves
        // What the non-literal arguments teach each open variable.
        let taught = System.Collections.Generic.Dictionary<int, ElemType>()
        let rec learn (pTy: IRType) (aTy: IRType) =
            match subst.Resolve pTy, subst.Resolve aTy with
            | IRTInfer n, t ->
                (match IR.stripUnits t with
                 | IRTScalar et when litClassOf et >= 0 && not (taught.ContainsKey n) -> taught[n] <- et
                 | ArrayElem aa ->
                     (match IR.stripUnits (subst.Resolve aa.ElemType) with
                      | IRTScalar et when litClassOf et >= 0 && not (taught.ContainsKey n) -> taught[n] <- et
                      | _ -> ())
                 | _ -> ())
            | ArrayElem pa, ArrayElem aa -> learn pa.ElemType aa.ElemType
            | IRTTuple pts, IRTTuple ats when pts.Length = ats.Length -> List.iter2 learn pts ats
            | IRTUnitAnnotated (pi, _), _ -> learn pi aTy
            | _, IRTUnitAnnotated (ai, _) -> learn pTy ai
            | _ -> ()
        // (a conditional with a literal arm teaches last: the literal is only that
        // wide by default, G631)
        let isLiteralSelect (a: TypedExpr) =
            match a with
            | SelectArms _ -> selectLeaves a |> List.exists hasLiteral
            | _ -> false
        for (p, a) in leafPairs do
            if not (isLO a) && not a.Kind.IsTExprArrayLit && not (isLiteralSelect a) then learn p a.Type
        for (p, a) in leafPairs do
            if isLiteralSelect a then learn p a.Type
        // The element (or open variable) a parameter position fixes.
        let target (p: IRType) : Choice<ElemType, int> option =
            match IR.stripUnits (subst.Resolve p) with
            | IRTScalar et when litClassOf et >= 0 -> Some (Choice1Of2 et)
            | IRTNat _ -> Some (Choice1Of2 ETInt64)
            | IRTIdxTagged (inner, _) ->
                (match IR.stripUnits (subst.Resolve inner) with
                 | IRTScalar et when litClassOf et = 0 -> Some (Choice1Of2 et)
                 | _ -> Some (Choice1Of2 ETInt64))
            | IRTInfer n ->
                (match taught.TryGetValue n with
                 | true, et -> Some (Choice1Of2 et)
                 | _ when subst.IsPolymorphicId n -> Some (Choice2Of2 n)
                 | _ -> None)
            | _ -> None
        // Untaught generic variables: the join of their literal arguments.
        let joins = System.Collections.Generic.Dictionary<int, ElemType>()
        for (p, a) in leafPairs do
            match literalOnlyElem subst a, target p with
            | Some le, Some (Choice2Of2 n) ->
                (match joins.TryGetValue n with
                 | true, cur -> (match widerOfClass cur le with Some w -> joins[n] <- w | None -> ())
                 | _ -> joins[n] <- le)
            | _ -> ()
        // An ARRAY-LITERAL argument (every leaf literal-only) takes the
        // element its parameter fixes: a concrete `Array<Float64 like I>`
        // parameter, or a generic element a non-literal argument taught.
        let arrayTarget (p: IRType) : ElemType option =
            match IR.stripUnits (subst.Resolve p) with
            | ArrayElem pa ->
                (match IR.stripUnits (subst.Resolve pa.ElemType) with
                 | IRTScalar et when litClassOf et >= 0 -> Some et
                 | IRTInfer n ->
                     (match taught.TryGetValue n with
                      | true, et -> Some et
                      | _ -> None)
                 | _ -> None)
            | IRTInfer n ->
                (match taught.TryGetValue n with
                 | true, et -> Some et
                 | _ -> None)
            | _ -> None
        // An ARRAY LITERAL OF TUPLES (gap G623): each cell takes, component by
        // component, the widths the parameter's element fixes, as it does under
        // an annotation of the same type. All or nothing, like
        // retypeArrayLiteralNest: the literal's cells have one type, so when a
        // component whose width is already fixed is not the parameter's, or a
        // literal does not fit, no cell is touched and the call is judged on
        // the literal as it is.
        let rec meets (p: IRType) (t: IRType) =
            match IR.stripUnits (subst.Resolve p), IR.stripUnits (subst.Resolve t) with
            | IRTTuple ps, IRTTuple ts when ps.Length = ts.Length -> List.forall2 meets ps ts
            | ArrayElem pa, ArrayElem ta -> meets pa.ElemType ta.ElemType
            | _, IRTScalar et when litClassOf et >= 0 ->
                (match target p with
                 | Some (Choice1Of2 want) -> want = et
                 | _ -> true)
            | _ -> true
        let allOrNone (es: TypedExpr option list) =
            if es |> List.forall Option.isSome then Some (es |> List.map Option.get) else None
        let rec firstCell (a: TypedExpr) =
            match a.Kind with
            | TExprArrayLit (cells, _) when isBracketRow a -> cells |> List.tryPick firstCell
            | _ -> Some a
        let rec atType (p: IRType) (a: TypedExpr) : TypedExpr option =
            match IR.stripUnits (subst.Resolve p), a.Kind with
            | IRTTuple ps, TExprTuple cs when ps.Length = cs.Length && not a.IdentityBoundary ->
                List.map2 atType ps cs |> allOrNone
                |> Option.map (fun cs' ->
                    { a with Kind = TExprTuple cs'; Type = IRTTuple (cs' |> List.map (_.Type)) })
            | ArrayElem pa, TExprArrayLit _ when isBracketRow a -> nestAt pa.ElemType a
            | _ ->
                match literalOnlyElem subst a, target p with
                | Some le, Some (Choice1Of2 et) when litClassOf et = litClassOf le -> retypeLiteralOnly subst et a
                | _ -> if meets p a.Type then Some a else None
        and nestAt (elem: IRType) (a: TypedExpr) : TypedExpr option =
            let rec cellsAt (e: TypedExpr) : TypedExpr option =
                match e.Kind, subst.Resolve e.Type with
                | TExprArrayLit (cells, arrTy), _ when isBracketRow e ->
                    cells |> List.map cellsAt |> allOrNone
                    |> Option.map (fun cells' -> { e with Kind = TExprArrayLit (cells', arrTy) })
                | _, ArrayElem rowTy -> if meets elem rowTy.ElemType then Some e else None
                | _ -> atType elem e
            cellsAt a |> Option.map (fun adapted ->
                match firstCell adapted with
                | Some cell ->
                    (match subst.Resolve cell.Type with
                     | ArrayElem rowTy -> withNestElem rowTy.ElemType adapted
                     | _ -> withNestElem cell.Type adapted)
                | None -> adapted)
        // AN `if` OR A `match` AS AN ARGUMENT (gap G631; a block's final value too)
        // takes the parameter's width in every arm or in none: its arms have one
        // type, so when one of them is a value of another width, or a literal that
        // does not fit, the call is judged on the argument as it is.
        let rec selectAt (p: IRType) (a: TypedExpr) : TypedExpr option =
            match a with
            | SelectArms (struct (arms, rebuild)) -> arms |> List.map (selectAt p) |> allOrNone |> Option.map rebuild
            | _ -> atType p a
        let holdsTuples (p: IRType) =
            match IR.stripUnits (subst.Resolve p) with
            | ArrayElem pa -> (IR.stripUnits (subst.Resolve pa.ElemType)).IsIRTTuple
            | _ -> false
        let rec adapt (p, a: TypedExpr) =
            match subst.Resolve p, a.Kind with
            | IRTTuple ps, TExprTuple cs when ps.Length = cs.Length ->
                let cs' = List.zip ps cs |> List.map adapt
                { a with Kind = TExprTuple cs'; Type = IRTTuple (cs' |> List.map (_.Type)) }
            | _ when isLiteralSelect a -> selectAt p a |> Option.defaultValue a
            | _ ->
                match a.Kind with
                | TExprArrayLit _ ->
                    (match arrayTarget p with
                     | Some et -> retypeArrayLiteralNest subst et a |> Option.defaultValue a
                     | None when holdsTuples p -> atType p a |> Option.defaultValue a
                     | None -> a)
                | _ ->
                match literalOnlyElem subst a, target p with
                | Some le, Some (Choice1Of2 et) when litClassOf et = litClassOf le -> retypeTo et a
                | Some le, Some (Choice1Of2 et) when litClassOf le = 1 && litClassOf et = 2 ->
                    retypeTo (if et = ETComplex64 then ETFloat32 else ETFloat64) a
                | Some le, Some (Choice2Of2 n) ->
                    (match joins.TryGetValue n with
                     | true, w when w <> le -> retypeTo w a
                     | _ -> a)
                | _ -> a
        let adapted = pairs |> List.map adapt
        adapted @ List.skip adapted.Length tArgs
    | _ -> tArgs

/// R19 at a call: a literal-only argument of a CONCRETE narrow parameter
/// (Int32 / Float32 / Complex64, bare, unit-carrying or index-tagged; tuple
/// parameters leaf by leaf, array literals cell by cell, G623, an `if` or a
/// `match` arm by arm, G631) whose literal does not fit. adaptLiteralArgs left
/// such an argument at its own width, which the call then narrowed at run
/// time (`g(5000000000)` over `i: Int32` printed 705032705).
let internal literalArgMisfit (env: TypeEnv) (headTy: IRType) (tArgs: TypedExpr list) : (TypedExpr * string) option =
    let subst = env.Shared.Subst
    match headTy with
    | FuncElem (paramTys, _) ->
        let target (p: IRType) =
            match IR.stripUnits (subst.Resolve p) with
            | IRTScalar (ETInt32 | ETNat32 | ETNat64 | ETFloat32 | ETComplex64 as et) -> Some et
            | IRTIdxTagged (inner, _) ->
                (match IR.stripUnits (subst.Resolve inner) with IRTScalar (ETInt32 as et) -> Some et | _ -> None)
            | _ -> None
        let rec judge (p: IRType, a: TypedExpr) =
            match a with
            | SelectArms _ -> selectLeaves a |> List.tryPick (fun arm -> judge (p, arm))
            | _ ->
            match subst.Resolve p, a.Kind with
            | IRTTuple ps, TExprTuple cs when ps.Length = cs.Length -> List.zip ps cs |> List.tryPick judge
            | ArrayElem pa, TExprArrayLit (cells, _) when isBracketRow a ->
                cells |> List.tryPick (fun c -> judge ((if isBracketRow c then p else pa.ElemType), c))
            | _ ->
                match target p with
                | Some et ->
                    literalOnlyMisfit subst et a
                    |> Option.map (fun text -> (a, LiteralDefaults.misfitMessage et text))
                | None -> None
        let paramTys = writtenArgSlots env paramTys tArgs
        List.zip (List.truncate tArgs.Length paramTys) (List.truncate paramTys.Length tArgs)
        |> List.tryPick judge
    | _ -> None

/// A literal array passed to a generic arrow receives the cell width that
/// the arrow's result already requires, either from its body or another fixed
/// argument sharing that result variable. This teaches only literal syntax;
/// named arrays and explicit casts retain their committed element types.
let internal adaptArrowLiteralArrays (env: TypeEnv) (tFunc: TypedExpr) (tArgs: TypedExpr list) =
    let subst = env.Shared.Subst
    match calleeDeclId env tFunc, subst.Resolve tFunc.Type with
    | Some fid, FuncElem (ps, _) ->
        match env.Shared.FuncArrowObligations.TryGetValue fid with
        | true, obs ->
            let root t =
                match IR.stripUnits (subst.Resolve t) with IRTInfer v -> Some v | _ -> None
            let taught = System.Collections.Generic.Dictionary<int, ElemType>()
            let rec learn p a =
                match IR.stripUnits (subst.Resolve p), IR.stripUnits (subst.Resolve a) with
                | IRTInfer v, IRTScalar et when litClassOf et >= 0 -> taught[v] <- et
                | ArrayElem p, ArrayElem a -> learn p.ElemType a.ElemType
                | IRTTuple ps, IRTTuple ats when ps.Length = ats.Length -> List.iter2 learn ps ats
                | _ -> ()
            for (i, p, a) in appArgPairs ps (tArgs |> List.map (_.Type)) do
                if (literalOnlyElem subst (tArgs[i])).IsNone && not (tArgs[i].Kind.IsTExprArrayLit) then
                    learn p a
            let numericObs =
                match env.Shared.FuncGenericObligations.TryGetValue fid with true, os -> os | _ -> []
            let resultWidths t =
                match IR.stripUnits (subst.Resolve t) with
                | IRTScalar et when litClassOf et >= 0 -> [et]
                | IRTInfer v ->
                    [ match taught.TryGetValue v with true, et -> yield et | _ -> ()
                      for ob in numericObs do
                          match ob with
                          | GOPromotion (w, _, partner, false) when root (IRTInfer w) = Some v -> yield partner
                          | _ -> () ]
                | _ -> []
            tArgs |> List.mapi (fun i arg ->
                match List.tryItem i ps, arg.Kind, subst.Resolve arg.Type with
                | Some p, TExprArrayLit _, ArrayElem a ->
                    let widths =
                        obs |> List.filter (fun ob -> root (IRTInfer ob.Head) = root p
                                                       && (root p).IsSome && ob.Args.Length = a.IndexTypes.Length)
                            |> List.collect (fun ob -> resultWidths ob.Result)
                            |> List.distinct
                    match widths with
                    | [et] -> retypeArrayLiteralNest subst et arg |> Option.defaultValue arg
                    | _ -> arg
                | _ -> arg)
        | _ -> tArgs
    | _ -> tArgs

/// R3 (lead review): the STORAGE of an array of integer EnumIdx values, for
/// the observations that convert a whole array to its keys -- "dense" (every
/// slot plain and unsymmetric: a stored array, a row view), "compound",
/// "sparse", "ragged" (RaggedIdx / DepIdx), "grouped" (a group_by result),
/// "other" (any other index kind), or "" when the type is no array of R
/// values. Each conversion admits only the storage kinds whose key array
/// (`Int64(xs)` / the lifted intrinsic) both lanes build; every other kind is
/// refused before the back end (it used to reach BL7004 / BL9002).
let internal enumKeyStorageKind (env: TypeEnv) (t: IRType) : string =
    match IR.stripUnits (env.Shared.Subst.Resolve t) with
    | ArrayElem at ->
        (match IR.stripUnits (env.Shared.Subst.Resolve at.ElemType) with
         | IntTaggedIndex tag when (intEnumKeysOfTag env tag).IsSome ->
             let kinds = at.IndexTypes |> List.map _.IxKind
             if kinds |> List.exists (fun k -> k = IxKSparse) then "sparse"
             elif kinds |> List.exists (fun k -> k = IxKCompound || k = IxKCompoundDynamic) then "compound"
             elif kinds |> List.exists (fun k -> k = IxKGroupOuter || k = IxKGroupMember) then "grouped"
             elif kinds |> List.exists (fun k -> match k with IxKRagged | IxKRaggedInline | IxKRaggedOpaque | IxKDep | IxKDepInner | IxKDepOuter -> true | _ -> false) then "ragged"
             elif at.IndexTypes |> List.forall (fun ix -> ix.IxKind = IxKPlain && ix.Symmetry = SymNone) then "dense"
             else "other"
         | _ -> "")
    | _ -> ""

/// The BL4003 refusal for an observation of an array of R values whose
/// storage `kind` the observation is not built over.
let internal enumKeyStorageRefusal (what: string) (kind: string) : TypeError =
    EnumKeyObserved
        ($"{what} reads the KEYS of an array of EnumIdx values, but this array is stored as a {kind} array, "
         + $"and this observation of its keys is not built over {kind} storage; "
         + "a value of an EnumIdx is a key represented as its position, so it is refused rather than "
         + "computed on the positions.")

/// R3 (the D2 ruling, its array half): which arguments of a call are ARRAYS of
/// integer EnumIdx values handed to a GENERIC parameter of a callee whose body
/// OBSERVES that parameter's values -- any generic obligation filed under the
/// variable the array instantiates (arithmetic, a comparison beside a number,
/// a cast, a math intrinsic, a section fold, prodsum: GONumericOperand and
/// its kin; an ordering or a sort key: GOKeyObserve; a subscript:
/// GOSubscript). A callee that only
/// passes the values on (no obligation) gets the array as it is, R included.
/// Such a call is the call of the callee's array instance at the argument
/// (enumKeyArrayInstanceOf); a callee with no recorded source keeps
/// observeEnumKeyArrayArgs' conversion.
let private enumKeyArrayNeeds (env: TypeEnv) (tFunc: TypedExpr) (paramTys: IRType list) (tArgs: TypedExpr list)
                              : (IRId * bool list) option =
    let isKeyElem (t: IRType) =
        match IR.stripUnits (env.Shared.Subst.Resolve t) with
        | IntTaggedIndex tag -> (intEnumKeysOfTag env tag).IsSome
        | _ -> false
    let isKeyArray (t: IRType) =
        match IR.stripUnits (env.Shared.Subst.Resolve t) with
        | ArrayElem at -> isKeyElem at.ElemType
        | _ -> false
    if not (tArgs |> List.exists (fun a -> isKeyArray a.Type)) then None
    else
    match calleeDeclId env tFunc with
    | None -> None
    | Some fid ->
        let obs = match env.Shared.FuncGenericObligations.TryGetValue fid with | true, os -> os | _ -> []
        if obs.IsEmpty then None
        else
        let rootOf (v: int) =
            match env.Shared.Subst.Resolve (IRTInfer v) |> IR.stripUnits with
            | IRTInfer r -> Some r
            | _ -> None
        let observed = obs |> List.choose (genericObligationVar >> rootOf) |> Set.ofList
        // The callee's variables this argument instantiates, through its
        // array shape (the same descent as the obligation judgment's).
        let rec learn (p: IRType) (a: IRType) (acc: int list) =
            match IR.stripUnits (env.Shared.Subst.Resolve p), IR.stripUnits (env.Shared.Subst.Resolve a) with
            | IRTInfer v, _ -> v :: acc
            | ArrayElem pa, ArrayElem aa -> learn pa.ElemType aa.ElemType acc
            | _ -> acc
        let needs =
            tArgs |> List.mapi (fun i (a: TypedExpr) ->
                match List.tryItem i paramTys with
                | Some p when isKeyArray a.Type ->
                    learn p a.Type [] |> List.exists (fun v -> observed.Contains v)
                | _ -> false)
        if not (List.contains true needs) then None else Some (fid, needs)

/// I2 (design-finding note 8, owner 2026-12-19): an ARRAY of integer EnumIdx
/// values handed to a generic parameter its callee OBSERVES makes the call the
/// call of the callee's ARRAY INSTANCE at that argument (formalism 4.3, the
/// instance an arrow parameter gets): the declaration checked again with the
/// parameter typed as the argument's array type, so each observation in the
/// body produces the written value where it stands, and a value that only
/// travels keeps its EnumIdx type -- `pick(v) = if reduce(v, (+)) > 5 then v
/// else v` returns an array of R, as `pick_t(v: Array<R like Idx<4>>)` does.
/// None when the callee has no recorded source (a static function, a lambda),
/// or when such an argument is a GROUPED value, which no parameter can take
/// (its row lengths live in the grouping's side state): such a call keeps
/// the conversion below, and its refusal.
let internal enumKeyArrayInstanceOf (env: TypeEnv) (tFunc: TypedExpr) (paramTys: IRType list) (tArgs: TypedExpr list)
                                    : (IRId * Map<int, IRType>) option =
    match enumKeyArrayNeeds env tFunc paramTys tArgs with
    | Some (fid, needs) when env.Shared.ArrowDeclSources.ContainsKey fid
                             && not (List.zip tArgs needs
                                     |> List.exists (fun (a, n) -> n && enumKeyStorageKind env a.Type = "grouped")) ->
        let arrays =
            List.zip tArgs needs
            |> List.mapi (fun i (a, n) -> if n then Some (i, env.Shared.Subst.Resolve a.Type) else None)
            |> List.choose id
        Some (fid, Map.ofList arrays)
    | _ -> None

/// The conversion for a callee with no array instance (a static function, a
/// lambda value): the observed array is handed over as its KEYS, `Int64(xs)`,
/// so the call's instance is an Int64 one -- the scalar rule beside it, one
/// level up. Refused (BL4003, fail closed) where handing over a converted
/// copy would change what the callee may observe of the argument's identity:
/// a `mut` parameter (its writes alias the caller's array) or a callee with a
/// `comm` / `anticomm` clause (the arguments' identity licenses its shared
/// storage).
let internal observeEnumKeyArrayArgs (env: TypeEnv) (tFunc: TypedExpr) (paramTys: IRType list) (tArgs: TypedExpr list)
                                     : TypeResult<TypedExpr list> =
    match enumKeyArrayNeeds env tFunc paramTys tArgs with
    | None -> Ok tArgs
    | Some (fid, needs) ->
        let fname = match tFunc.Kind with TExprVar (n, _, _) -> n | _ -> "the callee"
        let mutPositions = match env.Shared.MutParamPositions.TryGetValue fid with | true, ps -> ps | _ -> []
        let hasClause =
            (match env.Shared.FuncCommGroups.TryGetValue fid with | true, cg -> not cg.IsEmpty | _ -> false)
            || (match env.Shared.FuncAntisymGroups.TryGetValue fid with | true, ag -> not ag.IsEmpty | _ -> false)
        let refuse (a: TypedExpr) (why: string) =
            if a.Span.StartLine > 0 then setCurrentExprSpan a.Span
            Error (EnumKeyObserved
                    ($"'{fname}' computes on the values of its generic parameter, and this argument is an array of "
                     + "EnumIdx values: they are KEYS, represented as their positions, so the call hands it the keys "
                     + $"(an Int64 copy) -- but {why}. Spell the keys yourself and pass them: "
                     + "`let ks = Int64(xs)`, then pass `ks`."))
        List.zip tArgs needs
        |> List.mapi (fun i (a, n) ->
            if not n then Ok a
            elif enumKeyStorageKind env a.Type <> "dense" then
                if a.Span.StartLine > 0 then setCurrentExprSpan a.Span
                Error (enumKeyStorageRefusal $"The call of '{fname}' (which computes on this parameter's values)"
                                             (enumKeyStorageKind env a.Type))
            elif List.contains i mutPositions then
                refuse a "the parameter is `mut`: its writes would land in the copy, not in the caller's array"
            elif hasClause then
                refuse a "its `comm` / `anticomm` clause reads the arguments' identity, which a copy does not keep"
            else enumKeyArgHook.Value env a)
        |> List.fold (fun acc r ->
            match acc, r with
            | Ok xs, Ok x -> Ok (x :: xs)
            | Error e, _ -> Error e
            | _, Error e -> Error e) (Ok [])
        |> Result.map List.rev

/// The same conversion where the parameter is DECLARED an array of integers
/// that name no index type (`Array<Int64 like ..>`, `n: Int64^1`,
/// `Array<Nat<_> like ..>`): the callee reads integers, so an array of R values
/// is handed over as its written values, `Int64(xs)`, and refused under the same
/// conditions (formalism 3.10). A lambda callee has no declaration to ask for a
/// `mut` parameter or a clause. An EnumIdx whose keys are its positions needs no
/// copy: the array holds the integers already.
let private observeKeyArraysAtIntegerParams (env: TypeEnv) (tFunc: TypedExpr) (paramTys: IRType list) (tArgs: TypedExpr list)
                                            : TypeResult<TypedExpr list> =
    let elemOf (t: IRType) =
        match IR.stripUnits (env.Shared.Subst.Resolve t) with
        | ArrayElem at -> Some (IR.stripUnits (env.Shared.Subst.Resolve at.ElemType))
        | _ -> None
    let needs =
        tArgs |> List.mapi (fun i (a: TypedExpr) ->
            match elemOf a.Type with
            | Some (IntTaggedIndex tag) ->
                (match intEnumKeysOfTag env tag with
                 | Some keys when not (keysArePositions keys) ->
                     (List.tryItem i paramTys |> Option.bind elemOf |> Option.bind untaggedInt) = Some ETInt64
                 | _ -> false)
            | _ -> false)
    if not (List.contains true needs) then Ok tArgs
    else
    let fname = match tFunc.Kind with TExprVar (n, _, _) -> n | _ -> "the callee"
    let fid = calleeDeclId env tFunc
    let mutPositions =
        match fid with
        | Some f -> (match env.Shared.MutParamPositions.TryGetValue f with | true, ps -> ps | _ -> [])
        | None -> []
    let hasClause =
        match fid with
        | Some f ->
            (match env.Shared.FuncCommGroups.TryGetValue f with | true, cg -> not cg.IsEmpty | _ -> false)
            || (match env.Shared.FuncAntisymGroups.TryGetValue f with | true, ag -> not ag.IsEmpty | _ -> false)
        | None -> false
    List.zip tArgs needs
    |> List.mapi (fun i (a, n) ->
        let refuse (e: TypeError) =
            if a.Span.StartLine > 0 then setCurrentExprSpan a.Span
            Error e
        let because (why: string) =
            refuse (EnumKeyObserved
                        ($"'{fname}' takes an array of integers, and this argument is an array of EnumIdx values: they are "
                         + "KEYS, represented as their positions, so the call hands it the keys "
                         + $"(an Int64 copy) -- but {why}. Spell the keys yourself and pass them: "
                         + "`let ks = Int64(xs)`, then pass `ks`."))
        if not n then Ok a
        elif enumKeyStorageKind env a.Type <> "dense" then
            refuse (enumKeyStorageRefusal $"The call of '{fname}' (whose parameter is an array of integers)" (enumKeyStorageKind env a.Type))
        elif List.contains i mutPositions then
            because "the parameter is `mut`: its writes would land in the copy, not in the caller's array"
        elif hasClause then
            because "its `comm` / `anticomm` clause reads the arguments' identity, which a copy does not keep"
        else enumKeyArgHook.Value env a)
    |> sequenceResults

/// Attempt 1 of dispatchAppOrIndex: a subscript of a wreath (OrbIdx) array.
// SUBSCRIPTING A WREATH ARRAY, handled FIRST and EXPLICITLY -- because
// of the catch-all's vacuity, not tidiness. A depth-2 OrbIdx record is
// ONE index slot spanning prod(ri) raw axes, so `W(i,j,k,l)` has 4 args
// against 1 slot: the arity guard below is FALSE, no other arm matches,
// and without an arm here the catch-all mints a fresh inference var and
// returns Ok, letting a bogus subscript reach codegen/interp as a
// plausible dense read into a flat pool. Every exit below is explicit.
//
// THE RULE: a sole wreath slot takes exactly `Rank` = prod(ri) FLAT
// scalar subscripts (like a rank-k SymIdx group) and yields the ELEMENT
// type, per docs/plan-orbidx-decompaction.md section 2's
//     dense[t] = chi(t) * pool[orbRank(canon(t))],  0 on the zero set --
// both VALUES, not errors. A wrong ARITY (incl. a partial read, which
// has no residual class) is OrbitSubscriptArity; a wreath slot combined
// with other index slots has no pool layout, so it gets the generic
// storage refusal.
let private tryWreathSubscript (env: TypeEnv) (tFunc: TypedExpr) (tArgs: TypedExpr list) (arrTy: IRArrayType)
                               : TypeResult<TypedExpr> voption =
    let applies =
        not (List.isEmpty tArgs)
        && arrTy.IndexTypes |> List.exists (fun ix -> ix.Symmetry = SymWreath)
    if not applies then ValueNone
    else
    ValueSome <|
        (match arrTy.IndexTypes with
         | [ ix ] when ix.Symmetry = SymWreath ->
             let levels = ppOrbitLevels (orbitLevelsOf ix)
             let axes = max 1 ix.Rank
             if tArgs.Length <> axes then
                 Error (OrbitSubscriptArity (levels, axes, tArgs.Length))
             elif tArgs |> List.exists _.Kind.IsTExprWildcard then
                 // A `_` marks a FREE axis; freeing one axis of a wreath is the
                 // partial read again, in the other spelling. Same verdict, and
                 // the arity message's partial-read sentence is the right one:
                 // a hole is a coordinate not supplied.
                 Error (OrbitSubscriptArity (levels, axes, axes - (tArgs |> List.filter _.Kind.IsTExprWildcard |> List.length)))
             else
                 // Each coordinate is a label or a position of the BASE axis
                 // (IR.coordinateSlot), folded and judged as a compact group's is.
                 foldEnumIdxLabels env arrTy tArgs
                 |> Result.bind (fun tArgs -> checkArrayIndexTags env tFunc arrTy tArgs |> Result.map (fun () -> tArgs))
                 |> Result.map (fun tArgs ->
                     let identity = match tFunc.Kind with TExprVar (_, _, id) -> id | _ -> None
                     mkTyped (TExprIndex (tFunc, tArgs, identity)) arrTy.ElemType)
         | _ ->
             let ix = arrTy.IndexTypes |> List.find (fun ix -> ix.Symmetry = SymWreath)
             Error (OrbitStorageUnsupported (ppOrbitLevels (orbitLevelsOf ix),
                                             "array subscript of a wreath group combined with other index slots")))

/// Attempt 2 of dispatchAppOrIndex: a tree subscript at a static path.
// TREE SUBSCRIPT AT A STATIC PATH -- the P3/P4 read primitive.
//
// `T((c0, c1, ...))` names a complete root-to-leaf path, and because the
// shape is static and rides the Tag, the leaf offset is a COMPILE-TIME
// CONSTANT. So this arm builds no tree-shaped IR node at all: it folds the
// path to its offset and hands back an ORDINARY rank-1 subscript. That is
// what makes both back ends need nothing -- the C++ lane falls through
// compoundRead / wreathRead / lazyCompactRead / densePartialSubview to
// `rawSubscript` (T[k] -> data[k]) and the interpreter's `indexArray` takes
// its dense peel. They are byte-identical by construction, because both
// consume the same IRLit.
//
// A BARE SCALAR `T(c)` is the one-element path -- the parser has no 1-tuple
// form, so `T((0))` is a parenthesized scalar and arrives here the same
// way. It is self-limiting rather than special-cased: the fold accepts it
// only when the root's c-th child is a LEAF, and otherwise produces the
// "ends at internal node" message, which is the right answer.
//
// Everything NOT a static complete path refuses here: a non-literal
// coordinate (dynamic paths), a wildcard (partial views), a path that stops
// at an internal node (a subtree), an over-long or out-of-arity path (a
// domain error TreeRank names by STEP).
let private tryTreePathSubscript (_env: TypeEnv) (tFunc: TypedExpr) (tArgs: TypedExpr list) (arrTy: IRArrayType)
                                 : TypeResult<TypedExpr> voption =
    let applies =
        not (List.isEmpty tArgs)
        && arrTy.IndexTypes |> List.exists (fun ix -> ix.IxKind = IxKTree)
    if not applies then ValueNone
    else
    ValueSome <|
        (match arrTy.IndexTypes with
         | [ ix ] when ix.IxKind = IxKTree ->
             let rendered = match ix with TreeIdxLike r -> r | _ -> "TreeIdx<?>"
             // Recover the degree sequence from the Tag -- the ONE place the
             // shape lives; it is deliberately not in Extent, which holds the
             // leaf COUNT so that two coincidentally-equal cardinalities stay
             // distinct types.
             (match ix.Tag with
              | Some (TreeTag (_, degrees)) ->
                  let litOf (a: TypedExpr) =
                      match a.Kind with
                      | TExprLit (LitInt n) when n >= 0L && n <= 1000000L -> Some (int n)
                      | _ -> None
                  let pathOf (args: TypedExpr list) : Result<int list, string> =
                      match args with
                      | [ { Kind = TExprTuple comps } ] ->
                          if comps |> List.exists _.Kind.IsTExprWildcard then
                              Error "a wildcard `_` frees a coordinate, which is a PARTIAL path"
                          else
                              let ls = comps |> List.map litOf
                              if not ls.IsEmpty && ls |> List.forall Option.isSome
                              then Ok (ls |> List.map Option.get)
                              else Error "every child selector must be a compile-time integer literal"
                      | [ single ] ->
                          (match litOf single with
                           | Some c -> Ok [ c ]
                           | None ->
                               if single.Kind.IsTExprWildcard then
                                   Error "a wildcard `_` frees a coordinate, which is a PARTIAL path"
                               else
                                   Error "every child selector must be a compile-time integer literal")
                      | _ ->
                          Error "a tree read takes ONE argument -- the whole path as a single tuple, as in T((0, 1)) with inner parentheses"
                  (match pathOf tArgs with
                   | Error why -> Error (TreeIdxUnsupported (rendered, $"this array subscript ({why})"))
                   | Ok path ->
                       (match Blade.TreeRank.treeTables degrees
                              |> Result.bind (fun t -> Blade.TreeRank.treeForwardChecked t path) with
                        | Error detail ->
                            // TreeRank names the failing STEP, the arity it
                            // violated, or the internal node it stopped at.
                            Error (TreeIdxPath (rendered, detail))
                        | Ok off ->
                            // The read, as a plain literal subscript. Span
                            // carried from the original argument so diagnostics
                            // and tooling still point at the path as written.
                            let offLit =
                                { (List.head tArgs) with
                                    Kind = TExprLit (LitInt (int64 off))
                                    Type = IRTScalar ETInt64 }
                            let identity = match tFunc.Kind with TExprVar (_, _, id) -> id | _ -> None
                            Ok (mkTyped (TExprIndex (tFunc, [ offLit ], identity)) arrTy.ElemType)))
              | _ ->
                  // Kind says tree but the tag is missing or unparseable -- a
                  // state validateIR rejects. Refuse rather than fold against
                  // nothing.
                  Error (TreeIdxUnsupported (rendered, "this array subscript (the shape is not recoverable from the index type)")))
         | _ ->
             let ix = arrTy.IndexTypes |> List.find (fun ix -> ix.IxKind = IxKTree)
             let rendered = match ix with TreeIdxLike r -> r | _ -> "TreeIdx<?>"
             // A tree slot beside other slots is the hybrid form. Free in the
             // TYPE, but the read needs the trailing subscripts to survive the
             // path fold, which is a residual-view shape -- later, with the
             // partial paths.
             Error (TreeIdxUnsupported (rendered, "an array subscript of a tree slot combined with other index slots")))

/// Attempt 3 of dispatchAppOrIndex: the per-dimension read of a product-framed compact group.
// PER-DIMENSION READ OF A PRODUCT-FRAMED COMPACT GROUP (formalism 3.2,
// 8.4). `SymIdx<k, <I1, ..., Id>>` is the k-th symmetric power of a
// product frame: each of its k positions is a whole d-tuple, so the
// full-arity spelling is k * d coordinates -- `G3(x1, y1, x2, y2, x3, y3)`
// over `SymIdx<3, <XIdx, YIdx>>`. Each coordinate is judged against ITS
// factor (class, literal range, nominal tag: a `Nat<XIdx>` flows, a
// `Nat<ZIdx>` is refused -- here eagerly, and again once a kernel
// parameter's type has arrived with the iteration, via
// revalidateBodyTagChecks / subscriptSlotPairs, which is why the
// per-dimension spelling STAYS in the typed tree). Zonk then guards every
// non-literal coordinate against its factor's static extent (BL8006) and
// folds each d-tuple to its row-major compound position
// (Zonk.foldProductSubscripts), so both back ends see the flat read and
// canonicalize it exactly as `G3(p1, p2, p3)` does.
//
// THE COUNT RULE: the flat full arity keeps its meaning (the next arm);
// the per-dimension full arity is this read; a count between the two is
// refused (inside a group it is no read, on a boundary it would be a
// partial read of the group, which compactCoordWalk refuses for the
// flat spelling too); a larger count is over-indexing (IndexOverApplied,
// further down this dispatch).
let private tryProductFrameSubscript (env: TypeEnv) (tFunc: TypedExpr) (tArgs: TypedExpr list) (headTy: IRType) (arrTy: IRArrayType)
                                     : TypeResult<TypedExpr> voption =
    let applies =
        not (List.isEmpty tArgs)
        && not (tArgs |> List.exists _.Kind.IsTExprWildcard)
        && tArgs.Length > flatSubscriptArity arrTy.IndexTypes
        && tArgs.Length <= perDimSubscriptArity arrTy.IndexTypes
        && arrTy.IndexTypes |> List.exists (fun ix -> (productFrameFactors env ix).IsSome)
    if not applies then ValueNone
    else
    ValueSome <|
        let got = tArgs.Length
        let flatArity = flatSubscriptArity arrTy.IndexTypes
        let perDimArity = perDimSubscriptArity arrTy.IndexTypes
        if got <> perDimArity then
            Error (SubscriptArity (ppIRType (env.Shared.Subst.Resolve headTy), flatArity, perDimArity, got))
        else
        // Every factor's extent must be static: zonk folds the d-tuples to
        // compound positions with it, and guards each coordinate against it.
        let noStatic =
            arrTy.IndexTypes |> List.tryPick (fun ix ->
                match productFrameFactors env ix with
                | Some factors ->
                    factors
                    |> List.tryFind (fun f -> (tryEvalIntIR f.Extent).IsNone)
                    |> Option.map (fun f -> (ix, f))
                | None -> None)
        match noStatic with
        | Some (ix, f) -> Error (ProductSubscriptNoStaticExtent (ppIndexType ix, ppIndexType f))
        | None ->
        // The per-dimension slot list: every product-framed group expanded to
        // k copies of its d factors, every other record as itself -- a dense
        // view whose records pair 1:1 with the coordinates, so the subscript
        // judgment sees each coordinate against its own factor.
        let perDimSlots =
            arrTy.IndexTypes |> List.collect (fun ix ->
                match productFrameFactors env ix with
                | Some factors -> List.replicate ix.Rank factors |> List.concat
                | None -> List.replicate (max 1 ix.Rank) ix)
        let view = { arrTy with IndexTypes = perDimSlots }
        foldEnumIdxLabels env view tArgs
        |> Result.bind (fun tArgs ->
        checkArrayIndexTags env tFunc view tArgs
        |> Result.map (fun () ->
            let identity = match tFunc.Kind with TExprVar (_, _, id) -> id | _ -> None
            mkTyped (TExprIndex (tFunc, tArgs, identity)) arrTy.ElemType))

/// Attempt 4 of dispatchAppOrIndex: the full-arity read of a compact group.
// FULL-ARITY READ OF A COMPACT GROUP -- same hole the wreath arm above
// closes. A rank-k compact slot (SymIdx/AntisymIdx/HermitianIdx) is ONE
// index record spanning k dims and takes k FLAT subscripts, so `A(i,j)`
// presents 2 args against 1 slot: the next arm's arity guard is FALSE,
// and without this arm the read reaches the catch-all, mints a FRESH
// inference var, and succeeds at a type nothing downstream constrains
// -- defaulting to Float64 (a complex read needed a hand-written
// `: Complex128` to build at all, corpus index-types/168). Answer at
// the element type, exact arity only: a SHORT read still routes to the
// arm below (whole slots), an over-supplied one still falls through.
let private tryCompactFullSubscript (env: TypeEnv) (tFunc: TypedExpr) (tArgs: TypedExpr list) (arrTy: IRArrayType)
                                    : TypeResult<TypedExpr> voption =
    let applies =
        not (List.isEmpty tArgs)
        && tArgs.Length > arrTy.IndexTypes.Length
        && tArgs.Length = (arrTy.IndexTypes |> List.sumBy (fun ix -> max 1 ix.Rank))
        && arrTy.IndexTypes |> List.exists (fun ix ->
               ix.Rank >= 2 &&
               (match ix.Symmetry with
                | SymSymmetric | SymAntisymmetric | SymHermitian -> true
                | SymNone | SymWreath -> false))
    if not applies then ValueNone
    else
    ValueSome <|
        if tArgs |> List.exists _.Kind.IsTExprWildcard then
            // A hole frees ONE axis of the group, and a partially-read compact
            // group has no residual class -- the same refusal the wreath arm
            // gives a partial read, and the reason `decompact` exists.
            Error (CompactStorageErr "a wildcard `_` frees one axis of a compact (SymIdx / AntisymIdx / HermitianIdx) group, and a partially-read compact group has no residual class. Supply every coordinate of the group, or decompact(A, d) first and read the freed axis there.")
        else
            foldEnumIdxLabels env arrTy tArgs
            |> Result.bind (fun tArgs ->
            checkArrayIndexTags env tFunc arrTy tArgs
            |> Result.map (fun () ->
                let identity = match tFunc.Kind with TExprVar (_, _, id) -> id | _ -> None
                mkTyped (TExprIndex (tFunc, tArgs, identity)) arrTy.ElemType))

/// Attempt 5 of dispatchAppOrIndex: a read by coordinates (a compound or sparse head, or no more
/// subscripts than the array has coordinates): a full read or a view.
let private tryCoordinateSubscript (env: TypeEnv) (tFunc: TypedExpr) (tArgs: TypedExpr list) (headTy: IRType) (arrTy: IRArrayType)
                                   : TypeResult<TypedExpr> voption =
    let applies =
        // A compound head takes FLAT subscripts (k for the axis + one per
        // trailing dim), so its arg budget exceeds the slot count -- and it
        // ALWAYS routes here so validateTabulatedIndex owns the flat-count
        // accounting (no silent fresh-var fallthrough for compound heads).
        // Otherwise COORDINATES, not slots: a rank-k compact group takes k of
        // them, so a count between the slot count and the coordinate count
        // (3 subscripts of `SymIdx<3, n>, Idx<m>`) is a read too -- the walk
        // below judges it. (It used to fall to the fresh-var catch-all and be
        // accepted with no real type.)
        (match arrTy.IndexTypes with
         | h :: _ when h.IxKind = IxKCompound -> true
         | _ -> tArgs.Length <= arrayCoordCount arrTy)
    if not applies then ValueNone
    else
    let read =
        // The coordinate walk's refusals FIRST: a read with no residual class
        // must not be reported as a tag clash of a subscript paired with the
        // wrong record.
        (match arrTy.IndexTypes with
         | h :: _ when h.IxKind = IxKCompound || h.IxKind = IxKSparse -> Ok ()
         | _ -> compactCoordWalk arrTy tArgs.Length |> Result.map ignore)
        |> Result.bind (fun () ->
        validateTabulatedIndex env arrTy tArgs)
        |> Result.bind (fun () ->
        foldEnumIdxLabels env arrTy tArgs
        |> Result.bind (fun tArgs ->
        checkArrayIndexTags env tFunc arrTy tArgs
        |> Result.bind (fun () ->
            let identity = match tFunc.Kind with TExprVar (_, _, id) -> id | _ -> None
            // Tabulated-head consumption: the FIRST slot is one rank-k axis
            // filled by ONE k-tuple at the IR level (classify/compoundRead
            // read the pinned/free split off it).
            //   COMPOUND: flat surface B(c0,...,c(k-1),t...) -- pack the
            //       first k args into a synthetic tuple; j = k always.
            //   SPARSE: tuple surface S((a,_)) arrives as-is; j <= k.
            // Remaining args consume the trailing regular slots.
            let headIsTabulated =
                match arrTy.IndexTypes with
                | h :: _ -> h.IxKind = IxKCompound || h.IxKind = IxKSparse
                | [] -> false
            if headIsTabulated then
                let headSlot = List.head arrTy.IndexTypes
                let trailingSlots = List.tail arrTy.IndexTypes
                let k = headSlot.Rank
                // Flat compound packing: first k args -> one synthetic full
                // tuple (k >= 2; a rank-1 axis keeps its bare scalar arg,
                // which the existing scalar path already consumes as j = 1).
                let tArgs =
                    if headSlot.IxKind = IxKCompound && k >= 2 && tArgs.Length >= k then
                        let coords = tArgs |> List.truncate k
                        let packed =
                            { (List.head coords) with
                                Kind = TExprTuple coords
                                Type = IRTTuple (coords |> List.map (_.Type)) }
                        packed :: (tArgs |> List.skip k)
                    else tArgs
                let firstArg = List.head tArgs
                // Wildcard form (full-arity tuple, `_` = free axes):
                // validateTabulatedIndex already enforced full arity + >=1
                // pinned coordinate. CONSUME the holes by rewriting each
                // TExprWildcard to a unit literal, so the wildcard-escape
                // scan sees a hole-free value and codegen reads the
                // pinned/free split directly off the tuple (unit is never a
                // valid coordinate); IRCompoundProject records only the count.
                let wildPositions =
                    match firstArg.Kind with
                    | TExprTuple elems ->
                        elems |> List.mapi (fun i e -> (i, e))
                              |> List.choose (fun (i, e) -> match e.Kind with TExprWildcard -> Some i | _ -> None)
                    | _ -> []
                let firstArg =
                    if List.isEmpty wildPositions then firstArg
                    else
                        match firstArg.Kind with
                        | TExprTuple elems ->
                            let elems' =
                                elems |> List.map (fun e ->
                                    match e.Kind with
                                    | TExprWildcard -> { e with Kind = TExprLit LitUnit; Type = IRTUnit }
                                    | _ -> e)
                            { firstArg with
                                Kind = TExprTuple elems'
                                Type = IRTTuple (elems' |> List.map (_.Type)) }
                        | _ -> firstArg
                let tArgs = firstArg :: List.tail tArgs
                // Trailing-dim wildcards: `B((...), _)` leaves the trailing
                // dim FREE, identical to omitting the arg (lex-sorted,
                // trailing-innermost layout). Dropped here so the
                // wildcard-escape scan sees no unconsumed hole; must form a
                // contiguous SUFFIX -- a wildcard BEFORE a supplied trailing
                // index frees an INTERIOR dim, which needs a data restructure
                // and is rejected.
                let keptRemaining, interiorTrailingHole =
                    let isWild (e: TypedExpr) = e.Kind.IsTExprWildcard
                    let rec split acc seenWild args =
                        match args with
                        | [] -> (List.rev acc, false)
                        | e :: rest when isWild e -> split acc true rest
                        | e :: rest ->
                            if seenWild then (List.rev acc, true)
                            else split (e :: acc) false rest
                    split [] false (List.tail tArgs)
                let tArgs = firstArg :: keptRemaining
                // The coordinates left free: the holes of the wildcard form, all
                // after a short (prefix) tuple, all after the first for a scalar
                // (rank-1 compound). validateTabulatedIndex already
                // rejected the malformed shapes, so this is well-formed here.
                let free =
                    if not (List.isEmpty wildPositions) then wildPositions
                    else
                        match env.Shared.Subst.Resolve firstArg.Type with
                        | IRTTuple tys -> [ tys.Length .. k - 1 ]
                        | _ -> [ 1 .. k - 1 ]
                // Parent IR reference for the residual extent carrier: a
                // plain variable, or IRLitUnit placeholder for a non-var
                // parent (field access, chained residual) -- harmless since
                // codegen reads the ACTUAL array expr at the IRIndex site;
                // the carrier is only consulted for pass-throughs and
                // tryEvalIntIR (which returns None for it, correctly).
                let parentIR =
                    match tFunc.Kind with
                    | TExprVar (_, vid, _) -> IRVar (vid, headTy)
                    | _ -> IRLit IRLitUnit
                let residualFragment =
                    tabulatedResidualType headSlot parentIR free (fun () -> env.Shared.Builder.FreshId())
                // Remaining args after the compound tuple consume trailing slots.
                let remainingArgs = List.tail tArgs
                let trailingRemaining =
                    if remainingArgs.Length <= List.length trailingSlots then
                        trailingSlots |> List.skip remainingArgs.Length
                    else trailingSlots  // (validateTabulatedIndex/arity guard covers over-supply)
                let finalSlots = residualFragment @ trailingRemaining
                if interiorTrailingHole then
                    Error (WildcardErr "A wildcard `_` among the trailing indices of a compound array must come AFTER all supplied trailing indices (a free interior trailing dimension would require restructuring the trailing blocks). Reorder, or leave the trailing dims free by omitting them.")
                elif List.isEmpty finalSlots then
                    Ok (mkTyped (TExprIndex (tFunc, tArgs, identity)) arrTy.ElemType)
                else
                    Ok (mkTyped (TExprIndex (tFunc, tArgs, identity))
                                (mkArrayLike { arrTy with IndexTypes = finalSlots }))
            else
                // COORDINATES, NOT RECORDS (compactCoordWalk, already judged
                // above): the records after the supplied coordinates are the
                // view.
                match compactCoordWalk arrTy tArgs.Length with
                | Error e -> Error e
                | Ok [] ->
                    Ok (mkTyped (TExprIndex (tFunc, tArgs, identity)) arrTy.ElemType)
                | Ok remaining ->
                    Ok (mkTyped (TExprIndex (tFunc, tArgs, identity))
                                (mkArrayLike { arrTy with IndexTypes = remaining })))))
    ValueSome read

/// Attempt 8 of dispatchAppOrIndex (a head that is neither an array nor a function): a halo
/// window read.
// A HALO WINDOW READ `w(o)` whose window is already known (a seeded
// kernel parameter): the neighbour's position (haloWindowReadType). A
// window still open when its read was typed is settled the same way when
// it is bound (dischargeArrowApp).
let private tryHaloWindowRead (env: TypeEnv) (tFunc: TypedExpr) (tArgs: TypedExpr list) (headTy: IRType)
                              : TypeResult<TypedExpr> voption =
    match headTy with
    | IRTIdxTagged (_, IRefNamed tag) when tArgs.Length = 1 && (haloWindowReadType env tag).IsSome ->
        ValueSome (Ok (mkTyped (TExprApp (tFunc, tArgs)) (haloWindowReadType env tag).Value))
    | _ -> ValueNone

/// The last attempt of dispatchAppOrIndex, reached when no other recognised the head: a head
/// that cannot take arguments is refused; anything else is applied to a fresh result.
let private applyUnknownHead (env: TypeEnv) (tFunc: TypedExpr) (tArgs: TypedExpr list) : TypeResult<TypedExpr> =
    match nonCallableHead env tFunc with
    | Some t when not (List.isEmpty tArgs) -> Error (InvalidApplication t)
    | _ ->
    // THE WRONG BRACKET (design-finding note 7, owner ruling 2026-12-19): a
    // tuple's components and a pack's elements are read with `[]`; `()` is
    // an array subscript or a call. `t(1)` on a tuple used to check and fail
    // in g++ (BL9002), `args(0)` on a pack in IR validation (BL6001).
    match IR.stripUnits (env.Shared.Subst.Resolve tFunc.Type) with
    | IRTTuple _ when not (List.isEmpty tArgs) ->
        if tFunc.Span.StartLine > 0 then setCurrentExprSpan tFunc.Span
        Error (TupleParenErr "a tuple's component is read with square brackets: write `t[k]` (k an integer literal). Parentheses subscript an array or call a function.")
    | IRTPoly _ when not (List.isEmpty tArgs) ->
        if tFunc.Span.StartLine > 0 then setCurrentExprSpan tFunc.Span
        Error (TupleParenErr "an element of a `Poly` pack is read with square brackets: write `args[k]`. Parentheses subscript an array or call a function.")
    | _ ->
    let retTy = env.Shared.Subst.Fresh()
    Ok (mkTyped (TExprApp (tFunc, tArgs)) retTy)

/// The call's arguments as the judgment sees them (dispatchAppOrIndex, attempt 7).
let private prepareCallArgs (env: TypeEnv) (tFunc: TypedExpr) (paramTys: IRType list) (tArgs: TypedExpr list)
                            : TypeResult<TypedExpr list> =
    // THE RETIRED REGROUP first (owner ruling 2026-12-20): `g(b, c)` against
    // `g(t: Tuple<2>)` used to be one argument, the pair; it is refused,
    // naming the grouping (`g((b, c))`). No-op unless the callee declares a
    // tuple parameter AND only the old regroup could read the arguments.
    let calleeName =
        match tFunc.Kind with
        | TExprVar (n, _, _) -> n
        | _ -> "f"
    match retiredRegroupRefusal env calleeName paramTys tArgs with
    | Some e ->
        if tFunc.Span.StartLine > 0 then setCurrentExprSpan tFunc.Span
        Error e
    | None ->
    // A value of an INTEGER EnumIdx handed to a GENERIC parameter (`x: T`)
    // is OBSERVED, as its key: the body computes on `T` (`x + 1`, `x > y`)
    // and an instance at the EnumIdx itself would compute on the positions
    // that represent the keys (D2). The argument is spelled `Int64(v)`, so
    // the call's instance is an Int64 one.
    let tArgs =
        tArgs |> List.mapi (fun i (a: TypedExpr) ->
            match List.tryItem i paramTys |> Option.map (fun p -> IR.stripUnits (env.Shared.Subst.Resolve p)),
                  IR.stripUnits (env.Shared.Subst.Resolve a.Type) with
            | Some (IRTInfer pv), IntTaggedIndex tag
                when env.Shared.Subst.IsPolymorphicId pv && (intEnumKeysOfTag env tag).IsSome ->
                mkTypedSpan (TExprUnaryOp (OpCast "Int64", a)) (IRTScalar ETInt64) a.Span
            | _ -> a)
    // ...an ARRAY of such values at a parameter declared an array of plain
    // integers: its written values (observeKeyArraysAtIntegerParams).
    match observeKeyArraysAtIntegerParams env tFunc paramTys tArgs with
    | Error e -> Error e
    | Ok tArgs ->
    // ...and an ARRAY of such values, at a parameter the callee observes:
    // the call of the callee's array instance at it (enumKeyArrayInstanceOf,
    // applyFunction), or, for a callee with no instance, its keys
    // (observeEnumKeyArrayArgs, R3).
    match enumKeyArrayInstanceOf env tFunc paramTys tArgs with
    | Some _ -> Ok tArgs
    | None -> observeEnumKeyArrayArgs env tFunc paramTys tArgs

/// The TUPLE INSTANCE a call is the call of, if any (dispatchAppOrIndex,
/// attempt 7): a width-only `Tuple<N>` parameter of the callee (or one its body
/// hands to such a parameter) handed a tuple of width N whose type is settled -- the call of the declaration's instance
/// at that tuple, judged against the instance alone (design-finding note 7:
/// `Tuple<N>` is a partial type, its components decided per use). The
/// generic declaration is never judged against such a call, so no call's
/// component types reach the next one. A tuple still holding an open
/// variable keeps the generic judgment; the module-end pass re-targets it
/// (arrowArrayArgs). An instance's own fixed positions are not re-fixed.
let private tupleInstanceOf (env: TypeEnv) (tFunc: TypedExpr) (tArgs: TypedExpr list) =
    match calleeDeclId env tFunc with
    | Some fid ->
        (match env.Shared.ArrowDeclSources.TryGetValue fid with
         | true, (_, _, baseFixed, _) ->
             let arrays =
                 tupleDecidedParams env fid
                 |> List.filter (fun (i, _) -> not (baseFixed.ContainsKey i))
                 |> List.choose (tupleDecidedArg env tArgs)
                 |> List.filter (fun (_, t) -> freeInferVars env.Shared.Subst t |> Set.forall env.Shared.Subst.IsPolymorphicId)
             if arrays.IsEmpty then None else Some (fid, Map.ofList arrays)
         | _ -> None)
    | None -> None

/// The types a call fixes in the instance of FuncMixedRankParams, and the ragged
/// arrays it hands to generic parameters (G1080), or None when it needs no instance.
/// Of a recorded parameter EVERY array argument is fixed, since the body computes on
/// them together. Two bare parameters handed values of two ranks -- a number and an
/// array at a pair the body joins (FuncMixedRankPairs), or at one variable, a letter
/// written twice (`a: T, b: T`) or made one by the body -- are fixed with them: a bare
/// parameter takes its value whole (formalism 5.1; the owner's ruling of 2026-12-25 on
/// G1143). Two arrays of two ranks at one written letter stay refused. An argument still open keeps the generic declaration; the
/// module-end pass (retargetArrowCalls) asks again.
let private wholeArrayInstanceOf (env: TypeEnv) (tFunc: TypedExpr) (fid: IRId) (tArgs: TypedExpr list) : (IRId * Map<int, IRType>) option =
    let subst = env.Shared.Subst
    let paramTys = match IR.stripUnits (subst.Resolve tFunc.Type) with FuncElem (ps, _) -> ps | _ -> []
    match env.Shared.ArrowDeclSources.TryGetValue fid with
    | true, (srcDecl, _, baseFixed, _) when srcDecl.Params.Length >= tArgs.Length && paramTys.Length >= tArgs.Length ->
        let written (i: int) =
            match srcDecl.Params[i].Type with
            | Some (TyVar (n, _)) | Some (TyNamed (n, _)) | Some (TyAbstractArray ((TyVar (n, _) | TyNamed (n, _)), _, _)) -> Some n
            | _ -> None
        let arrays =
            tArgs |> List.indexed |> List.choose (fun (i, a) ->
                match IR.stripUnits (subst.Resolve a.Type) with
                | ArrayElem at when not (baseFixed.ContainsKey i) && not (writtenCell srcDecl.Params[i].Type) -> Some (i, at)
                | _ -> None)
        let mixed =
            match env.Shared.FuncMixedRankParams.TryGetValue fid with
            | true, recorded ->
                arrays |> List.exists (fun (i, at) -> recorded |> Map.tryFind i |> Option.exists (fun k -> k <> at.IndexTypes.Length))
            | _ -> false
        // (0: one number, a literal one included; None: not known, or no number.)
        let cellOfSignature (v: int) =
            env.CurrentSignature |> List.exists (fun t ->
                match IR.stripUnits (subst.Resolve t) with
                | ArrayElem at -> IR.stripUnits (subst.Resolve at.ElemType) = IRTInfer v
                | _ -> false)
        let rankAt (i: int) =
            match IR.stripUnits (subst.Resolve tArgs[i].Type) with
            | ArrayElem at -> Some at.IndexTypes.Length
            | IRTScalar _ -> Some 0
            | IRTIdxTagged (inner, _) when (IR.stripUnits (subst.Resolve inner)).IsIRTScalar -> Some 0
            | IRTInfer v when (subst.GetLiteralDefault v).IsSome || subst.IsCellVariable v || cellOfSignature v -> Some 0
            | IRTInfer v -> subst.GetArityConstraint v |> Option.filter (fun k -> k >= 1)
            | _ -> None
        // A parameter of a bare variable's type, and the variable.
        let bareVar (i: int) =
            if baseFixed.ContainsKey i || (writtenCell srcDecl.Params[i].Type && rankAt i <> Some 0) then None
            else
                match IR.stripUnits (subst.Resolve paramTys[i]) with
                | IRTInfer v when subst.GetArityConstraint v |> Option.forall (fun k -> k < 1) -> Some v
                | _ -> None
        let twoRanks (i: int) (j: int) =
            match rankAt i, rankAt j with
            | Some a, Some b -> a <> b && min a b = 0
            | _ -> false
        // The width a literal, or an array literal of them, has so far.
        let rec literalCells (e: TypedExpr) : ElemType option =
            match e.Kind with
            | TExprArrayLit (cells, _) ->
                (match cells |> List.map literalCells with
                 | first :: rest when rest |> List.forall ((=) first) -> first
                 | _ -> None)
            | _ -> literalOnlyElem subst e
        // Values at one variable have one element type: where the two known ones differ the
        // call is refused at the argument (firstAbstractVarConflict), a literal's class told
        // by its spelling.
        let elementsMeet (i: int) (j: int) =
            let element (t: IRType) =
                let of' (t: IRType) =
                    match IR.stripUnits (subst.Resolve t) with
                    | IRTScalar et -> Some (et, false)
                    | IRTInfer v -> subst.GetLiteralDefault v |> Option.map (fun et -> (et, true))
                    | _ -> None
                match IR.stripUnits (subst.Resolve t) with
                | ArrayElem at -> of' at.ElemType
                | t -> of' t
            let literal (i: int) = (literalCells tArgs[i]).IsSome
            match element tArgs[i].Type, element tArgs[j].Type with
            | Some (a, la), Some (b, lb) when bareVar i = bareVar j ->
                a = b || ((la || lb || literal i || literal j) && litClassOf a = litClassOf b)
            | _ -> true
        let joinedArgs =
            let positions = [ 0 .. tArgs.Length - 1 ]
            let recorded = match env.Shared.FuncMixedRankPairs.TryGetValue fid with | true, ps -> ps | _ -> []
            let onePlace (i: int) (j: int) =
                i < j && (bareVar i).IsSome && (bareVar i = bareVar j || List.contains (i, j) recorded)
            List.allPairs positions positions
            |> List.filter (fun (i, j) -> onePlace i j && twoRanks i j && elementsMeet i j)
            |> List.collect (fun (i, _) ->
                // (with every parameter of the same variable: one letter's are fixed together)
                let v = bareVar i
                positions |> List.filter (fun k ->
                    k = i || bareVar k = v || List.contains (min i k, max i k) recorded))
            |> List.distinct
        // (A grouped array is no argument at all: the back end's BL7004.)
        let ragged (at: IRArrayType) =
            at.IndexTypes |> List.exists (fun ix -> isRaggedRowKind ix.IxKind)
            && not (at.IndexTypes |> List.exists (fun ix -> ix.IxKind = IxKGroupMember || ix.IxKind = IxKGroupOuter))
        // A generic parameter that takes the array's rank: an instance changes no rank
        // the generic declaration asks for (a dense array of that rank is refused too).
        let takes (i: int) (rank: int) =
            (srcDecl.Params[i].Type.IsNone || (written i).IsSome)
            && (match IR.stripUnits (subst.Resolve paramTys[i]) with
                | ArrayElem p -> p.IndexTypes.Length = rank
                | IRTInfer v -> subst.GetArityConstraint v |> Option.forall ((=) rank)
                | _ -> false)
        // One letter at one rank is one type here, and rows of their own lengths are no
        // rectangle's: a ragged array beside a dense one at it is refused.
        arrays |> List.iter (fun (i, at) ->
            if ragged at && takes i at.IndexTypes.Length then
                match arrays |> List.tryFind (fun (j, bt) -> not (ragged bt) && bt.IndexTypes.Length = at.IndexTypes.Length
                                                             && subst.Resolve paramTys[j] = subst.Resolve paramTys[i]) with
                | Some (j, _) ->
                    if tArgs[j].Span.StartLine > 0 then setCurrentExprSpan tArgs[j].Span
                    raise (TypeErrorRaised (TypeMismatchErr $"arguments {i + 1} and {j + 1} of '{srcDecl.Name}' are of one declared type, and argument {i + 1} has rows of their own lengths (a ragged array) where argument {j + 1} is a rectangle: declare the two parameters with different letters (`r: T^2, s: U^2`)", None))
                | None -> ())
        let wanted =
            if mixed || not joinedArgs.IsEmpty then List.map fst arrays @ joinedArgs |> List.distinct
            else arrays |> List.filter (fun (i, at) -> ragged at && takes i at.IndexTypes.Length) |> List.map fst
        if wanted.IsEmpty then None
        else
            // A literal takes the width of an argument of the same letter or variable,
            // else its default: the instance is checked at a settled type.
            let related (i: int) (j: int) =
                i <> j
                && ((written i).IsSome && written i = written j
                    || not (Set.isEmpty (Set.intersect (freeInferVars subst (subst.Resolve paramTys[i])) (freeInferVars subst (subst.Resolve paramTys[j])))))
            let widthOf (t: IRType) =
                let scalarOf (t: IRType) = match IR.stripUnits (subst.Resolve t) with IRTScalar et -> Some et | _ -> None
                match IR.stripUnits (subst.Resolve t) with
                | ArrayElem at -> scalarOf at.ElemType
                | t -> scalarOf t
            for i in wanted do
                for v in freeInferVars subst (subst.Resolve tArgs[i].Type) do
                    match subst.GetLiteralDefault v with
                    | Some width ->
                        let settled =
                            [ 0 .. tArgs.Length - 1 ] |> List.tryPick (fun j -> if related i j then widthOf tArgs[j].Type else None)
                        (match settled with
                         | Some et when litClassOf et = litClassOf width -> unify subst (IRTInfer v) (IRTScalar et)
                         | _ -> unify subst (IRTInfer v) (IRTScalar width))
                        |> ignore
                    | None -> ()
            // (An array literal's cells are typed at their default already: beside a related
            // argument the parameter takes that one's width, which the literal then meets.)
            let fixedTys =
                wanted |> List.map (fun i ->
                    let t = subst.Resolve tArgs[i].Type
                    match t, literalCells tArgs[i] with
                    | ArrayElem at, Some width ->
                        let settled =
                            [ 0 .. tArgs.Length - 1 ] |> List.tryPick (fun j ->
                                if related i j && (literalCells tArgs[j]).IsNone then widthOf tArgs[j].Type else None)
                        (match settled with
                         | Some et when litClassOf et = litClassOf width -> (i, mkArrayLike { at with ElemType = IRTScalar et })
                         | _ -> (i, t))
                    | _ -> (i, t))
            // (A joined argument over the enclosing declaration's own element is as settled as
            // it will be: the instance is generic in it, checkArrowVariant.)
            let settled (t: IRType) =
                freeInferVars subst t |> Set.forall (fun v -> not joinedArgs.IsEmpty && subst.IsPolymorphicId v)
            if fixedTys |> List.exists (fun (_, t) -> not (settled t)) then None
            else Some (fid, Map.ofList fixedTys)
    | _ -> None

/// The rank instance a call is the call of, if any (dispatchAppOrIndex, attempt 7).
let private rankInstanceOf (env: TypeEnv) (tFunc: TypedExpr) (tArgs: TypedExpr list) =
    match calleeDeclId env tFunc with
    | Some fid when env.Shared.ArrowDeclSources.ContainsKey fid ->
        (match env.Shared.FuncRankGenericParams.TryGetValue fid with
         | true, decided ->
             let arrays =
                 decided |> Map.toList |> List.choose (fun (i, r) ->
                     if i < tArgs.Length then
                         let t = env.Shared.Subst.Resolve (List.item i tArgs).Type
                         match IR.stripUnits t with
                         | ArrayElem at when at.IndexTypes.Length <> r
                                             && Set.isEmpty (freeInferVars env.Shared.Subst t) -> Some (i, t)
                         | _ -> None
                     else None)
             if arrays.IsEmpty then wholeArrayInstanceOf env tFunc fid tArgs else Some (fid, Map.ofList arrays)
         | _ -> wholeArrayInstanceOf env tFunc fid tArgs)
    | _ -> None

// POINT THE CARET AT THE ARGUMENT THE MESSAGE NAMES. `currentExprSpan`
// is stamped by `inferExpr` on entry to EVERY node and the last stamp
// wins (TypeEnv.locateError), so by the time these checks run it holds
// the LAST argument inferred -- the text said "argument 4" while the
// caret underlined argument 8 (`examples/lswosa.blade`'s BL3010, and
// every other argument-indexed refusal below shares the defect). Each
// check already knows the offending index; re-stamp before building the
// error so the two agree. No-op when the argument carries no span
// (synthesized nodes), which leaves the previous behaviour intact.
let private atArgOf (tArgs: TypedExpr list) (i: int) =
    if i >= 0 && i < tArgs.Length then
        let s = (List.item i tArgs).Span
        if s.StartLine > 0 then setCurrentExprSpan s

/// The call judgment's irreps / block-spec clash (see judgeCall's ladder).
let private irrepsClashOf (env: TypeEnv) (paramTys: IRType list) (tArgs: TypedExpr list) =
    let n = min paramTys.Length tArgs.Length
    List.zip (List.truncate n paramTys) (List.truncate n tArgs)
    |> List.mapi (fun i pair -> (i, pair))
    |> List.tryPick (fun (i, (pTy, arg)) ->
        match env.Shared.Subst.Resolve pTy, env.Shared.Subst.Resolve arg.Type with
        | ArrayElem pa, ArrayElem aa when pa.IndexTypes.Length = aa.IndexTypes.Length ->
            List.zip pa.IndexTypes aa.IndexTypes
            |> List.tryPick (fun (pi, ai) ->
                match pi.Tag, ai.Tag with
                | Some (BlockSpecTag _), Some (BlockSpecTag _) when indexPairIncompatible pi ai ->
                    Some (i, pi, ai)
                | _ -> None)
        | _ -> None)

/// The call judgment's per-slot rank clash (see judgeCall's ladder).
let private indexRankClashOf (env: TypeEnv) (paramTys: IRType list) (tArgs: TypedExpr list) =
    let n = min paramTys.Length tArgs.Length
    List.zip (List.truncate n paramTys) (List.truncate n tArgs)
    |> List.mapi (fun i pair -> (i, pair))
    |> List.tryPick (fun (i, (pTy, arg)) ->
        match env.Shared.Subst.Resolve pTy, env.Shared.Subst.Resolve arg.Type with
        | ArrayElem pa, ArrayElem aa when pa.IndexTypes.Length = aa.IndexTypes.Length ->
            List.zip pa.IndexTypes aa.IndexTypes
            |> List.mapi (fun slot pair -> (slot, pair))
            |> List.tryPick (fun (slot, (pi, ai)) ->
                if indexRankDiffers pi ai then Some (i, slot, pi, ai) else None)
        | _ -> None)

/// The unit signature a slot's type or a value's type carries -- an array's is its element's --
/// and whether that type is KNOWN: the strict quantity check below must not refuse a type that is
/// still an unresolved inference variable (a kernel body calling a helper before its parameters
/// are bound).
let internal slotUnitSig (env: TypeEnv) (t: IRType) : UnitSig option * bool =
    match env.Shared.Subst.Resolve t with
    | ArrayElem at ->
        let e = env.Shared.Subst.Resolve at.ElemType
        (IR.getUnits e, not e.IsIRTInfer)
    | IRTInfer _ -> (None, false)
    | resolved -> (IR.getUnits resolved, true)

/// STRICT quantity slots (BL3010): a parameter declared with a QUANTITY (Nominal = Some) rejects
/// any CONCRETE value not carrying that nominal -- bare and structurally dimensioned ones alike;
/// the caller must ascribe. A structural (None) parameter refuses nothing here. The one judgment
/// for a call's argument, a kernel's row, a `<$>` stage's cell, and each member of a tuple in any
/// of them (tupleMemberClash).
let internal quantitySlotClash (env: TypeEnv) (where: string) (paramTy: IRType) (valueTy: IRType) : TypeError option =
    match slotUnitSig env paramTy, slotUnitSig env valueTy with
    | (Some pu, _), (vu, true) when pu.Nominal.IsSome
                                    && (match vu with Some v -> v.Nominal <> pu.Nominal | None -> true) ->
        let got =
            match vu with
            | None -> "bare (it carries no unit signature)"
            | Some v ->
                match v.Nominal with
                | Some qn -> $"the quantity '{qn}'"
                | None -> $"structurally dimensioned ({ppUnitSig v})"
        Some (QuantityArgMismatch (where, pu.Nominal.Value, got))
    | _ -> None

/// Two signatures that both exist and disagree: other dimensions or another quantity (BL3006), or
/// one dimension at two MAGNITUDES. Passing a value is a seam that inserts no factor, so the
/// difference is named instead of handing the callee a raw number in the wrong magnitude.
let internal unitSlotClash (env: TypeEnv) (where: string) (paramTy: IRType) (valueTy: IRType) : TypeError option =
    match slotUnitSig env paramTy, slotUnitSig env valueTy with
    | (Some pu, _), (Some vu, _) when not (unitCompatible pu vu) ->
        Some (UnitMismatch (where, ppUnitSig pu, ppUnitSig vu))
    | (Some pu, _), (Some vu, _) when not (unitSameScale pu vu) ->
        Some (UnitMagnitudeErr $"{where} expects {ppUnitSig pu} but got {ppUnitSig vu}: same dimensions, magnitudes differing by the factor {ppUnitScale (unitConversionFactor vu pu)}")
    | _ -> None

/// THE MEMBERS OF A TUPLE PARAMETER (G636). A whole tuple carries no signature, so a judgment that
/// reads one off the parameter says nothing about its members: this hands `judge` each member
/// beside the member it meets, at every depth, and through an array whose cells are tuples. `where`
/// names the argument; a member is `<where>, component k`, with its spelling (`p[1]`) when the
/// source names the parameter. Widths that disagree are unify's to report.
let internal tupleMemberClash (env: TypeEnv) (judge: string -> IRType -> IRType -> TypeError option)
                              (where: string) (name: string option) (paramTy: IRType) (valueTy: IRType) : TypeError option =
    let rec go (where: string) (path: string option) (p: IRType) (v: IRType) : TypeError option =
        match env.Shared.Subst.Resolve p, env.Shared.Subst.Resolve v with
        | IRTTuple ps, IRTTuple vs when ps.Length = vs.Length ->
            List.zip ps vs
            |> List.indexed
            |> List.tryPick (fun (j, (pm, vm)) ->
                let where = $"{where}, component {j + 1}"
                let path = path |> Option.map (fun n -> $"{n}[{j}]")
                let shown = match path with Some n -> $"{where} (`{n}`)" | None -> where
                judge shown pm vm |> Option.orElseWith (fun () -> go where path pm vm))
        | ArrayElem pa, ArrayElem va -> go where None pa.ElemType va.ElemType
        | _ -> None
    go where name paramTy valueTy

/// A judgment of one slot: the parameter itself, then its members. `label` (the argument's name in
/// the message and the parameter's spelling) is asked for only when there is a refusal to write.
let internal slotAndMembersClash (env: TypeEnv) (judge: string -> IRType -> IRType -> TypeError option)
                                 (label: unit -> string * string option) (paramTy: IRType) (valueTy: IRType) : TypeError option =
    let clash (where: string, name: string option) =
        judge where paramTy valueTy
        |> Option.orElseWith (fun () -> tupleMemberClash env judge where name paramTy valueTy)
    if (clash ("", None)).IsNone then None else clash (label ())

/// The names a callee's declaration (or a lambda) gives its parameters, for a message; [] when the
/// head names neither.
let internal calleeParamNames (env: TypeEnv) (tFunc: TypedExpr) : string list =
    match argLambdaInfo env tFunc with
    | Some li -> li.Params |> List.map (_.Name)
    | None ->
        match calleeDeclId env tFunc |> Option.map env.Shared.FuncParamNames.TryGetValue with
        | Some (true, names) -> names
        | _ -> []

/// Parameter `i`'s name as the callee's source wrote it; a synthesized `__` name is not shown.
let internal calleeParamName (env: TypeEnv) (tFunc: TypedExpr) (i: int) : string option =
    List.tryItem i (calleeParamNames env tFunc) |> Option.filter (fun n -> not (n.StartsWith "__"))

/// One label per ROW a kernel lambda takes: the argument, and the parameter's spelling when the
/// source wrote one. The wrapper a named function is applied by (etaExpandFunctionKernel,
/// `lambda(__k) -> f(__k)`) reads as the function; a tuple parameter expanded into rows
/// (buildApplyInfo: `__tp..` parameters, the body opening with `let p = (__tp.., ..)`) reads as
/// the one parameter it is, each row a member of it. A synthesized name is not shown.
let internal kernelRowLabels (env: TypeEnv) (li: TypedLambdaInfo) : (string * string option) list =
    let rec opened (e: TypedExpr) (packs: Map<IRId, IRId * string * int>) =
        match e.Kind with
        | TExprLet (name, vid, { Kind = TExprTuple items }, body) ->
            let member' (acc: Map<IRId, IRId * string * int>) (j: int, item: TypedExpr) =
                match item.Kind with
                | TExprVar (n, id, _) when n.StartsWith "__tp" -> Map.add id (vid, name, j) acc
                | _ -> acc
            opened body (List.indexed items |> List.fold member' packs)
        | TExprLet (_, _, _, body) -> opened body packs
        | _ -> (e, packs)
    let (core, packs) = opened li.Body Map.empty
    let wrapped =
        match core.Kind with
        | TExprApp (f, args) ->
            List.indexed args
            |> List.choose (fun (i, a) ->
                match a.Kind, calleeParamName env f i with
                | TExprVar (n, _, _), Some source when n.StartsWith "__k" -> Some (n, source)
                | _ -> None)
            |> Map.ofList
        | _ -> Map.empty
    let shown (name: string) =
        let source = Map.tryFind name wrapped |> Option.defaultValue name
        if source.StartsWith "__" then None else Some source
    let label (seen: IRId list) (p: TypedParam) =
        match Map.tryFind p.VarId packs with
        | Some (owner, name, j) ->
            let seen = if List.contains owner seen then seen else owner :: seen
            let where = $"argument {seen.Length}, component {j + 1}"
            (match shown name with
             | Some n -> (($"{where} (`{n}[{j}]`)", Some $"{n}[{j}]"), seen)
             | None -> ((where, None), seen))
        | None ->
            let seen = p.VarId :: seen
            (($"argument {seen.Length}", shown p.Name), seen)
    List.mapFold label [] li.Params |> fst

/// The label of parameter `i` of a kernel in a slot (kernelRowLabels), whatever its spelling.
let internal kernelSlotLabel (env: TypeEnv) (tKernel: TypedExpr) (i: int) : string * string option =
    let written =
        match argLambdaInfo env tKernel with
        | Some li -> List.tryItem i (kernelRowLabels env li)
        | None -> None
    written |> Option.defaultWith (fun () ->
        ($"argument {i + 1}", calleeParamName env tKernel i))

/// A kernel slot whose parameter meets its cell by `unify`: a unit refusal inside a TUPLE cell
/// names the member (tupleMemberClash). A plain parameter's refusal, and every other one, is
/// returned as it was.
let internal nameMemberClash (env: TypeEnv) (label: unit -> string * string option) (paramTy: IRType) (cell: IRType)
                             (r: TypeResult<unit>) : TypeResult<unit> =
    match r with
    | Error (UnitMismatch _ | UnitMagnitudeErr _) ->
        let (where, name) = label ()
        (match tupleMemberClash env (unitSlotClash env) where name paramTy cell with
         | Some e -> Error e
         | None -> r)
    | _ -> r

/// The call judgment's unit clash, in three stages (see judgeCall's ladder). Its refusals stamp
/// the span of the argument they name as they are found.
let private unitClashOf (env: TypeEnv) (tFunc: TypedExpr) (paramTys: IRType list) (tArgs: TypedExpr list) =
    let atArg (i: int) = atArgOf tArgs i
    let unitClash =
        let n = min paramTys.Length tArgs.Length
        // Incompatible units, then another magnitude, then the strict quantity slot.
        let judge (where: string) (pTy: IRType) (aTy: IRType) =
            unitSlotClash env where pTy aTy
            |> Option.orElseWith (fun () -> quantitySlotClash env where pTy aTy)
        List.zip (List.truncate n paramTys) (List.truncate n tArgs)
        |> List.indexed
        |> List.tryPick (fun (i, (pTy, arg)) ->
            let clash = judge $"argument {i + 1}" pTy arg.Type
            if clash.IsSome then atArg i
            clash)
    // INTO A TUPLE ARGUMENT. Every check above reads
    // `IR.getUnits` / `ArrayElem` off the argument AS A WHOLE, and both
    // answer "nothing here" for an `IRTTuple` -- so with a COMPONENT-TYPED
    // tuple parameter (`Tuple<U^1, T<time>^1>`, or the identical written
    // `(U^1, T<time>^1)`) a wrong unit or a wrong shape INSIDE a component
    // was invisible at this seam and surfaced as a g++ failure. Written
    // component types exist precisely so that they can be checked, so each
    // gets the judgements its top-level twin gets, at every depth (G636:
    // before it one level, and the units' incompatibility alone).
    //
    // Folded into `unitClash` rather than added as a fifth clash so the
    // arm structure below is untouched; the top-level verdict still wins.
    //
    // Only when the widths already agree -- a width disagreement is unify's
    // ordinary equal-length `IRTTuple` refusal and reads better from there. A
    // `Tuple<N>` parameter's element slots are fresh inference variables, so
    // the width-only spelling keeps exactly today's behaviour and only the
    // written spelling gains the check.
    let unitClash =
        match unitClash with
        | Some _ -> unitClash
        | None ->
            let n = min paramTys.Length tArgs.Length
            let shapeOf t =
                match env.Shared.Subst.Resolve t with
                | ArrayElem at -> (at.IndexTypes.Length, env.Shared.Subst.Resolve at.ElemType)
                | r -> (0, r)
            // "Concrete" must see through the UNIT wrapper. A `T<day>^1`
            // annotation produces an inference variable wearing a unit
            // (`IRTUnitAnnotated(IRTInfer _, day)`), and a bare `IRTInfer`
            // test reads that as concrete -- so the rank comparison below
            // fired against a rank inference had not determined yet and
            // rejected a correct program. The identical program without
            // units passed, which is the tell: units must not decide
            // whether a type is known, only what it measures.
            let isConcrete t = not (IR.stripUnits (env.Shared.Subst.Resolve t)).IsIRTInfer
            let judgeMember (where: string) (pc: IRType) (ac: IRType) =
                unitSlotClash env where pc ac
                |> Option.orElseWith (fun () ->
                    let (pr, _) = shapeOf pc
                    let (ar, ae) = shapeOf ac
                    if isConcrete pc && isConcrete ae && pr <> ar then
                        Some (TypeMismatchErr (sprintf
                                "%s: the parameter component is declared %s (rank %d) but the argument component is %s (rank %d). A call site performs no conversion between these -- pass a value of the declared type, or change the declared component type."
                                where (ppIRType (env.Shared.Subst.Resolve pc)) pr
                                (ppIRType (env.Shared.Subst.Resolve ac)) ar))
                    else None)
                |> Option.orElseWith (fun () -> quantitySlotClash env where pc ac)
            List.zip (List.truncate n paramTys) (List.truncate n tArgs)
            |> List.indexed
            |> List.tryPick (fun (i, (pTy, arg)) ->
                if (tupleMemberClash env judgeMember "" None pTy arg.Type).IsNone then None
                else
                    atArg i
                    tupleMemberClash env judgeMember $"argument {i + 1}" (calleeParamName env tFunc i) pTy arg.Type)
    // THE CALLEE'S UNIT DEMANDS (UnitScheme): a generic body that adds, compares
    // or branches between two parameters demands their units agree, and the call is
    // where the units are known.
    // `add(x: T^0, y: T^0) = x + y` applied to meters and seconds was
    // accepted (and typed assignable to anything) before this.
    let unitClash =
        unitClash |> Option.orElseWith (fun () ->
            match unitSchemeOf env tFunc with
            | Some scheme when not (scheme.Demands.IsEmpty && scheme.Roots.IsEmpty) ->
                let callee = match tFunc.Kind with TExprVar (nm, _, _) -> nm | _ -> "the lambda"
                (match unitSchemeAt callee scheme (tArgs |> List.map (argumentUnit env)) with
                 | Error e -> Some e
                 | Ok _ -> None)
            | _ -> None)
    unitClash

// The callee NAME through the application spine, plus how many arguments
// earlier groups already consumed -- which is what turns a DECLARED
// parameter position into a position in THIS group, so a curried
// `f(a)(b)` reaches the check too. Shared by the two checks that read a
// name-keyed table of the callee's declaration: mutClash (write
// permission) and coIterClash (co-iteration extent agreement).
let rec private appRootAndOffset (t: TypedExpr) : (string * int) option =
    match t.Kind with
    | TExprVar (name, _, _) -> Some (name, 0)
    | TExprApp (f, args) ->
        appRootAndOffset f |> Option.map (fun (n, off) -> (n, off + List.length args))
    | _ -> None

// The DECLARATION the application spine's root names (binder id, through
// `let` aliases), which keys the callee's recorded facts.
let private appRootDeclId (env: TypeEnv) (tFunc: TypedExpr) : IRId =
    let rec rootOf (t: TypedExpr) =
        match t.Kind with
        | TExprVar _ -> Some t
        | TExprApp (f, _) -> rootOf f
        | _ -> None
    rootOf tFunc |> Option.bind (calleeDeclId env) |> Option.defaultValue -1

// mutClash (BL4005) - WRITE PERMISSION, the one check here about the
// caller's binding form rather than its type. A `mut` parameter writes
// back into the caller's array, so the caller must hold write access
// to grant it: formalism 2.7 lists only `let mut x = e` as passable to
// a `mut` param. Nothing enforced that, and the damage was
// shape-dependent rather than merely absent -- a plain `let` passed
// directly WAS mutated in some call shapes and silently was not in
// others, so the binding form promised one thing and the program did
// whichever the call shape happened to produce.
//
// Keyed on the callee NAME through the application spine, so a curried
// call reaches it: `f(a)(b)` arrives here with `f(a)` as the head, and
// `appRootAndOffset` recovers both the root name and how many
// arguments earlier groups already consumed, which is what turns a
// declared position into a position in THIS group.
//
// Forwarding one `mut` parameter into another is exactly the case that
// must keep working: a `mut` param binds MutPassable, so it satisfies
// the same predicate a `let mut` binding does, and no special case is
// needed. `__`-prefixed callees and arguments are exempt (synthesized
// buffers, e.g. grad()'s out-buffer ABI).
let private mutClashOf (env: TypeEnv) (tFunc: TypedExpr) (tArgs: TypedExpr list) (rootDeclId: IRId) =
    match appRootAndOffset tFunc with
    | Some (fname, offset) when not (env.Shared.Builder.IsCompilerName fname) ->
        (match env.Shared.MutParamPositions.TryGetValue rootDeclId with
         | true, positions ->
             positions
             |> List.tryPick (fun declPos ->
                 let i = declPos - offset
                 if i < 0 || i >= tArgs.Length then None
                 else
                     match (List.item i tArgs).Kind with
                     | TExprVar (aname, _, _) when env.Shared.Builder.IsCompilerName aname -> None
                     | TExprVar (aname, _, _) ->
                         (match lookupVar aname env with
                          | Some info when info.Assign = MutPassable -> None
                          | Some info when info.Assign = ReadOnly ->
                              Some (i, fname, declPos, $"'{aname}' is a `let static` or a non-`mut` parameter")
                          | Some _ -> Some (i, fname, declPos, $"'{aname}' is a plain `let`")
                          // Not a tracked binding (an import or a
                          // builtin): no permission to reason about,
                          // so leave it to the checks that do.
                          | None -> None)
                     // Anything that is not a NAME has no storage the
                     // caller could observe a write through: the
                     // callee would write into a temporary.
                     | _ -> Some (i, fname, declPos, "a computed expression has no binding to write back into"))
         | _ -> None)
    | _ -> None

// extentClash (BL3016) - consumed LAST (see the arm below), and the
// only check here whose failure is a MEMORY error rather than a g++
// rejection or a discipline violation. Codegen treats
// a parameter's LITERAL extent as ground truth: it bakes it into the
// emitted subscripts, loop bounds and result allocations, and never
// consults the argument's runtime extent. So `Idx<2>` into an `Idx<4>`
// parameter emits reads two doubles past the allocation -- in the
// DECLARATIVE path (`method_for(w) <@> ...`) exactly as in the
// raw-index path, and worse there, since the over-long result array
// carries the garbage out as a value.
//
// Literal-vs-literal only, ranks equal. A symbolic extent (`Idx<n>`,
// ragged/compound/opaque) emits a runtime `.extents[d]` read and is
// already correct, so it keeps the historical looseness -- as does an
// argument still unresolved here.
// The comparison itself is the SHARED refinement `staticExtentClash`,
// the same predicate every ascription seam calls.
let private extentClashOf (env: TypeEnv) (paramTys: IRType list) (tArgs: TypedExpr list) =
    let n = min paramTys.Length tArgs.Length
    List.zip (List.truncate n paramTys) (List.truncate n tArgs)
    |> List.mapi (fun i pair -> (i, pair))
    |> List.tryPick (fun (i, (pTy, arg)) ->
        staticExtentClash env.Shared.Subst pTy arg.Type
        |> Option.map (fun (d, pe, ae) -> (i, d, pe, ae)))

/// Where one axis of a value in a callable's body comes from (coIterReading).
type private AxisOrigin =
    /// It is one of these axes of the callable's parameters: (position, axis).
    | OfParams of (int * int) list
    /// It is this axis, whatever the parameters are.
    | OfAxis of IRIndexType
    /// The value has no such axis (a scalar, or an axis past its rank).
    | NoAxis
    /// The body does not say in a form this reads.
    | Unread

/// THE CO-ITERATIONS a body performs over its own PARAMETERS, axis by axis: what must agree where the parameters'
/// arrays are known, a call or a kernel's application (`coIterVerdict`). `T^1` is a rank and an element type (formalism
/// 5.1): two arrays of different lengths or over differently named axes may both be passed, and it is walking them
/// TOGETHER that needs them to agree -- in the body, where nothing is known of either yet.
///
/// What walks two arrays together: a zip, an elementwise operator (still an operator node while its operands are open),
/// and a call of a function that walks its own parameters so. An operand is traced to the parameter's axis it runs over
/// through lets, elementwise maps, subscripts, a kernel's own row parameters and the body of a called function.
///
/// Each entry holds the axes walked plus the literal extents and NAMED records of the other operands. One needs a
/// parameter (nothing else defers to the call site) and something to disagree with, so `a * a` records nothing.
///
/// The second answer: could every place that may walk two parameters together be read? Where not (a function-valued
/// callee, a pipeline of loops, `a <|> b`), a call that brings two names to one type variable stays refused (BL3001).
let rec private coIterReading (env: TypeEnv) (depth: int) (paramIds: IRId list) (body: TypedExpr) : CoIterObligation list * bool =
    let subst = env.Shared.Subst
    let positionOf (vid: IRId) = List.tryFindIndex ((=) vid) paramIds
    let axisOf, standsFor = coIterReader env depth (fun vid -> positionOf vid |> Option.map (fun k -> fun axis -> OfParams [ (k, axis) ])) body
    let complete = ref true
    let found = ResizeArray<CoIterObligation>()
    let topRank = 6
    let rankOf (e: TypedExpr) = writtenOrOpenRank subst e.Type |> Option.defaultValue topRank
    // The parameters a node reads, through its lets.
    let reached = System.Collections.Generic.Dictionary<TypedExpr, Set<int>>(HashIdentity.Reference)
    let rec reach (e: TypedExpr) : Set<int> =
        // TAILCALLS-OFF: recurses over one expression; guarded by StackGuard.
        StackGuard.check "type checking" e.Span
        match reached.TryGetValue e with
        | true, r -> r
        | _ ->
            reached[e] <- Set.empty
            let r =
                match e.Kind with
                | TExprVar (_, vid, _) ->
                    (match positionOf vid with
                     | Some k -> Set.singleton k
                     | None -> standsFor vid |> List.map reach |> Set.unionMany)
                | _ -> typedExprChildren e |> List.map reach |> Set.unionMany
            reached[e] <- r
            r
    let several (es: TypedExpr list) = (es |> List.map reach |> Set.unionMany).Count > 1
    let ofOrigins (origins: AxisOrigin list) =
        let axes = origins |> List.collect (function OfParams ps -> ps | _ -> []) |> List.distinct |> List.sort
        let others = origins |> List.choose (function OfAxis ix -> Some ix | _ -> None)
        (axes, others)
    let record (axes: (int * int) list) (lits: int64 list) (named: IRIndexType list) =
        let lits = List.distinct lits
        let named = named |> List.distinctBy (fun ix -> ix.Tag, ix.IxKind)
        if not axes.IsEmpty && axes.Length + lits.Length + named.Length > 1 then
            found.Add { Axes = axes; BodyExtents = lits; BodyHeads = named }
    let literals (ixs: IRIndexType list) = ixs |> List.choose (fun ix -> tryEvalIntIR ix.Extent)
    let named (ixs: IRIndexType list) = ixs |> List.filter _.Tag.IsSome
    /// Operands walked together over their first `rank` axes.
    let together (operands: TypedExpr list) (rank: int) =
        for axis in 0 .. rank - 1 do
            let origins = operands |> List.map (fun o -> axisOf o axis)
            // (a scalar beside an array is spread over it)
            let walked = origins |> List.filter (fun o -> not o.IsNoAxis)
            if walked.Length > 1 then
                let (axes, others) = ofOrigins walked
                record axes (literals others) (named others)
                if walked |> List.exists _.IsUnread && several operands then complete.Value <- false
    let boundByFirstOperand (shared: IRIndexType list) (types: IRArrayType list) =
        // The obligation is "the walk takes its records from OPERAND 1". That is true of a zip, where
        // `zipSharedRecords` returns operand 1's OWN head record -- and false of `for (A, B) in range<I>`, which
        // shares the RANGE's: a 6-array passed there is walked 3 wide and merely has its tail ignored. Both shapes
        // build the same node, so tell them apart by whether the shared head IS operand 1's head.
        match shared, types with
        | s :: _, at0 :: _ -> (match at0.IndexTypes with h0 :: _ -> h0.Id = s.Id | [] -> false)
        | _ -> false
    let seen = System.Collections.Generic.HashSet<TypedExpr>(HashIdentity.Reference)
    let rec walk (e: TypedExpr) =
        // TAILCALLS-OFF: recurses over one expression; guarded by StackGuard.
        StackGuard.check "type checking" e.Span
        if seen.Add e then
            // (a pipeline, or a kernel that is no lambda here: what it does with its operands is not read)
            (match e.Kind with
             | TExprApply ai when (ai.IsComposeApply || not (ai.Kernel.Kind.IsTExprSection || (kernelLambda standsFor ai.Kernel).IsSome)) && several ai.Arrays ->
                 complete.Value <- false
             | _ -> ())
            (match e.Kind with
             | TExprBinOp (Elementwise, op, l, r) when walksTogether op -> together [ l; r ] (min (rankOf l) (rankOf r))
             // (what a kernel takes as a row is not walked; a loop without its kernel walks one axis at least)
             | TExprMethodFor { Arrays = arrays; ArrayTypes = types; SharedIndexTypes = (_ :: _ as shared) }
                     when arrays.Length >= 2 && arrays.Length = types.Length && boundByFirstOperand shared types ->
                 together arrays 1
             | TExprApply ai when ai.Arrays.Length >= 2 && ai.Arrays.Length = ai.ArrayTypes.Length && boundByFirstOperand ai.SharedIndexTypes ai.ArrayTypes ->
                 together ai.Arrays (sharedWalk ai)
             // A call: what the callee walks together, by the arguments that stand there. One whose type is already
             // concrete discharges into a literal / named record the others must match.
             | TExprApp (f, passed) when not (isArrayHead subst f) ->
                 let known =
                     match f.Kind with
                     // (a lambda of this body is read where it stands, its parameters being its calls' arguments)
                     | _ when (kernelLambda standsFor f).IsSome -> true
                     | _ ->
                         match calleeDeclId env f with
                         | None -> false
                         | Some fid ->
                             (match env.Shared.FuncCoIterObligations.TryGetValue fid with
                              | true, obs ->
                                  for ob in obs do
                                      let origins =
                                          ob.Axes |> List.choose (fun (k, axis) -> List.tryItem k passed |> Option.map (fun a -> axisOf a axis))
                                          |> List.filter (fun o -> not o.IsNoAxis)
                                      let (axes, others) = ofOrigins origins
                                      record axes (ob.BodyExtents @ literals others) (ob.BodyHeads @ named others)
                                      if origins |> List.exists _.IsUnread && several passed then complete.Value <- false
                              | _ -> ())
                             env.Shared.FuncCoIterRead.Contains fid
                 if not known && several passed then complete.Value <- false
             // (none of these walks two arrays together, or it may at any two names where it is written)
             | TExprIf _ | TExprMatch _ | TExprArrayLit _ | TExprAssign _ | TExprBlock _
             | TExprMethodFor _ | TExprApply _ | TExprBinOp _ | TExprApp _ | TExprTuple _ | TExprLet _ | TExprSequence _
             | TExprLambda _ | TExprIndex _ | TExprTupleIndex _ | TExprProdSum _ | TExprGram _ | TExprGramApply _ | TExprMatmul _
             | TExprSolve _ | TExprLuSolve _ | TExprStack _ | TExprJoin _ | TExprReduce _ | TExprFusion _ | TExprParallel _
             | TExprStruct _ | TExprComplexLit _ | TExprFma _ -> ()
             | _ -> (match typedExprChildren e with
                     | [] | [ _ ] -> ()
                     | children -> if several children then complete.Value <- false))
            typedExprChildren e |> List.iter walk
    walk body
    (found |> List.ofSeq |> List.distinct, complete.Value)

/// How many shared axes a co-iterating application walks: those its kernel does not take as a row.
and private sharedWalk (ai: TypedApplyInfo) : int =
    ai.SharedIndexTypes.Length - (if ai.KernelInputRanks.IsEmpty then 0 else List.max ai.KernelInputRanks)

/// Does the elementwise operator walk two arrays together (the elementwise arm of inferBinOp)?
and private walksTogether (op: BinOp) : bool =
    match op with
    | OpAdd | OpSub | OpMul | OpDiv | OpMod | OpCaret | OpMath2 _
    | OpEq | OpNeq | OpLt | OpLe | OpGt | OpGe | OpAnd | OpOr -> true
    | _ -> false

/// The rank a type has or was written with, an open cell's 0 among them.
and private writtenOrOpenRank (subst: Subst) (t: IRType) : int option =
    match IR.stripUnits (subst.Resolve t) with
    | ArrayElem at -> Some at.IndexTypes.Length
    | IRTInfer v ->
        subst.GetArityConstraint v
        |> Option.orElseWith (fun () ->
            match subst.GetDerived v with
            | Some (_, (ElementOf | CellOf)) -> Some 0
            | _ -> if subst.IsScalarPinned v || (subst.GetLiteralDefault v).IsSome then Some 0 else None)
    | _ -> Some 0

and private isArrayHead (subst: Subst) (f: TypedExpr) : bool =
    match IR.stripUnits (subst.Resolve f.Type) with
    | ArrayElem _ -> true
    | IRTInfer v -> (subst.GetArityConstraint v).IsSome
    | _ -> false

/// The lambda a kernel or a callee is, written there or bound to a name of the body.
and private kernelLambda (standsFor: IRId -> TypedExpr list) (k: TypedExpr) : TypedLambdaInfo option =
    match k.Kind with
    | TExprLambda li -> Some li
    | TExprReynolds (inner, _) -> kernelLambda standsFor inner
    | TExprVar (_, vid, _) -> (match standsFor vid with [ { Kind = TExprLambda li } ] -> Some li | _ -> None)
    | _ -> None

/// The reader of one body: where each axis of a value in it comes from, `outer` answering for the variables it is
/// given; and the values a variable the body binds stands for.
and private coIterReader (env: TypeEnv) (depth: int) (outer: IRId -> (int -> AxisOrigin) option) (body: TypedExpr)
                         : (TypedExpr -> int -> AxisOrigin) * (IRId -> TypedExpr list) =
    let subst = env.Shared.Subst
    let lets = System.Collections.Generic.Dictionary<IRId, TypedExpr>()
    let assigned = System.Collections.Generic.HashSet<IRId>()
    // A lambda's parameter: each operand it is a row of (a call's argument, whole), and how many of its axes the loop
    // takes, None where that is not known.
    let rows = System.Collections.Generic.Dictionary<IRId, (TypedExpr * int option) list>()
    let cells = System.Collections.Generic.HashSet<IRId>()
    let standsFor (vid: IRId) =
        match lets.TryGetValue vid, rows.TryGetValue vid with
        | (true, v), _ -> [ v ]
        | _, (true, rs) -> rs |> List.map fst
        | _ -> []
    let addRow (p: TypedParam) (operand: TypedExpr) (taken: int option) =
        let before = match rows.TryGetValue p.VarId with | true, rs -> rs | _ -> []
        rows[p.VarId] <- (operand, taken) :: before
    let visited = System.Collections.Generic.HashSet<TypedExpr>(HashIdentity.Reference)
    let rec collect (e: TypedExpr) =
        // TAILCALLS-OFF: recurses over one expression; guarded by StackGuard.
        StackGuard.check "type checking" e.Span
        if visited.Add e then
            (match e.Kind with
             | TExprLet (_, vid, v, _) -> lets[vid] <- v
             | TExprAssign ({ Kind = TExprVar (_, vid, _) }, _) -> assigned.Add vid |> ignore
             | TExprBlock (stmts, _) ->
                 let rec noteStmt (s: TypedStmt) =
                     match s with
                     | TStmtLet b when List.isEmpty b.SubBindings -> lets[b.VarId] <- b.Value
                     | TStmtAssign ({ Kind = TExprVar (_, vid, _) }, _) -> assigned.Add vid |> ignore
                     | TStmtForIn (_, _, _, _, inner) -> inner |> List.iter noteStmt
                     | _ -> ()
                 stmts |> List.iter noteStmt
             | TExprApply ai when not ai.IsComposeApply ->
                 kernelLambda standsFor ai.Kernel |> Option.iter (fun li ->
                     List.zip (List.truncate ai.Arrays.Length li.Params) (List.truncate li.Params.Length ai.Arrays)
                     |> List.iteri (fun i (p, a) ->
                         let taken =
                             match List.tryItem i ai.ArrayTypes, List.tryItem i ai.KernelInputRanks with
                             | Some at, Some k when li.Params.Length = ai.Arrays.Length && at.IndexTypes |> List.forall (fun ix -> ix.Rank = 1) ->
                                 Some (at.IndexTypes.Length - k)
                             | _ -> None
                         addRow p a taken))
             | TExprReduce (_, k, _) | TExprMask (_, k) | TExprSort (_, k) ->
                 kernelLambda standsFor k |> Option.iter (fun li -> for p in li.Params do cells.Add p.VarId |> ignore)
             | TExprApp (f, passed) ->
                 kernelLambda standsFor f |> Option.iter (fun li ->
                     if li.Params.Length = passed.Length then List.iter2 (fun p a -> addRow p a (Some 0)) li.Params passed)
             | _ -> ())
            typedExprChildren e |> List.iter collect
    collect body
    let byType (e: TypedExpr) (axis: int) =
        match IR.stripUnits (subst.Resolve e.Type) with
        | ArrayElem at ->
            (match List.tryItem axis at.IndexTypes with
             | None -> NoAxis
             | Some ix when ix.Tag.IsSome || ix.IxKind <> IxKPlain || (tryEvalIntIR ix.Extent).IsSome -> OfAxis ix
             | Some _ -> Unread)
        | _ -> if writtenOrOpenRank subst e.Type = Some 0 then NoAxis else Unread
    let merge (origins: AxisOrigin list) =
        if origins |> List.exists _.IsUnread then Unread
        else
            match origins |> List.collect (function OfParams ps -> ps | _ -> []) |> List.distinct with
            | [] -> origins |> List.tryFind _.IsOfAxis |> Option.defaultValue NoAxis
            | ps -> OfParams ps
    let callees = System.Collections.Generic.Dictionary<TypedExpr, TypedExpr -> int -> AxisOrigin>(HashIdentity.Reference)
    let memo = System.Collections.Generic.Dictionary<TypedExpr, Map<int, AxisOrigin>>(HashIdentity.Reference)
    let rec axisOf (e: TypedExpr) (axis: int) : AxisOrigin =
        // TAILCALLS-OFF: recurses over one expression; guarded by StackGuard.
        StackGuard.check "type checking" e.Span
        let known = match memo.TryGetValue e with | true, m -> m | _ -> Map.empty
        match Map.tryFind axis known with
        | Some o -> o
        | None ->
            memo[e] <- Map.add axis Unread known
            let origin = read e axis
            memo[e] <- Map.add axis origin memo[e]
            origin
    and read (e: TypedExpr) (axis: int) : AxisOrigin =
        let isScalar (x: TypedExpr) = writtenOrOpenRank subst x.Type |> Option.forall ((=) 0)
        match e.Kind with
        | TExprLit _ -> NoAxis
        | TExprVar (_, vid, _) ->
            (match outer vid with
             | Some at -> at axis
             | None ->
                 if assigned.Contains vid then byType e axis
                 elif cells.Contains vid then NoAxis
                 else
                     match rows.TryGetValue vid, lets.TryGetValue vid with
                     | (true, rs), _ ->
                         let ofRow (operand: TypedExpr, taken: int option) =
                             match taken, writtenOrOpenRank subst operand.Type with
                             // (a cell of the operand: no axis of it is left)
                             | Some n, Some k when n >= k -> NoAxis
                             | Some n, _ -> axisOf operand (axis + n)
                             | None, _ -> byType e axis
                         // (one lambda applied to several values: each use is another row)
                         (match rs |> List.map ofRow |> List.distinct with [ o ] -> o | _ -> Unread)
                     | _, (true, v) -> axisOf v axis
                     | _ -> byType e axis)
        | TExprCompute x | TExprPure x | TExprRead x | TExprArrayNegate x | TExprArrayConjugate x | TExprUnaryOp (_, x) | TExprGuard (_, x) -> axisOf x axis
        | TExprLet (_, _, _, b) -> axisOf b axis
        | TExprBlock (_, Some fin) -> axisOf fin axis
        | TExprIf (_, a, b) -> (match axisOf a axis, axisOf b axis with x, y when x = y -> x | _ -> byType e axis)
        | TExprBinOp (Elementwise, op, l, r) when walksTogether op -> merge [ axisOf l axis; axisOf r axis ]
        | TExprIndex (a, idxs, _) when idxs |> List.forall isScalar && not (idxs |> List.exists _.Kind.IsTExprWildcard) -> axisOf a (axis + idxs.Length)
        | TExprApp (a, idxs) when isArrayHead subst a && idxs |> List.forall isScalar && not (idxs |> List.exists _.Kind.IsTExprWildcard) -> axisOf a (axis + idxs.Length)
        // A fold takes the innermost axis.
        | TExprReduce (a, _, _) ->
            (match writtenOrOpenRank subst a.Type with
             | Some k when axis >= k - 1 -> NoAxis
             | Some _ -> axisOf a axis
             | None -> byType e axis)
        | TExprTranspose (a, d1, d2) -> axisOf a (if axis = d1 then d2 elif axis = d2 then d1 else axis)
        | TExprMethodFor { Arrays = [ a ]; SharedIndexTypes = [] } -> axisOf a axis
        | TExprApply ai when not ai.IsComposeApply && ai.ArrayTypes.Length = ai.Arrays.Length && ai.KernelInputRanks.Length = ai.Arrays.Length
                             && (match IR.stripUnits (subst.Resolve e.Type) with
                                 | ArrayElem at -> at.IndexTypes |> List.forall (fun ix -> ix.Rank = 1 && ix.Symmetry = SymNone)
                                 | _ -> true) ->
            let taken = List.map2 (fun (at: IRArrayType) k -> at.IndexTypes.Length - k) ai.ArrayTypes ai.KernelInputRanks
            let inKernel (past: int) =
                match kernelLambda standsFor ai.Kernel with
                | Some li when not ai.KernelTDims.IsEmpty -> axisOf li.Body past
                | _ -> if ai.KernelTDims.IsEmpty then NoAxis else byType e axis
            if not ai.SharedIndexTypes.IsEmpty then
                if axis < sharedWalk ai then merge (ai.Arrays |> List.map (fun a -> axisOf a axis))
                else inKernel (axis - sharedWalk ai)
            else
                // (an outer product: the operands' axes in order)
                let rec place (arrays: (TypedExpr * int) list) (d: int) =
                    match arrays with
                    | [] -> inKernel d
                    | (a, n) :: rest -> if d < n then axisOf a d else place rest (d - n)
                place (List.zip ai.Arrays taken) axis
        | TExprApp (f, _) when (kernelLambda standsFor f).IsSome -> axisOf (kernelLambda standsFor f).Value.Body axis
        // The body of a called function says which of its arguments a row comes from.
        | TExprApp (f, passed) when depth < 8 ->
            (match writtenOrOpenRank subst e.Type, calleeDeclId env f |> Option.map env.Shared.FuncRowBodies.TryGetValue with
             | Some k, _ when axis >= k -> NoAxis
             | _, Some (true, (ids, callee)) when ids.Length = passed.Length ->
                 let reader =
                     match callees.TryGetValue e with
                     | true, r -> r
                     | _ ->
                         let r, _ =
                             coIterReader env (depth + 1) (fun vid ->
                                 List.tryFindIndex ((=) vid) ids |> Option.map (fun k -> fun d -> axisOf passed[k] d)) callee
                         callees[e] <- r
                         r
                 reader callee axis
             | _ -> byType e axis)
        | _ -> byType e axis
    axisOf, standsFor

/// Which axes of arrays that meet at one letter are over different names (formalism 5.1: a letter is a rank and an
/// element type), or None when none is, their ranks differ, or such an axis is one of labels: an array without the axis's
/// name is read by position, so its labels have to stay (formalism 3.10).
let internal axesOfTwoNames (env: TypeEnv) (arrays: IRIndexType list list) : bool list option =
    match arrays with
    | first :: rest when not rest.IsEmpty && rest |> List.forall (fun ixs -> ixs.Length = first.Length) ->
        let mixed =
            List.init first.Length (fun d ->
                let axis = arrays |> List.map (List.item d)
                axis |> List.exists (fun x -> axis |> List.exists (fun y -> not (indexNamesCoIterable x y))))
        let labelled = arrays |> List.exists (fun ixs -> List.exists2 (fun ix drop -> drop && slotIsEnumIdx env ix) ixs mixed)
        if List.contains true mixed && not labelled then Some mixed else None
    | _ -> None

/// The array type without the names of those axes.
let internal withoutNames (mixed: bool list) (at: IRArrayType) : IRType =
    mkArrayLike { at with IndexTypes = List.map2 (fun (ix: IRIndexType) drop -> if drop then { ix with Tag = None } else ix) at.IndexTypes mixed }

/// Are all co-iterations of a kernel's body read (coIterReading)?
let internal coIterationsRead (env: TypeEnv) (paramIds: IRId list) (body: TypedExpr) : bool =
    coIterReading env 0 paramIds body |> snd

/// The lambda a call's head is: written there, or a name bound to one that is no declaration.
let private lambdaHead (env: TypeEnv) (tFunc: TypedExpr) : TypedLambdaInfo option =
    match tFunc.Kind with
    | TExprLambda li -> Some li
    | TExprVar (name, vid, _) ->
        (match lookupVar name env with
         | Some { VarId = id; TypedValue = Some { Kind = TExprLambda li } } when id = vid -> Some li
         | _ -> None)
    | _ -> None

/// The same of a callee's body: a declaration's record, or the lambda the head is.
let private calleeCoIterationsRead (env: TypeEnv) (tFunc: TypedExpr) : bool =
    (match calleeDeclId env tFunc with Some fid -> env.Shared.FuncCoIterRead.Contains fid | None -> false)
    || (match lambdaHead env tFunc with
        | Some li -> coIterationsRead env (li.Params |> List.map (_.VarId)) li.Body
        | None -> false)

/// coIterReading's obligations, for a kernel's application (buildApplyInfo).
let coIterObligations (env: TypeEnv) (paramIds: IRId list) (body: TypedExpr) : CoIterObligation list =
    coIterReading env 0 paramIds body |> fst

/// Record what a callable walks together (FuncCoIterObligations) and whether that is all of it (FuncCoIterRead).
let recordCoIterations (env: TypeEnv) (fid: IRId) (paramIds: IRId list) (body: TypedExpr) : unit =
    let (obs, complete) = coIterReading env 0 paramIds body
    if obs.IsEmpty then env.Shared.FuncCoIterObligations.Remove fid |> ignore
    else env.Shared.FuncCoIterObligations[fid] <- obs
    if complete then env.Shared.FuncCoIterRead.Add fid |> ignore
    else env.Shared.FuncCoIterRead.Remove fid |> ignore

// coIterClash (BL3016) - the CALL-SITE half of the zip agreement
// obligation, and the second memory error on this ladder.
//
// `TypeLower.zipHeadClash` refuses a mismatched zip at the zip, but
// only literal-vs-literal. A callee whose parameters are abstract
// (`T^1`) has no extents there, so `zip(a, b)` was accepted
// unconditionally -- and the co-iteration nest bounds EVERY level by
// operand 1 while every operand peels at every level (IRStorage), so
// the longer argument's extent is walked over the shorter one's
// storage. `addup(q6, p3)` on such a body returned a number computed
// from three doubles past the end of `p`.
//
// The callee's body is invisible here, so the obligation rides
// `FuncCoIterObligations` (checkFunctionDecl). Literal-vs-literal only, on
// the SHARED (leading) axis, matching every sibling extent check on
// this ladder: a symbolic extent reads `.extents[d]` at runtime and
// keeps the historical looseness.
//
// The same obligation carries the NOMINAL half (BL3027,
// `coIterVerdict`): `cov(R(0), H(0))` over a DayIdx and an HourIdx row
// of equal extent is in bounds, but walks two index spaces as one --
// the refusal `R(0) * H(0)` gets at top level. buildApplyInfo
// discharges the same verdict for `method_for(R, H) <@> cov`.
let private coIterClashOf (env: TypeEnv) (tFunc: TypedExpr) (tArgs: TypedExpr list) (rootDeclId: IRId) =
    let head =
        match lambdaHead env tFunc with
        // (`f(a)(b)`: the partial application `f(a)` is a lambda, and so is a name bound to one)
        | Some li when not (env.Shared.FuncCoIterObligations.ContainsKey rootDeclId) ->
            let name = match tFunc.Kind with TExprVar (name, _, _) -> name | _ -> "this function"
            Some (name, 0, coIterObligations env (li.Params |> List.map (_.VarId)) li.Body)
        | _ ->
            appRootAndOffset tFunc |> Option.map (fun (fname, offset) ->
                (fname, offset, (match env.Shared.FuncCoIterObligations.TryGetValue rootDeclId with | true, obs -> obs | _ -> [])))
    match head with
    | Some (fname, offset, (_ :: _ as obs)) ->
             // THE WHOLE APPLICATION SPINE. When a multi-group
             // application reaches this seam as `TExprApp(TExprApp(f,
             // [a]), [b])`, the obligation relates a position in the
             // EARLIER group to one in this group, and rebasing the
             // positions into this group alone dropped the earlier
             // arguments. The earlier arguments are recovered from the
             // spine and declared positions index the flattened list.
             let rec spineArgs (t: TypedExpr) : TypedExpr list =
                 match t.Kind with
                 | TExprApp (f, args) -> spineArgs f @ args
                 | _ -> []
             let allArgs = spineArgs tFunc @ tArgs
             // The span to blame is an argument of THIS group; a
             // clash partner in an earlier group is named by its
             // declared position in the message only.
             let hereIdx (declPos: int) = max 0 (declPos - offset)
             // (blamed argument, refusal, is-the-EXTENT-half): the
             // extent half outranks the judgment's own type clash
             // below, the name half does not.
             coIterVerdict env obs (fun i -> List.tryItem i allArgs |> Option.map (_.Type))
             |> Option.map (function
                 | CoIterExtentArgs (a, b, ea, eb) ->
                     (hereIdx b, CoIterArgExtentMismatch (fname, a + 1, b + 1, ea, eb), true)
                 | CoIterExtentBody (a, ea, l) ->
                     (hereIdx a, CoIterBodyExtentMismatch (fname, a + 1, ea, l), true)
                 | CoIterNameArgs (a, b, ha, hb) ->
                     (hereIdx b,
                      CoIterIndexMismatch ($"arguments {a + 1} and {b + 1} of '{fname}'", $"'{fname}'",
                                           coIterHeadName ha, coIterHeadName hb, ppExtentOf ha.Extent),
                      false)
                 | CoIterNameBody (a, h, bh) ->
                     (hereIdx a,
                      CoIterIndexMismatch ($"argument {a + 1} of '{fname}' and an array its body fixes", $"'{fname}'",
                                           coIterHeadName h, coIterHeadName bh, ppExtentOf h.Extent),
                      false))
    | _ -> None

// mutAliasClash (BL4005) - the Fortran no-alias rule, the second half
// of write permission. A binding passed to a `mut` parameter must not
// ALSO reach the callee through another parameter as an array (the
// same name, or a view of it): the callee's writes through the `mut`
// alias are then visible mid-call through the other, so the result
// depends on the order the body happens to read and write in --
// `f(x, x)` with `b(0) = a(0) + 1` after `a(0) = 5` read 5 through `b`.
// A scalar read of the binding (`x(0)`) is evaluated before the call
// and is not an alias. `__` names are synthesized and exempt, like
// mutClash.
let private mutAliasClashOf (env: TypeEnv) (tFunc: TypedExpr) (tArgs: TypedExpr list) (rootDeclId: IRId) =
    match appRootAndOffset tFunc with
    | Some (fname, offset) when not (env.Shared.Builder.IsCompilerName fname) ->
        (match env.Shared.MutParamPositions.TryGetValue rootDeclId with
         | true, positions ->
             let rec root (t: TypedExpr) =
                 match t.Kind with
                 | TExprVar (n, _, _) -> Some n
                 | TExprIndex (b, _, _) -> root b
                 | _ -> None
             let isArray (t: TypedExpr) =
                 match env.Shared.Subst.Resolve t.Type with
                 | ArrayElem _ -> true
                 | _ -> false
             positions |> List.tryPick (fun declPos ->
                 let i = declPos - offset
                 if i < 0 || i >= tArgs.Length then None
                 else
                     match (List.item i tArgs).Kind with
                     | TExprVar (aname, _, _) when not (env.Shared.Builder.IsCompilerName aname) ->
                         tArgs |> List.indexed |> List.tryPick (fun (j, other) ->
                             if j <> i && isArray other && root other = Some aname then
                                 Some (j, fname, i, aname)
                             else None)
                     | _ -> None)
         | _ -> None)
    | _ -> None

// N16, the other half of the same rule: the binding passed to a `mut`
// parameter must not ALSO be one the callee reads or writes directly
// by name (a module-level or captured binding) -- `bump(x)` where
// `bump(a: mut ...)` writes `a(0)` and then reads the global `x(0)`
// sees its own write through the second name. Matched by binder id,
// so a callee-local or parameter that merely shares the name is not.
let private mutGlobalClashOf (env: TypeEnv) (tFunc: TypedExpr) (tArgs: TypedExpr list) (rootDeclId: IRId) =
    match appRootAndOffset tFunc with
    | Some (fname, offset) when not (env.Shared.Builder.IsCompilerName fname) ->
        (match env.Shared.MutParamPositions.TryGetValue rootDeclId,
               env.Shared.FuncOuterReads.TryGetValue rootDeclId with
         | (true, positions), (true, reads) ->
             let rec rootVar (t: TypedExpr) =
                 match t.Kind with
                 | TExprVar (n, vid, _) -> Some (n, vid)
                 | TExprIndex (b, _, _) -> rootVar b
                 | TExprField (o, _, _) -> rootVar o
                 | _ -> None
             positions |> List.tryPick (fun declPos ->
                 let i = declPos - offset
                 if i < 0 || i >= tArgs.Length then None
                 else
                     match rootVar (List.item i tArgs) with
                     | Some (aname, vid) when not (env.Shared.Builder.IsCompilerName aname)
                                              && reads |> List.exists (fun (_, r) -> r = vid) ->
                         Some (i, fname, aname)
                     | _ -> None)
         | _ -> None)
    | _ -> None

/// The refusal of a call whose judgment found the clash `e` at argument `i` (judgeCall).
let private judgedClashError (env: TypeEnv) (calleeDesc: string) (paramTys: IRType list) (tArgs: TypedExpr list)
                             (judgedCopies: IRType list) (i: int) (e: TypeError) : TypeResult<TypedExpr> =
    atArgOf tArgs i
    (match e with
     | IndexRankMismatch (site, pTy, pr, aTy, ar) ->
         Error (IndexRankMismatch ($"argument {i + 1}, {site}", pTy, pr, aTy, ar))
     // ...and an arrow parameter's refusal (arrowObligationClash),
     // which already names the argument and what it had to be.
     | ExtentArgMismatch _ | InvalidCast _ | ImplicitNumericMix _ | ArgTypeMismatch _ | ArgRankMismatch _ -> Error e
     // ...and a subscript's class at this instance (GOSubscript).
     | SubscriptNotIntegral _ | EnumKeyObserved _ -> Error e
     // ...and the numbers-only rule's per-instance refusal
     // (GONumericOperand), which names the operator and the type.
     | TypeMismatchErr _ | BuiltinArgErr _ -> Error e
     // ...and one letter given two element types (letterDemand).
     | LetterElementErr _ -> Error e
     // A generic variable the body settled as a scalar (D1's rank-0
     // pin): its own sentence names why and what to change.
     | ScalarPinnedArray got -> Error (ScalarPinnedArray $"{got} (argument {i + 1} of {calleeDesc})")
     | DeclaredScalarArray (name, got) -> Error (DeclaredScalarArray (name, $"{got} (argument {i + 1} of {calleeDesc})"))
     | _ ->
         // An open declared parameter (`T^1`) reads as a
         // variable id; show what THIS call's instance of it was
         // taught by the earlier argument instead.
         let pTy =
             match env.Shared.Subst.Resolve (List.item i paramTys), e with
             | IRTInfer _, _ when i < judgedCopies.Length -> env.Shared.Subst.Resolve (List.item i judgedCopies)
             | declared, _ -> declared
         let aTy = env.Shared.Subst.Resolve (List.item i tArgs).Type
         // An index NAME is part of the type, and `ppIRType`
         // spells it (`Lat`, not `Idx<3>`), so two axes that differ
         // only by name never read "declared X but got X".
         let pp1, pp2 = ppIRType pTy, ppIRType aTy
         // ...and two MODULES' types of one source name (D11:
         // A's `P`, B's `P`) are spelled qualified.
         let pp1, pp2 =
             if pp1 = pp2 then
                 let q1, q2 = withQualifiedTypeNames (fun () -> ppIRType pTy, ppIRType aTy)
                 if q1 <> q2 then q1, q2 else pp1, pp2
             else pp1, pp2
         // A CONCRETE-ELEMENT caret parameter (`Float64^2`) is
         // dense: its axes are the unnamed, unknown-extent plain
         // axes TypeLower's TyAbstractArray arm mints. Handed a
         // compact-storage argument, say so and name the concrete
         // type rather than leave a bare "declared X but got Y".
         let isAbstractDenseAxis (ix: IRIndexType) =
             ix.IxKind = IxKPlain && ix.Tag.IsNone && ix.Symmetry = SymNone && ix.Rank = 1
             && (match ix.Extent with IRParam ("?", _, _) -> true | _ -> false)
         let isCompactAxis (ix: IRIndexType) =
             ix.Rank > 1 || ix.Symmetry <> SymNone
             || (match ix.IxKind with IxKCompound | IxKCompoundDynamic | IxKSparse -> true | _ -> false)
         match IR.stripUnits pTy, IR.stripUnits aTy with
         // An abstract `T^k` the body never shaped (argPairClash's caret arm).
         | IRTInfer pid, ArrayElem aa when aa.IndexTypes |> List.exists isCompactAxis ->
             let rank = env.Shared.Subst.GetArityConstraint pid |> Option.defaultValue aa.IndexTypes.Length
             Error (DenseCaretCompactArg (i + 1, calleeDesc, $"T^{rank}", pp2))
         | ArrayElem pa, ArrayElem aa
                 when not pa.IndexTypes.IsEmpty
                      && pa.IndexTypes |> List.forall isAbstractDenseAxis
                      && aa.IndexTypes |> List.exists isCompactAxis ->
             Error (DenseCaretCompactArg (i + 1, calleeDesc, pp1, pp2))
         | _ ->
         Error (ArgTypeMismatch (i + 1, calleeDesc, pp1, pp2)))

/// An argument's type as a one-body callee's open parameter takes it: its SHAPE, not its length, so a later
/// argument of another length is as legal as it is for a `Float64^1` parameter. An unnamed literal axis becomes
/// an unknown one, read from the argument at run time; a named index type keeps its extent (part of its identity).
let private atItsShape (env: TypeEnv) (t: IRType) : IRType =
    match t with
    | ArrayElem at ->
        mkArrayLike { at with
                        IndexTypes =
                            at.IndexTypes |> List.map (fun ix ->
                                match ix.Tag, ix.Extent with
                                | None, IRLit (IRLitInt _) when ix.IxKind = IxKPlain && ix.Symmetry = SymNone ->
                                    { ix with Extent = mkAbstractAxisExtent (env.Shared.Builder.FreshId()) }
                                | _ -> ix) }
    | t -> t

/// A parameter's and an argument's type taken apart as far as both have one shape: the cells of two arrays of one
/// slot count, the components of two tuples of one width (`x: T^1` meets a row at its element). The flag: the
/// leaves are cells of an array.
let rec private shapeLeafPairs (subst: Subst) (inArray: bool) (p: IRType) (a: IRType) : (bool * IRType * IRType) list =
    match IR.stripUnits (subst.Resolve p), IR.stripUnits (subst.Resolve a) with
    | ArrayElem pa, ArrayElem aa when pa.IndexTypes.Length = aa.IndexTypes.Length ->
        shapeLeafPairs subst true pa.ElemType aa.ElemType
    | IRTTuple ps, IRTTuple ats when ps.Length = ats.Length ->
        List.map2 (shapeLeafPairs subst inArray) ps ats |> List.concat
    | _ -> [ (inArray, p, a) ]

/// The call judgment's OPEN PARAMETERS (judgeCallInstance): a callee that is one value whose
/// open parameter this call may decide has it decided, or refused, here. The first refusal, if any.
let private judgeOpenParams (env: TypeEnv) (tFunc: TypedExpr) (tArgs: TypedExpr list) (pCopies: IRType list)
                            : (int * TypeError) option =
    // A LET-BOUND LAMBDA CALLED DIRECTLY is one body whose
    // first use decides (formalism 4.3): a parameter its body
    // left open is bound by the first call that passes a
    // SCALAR (a later integer literal adapts to a Float64 it
    // decided, as a literal does). It used to stay open and fall
    // to zonk's Float64 default, so `let f = lambda(x) -> x + 1`
    // (kept a lambda by a value use) typed `f(6) / 4` as the
    // Float64 1.75 where `6 + 1` is the Int64 7 and `7 / 4` is 1.
    // Only a plain variable (never a signature variable, a
    // literal's or a subscript's), and only a scalar argument:
    // an array would re-shape a body already typed as a value.
    // The same holds for a function value an APPLICATION
    // computed (`let gd = keep(dbl)`): one runtime value, whose
    // open parameter (an instantiated copy of `dbl`'s, or a
    // passed lambda's) only its calls can decide -- it used to
    // fall to the Float64 default, so `gd(4)` printed 8.0.
    let lambdaHead =
        match tFunc.Kind with
        | TExprVar (name, _, _) ->
            (match lookupVar name env with
             | Some { TypedValue = Some { Kind = TExprLambda _ } } -> true
             | Some { TypedValue = Some { Kind = TExprApp _ }; Scheme = None } -> true
             | _ -> false)
        // G275: a lambda APPLIED WHERE IT IS WRITTEN has this one
        // call: a literal argument decides its open parameter as
        // a direct call of a let-bound one does (a fixed scalar
        // argument seeded it before the body: ExprApp's lambda
        // head arm). It fell to the Float64 default and the call
        // converted the argument: `(lambda(x) -> x)(7)` was 7.0.
        | TExprLambda _ -> true
        | _ -> false
    // THE BACKSTOP (R10; lead ruling 2026-11-15): an argument the
    // arm below does not bind -- a tuple, a function value -- must
    // never meet a parameter the body left open: that parameter
    // falls to zonk's Float64 default and the call converted the
    // argument, or g++ refused it (BL9002). Refused here instead,
    // at the argument, naming the fix (annotate the parameter).
    let openParamRefusal : (int * TypeError) option ref = ref None
    // Every callee that is ONE value whose open parameter this call
    // may decide -- not a declared function (its variables are
    // instantiated per call): a let-bound lambda or section, an
    // alias of one, a lambda applied where it is written, a
    // residual application (`f(0)(true)`).
    // Every callee that is ONE value whose open parameter this call
    // may decide: NOT a declared function (its variables are
    // instantiated per call; FuncSigVarRange). Judged by the callee's
    // TYPE, not its syntax -- a let-bound lambda, an alias chain, a
    // section, a lambda applied where written, a residual
    // application, a function a block or an `if` produces, a
    // function-typed parameter -- since only an open MONOMORPHIC
    // parameter variable is ever bound (openMono below).
    let lambdaishHead =
        lambdaHead
        || (match calleeDeclId env tFunc with
            | Some fid -> not (env.Shared.FuncSigVarRange.ContainsKey fid)
            | None -> true)
    // The value an alias chain denotes, followed BY BINDER ID
    // (SharedTables.BinderValues for a block let, else the scope's own
    // binding when it is still the recorded binder): a later
    // binding that shadows a name never redirects the chain.
    let rec chaseValue (fuel: int) (n: string) (id: IRId) : TypedExpr option =
        if fuel <= 0 then None
        else
            let v =
                match env.Shared.BinderValues.TryGetValue id with
                | true, tv -> Some tv
                | _ ->
                    match lookupVar n env with
                    | Some vi when vi.VarId = id -> vi.TypedValue
                    | _ -> None
            match v with
            | Some { Kind = TExprVar (n2, id2, _) } when id2 <> id -> chaseValue (fuel - 1) n2 id2
            | other -> other
    // An OPERATOR SECTION called directly or through aliases
    // (`let op = (+)`, `op(true, false)`): judged on its arguments
    // here, at the call, exactly as the operator written between
    // them would be (the numbers-only rule and its logical mirror).
    let sectionOp =
        match tFunc.Kind with
        | TExprSection op -> Some op
        | TExprVar (name, vid, _) ->
            (match chaseValue 64 name vid with
             | Some { Kind = TExprSection op } -> Some op
             | _ -> None)
        | _ -> None
    (match sectionOp, tArgs with
     | Some op, [ a; b ] ->
         (match judgeNonNumericOperand env op a b with
          | Some (leftOff, msg) -> openParamRefusal.Value <- Some ((if leftOff then 0 else 1), TypeMismatchErr msg)
          | None ->
              // An operand still open: the same generic and deferred
              // demands an infix `a op b` records (`function outer(b) =
              // { let op = (+); op(b, b) }` is judged at `outer(true)`).
              recordGenericNumericObligation env op a b
              recordOpenNumericDemands env op a b)
     | _ -> ())
    let openMono (pid: int) =
        not (env.Shared.Subst.IsPolymorphicId pid)
        && (env.Shared.Subst.GetLiteralDefault pid).IsNone
        && not (env.Shared.Subst.IsIndexDefault pid)
        && (env.Shared.Subst.GetArityConstraint pid).IsNone
        && (env.Shared.Subst.GetRankLowerBound pid).IsNone
    // A parameter a NESTED function applies: a function decides it, by the
    // obligations of its arrow (SharedTables.FuncArrowObligations).
    let appliedByNested (i: int) =
        match calleeDeclId env tFunc |> Option.map env.Shared.FuncArrowObligations.TryGetValue, IR.stripUnits (env.Shared.Subst.Resolve tFunc.Type) with
        | Some (true, obs), FuncElem (ps, _) when i < ps.Length ->
            obs |> List.exists (fun ob -> env.Shared.Subst.Resolve (IRTInfer ob.Head) = env.Shared.Subst.Resolve ps[i])
        | _ -> false
    // A tuple with no open component anywhere: a value of one type.
    let rec closedTuple (t: IRType) =
        match IR.stripUnits (env.Shared.Subst.Resolve t) with
        | IRTTuple ts -> ts |> List.forall closedTuple
        | IRTInfer _ | FuncElem _ | IRTArrow _ -> false
        | ArrayElem a -> closedTuple a.ElemType
        | _ -> true
    if lambdaishHead then
        for (_, pTy, aTy) in appArgPairs pCopies (tArgs |> List.map (_.Type)) do
            match IR.stripUnits (env.Shared.Subst.Resolve pTy), IR.stripUnits (env.Shared.Subst.Resolve aTy) with
            // THE DEFERRED DEMAND MOVES TO AN ENCLOSING GENERIC VARIABLE:
            // `function outer(b) = { let dbl = lambda(x) -> x + x; dbl(b) }`
            // -- the parameter stays open (its instance is outer's), so
            // the arithmetic its body deferred on it is outer's own
            // obligation, judged at `outer(true)` with a span.
            | IRTInfer pid, IRTInfer aid
                    when openMono pid && env.Shared.Subst.IsPolymorphicId aid
                         && (env.Shared.Subst.GetLiteralDefault aid).IsNone ->
                (match env.CurrentGenericObligations with
                 | Some acc ->
                     for kv in List.ofSeq env.Shared.OpenNumericDemands do
                         match env.Shared.Subst.Resolve (IRTInfer kv.Key) |> IR.stripUnits with
                         | IRTInfer r when r = pid ->
                             let (opName, stringOk) = kv.Value
                             acc.Add(GONumericOperand (aid, opName, stringOk))
                         | _ -> ()
                 | None -> ())
            | _ -> ()
    if lambdaishHead then
        for (i, pTy, aTy) in appArgPairs pCopies (tArgs |> List.map (_.Type)) do
            match IR.stripUnits (env.Shared.Subst.Resolve pTy), IR.stripUnits (env.Shared.Subst.Resolve aTy) with
            | IRTInfer pid, ((IRTTuple _ | FuncElem _) as a)
                    when openParamRefusal.Value.IsNone
                         && not (isValueUseVar env pid)
                         && not (appliedByNested i)
                         // (F2: a CLOSED tuple decides the parameter like a
                         // struct below; only one with an open component, or
                         // a function value, still meets the refusal)
                         && not (closedTuple a)
                         && not (match a with ArrayElem _ -> true | _ -> false)
                         && not (env.Shared.Subst.IsPolymorphicId pid)
                         && (env.Shared.Subst.GetLiteralDefault pid).IsNone
                         && not (env.Shared.Subst.IsIndexDefault pid)
                         && (env.Shared.Subst.GetArityConstraint pid).IsNone
                         && (env.Shared.Subst.GetRankLowerBound pid).IsNone ->
                let what = if a.IsIRTTuple then "a tuple" else "a function value"
                openParamRefusal.Value <-
                    Some (i, TypeMismatchErr (
                            $"argument {i + 1} is {what} ({ppIRType a}), and the called lambda's parameter "
                            + "is left open by its body, which was typed before this call as a single value: "
                            + "it would be compiled at a default numeric type and the argument converted. "
                            + "Annotate the parameter with the argument's type."))
            | _ -> ()
        // Does the lambda with the open parameter `pid` stand in the declaration whose type variable `aid` is?
        let standsUnder (pid: int) (aid: int) =
            env.Shared.Subst.IsPolymorphicId aid && (env.Shared.Subst.GetLiteralDefault aid).IsNone
            && env.Shared.OneValueParamScopes |> Seq.exists (fun kv ->
                (freeInferVars env.Shared.Subst (env.Shared.Subst.Resolve (IRTInfer kv.Key))).Contains pid
                && kv.Value |> List.concat
                   |> List.exists (fun t -> (freeInferVars env.Shared.Subst (env.Shared.Subst.Resolve t)).Contains aid))
        // (Two arrays over differently named axes at one letter: it keeps no name there, as a declaration's does not.)
        let lettersOfTwoNames =
            let arrays =
                appArgPairs pCopies (tArgs |> List.map (_.Type))
                |> List.choose (fun (_, pTy, aTy) ->
                    match IR.stripUnits (env.Shared.Subst.Resolve pTy), IR.stripUnits (env.Shared.Subst.Resolve aTy) with
                    | IRTInfer pid, ArrayElem at -> Some (pid, at.IndexTypes)
                    | _ -> None)
                |> List.groupBy fst
                |> List.choose (fun (pid, args) -> axesOfTwoNames env (args |> List.map snd) |> Option.map (fun mixed -> (pid, mixed)))
                |> Map.ofList
            if arrays.IsEmpty || not (calleeCoIterationsRead env tFunc) then Map.empty else arrays
        // A parameter written `x: T^k` of a lambda kept one value (gap G725) takes the array's shape...
        for (_, pTy, aTy) in appArgPairs pCopies (tArgs |> List.map (_.Type)) do
            match IR.stripUnits (env.Shared.Subst.Resolve pTy), IR.stripUnits (env.Shared.Subst.Resolve aTy) with
            | IRTInfer pid, IRTInfer aid
                    when not (env.Shared.Subst.IsPolymorphicId pid) && pid <> aid
                         && (env.Shared.Subst.GetArityConstraint pid).IsSome
                         && env.Shared.Subst.GetArityConstraint pid = env.Shared.Subst.GetArityConstraint aid
                         && standsUnder pid aid ->
                unify env.Shared.Subst (IRTInfer pid) (IRTInfer aid) |> ignore
            // (an array already in the lambda's body, and a `T^k` no use has shaped yet: its element, G454)
            | ArrayElem pa, IRTInfer aid when env.Shared.Subst.GetArityConstraint aid = Some pa.IndexTypes.Length ->
                (match IR.stripUnits (env.Shared.Subst.Resolve pa.ElemType) with
                 | IRTInfer eid when openMono eid && standsUnder eid aid ->
                     unify env.Shared.Subst (IRTInfer eid) (env.Shared.Subst.ElementVar aid) |> ignore
                 | _ -> ())
            | IRTInfer pid, (ArrayElem aa as a)
                    when not (env.Shared.Subst.IsPolymorphicId pid)
                         && env.Shared.Subst.GetArityConstraint pid = Some aa.IndexTypes.Length ->
                let shape = atItsShape env (stripUnitsDeep env.Shared.Subst a)
                unify env.Shared.Subst (IRTInfer pid)
                    (match Map.tryFind pid lettersOfTwoNames, shape with
                     | Some mixed, ArrayElem at -> withoutNames mixed at
                     | _ -> shape) |> ignore
            | _ -> ()
        // ...and one the body shaped already meets it cell by cell, as a tuple parameter does component by component.
        for (i, inArray, pTy, aTy) in
                appArgPairs pCopies (tArgs |> List.map (_.Type))
                |> List.collect (fun (i, p, a) ->
                    shapeLeafPairs env.Shared.Subst false p a |> List.map (fun (cells, p, a) -> (i, cells, p, a)))
                // (a literal takes the type the other arguments give its variable)
                |> List.sortBy (fun (i, _, _, _) -> if isNumericLiteralOperand (List.item i tArgs) then 1 else 0) do
            match IR.stripUnits (env.Shared.Subst.Resolve pTy) with
            | IRTInfer pid when openMono pid ->
                // Bind a NON-NUMERIC scalar -- unless an earlier call of
                // this one value already handed the open parameter a
                // number without binding it (an alias or a section: the
                // literal-width rule leaves those open), where binding
                // now would change what that call computed: refused at
                // this argument instead.
                let bindOrRefuse (s: IRType) (what: string) =
                    // (Queried through the substitution: a unification since
                    // the numeric call may have merged the recorded variable.)
                    let numericMet =
                        env.Shared.NumericMetOpenParams.Keys |> Seq.exists (fun k ->
                            match env.Shared.Subst.Resolve (IRTInfer k) |> IR.stripUnits with
                            | IRTInfer r -> r = pid
                            | _ -> false)
                    if numericMet then
                        if openParamRefusal.Value.IsNone then
                            openParamRefusal.Value <-
                                Some (i, TypeMismatchErr (
                                        $"argument {i + 1} is {what}, and an earlier call gave this parameter a number: "
                                        + "the parameter is left open by the callee's body and is compiled at a default "
                                        + "numeric type, so this argument would be converted, and Blade converts nothing "
                                        + "implicitly. Annotate the parameter, or convert explicitly with a numeric cast "
                                        + "(`Int64(b)`)."))
                    else unify env.Shared.Subst (IRTInfer pid) s |> ignore
                (match IR.stripUnits (env.Shared.Subst.Resolve aTy) with
                 // (A NUMERIC argument binds only a let-bound lambda's own
                 // parameter, as before: the literal-width rule decides the
                 // rest -- and the parameter remembers it met a number.)
                 | IRTScalar (ETInt32 | ETInt64 | ETNat32 | ETNat64 | ETFloat32 | ETFloat64 | ETComplex64 | ETComplex128) as s ->
                     // (G275: also a generic declaration's VALUE-USE
                     // copy, whose variables belong to this one use)
                     // (a literal at a bare `T` whose letter's cells are known: their width)
                     let s =
                         match literalOnlyElem env.Shared.Subst (List.item i tArgs) with
                         | Some le ->
                             env.Shared.OneValueLetters |> Seq.tryPick (fun (struct (free, cell)) ->
                                 match IR.stripUnits (env.Shared.Subst.Resolve (IRTInfer free)), IR.stripUnits (env.Shared.Subst.Resolve (IRTInfer cell)) with
                                 | IRTInfer r, (IRTScalar et as cells) when r = pid && litClassOf et = litClassOf le -> Some cells
                                 | _ -> None)
                             |> Option.defaultValue s
                         | None -> s
                     if lambdaHead || isValueUseVar env pid || inArray then unify env.Shared.Subst (IRTInfer pid) s |> ignore
                     elif not (env.Shared.NumericMetOpenParams.ContainsKey pid) then env.Shared.NumericMetOpenParams[pid] <- (List.item i tArgs).Span
                 // ...and a NON-NUMERIC scalar value (R10, the numbers-only
                 // rule): a Bool, a String, a struct or a sum-type value.
                 // Left open, the parameter fell to zonk's Float64
                 // default and the call converted the argument silently
                 // -- `{ let dbl = lambda(x) -> x + x; dbl(true) }` computed
                 // 2.0 and `idl(true)` printed 1.0. Bound, the body's
                 // arithmetic is judged on the Bool (BL3001, the post-zonk
                 // sweep) and a pass-through keeps the Bool.
                 | IRTScalar ETBool as s -> bindOrRefuse s "a Bool"
                 | IRTScalar ETString as s -> bindOrRefuse s "a String"
                 // An index value (an iteration index of a named
                 // index type, an EnumIdx key or label) and a count
                 // keep their own type too, never a Float64 default.
                 | (IRTIdxTagged _ | IRTNat _) as s -> bindOrRefuse s "an index value"
                 | IRTNamed n as s
                        when (match lookupTypeDef n env with
                              | Some (TDIStruct _) | Some (TDIVariant _) -> true
                              | _ -> false) ->
                     bindOrRefuse s $"a {Blade.Types.TypeOrigins.sourceName n} value"
                 // F2: a tuple whose every component is decided (an array
                 // of tuples' cell, say) is the parameter's type as a
                 // struct is: its projections (`p[0]`) settle from it.
                 | IRTTuple _ as s when closedTuple s -> bindOrRefuse s "a tuple"
                 // (An array, a function or an open tuple reaching a value use's
                 // copy is judged below, as an argument of a declaration is.)
                 // The type variable of a declaration the lambda stands in: the first use decides, as at a type.
                 | IRTInfer aid when standsUnder pid aid ->
                     unify env.Shared.Subst (IRTInfer pid) (IRTInfer aid) |> ignore
                 | IRTInfer aid when (env.Shared.Subst.GetLiteralDefault aid).IsSome ->
                     if lambdaHead || isValueUseVar env pid then unify env.Shared.Subst (IRTInfer pid) (IRTInfer aid) |> ignore
                     elif not (env.Shared.NumericMetOpenParams.ContainsKey pid) then env.Shared.NumericMetOpenParams[pid] <- (List.item i tArgs).Span
                 // AN OPEN ARGUMENT MEETS AN OPEN PARAMETER (both plain
                 // monomorphic variables: a kernel parameter typed after
                 // its body, say): LINKED, not unified -- settled once
                 // the argument is decided (settleOpenArgLinks). A
                 // NON-number decides the parameter as a direct
                 // argument would: `(lambda(x) -> x)(b)` over Bool
                 // cells is a Bool lambda, never a Float64 default the
                 // cell is converted into. A NUMBER leaves the parameter
                 // as it was (its literal-width default, the values the
                 // program always computed): unifying them would let a
                 // later Int64 cell retype an earlier `g(3.0)` to an
                 // integer division.
                 // (Not a parameter the body APPLIES -- a pending arrow
                 // application on it: that is a function-typed slot the
                 // arrow machinery decides, and a halo window handed to it
                 // keeps its own refusal, loops/225.)
                 | IRTInfer aid when aid <> pid && openMono aid
                                     && not (env.Shared.PendingArrowApps |> Seq.exists (fun app ->
                                             match IR.stripUnits (env.Shared.Subst.Resolve app.Head.Type) with
                                             | IRTInfer h -> h = pid
                                             | _ -> false)) ->
                     env.Shared.OpenArgLinks.Add((pid, aid, (List.item i tArgs).Span))
                     // ...and the parameter's deferred NUMERIC DEMANDS
                     // are the argument's too (a non-number it is later
                     // given would bind the parameter and meet them),
                     // so they reach a generic parameter further out:
                     // `let g = lambda(y) -> f(y); g(b)` judges `f`'s
                     // `x + x` at `outer(true)`. A demand refuses only
                     // a non-number; no numeric type changes.
                     for kv in List.ofSeq env.Shared.OpenNumericDemands do
                         match env.Shared.Subst.Resolve (IRTInfer kv.Key) |> IR.stripUnits with
                         | IRTInfer r when r = pid ->
                             let (opName, stringOk) = kv.Value
                             recordOpenNumericDemand env opName stringOk (List.item i tArgs)
                         | _ -> ()
                 | _ -> ())
            | _ -> ()
        // F2: the parameters this call just decided reach the
        // callee's field reads and tuple projections (the call's
        // result is often one: (lambda(q) -> q.x)(p)).
        (match tFunc.Kind with
         | TExprLambda _ -> settleOpenProjections env tFunc
         | TExprVar (n, vid, _) -> chaseValue 64 n vid |> Option.iter (settleOpenProjections env)
         | _ -> ())
    openParamRefusal.Value

/// The call judgment's OPEN SLOTS (judgeCallInstance): a function argument's open parameter meets
/// its declared slot. The first refusal, if any, and the slots bound with their recorded applications.
let private openSlotBindings (env: TypeEnv) (tFunc: TypedExpr) (tArgs: TypedExpr list) (pCopies: IRType list) =
    // A FUNCTION ARGUMENT'S OPEN PARAMETER MEETS ITS DECLARED
    // SLOT -- `let g = lambda(v) -> v(0) * 2.0; ap(g, xs)` with
    // `ap(f: (Float64^1) -> Float64, ..)`. A lambda literal
    // written AT the call is checked against the slot before its
    // body is typed (ExprApp seeds it); a `let`-bound one was
    // typed at its binding, and a parameter its body left open
    // is the caller's to bind: the HM application rule, as for
    // an open argument (below), one level in. Without it the
    // judgment compared only what was concrete, the open
    // parameter kept its zonk default (or its applications the
    // function reading), and g++ was handed a lambda of the
    // wrong type (BL9002). The lambda is one body, so this use
    // decides for every later one. Only a plain monomorphic
    // variable is bound (never a declaration's signature
    // variable, a literal's, or a subscript's), units stripped
    // as everywhere in the judgment (they are unitClash's). A
    // generic slot (`(T^1) -> T`) binds it to this call's copy,
    // which the other arguments then decide -- so a seeded
    // literal's own copy is linked to the judgment's too.
    //
    // A slot that is (or may become) an ARRAY or a FUNCTION binds
    // it only when the body used it as nothing but an
    // application head (lambdaParamOnlyApplied): any other use
    // (`lambda(v) -> v * 2.0`) was typed as a single value while
    // it was open, so a declared array slot is refused at the
    // argument -- annotate the parameter -- and an argument that
    // is not a recognizable lambda is left as before.
    let openSlotRefusal : (int * TypeError) option ref = ref None
    let openSlotVars =
        appArgPairs pCopies (tArgs |> List.map (_.Type))
        |> List.collect (fun (i, pTy, aTy) ->
            match env.Shared.Subst.Resolve pTy, env.Shared.Subst.Resolve aTy with
            | FuncElem (pSlots, _), FuncElem (aSlots, _) when pSlots.Length = aSlots.Length ->
                let li = argLambdaInfo env (List.item i tArgs)
                // (A slot whose array or tuple shape the lambda wrote, `x: T^1`, is met at its cells, G725.)
                List.zip pSlots aSlots |> List.indexed
                |> List.collect (fun (j, (ps, a)) ->
                    shapeLeafPairs env.Shared.Subst false ps a |> List.map (fun (_, ps, a) -> (j, (ps, a))))
                |> List.choose (fun (j, (ps, a)) ->
                    match env.Shared.Subst.Resolve a with
                    | IRTInfer aid when not (env.Shared.Subst.IsPolymorphicId aid)
                                       && (env.Shared.Subst.GetLiteralDefault aid).IsNone
                                       && not (env.Shared.Subst.IsIndexDefault aid) ->
                        let target = stripUnitsDeep env.Shared.Subst (env.Shared.Subst.Resolve ps)
                        // The lambda parameter this slot is, if the
                        // argument is a lambda we can see: is it
                        // used only as an application head?
                        let onlyApplied =
                            li |> Option.bind (fun li ->
                                List.tryItem j li.Params
                                |> Option.filter (fun p -> env.Shared.Subst.Resolve p.Type = IRTInfer aid)
                                |> Option.map (fun p -> lambdaParamOnlyApplied p.VarId li.Body))
                        // Some true: an array or a function; Some
                        // false: open, so it may become one.
                        let shaped =
                            match target with
                            | ArrayElem _ | IRTArrow _ -> Some true
                            | IRTInfer t when (env.Shared.Subst.GetArityConstraint t |> Option.exists (fun k -> k >= 1))
                                              || (env.Shared.Subst.GetRankLowerBound t |> Option.exists (fun k -> k >= 1)) -> Some true
                            | IRTInfer _ -> Some false
                            | _ -> None
                        let bind () =
                            if target = IRTInfer aid then None
                            else
                                // Its recorded applications, taken
                                // while it is still the head's root.
                                let apps =
                                    env.Shared.PendingArrowApps |> List.ofSeq |> List.filter (fun app ->
                                        match env.Shared.Subst.Resolve app.Head.Type with
                                        | IRTInfer h -> h = aid
                                        | _ -> false)
                                match unify env.Shared.Subst (IRTInfer aid) target with
                                | Ok () -> Some (i, apps)
                                | Error _ -> None
                        match shaped, onlyApplied with
                        | None, _ -> bind ()
                        // (`x: T^1` in a lambda kept one value: typed as an array of that rank, G725)
                        | Some _, _ when (env.Shared.Subst.GetArityConstraint aid) |> Option.exists (fun k -> k >= 1) -> bind ()
                        // A generic declaration's value use: the slot decides it.
                        | Some _, _ when isValueUseVar env aid -> bind ()
                        | Some _, Some true -> bind ()
                        | Some true, Some false ->
                            if openSlotRefusal.Value.IsNone then
                                let desc =
                                    match tFunc.Kind with
                                    | TExprVar (name, _, _) -> $"'{name}'"
                                    | _ -> "this function"
                                // A generic slot reads as its rank,
                                // not as a bare type variable.
                                let slotDesc =
                                    match target with
                                    | IRTInfer t ->
                                        let k =
                                            env.Shared.Subst.GetArityConstraint t
                                            |> Option.orElse (env.Shared.Subst.GetRankLowerBound t)
                                            |> Option.defaultValue 1
                                        $"an array of rank {k}"
                                    | t -> ppIRType t
                                openSlotRefusal.Value <-
                                    Some (i, ArgTypeMismatch (i + 1, desc,
                                            $"a function whose parameter {j + 1} is {slotDesc} (the passed lambda's "
                                            + "unannotated parameter is used as a single value in its body, which was typed "
                                            + "before this call: annotate the parameter)",
                                            ppIRType (env.Shared.Subst.Resolve aTy)))
                            None
                        | _ -> None
                    | _ -> None)
            | _ -> [])
    // A GENERIC DECLARATION NAMED AS THE ARGUMENT is an instance at its slot: the
    // slot decides the whole of its signature, inside an array or a tuple and
    // in the result too. (A slot it cannot meet is the judgment's to refuse.)
    for (_, pTy, aTy) in appArgPairs pCopies (tArgs |> List.map (_.Type)) do
        match env.Shared.Subst.Resolve pTy, env.Shared.Subst.Resolve aTy with
        | FuncElem _ as p, (FuncElem _ as a) when freeInferVars env.Shared.Subst a |> Set.exists (isValueUseVar env) ->
            unify env.Shared.Subst a (stripUnitsDeep env.Shared.Subst p) |> ignore
        | _ -> ()
    (openSlotRefusal.Value, openSlotVars)

/// How the name of a length only a call's own binding knows begins (runTimeSizedReturn).
let internal callLengthPrefix = "__hm"

/// The instantiated return of a call whose arguments share a type variable but not a length (instantiatedReturn): each
/// axis on which they differ gets an extent read at run time, as the monomorph's binding has it (IRMono.settleVarying),
/// and an index name they do not share is dropped. None (the declared return) when a copy is still open.
let private runTimeSizedReturn (env: TypeEnv) (tArgs: TypedExpr list) (pCopies: IRType list) (retCopy: IRType)
                               (copyIds: Set<int>) : IRType option =
    let subst = env.Shared.Subst
    let runTime (d: int) (ix: IRIndexType) =
        { ix with Extent = IRParam ($"{callLengthPrefix}{env.Shared.Builder.FreshId()}_extent{d}", 0, IRTNat None) }
    let resolved (v: int) = subst.Resolve (IRTInfer v)
    let argsOf =
        appArgPairs pCopies (tArgs |> List.map (_.Type))
        |> List.choose (fun (_, p, a) ->
            match p with
            | IRTInfer pid when copyIds.Contains pid -> Some (pid, subst.Resolve a)
            | _ -> None)
        |> List.groupBy fst
        |> List.map (fun (pid, args) -> (pid, List.map snd args))
        |> Map.ofList
    // The variable's type with the lengths all of its arguments have, or None when they agree on every one.
    let shared (v: int) =
        match Map.tryFind v argsOf, resolved v with
        | Some args, ArrayElem arr ->
            let axes =
                args |> List.choose (fun a -> match a with ArrayElem aa -> Some aa.IndexTypes | _ -> None)
                |> List.filter (fun ixs -> ixs.Length = arr.IndexTypes.Length)
            let ixs =
                arr.IndexTypes |> List.mapi (fun d ix ->
                    let others = axes |> List.map (List.item d)
                    let ix = if others |> List.forall (fun o -> o.Tag = ix.Tag) then ix else { ix with Tag = None; IxKind = IxKPlain }
                    if others |> List.forall (fun o -> extentsAgree o.Extent ix.Extent) then ix else runTime d ix)
            if ixs = arr.IndexTypes then None else Some (mkArrayLike { arr with IndexTypes = ixs })
        | _ -> None
    // A type computed from such a variable (`b > 2.0`, `abs(b)`) has its shape, so none of its lengths is known.
    let rec computedFromOne (fuel: int) (v: int) =
        fuel > 0
        && (subst.GetElemCastSources v @ subst.GetDerivedSources v
            |> List.exists (fun s -> (shared s).IsSome || computedFromOne (fuel - 1) s))
    let instance (v: int) =
        match shared v, resolved v with
        | Some t, _ -> t
        | None, ArrayElem arr when computedFromOne 16 v ->
            mkArrayLike { arr with IndexTypes = arr.IndexTypes |> List.mapi runTime }
        | None, t -> t
    let r = substInferVars (copyIds |> Seq.map (fun v -> (v, instance v)) |> Map.ofSeq) retCopy |> subst.Resolve
    if Set.isEmpty (Set.intersect (freeInferVars subst r) copyIds) then Some r else None

/// The call's RESULT as the judgment instantiated it (judgeCallInstance), or None for the declared
/// return.
let private instantiatedReturn (env: TypeEnv) (tFunc: TypedExpr) (tArgs: TypedExpr list) (pCopies: IRType list)
                               (retCopy: IRType) (copyIds: Set<int>) (copyMap: Map<int, int>) (closedDecl: bool)
                               (clash: (int * TypeError) option) : IRType option =
    // Extents are NOT part of type identity, and a `T^1` shared
    // by two parameters admits arrays of different lengths
    // (the monomorph reads a `T^k` parameter's extents at run
    // time; loops/150 passes a 9- and a 4-cell array). But a
    // copy taught by the FIRST argument carries that
    // argument's LITERAL extents, so a later argument of a
    // different length means the instance cannot say what
    // length the result has.
    // An argument whose length only the RUN knows is a
    // different length too, as far as this call can tell
    // (G534): `pick(s5, d2)` returning its second argument
    // was typed Idx<5>, and `pick(s5, d2)(4)`, judged in
    // range against that literal, was read past d2's end.
    let extentsDisagree =
        appArgPairs pCopies (tArgs |> List.map (_.Type))
        |> List.exists (fun (_, pTy, aTy) ->
            (staticExtentClash env.Shared.Subst pTy aTy).IsSome
            || (match pTy with
                | IRTInfer pid when copyIds.Contains pid -> literalMeetsRunTimeExtent env.Shared.Subst pTy aTy
                | _ -> false))
    // An ARROW PARAMETER of the callee still OPEN at this call
    // (the caller's own parameter: arrowObligationClash
    // re-recorded the application on it, so the caller's
    // parameter becomes an arrow parameter in turn). The
    // call's result is the INSTANCE's -- the copy, which the
    // re-recorded application's result is part of and which
    // the caller's settlement makes the caller's generic
    // variable. The declared return would tie the CALLER's
    // result to the callee's own signature variable, which
    // every instance of the caller then binds (a second
    // element type was refused, or left unresolved).
    let arrowOpen =
        match calleeDeclId env tFunc with
        | Some fid ->
            (match env.Shared.FuncArrowObligations.TryGetValue fid with
             | true, obs ->
                 obs |> List.exists (fun ob ->
                     match env.Shared.Subst.Resolve (IRTInfer ob.Head) with
                     | IRTInfer h ->
                         (match Map.tryFind h copyMap with
                          | Some c ->
                              (match env.Shared.Subst.Resolve (IRTInfer c) with
                               | IRTInfer _ -> true
                               | _ -> false)
                          | None -> false)
                     | _ -> false)
             | _ -> false)
        | None -> false
    // The call's RESULT is the instantiated return when the
    // arguments determined it completely (no copy left open);
    // otherwise the declared return, as before -- a return the
    // arguments do not reach (a deduced return still being
    // inferred inside its own body) must not be decoupled.
    // Nor is a RECURSIVE call's result instantiated: inside the
    // body the declaration is still being inferred, and a
    // concrete result there would flow back into its own
    // signature through the body/return unify.
    // (An arrow parameter still open: the instance's, above.)
    match clash with
    | Some _ -> None
    | None when closedDecl && arrowOpen -> Some (env.Shared.Subst.Resolve retCopy)
    | None when not closedDecl && not (Set.isEmpty copyIds) -> None
    // ...so the result is the instance's with each such length read at run time, never the first argument's over a
    // value that may have another's. (The declared return would hand this caller the callee's own variable, which its
    // next use then binds for every other call, G454.)
    | None when extentsDisagree -> runTimeSizedReturn env tArgs pCopies retCopy copyIds
    | None ->
        // AN OPEN ARGUMENT MEETS ITS PARAMETER'S COPY -- the
        // HM application rule, for the one kind of open
        // argument that is the caller's own to bind: a plain
        // monomorphic variable (a lambda parameter, the eta
        // wrapper `lambda(__k) -> mean(__k)` a named-function
        // kernel becomes). Without it the result fell back to
        // the DECLARED return, and whatever later resolved the
        // caller's variable (the kernel's row) bound the
        // DECLARATION through it: `method_for(B) <@> mean` over
        // Float64 rows pinned `mean` to Float64, and every later
        // `mean(int_row)` was refused (or, called earlier, died
        // in g++ against the one emitted `double mean(..)`).
        // A declaration's own signature variable (polymorphic)
        // and a literal's width-flexible variable are never
        // bound here: the first is IR monomorphization's, the
        // second adapts to its parameter on its own terms.
        // Not inside a named function DECLARATION body: there an open
        // argument is typically tied to the declaration's own
        // signature (a pack element `head` of `a: Poly<T^1>`), and
        // binding it to a non-generic copy collapsed the declaration to
        // one instance (arity/024, /026, /031).
        //
        // Inside a declaration body the argument that IS the
        // caller's to link is its OWN signature variable
        // (polymorphic, reachable from its signature --
        // TypeEnv.CurrentSignature): `function m2(x: T) -> T
        // = idg(x)`. The HM rule: the COPY is bound to the
        // caller's variable (never the other way), so the
        // result is expressed in the caller's variables and
        // is generalized with them. Only where the two
        // already have the same SHAPE (variable against
        // variable, arrays element-wise): an unshaped `T^k`
        // is never shaped here, since shaping a parameter
        // mid-body re-routes every array expression typed
        // after it (a deferred binop became a zip pipeline
        // the symmetry deduction cannot see through --
        // ad-jvp-comb/085's BL4010 vanished -- and a Poly
        // pack element lost its tail, arity/026, /058). That
        // shape (`m2(row: T^1) = tot(row) / ..` with tot's
        // parameter already an array) is specialized per
        // instance by IR monomorphization instead
        // (IRMono.specializeHMFunction's inner-call learning).
        // Never another declaration's variable leaked in
        // through an unlinked call's declared return, nor a
        // lambda annotation's `T^k` minted in the body.
        // The written variable of a parameter of the LAMBDA being
        // read is the lambda's own (`lambda(a: T^1) -> keep(a)`, gap
        // G1052): unlinked, the result was typed at `keep`'s variable,
        // and a map took the row it returns for one cell.
        let isLambdaParam (aid: int) =
            env.LambdaParamVars |> List.exists (List.exists (fun p ->
                match env.Shared.Subst.Resolve (IRTInfer p) |> IR.stripUnits with
                | IRTInfer v -> v = aid
                | _ -> false))
        let isOwn (aid: int) =
            env.Shared.Subst.IsPolymorphicId aid
            && (isLambdaParam aid
                || (env.CurrentSignature :: env.EnclosingSignatures |> List.concat
                    |> List.exists (fun t -> (freeInferVars env.Shared.Subst (env.Shared.Subst.Resolve t)).Contains aid))
                // (a let-bound lambda typed as the declaration it abbreviates, formalism 4.3: its parameters are its
                // signature. `let h = lambda(y) -> f(y)` took `f`'s declared return, which `f`'s first call then typed.)
                || env.Shared.LetLambdaParamVars |> Seq.exists (fun p ->
                    match env.Shared.Subst.Resolve (IRTInfer p) |> IR.stripUnits with
                    | IRTInfer root -> root = aid
                    | _ -> false))
        // ...or a variable computed from one: a real counterpart, an element, an element cast.
        let rec isOwnOrDerived (fuel: int) (aid: int) =
            isOwn aid
            || (fuel > 0 && env.Shared.Subst.IsPolymorphicId aid
                && (let srcs = env.Shared.Subst.GetElemCastSources aid @ env.Shared.Subst.GetDerivedSources aid
                    not srcs.IsEmpty
                    && srcs |> List.forall (fun s ->
                        match env.Shared.Subst.Resolve (IRTInfer s) |> IR.stripUnits with
                        | IRTInfer leaf -> isOwnOrDerived (fuel - 1) leaf
                        | _ -> false)))
        let rec linkOwn (p: IRType) (a: IRType) : bool =
            let p = stripUnitsDeep env.Shared.Subst (env.Shared.Subst.Resolve p)
            let a = stripUnitsDeep env.Shared.Subst (env.Shared.Subst.Resolve a)
            match p, a with
            | IRTInfer pid, IRTInfer aid when copyIds.Contains pid && isOwnOrDerived 16 aid ->
                (match unify env.Shared.Subst (IRTInfer pid) (IRTInfer aid) with
                 | Ok () -> true
                 | Error _ -> false)
            // The callee's parameter is an array already and the caller's `T^k` has no shape yet (`sd(row: T^1) =
            // sqrt(ve(row))`): the callee's element, at this call, is the ELEMENT OF the caller's variable, known
            // when a call gives that one its array (Subst.ElementVar, G454). The caller's parameter is not shaped.
            | ArrayElem pa, IRTInfer aid when isOwnOrDerived 16 aid ->
                (match stripUnitsDeep env.Shared.Subst pa.ElemType with
                 | IRTInfer pid when copyIds.Contains pid ->
                     (match unify env.Shared.Subst (IRTInfer pid) (env.Shared.Subst.ElementVar aid) with
                      | Ok () -> true
                      | Error _ -> false)
                 | _ -> false)
            | ArrayElem pa, ArrayElem aa when pa.IndexTypes.Length = aa.IndexTypes.Length ->
                linkOwn pa.ElemType aa.ElemType
            | IRTTuple ps, IRTTuple xs when ps.Length = xs.Length ->
                List.fold2 (fun acc x y -> linkOwn x y || acc) false ps xs
            | _ -> false
        // AN UNANNOTATED PARAMETER BESIDE ANOTHER ARGUMENT OF ITS VARIABLE (G1121): `lambda(b) -> pick(x, b)` over `T^1`
        // parameters says of `b` what `lambda(b: T^1)` says, its rank, and the row it meets decides the rest. Bound to
        // x's type it took x's length too, and a row of another length was refused. (In a declaration's own body its
        // own unannotated parameter alone, `function g(b) = pick(x, b)`.)
        let inDeclaration = env.CurrentGenericObligations.IsSome && not env.InLambdaBody
        let rankedHere =
            if Set.isEmpty copyIds then Set.empty
            else
                let rankOf (t: IRType) =
                    match t with
                    | ArrayElem at when at.IndexTypes |> List.forall (fun ix -> ix.IxKind = IxKPlain && ix.Rank = 1 && ix.Symmetry = SymNone) ->
                        Some at.IndexTypes.Length
                    | IRTInfer v -> env.Shared.Subst.GetArityConstraint v |> Option.filter (fun k -> k >= 1)
                    | _ -> None
                let unrankedVar (t: IRType) =
                    match t with
                    | IRTInfer v when (env.Shared.Subst.GetArityConstraint v).IsNone
                                      && (env.Shared.Subst.GetLiteralDefault v).IsNone
                                      && not (env.Shared.Subst.IsIndexDefault v)
                                      && (env.Shared.Subst.GetElemCastSources v).IsEmpty
                                      && (env.Shared.Subst.GetDerivedSources v).IsEmpty
                                      && (isOwn v || (not inDeclaration && not (env.Shared.Subst.IsPolymorphicId v))) -> Some v
                    | _ -> None
                appArgPairs pCopies (tArgs |> List.map (_.Type))
                |> List.choose (fun (i, p, a) ->
                    match p with
                    | IRTInfer pid when copyIds.Contains pid -> Some (pid, (i, stripUnitsDeep env.Shared.Subst (env.Shared.Subst.Resolve a)))
                    | _ -> None)
                |> List.groupBy fst
                |> List.collect (fun (pid, args) ->
                    let args = args |> List.map (fun (_, (_, t)) -> t)
                    let unranked = args |> List.choose unrankedVar
                    let ranks =
                        match args |> List.choose rankOf |> List.distinct with
                        // (`function h(a, b) = pick(a, b)`: the callee's own caret)
                        | [] when inDeclaration && (List.distinct args).Length > 1 -> rankOf (IRTInfer pid) |> Option.toList
                        | ranks -> ranks
                    match ranks with
                    | [ k ] when args |> List.forall (fun t -> (rankOf t).IsSome || (unrankedVar t).IsSome)
                                 && unranked |> List.forall (fun v -> env.Shared.Subst.GetRankLowerBound v |> Option.forall (fun b -> b <= k)) ->
                        for v in unranked do env.Shared.Subst.ConstrainArity(v, k)
                        // (a lambda bound to a name is a value of its own: what no use decided has the array's type)
                        args |> List.tryPick (fun t ->
                            match t with
                            | ArrayElem at when (freeInferVars env.Shared.Subst t).IsEmpty -> Some (mkArrayLike { at with IsVirtual = false; Identity = None })
                            | _ -> None)
                        |> Option.iter (fun row ->
                            for t in args do
                                match t with
                                | IRTInfer v when not (env.Shared.Subst.IsPolymorphicId v) -> env.Shared.Subst.MarkRowDefault(v, row)
                                | _ -> ())
                        unranked
                    | _ -> [])
                |> Set.ofList
        // TWO ROWS OF ONE WRITTEN VARIABLE (G1052): `pick(b, a)` over `T^1` parameters, `b` and `a` rows the caller
        // knows by different variables. Linked to the first, the result would have b's length, which a's rows need not
        // have: it is an array of that element whose lengths only the run knows.
        let apart =
            if Set.isEmpty copyIds then Map.empty
            else
                appArgPairs pCopies (tArgs |> List.map (_.Type))
                |> List.choose (fun (_, p, a) ->
                    match p, stripUnitsDeep env.Shared.Subst (env.Shared.Subst.Resolve a) with
                    | IRTInfer pid, (IRTInfer aid as t) when copyIds.Contains pid ->
                        env.Shared.Subst.GetArityConstraint aid
                        |> Option.filter (fun k -> k >= 1)
                        |> Option.map (fun k -> (pid, (t, k, isLambdaParam aid || isOwn aid || rankedHere.Contains aid)))
                    | IRTInfer pid, (ArrayElem at as t) when copyIds.Contains pid && at.IndexTypes |> List.forall (fun ix -> ix.IxKind = IxKPlain && ix.Rank = 1 && ix.Symmetry = SymNone) ->
                        Some (pid, (t, at.IndexTypes.Length, false))
                    | _ -> None)
                |> List.groupBy fst
                |> List.choose (fun (pid, args) ->
                    let args = args |> List.map snd
                    let (first, k, _) = args.Head
                    // (two arrays whose lengths have two names, `like I` beside a row the body has read a cell of, G1131)
                    let otherLength (t: IRType) =
                        match first, t with
                        | ArrayElem x, ArrayElem y when x.IndexTypes.Length = y.IndexTypes.Length ->
                            List.exists2 (fun (ix: IRIndexType) (iy: IRIndexType) -> not (extentsAgree ix.Extent iy.Extent)) x.IndexTypes y.IndexTypes
                        | _ -> false
                    if ((args |> List.exists (fun (_, _, own) -> own) && args |> List.exists (fun (t, _, _) -> t <> first))
                        || args |> List.exists (fun (t, _, _) -> otherLength t))
                       && args |> List.forall (fun (_, k', _) -> k' = k)
                    then Some (pid, (first, k))
                    else None)
                |> Map.ofList
                |> Map.map (fun _ (first, k) ->
                    let elem = match first with IRTInfer v -> env.Shared.Subst.ElementVar v | ArrayElem at -> at.ElemType | t -> t
                    let axis (d: int) =
                        { Id = env.Shared.Builder.FreshId(); Rank = 1; Symmetry = SymNone; Tag = None; IxKind = IxKPlain
                          Kind = SDimension; Dependencies = []
                          Extent = IRParam ($"{callLengthPrefix}{env.Shared.Builder.FreshId()}_extent{d}", 0, IRTNat None) }
                    mkArrayLike { ElemType = elem; IndexTypes = List.init k axis; IsVirtual = false; Identity = None })
        let linked =
            if Set.isEmpty copyIds then
                // A CLOSED signature: nothing to link. But an
                // open argument meeting a CONCRETE SCALAR
                // parameter -- the residual `__pa` of a
                // partial application (`pick(v)` reaching the
                // array instance's `i: Int64`), a one-body
                // lambda's parameter passed on (`lambda(k) ->
                // f(k)`) -- zonk-defaulted to Float64, and
                // g++ was handed a double for an `int64_t`
                // parameter (BL9002). It is not BOUND here (a
                // kernel's row may still bring `Nat<I>`,
                // which an Int64 binding would refuse); the
                // parameter's type becomes its DEFAULT
                // (Subst.paramDefaults), what zonk gives it
                // if nothing else does.
                // Nor is it left unjudged: the call is judged
                // again once the row decided it
                // (SharedTables.OpenCallArgs) -- a Float64 row into
                // `i: Int64` is the mismatch it would have been
                // written directly, a foreign `Nat<M>` into
                // `Nat<L>` too.
                appArgPairs pCopies (tArgs |> List.map (_.Type))
                |> List.iter (fun (i, pTy, aTy) ->
                    match env.Shared.Subst.Resolve aTy, IR.stripUnits (env.Shared.Subst.Resolve pTy) with
                    | OpenVar aid, (IRTScalar _ | IRTIdxTagged (IRTScalar _, IRefNamed _) as p)
                            when not (env.Shared.Subst.IsPolymorphicId aid)
                                 && (env.Shared.Subst.GetLiteralDefault aid).IsNone
                                 && (env.Shared.Subst.GetArityConstraint aid).IsNone
                                 && (env.Shared.Subst.GetRankLowerBound aid).IsNone ->
                        (match p with
                         | IRTScalar et -> env.Shared.Subst.MarkParamDefault(aid, et)
                         | _ -> ())
                        env.Shared.OpenCallArgs.Add (List.item i tArgs) |> ignore
                    | _ -> ())
                false
            elif inDeclaration then
                appArgPairs pCopies (tArgs |> List.map (_.Type))
                |> List.fold (fun acc (_, pTy, aTy) ->
                    linkOwn pTy aTy || acc) false
            else
                let isCopy (pTy: IRType) = match pTy with IRTInfer v -> copyIds.Contains v | _ -> false
                // (a variable of rows that differ is linked to the first of them alone: `apart` types the result)
                let metApart = System.Collections.Generic.HashSet<int>()
                let isSecondApart (pTy: IRType) = match pTy with IRTInfer v when apart.ContainsKey v -> not (metApart.Add v) | _ -> false
                // A TUPLE argument is linked component by component: the
                // wrapper of a width-only `Tuple<N>` function hands on a
                // tuple of its own open variables, and left unlinked they
                // took the declared return, so the first kernel use decided
                // the declaration (G637).
                let rec linkOpen (acc: bool) (i: int, pTy: IRType, aTy: IRType) : bool =
                    // A lambda nested in a generic declaration
                    // owns fresh monomorphic parameters too.
                    // Link those to this call's copies before
                    // falling back to a declared return; an eta
                    // kernel must never bind the callee itself.
                    if isSecondApart pTy then acc else
                    if linkOwn pTy aTy then true else
                    match env.Shared.Subst.Resolve aTy, IR.stripUnits (env.Shared.Subst.Resolve pTy) with
                    | IRTTuple xs, IRTTuple ps when xs.Length = ps.Length ->
                        List.zip ps xs |> List.fold (fun acc (p, x) -> linkOpen acc (i, p, x)) acc
                    | OpenVar aid, _ when not (env.Shared.Subst.IsPolymorphicId aid)
                                       && (env.Shared.Subst.GetLiteralDefault aid).IsNone
                                       && not (env.Shared.Subst.IsIndexDefault aid) ->
                        // A CONCRETE scalar parameter -- no copy in
                        // it, so binding links nothing -- is not
                        // bound either, as for a closed signature
                        // (above): the argument's default, judged
                        // again once known. An unannotated index
                        // parameter pinned `Int64` in the generic
                        // body (`g(m: T^1, k) = m(k)`) is re-pinned
                        // `Nat<L>` by an array instance this very
                        // call may become; binding a kernel's
                        // parameter Int64 here dropped the proof a
                        // `range<L>` row brings (a BL8006 guard)
                        // and let a foreign `range<M>` through.
                        match IR.stripUnits (env.Shared.Subst.Resolve pTy) with
                        | IRTScalar et when (env.Shared.Subst.GetArityConstraint aid).IsNone
                                            && (env.Shared.Subst.GetRankLowerBound aid).IsNone ->
                            env.Shared.Subst.MarkParamDefault(aid, et)
                            env.Shared.OpenCallArgs.Add (List.item i tArgs) |> ignore
                            true
                        // Another argument made this variable an array (`pick(x, b)` over `a: T^1, b: T^1`): the two
                        // share the element type and the rank, never a length or an axis. A parameter written `b: T^1`
                        // has its rank already, and its row decides the rest.
                        | ArrayElem _ when isCopy pTy && (env.Shared.Subst.GetArityConstraint aid).IsSome -> acc
                        | _ ->
                        (match unify env.Shared.Subst (IRTInfer aid) (stripUnitsDeep env.Shared.Subst pTy) with
                         | Ok () -> true
                         | Error _ -> acc)
                    | _ -> acc
                appArgPairs pCopies (tArgs |> List.map (_.Type)) |> List.fold linkOpen false
        let r = env.Shared.Subst.Resolve (if apart.IsEmpty then retCopy else substInferVars apart retCopy)
        // The callee's own copies, by what stands for each now: a generic function passed as an argument brings copies
        // too, and one the call does not decide (`keep(dbl)`) is a later use's to decide.
        let calleeCopies =
            copyMap |> Map.toSeq |> Seq.choose (fun (_, c) ->
                match IR.stripUnits (env.Shared.Subst.Resolve (IRTInfer c)) with
                | IRTInfer root -> Some root
                | _ -> None)
            |> Set.ofSeq
        let openCopies = Set.intersect (freeInferVars env.Shared.Subst r) (Set.intersect copyIds calleeCopies)
        if Set.isEmpty openCopies then Some r
        else
            // Linked: every copy the return still mentions is
            // reachable from a parameter copy, i.e. from the
            // arguments -- the caller's variables now carry it.
            let paramFree =
                pCopies |> List.map (fun t -> freeInferVars env.Shared.Subst (env.Shared.Subst.Resolve t))
                |> Set.unionMany
            // An ELEMENT-CAST / comparison result copy (`T
            // with element Bool`) is reached through its
            // sources: once they are the arguments', so is
            // it. Left out, the eta wrapper a named-function
            // kernel becomes (`<@> pos`) took the DECLARED
            // return and bound the declaration's own result
            // variable at that one kernel use -- every array
            // instance then returned a scalar.
            // Transitively: a chained result (`Float64(x) > 0.5`)
            // has an elem-cast copy as its source.
            let rec reachedViaSources (fuel: int) (v: int) =
                let srcs = env.Shared.Subst.GetElemCastSources v @ env.Shared.Subst.GetDerivedSources v
                fuel > 0 && not srcs.IsEmpty
                && srcs |> List.forall (fun s ->
                    freeInferVars env.Shared.Subst (env.Shared.Subst.Resolve (IRTInfer s))
                    |> Set.forall (fun f -> paramFree.Contains f || reachedViaSources (fuel - 1) f))
            let openCopies = openCopies |> Set.filter (fun v -> not (reachedViaSources 16 v))
            // The Bool of a call at the declaration's own open variable (`gt(z)`) is the
            // declaration's as `z > 1` is: `!gt(z)` has z's shape too (gap G800).
            let rec staysOpen (fuel: int) (v: int) =
                env.Shared.Subst.IsPolymorphicId v
                || (let srcs = env.Shared.Subst.GetElemCastSources v
                    fuel > 0 && not srcs.IsEmpty
                    && srcs |> List.forall (fun s ->
                        match env.Shared.Subst.Resolve (IRTInfer s) |> IR.stripUnits with
                        | IRTInfer leaf -> staysOpen (fuel - 1) leaf
                        | _ -> false)
                    && (env.Shared.Subst.MarkPolymorphic v; true))
            if linked && Set.isSubset openCopies paramFree then
                freeInferVars env.Shared.Subst r |> Set.iter (staysOpen 16 >> ignore)
                Some r
            else None

/// The bare `T` variables of a callee whose letter it spells another way too, each with the variable of the letter's
/// cells (recordDerivedDemands).
let private letterCellsOf (env: TypeEnv) (tFunc: TypedExpr) : Map<int, int> =
    match calleeDeclId env tFunc |> Option.map env.Shared.FuncGenericObligations.TryGetValue with
    | Some (true, obs) ->
        obs |> List.choose (function GOElemAgree (v, w, op) when op = letterDemand -> Some (v, w) | _ -> None) |> Map.ofList
    | _ -> Map.empty

/// The variables a call's arguments bring that belong to this call alone: those of a generic function named as an
/// argument (`ap(tot, y)`), typed at a copy of its signature (instantiateGenericValueUse). The call decides them with
/// the callee's own copies: `ap(f: (T^1) -> T^0, x: T^1)` makes `tot`'s element the element of `y` (gap G804).
let private genericUseCopiesOf (env: TypeEnv) (tArgs: TypedExpr list) : Set<int> =
    tArgs |> List.map (fun a ->
        match env.Shared.Subst.Resolve a.Type with
        | FuncElem _ as t -> freeInferVars env.Shared.Subst t |> Set.filter env.Shared.GenericUseCopyVars.Contains
        | _ -> Set.empty)
    |> Set.unionMany

/// The same for a VARIADIC call: each element of a pack meets its own argument, so `first(xs, ys)` over `args: Poly<T^1>`
/// is typed at this call's width (G454). None, the declared return, where the arguments do not decide it: a result whose
/// rank the arity decides, an element that adapts or clashes (monomorphization judges it).
let private polyInstantiatedReturn (env: TypeEnv) (tFunc: TypedExpr) (argParamTys: IRType list) (tArgs: TypedExpr list)
                                   (retTy: IRType) : IRType option =
    match calleeQuantifier env tFunc with
    | _, false -> None
    | quantified, closedDecl ->
        // (A lone pack takes every argument as one element, a tuple too: formalism 4.3.)
        let pairs =
            match argParamTys |> List.map env.Shared.Subst.Resolve with
            | [ IRTPoly (inner, _) ] -> tArgs |> List.mapi (fun i a -> (i, inner, a))
            | _ -> polyArgPairs env argParamTys tArgs
        let copied, copyIds, copyMap =
            instantiateOpenVarsWithMap env.Shared.Subst quantified ((pairs |> List.map (fun (_, p, _) -> p)) @ [retTy])
        if copyIds.IsEmpty then None
        else
            let pCopies = List.truncate pairs.Length copied
            let args = pairs |> List.map (fun (_, _, a) -> a)
            let decided = Set.union copyIds (genericUseCopiesOf env tArgs)
            let clash =
                List.zip pCopies args |> List.indexed |> List.tryPick (fun (i, (p, a)) ->
                    argPairClash env.Shared.Subst decided true ALNone p a.Type |> Option.map (fun e -> (i, e)))
            instantiatedReturn env tFunc args pCopies (List.last copied) copyIds copyMap closedDecl clash

/// A bare `T` written only in a body (`let s: T = 0` under `x: T^1`) that its value gave no type of its own is a cell of
/// the letter: nothing else decides it, and a call would leave it open. `signature`: the types the declaration writes.
let internal settleBodyLetters (env: TypeEnv) (signature: IRType list) : unit =
    let subst = env.Shared.Subst
    let letters = subst.LettersInScope
    for (name, arity, var) in letters do
        if arity = Subst.BareLetter then
            match var, subst.Resolve var, letters |> List.tryFind (fun (n, k, _) -> n = name && k = 0) with
            | IRTInfer own, (IRTInfer leaf as still), Some (_, _, cell)
                    when (leaf = own || (subst.GetLiteralDefault leaf).IsSome)
                         && not (signature |> List.exists (fun t -> (freeInferVars subst (subst.Resolve t)).Contains leaf)) ->
                unify subst still cell |> ignore
            | _ -> ()

/// `function rr(a: T) -> T^0 = a`: the body makes a letter's bare `T` and its cell one variable, so the bare one is a
/// declared scalar too (declaredScalarsOf: the plain name in its set).
let internal noteMergedScalars (env: TypeEnv) (key: IRId) : unit =
    match env.Shared.FuncDeclaredScalars.TryGetValue key with
    | true, (ps, ret, names) ->
        let subst = env.Shared.Subst
        let letters = subst.LettersInScope
        let merged =
            letters |> List.choose (fun (name, arity, var) ->
                if arity <> Subst.BareLetter || not (names.Contains (name + "^0")) then None
                else
                    letters |> List.tryPick (fun (n, k, cell) ->
                        match subst.Resolve var, subst.Resolve cell with
                        | IRTInfer a, IRTInfer b when n = name && k = 0 && a = b -> Some name
                        | _ -> None))
        if not merged.IsEmpty then
            env.Shared.FuncDeclaredScalars[key] <- (ps, ret, Set.union names (Set.ofList merged))
    | _ -> ()

/// What a finished body asks of the variables DERIVED from its signature's (Subst.DerivedPairs, minted at or after
/// `lo`): a real counterpart (`abs`), an element, the cell of a letter. When the body fixed one, or merged it with
/// another source's (`abs(x) + abs(y)`), each call must make the sources agree: judged at the instance like any other.
let internal recordDerivedDemands (env: TypeEnv) (lo: int) (acc: ResizeArray<GenericObligation>) : unit =
    let subst = env.Shared.Subst
    let openPoly (v: int) =
        match IR.stripUnits (subst.Resolve (IRTInfer v)) with
        | IRTInfer x when subst.IsPolymorphicId x -> Some x
        | _ -> None
    let rec elemOf (t: IRType) =
        match IR.stripUnits t with
        | ArrayElem a -> elemOf (subst.Resolve a.ElemType)
        | t -> t
    let pairs = subst.DerivedPairs lo
    // One letter, several spellings (`a: T^1, b: T^2, c: T`): where the body gave one its shape, its cells are the
    // letter's variable; where it fixed the letter (`x: T^1 -> T^0` returning a Float64), they are that type.
    for (r, s, kind) in pairs do
        match kind, elemOf (subst.Resolve (IRTInfer r)), subst.Resolve (IRTInfer s) with
        | (ElementOf | CellOf), IRTInfer e, (ArrayElem _ as shaped) ->
            (match elemOf shaped with
             | IRTInfer e2 when e2 <> e && subst.IsPolymorphicId e2 -> unify subst (IRTInfer e) (IRTInfer e2) |> ignore
             | IRTScalar et when subst.IsPolymorphicId e -> acc.Add(GOElemIs (e, et))
             | _ -> ())
        | (ElementOf | CellOf), IRTScalar et, (ArrayElem _ as shaped) ->
            (match elemOf shaped with
             | IRTInfer e2 when subst.IsPolymorphicId e2 && (subst.GetLiteralDefault e2).IsNone -> acc.Add(GOElemIs (e2, et))
             | _ -> ())
        | CellOf, IRTInfer e, IRTScalar et when subst.IsPolymorphicId e -> acc.Add(GOElemIs (e, et))
        | _ -> ()
    let opOf (kind: DerivedKind) =
        match kind with
        | RealCounterpart -> "abs()"
        | ComplexPart -> "real() or imag()"
        | ComplexAngle | ElementOf | CellOf -> "an operator"
    for (r, s, kind) in pairs do
        match openPoly s, elemOf (subst.Resolve (IRTInfer r)) with
        | None, _ -> ()
        // (an angle is a Float64 whatever the source is: it asks nothing of it)
        | _ when kind = ComplexAngle -> ()
        | Some sv, IRTScalar et ->
            acc.Add(
                match kind with
                | RealCounterpart -> GOPromotion (sv, opOf kind, et, false)
                | ComplexPart | ComplexAngle -> GOComplexPart (sv, et)
                | ElementOf | CellOf -> GOElemIs (sv, et))
        // (named by the letter's `T^k` where the body gave that no shape: a variable the signature has)
        | Some sv, IRTInfer rv when kind = CellOf ->
            let cells =
                match subst.GetDerived rv with
                | Some (caret, ElementOf) -> openPoly caret |> Option.defaultValue rv
                | _ -> rv
            if cells <> sv then acc.Add(GOElemAgree (sv, cells, letterDemand))
        | Some sv, IRTInfer rv ->
            for (r2, s2, kind2) in pairs do
                if s2 <> s && kind2 = kind then
                    match elemOf (subst.Resolve (IRTInfer r2)), openPoly s2 with
                    | IRTInfer rv2, Some sv2 when rv2 = rv && sv2 <> sv && sv < sv2 -> acc.Add(GOElemAgree (sv, sv2, opOf kind))
                    | _ -> ()
        | _ -> ()

/// What the lambdas of a finished generic body ask of the declaration's type variables: a lambda that is one value is
/// typed before the call that makes its parameter such a variable (`let mut g = lambda(y) -> y * 2.0`, `g(x)`,
/// SharedTables.OneValueParamScopes), so its operators are recorded once more, now that the operands are known.
let internal recordOneValueDemands (env: TypeEnv) (body: TypedExpr) : unit =
    if env.Shared.OneValueParamScopes.Count > 0 then
        let rec walk (inLambda: bool) (e: TypedExpr) =
            StackGuard.check "type checking" e.Span
            (match e.Kind with
             | TExprBinOp ((Elementwise | Outer), op, l, r) when inLambda ->
                 recordGenericNumericObligation env op l r
                 recordGenericMixObligation env op l r
             | TExprUnaryOp (OpNeg, x) when inLambda -> recordGenericNegationObligation env x
             | _ -> ())
            let inside = match e.Kind with TExprLambda _ -> true | _ -> inLambda
            for c in typedExprChildren e do walk inside c
        walk false body

/// THE VALUE USES OF GENERIC DECLARATIONS (GenericValueUse) whose parameters are
/// known by now. A call hands an array, a tuple or a caret of another rank to an
/// INSTANCE of the declaration checked at it (applyFunction's attempts); a use as
/// a value meets the same parameters through its slot, or through the calls it
/// reaches, so it names the same instance: the reference is replaced before zonk
/// (SharedTables.ArrowRetargets). `from`: the first use to look at. Returns the
/// refusals, each located at the reference.
let internal settleGenericValueUses (env: TypeEnv) (from: int) (final: bool) : (Span * TypeError) list =
    let subst = env.Shared.Subst
    let errors = ResizeArray<Span * TypeError>()
    let argsOf (at: Span) (t: IRType) =
        match subst.Resolve t with
        | FuncElem (ps, _) -> ps |> List.map (fun p -> mkTypedSpan (TExprVar ("__use_arg", 0, None)) p at)
        | _ -> []
    let rec instanceAt (fuel: int) (decl: TypedExpr) (args: TypedExpr list) : TypeResult<TypedExpr option> =
        let paramTys = match subst.Resolve decl.Type with FuncElem (ps, _) -> ps | _ -> []
        let wanted =
            enumKeyArrayInstanceOf env decl paramTys args
            |> Option.orElseWith (fun () -> tupleInstanceOf env decl args)
            |> Option.orElseWith (fun () -> rankInstanceOf env decl args)
            |> Option.orElseWith (fun () -> arrowArrayArgs env decl args true)
        match wanted with
        | Some (fid, arrays) when fuel > 0 ->
            arrowVariantHook.Value env fid arrays
            |> Result.bind (fun head ->
                let head = { head with Span = decl.Span }
                instanceAt (fuel - 1) head args |> Result.map (Option.orElse (Some head)))
        | _ -> Ok None
    let mutable i = from
    while i < env.Shared.GenericValueUses.Count do
        let u = env.Shared.GenericValueUses[i]
        i <- i + 1
        if not u.Settled then
            let args = argsOf u.Node.Span u.Node.Type
            let settled = args |> List.forall (fun a -> Set.isEmpty (freeInferVars subst a.Type))
            if settled || final then u.Settled <- true
            let instanced = match calleeDeclId env u.Decl with Some fid -> env.Shared.ArrowDeclSources.ContainsKey fid | None -> false
            if instanced then
                match instanceAt 8 u.Decl args with
                | Ok None -> ()
                | Ok (Some head) ->
                    u.Settled <- true
                    let node = instantiateGenericValueUse env head
                    (match unify subst node.Type u.Node.Type with
                     | Ok () -> env.Shared.ArrowRetargets[u.Node] <- node
                     | Error e -> errors.Add((u.Node.Span, e)))
                | Error e ->
                    u.Settled <- true
                    errors.Add((errorOwnSpan e |> Option.defaultValue u.Node.Span, e))
    List.ofSeq errors

/// A projection of a kernel's open parameter handed to a parameter that is an array (`tot(real(r))` over `tot(x: T^1)`):
/// the parameter is a row, and is given that shape before the call is judged (G1115).
let private shapeOpenProjections (env: TypeEnv) (paramTys: IRType list) (tArgs: TypedExpr list) : unit =
    if env.InLambdaBody then
        let n = min paramTys.Length tArgs.Length
        List.iter2 (fun pTy (arg: TypedExpr) ->
            let subst = env.Shared.Subst
            let rank =
                match IR.stripUnits (subst.Resolve pTy) with
                | ArrayElem pa -> pa.IndexTypes.Length
                | IRTInfer pid -> subst.GetArityConstraint pid |> Option.defaultValue 0
                | _ -> 0
            match subst.Resolve arg.Type with
            | OpenVar v when rank >= 1 && not (subst.IsPolymorphicId v) && not (subst.ShapeSources v).IsEmpty ->
                requireArrayArgMinRank env arg "call" rank |> ignore
            | _ -> ()) (List.truncate n paramTys) (List.truncate n tArgs)

let rec internal dispatchAppOrIndex (env: TypeEnv) (tFunc: TypedExpr) (tArgs: TypedExpr list) : TypeResult<TypedExpr> =
    // MATCH ON THE RESOLVED HEAD, when the head is a bare inference var.
    //
    // `tFunc.Type` is whatever the head node was stamped with where it was
    // BUILT. For a call to a function with a DEDUCED (unannotated) return
    // type, that is the var the checker minted at the call site -- the real
    // array only ever appears in the substitution. Every arm below needs a
    // concrete `ArrayElem` / `FuncElem` shape, so a var head missed all of
    // them and fell into the catch-all, which mints a FRESH var and returns
    // Ok. That vacuity is why
    //
    //     function grid(ts: Array<Float64 like Idx<4>>) = ...rank 2...
    //     let cells = grid(tim)
    //     let row0 = cells(0)
    //
    // typed `row0` as a SCALAR: `check` passed, and codegen -- which sees
    // the post-monomorphization rank-2 binding type -- emitted
    // `double row0 = Array<double,1>{ cells.data[0L], ... }`. Annotating
    // either the function's return or the binding hid it, because then the
    // head was already concrete here.
    //
    // Narrow ON PURPOSE: only a bare `IRTInfer` head is resolved. A head that
    // already matched an arm keeps matching that arm with the same binding,
    // so this can only convert "fell into the vacuous catch-all" into "routed
    // properly" -- and a head that is still open after Resolve reaches the
    // same catch-all it always did.
    let headTy =
        match tFunc.Type with
        | IRTInfer _ -> env.Shared.Subst.Resolve tFunc.Type
        // (an open unit says nothing of what the head is)
        | OpenVar _ -> env.Shared.Subst.Resolve (IR.stripUnits tFunc.Type)
        | t -> t
    // Round 6: literal-only arguments take the width their position fixes.
    let tArgs = adaptArrowLiteralArrays env tFunc tArgs
    let tArgs = adaptLiteralArgs env (env.Shared.Subst.Resolve headTy) tArgs
    match literalArgMisfit env (env.Shared.Subst.Resolve headTy) tArgs with
    | Some (a, msg) ->
        if a.Span.StartLine > 0 then setCurrentExprSpan a.Span
        Error (ImplicitNumericMix msg)
    | None ->
    // THE CHAIN OF ATTEMPTS, in order. Each attempt recognises one form and owns it (Ok or Error);
    // one that declines (ValueNone) passes the same head and arguments to the next. The three head
    // shapes are disjoint (ArrayElem and FuncElem are disjoint views of an arrow), so an array head
    // meets attempts 1-6, a function head attempt 7 alone, any other head attempts 8-10, and every
    // chain ends in the catch-all.
    match headTy with
    | ArrayElem arrTy when (signlessAntisymRead env.Shared.Subst.Resolve arrTy tArgs.Length).IsSome ->
        Error (signlessAntisymRead env.Shared.Subst.Resolve arrTy tArgs.Length).Value
    | ArrayElem arrTy ->
        (match tryWreathSubscript env tFunc tArgs arrTy with
         | ValueSome r -> r
         | ValueNone ->
         match tryTreePathSubscript env tFunc tArgs arrTy with
         | ValueSome r -> r
         | ValueNone ->
         match tryProductFrameSubscript env tFunc tArgs headTy arrTy with
         | ValueSome r -> r
         | ValueNone ->
         match tryCompactFullSubscript env tFunc tArgs arrTy with
         | ValueSome r -> r
         | ValueNone ->
         match tryCoordinateSubscript env tFunc tArgs headTy arrTy with
         | ValueSome r -> r
         | ValueNone ->
         match tryOverIndexing env tFunc tArgs headTy arrTy with
         | ValueSome r -> r
         | ValueNone -> applyUnknownHead env tFunc tArgs)
    // BOUND, not returned (see the comment at judgeCall's hand-off to completeCall).
    // TAILCALLS-OFF: tail calls are off since 2026-11-30 (Blade.fsproj); the binding is no longer needed for speed.
    | FuncElem (paramTys, retTy) -> (match applyFunction env tFunc tArgs paramTys retTy with Ok applied -> Ok applied | Error e -> Error e)
    | _ ->
    match tryHaloWindowRead env tFunc tArgs headTy with
    | ValueSome r -> r
    | ValueNone ->
    match tryCaretParamSubscript env tFunc tArgs headTy with
    | ValueSome r -> r
    | ValueNone ->
    match tryOpenHeadApplication env tFunc tArgs headTy with
    | ValueSome r -> r
    | ValueNone -> applyUnknownHead env tFunc tArgs

/// Attempt 6 of dispatchAppOrIndex: more subscripts than the array has coordinates.
// OVER-INDEXING: more subscripts than the array has coordinates. Every
// array arm above guards on a coordinate count, so `xs(0, 1)` on a rank-1
// array matched none of them and reached the fresh-var catch-all: `check`
// passed and g++ was handed `double[...]` (BL9002). Dimensional currying
// reads the excess as an application of the ELEMENT, `xs(0)(1)`: an
// element that takes arguments (a function or an array, formalism 4.3's
// `models(lat, lon)(params)`) consumes them; any other element is refused
// here, at the first excess subscript. An element still OPEN is refused
// too: it is a `T^k` parameter's element variable, which stands for a
// single value, and re-dispatching it would only re-enter the catch-all.
and private tryOverIndexing (env: TypeEnv) (tFunc: TypedExpr) (tArgs: TypedExpr list) (headTy: IRType) (arrTy: IRArrayType)
                            : TypeResult<TypedExpr> voption =
    let applies =
        not (List.isEmpty tArgs) && tArgs.Length > arrayCoordCount arrTy
    if not applies then ValueNone
    else
    ValueSome <|
        let coords = arrayCoordCount arrTy
        match IR.stripUnits (env.Shared.Subst.Resolve arrTy.ElemType) with
        | ArrayElem _ | FuncElem _ | IRTArrow _ ->
            let now, rest = List.splitAt coords tArgs
            dispatchAppOrIndex env tFunc now
            |> Result.bind (fun head -> dispatchAppOrIndex env head rest)
        | _ ->
            if tArgs[coords].Span.StartLine > 0 then setCurrentExprSpan (tArgs[coords].Span)
            // Named as the program spells it: a `T^k` parameter's type is
            // `T^k`, not the array shape its use synthesized
            // (`Array<'a like Idx<n>>`).
            let shown =
                match env.Shared.Subst.CaretSpellingOf headTy with
                | Some caret -> caret
                | None -> ppIRType headTy
            Error (IndexOverApplied (shown, coords, tArgs.Length))

/// Attempt 7 of dispatchAppOrIndex, the only one a function head meets: the CALL, judged against
/// the callee's parameters.
and private applyFunction (env: TypeEnv) (tFunc: TypedExpr) (tArgs: TypedExpr list) (paramTys: IRType list) (retTy: IRType)
                          : TypeResult<TypedExpr> =
    match prepareCallArgs env tFunc paramTys tArgs with
    | Error e -> Error e
    | Ok tArgs ->
    shapeOpenProjections env paramTys tArgs
    // AN ARRAY OF ENUMIDX VALUES at a parameter the callee observes: the call
    // of the declaration's array instance at it (enumKeyArrayInstanceOf), so
    // the body observes the written values where it reads them and a value
    // that only travels keeps its EnumIdx type.
    match enumKeyArrayInstanceOf env tFunc paramTys tArgs with
    | Some (fid, arrays) ->
        arrowVariantHook.Value env fid arrays
        |> Result.bind (fun head -> dispatchAppOrIndex env { head with Span = tFunc.Span } tArgs)
    | None ->
    // A SYMBOLIC-RANK PARAMETER (`x: T^k`) whose rank the declaration's
    // body decided (SharedTables.FuncRankGenericParams) handed an array of
    // ANOTHER rank: the call of the declaration's instance at that array,
    // whose body routes by the concrete rank -- `reduce(x, (+))` folds the
    // innermost axis of whatever rank arrives. It was refused (BL3001,
    // "expects a rank-1 array"): the generic declaration routed its
    // unshaped operand at rank 1.
    match subscriptInstanceCall env tFunc tArgs true (fun head -> dispatchAppOrIndex env head tArgs) with
    | Some r -> r
    | None ->
    match tupleInstanceOf env tFunc tArgs with
    | Some (fid, arrays) ->
        arrowVariantHook.Value env fid arrays
        |> Result.bind (fun head -> dispatchAppOrIndex env { head with Span = tFunc.Span } tArgs)
    | None ->
    match rankInstanceOf env tFunc tArgs with
    | Some (fid, arrays) ->
        arrowVariantHook.Value env fid arrays
        |> Result.bind (fun head -> dispatchAppOrIndex env { head with Span = tFunc.Span } tArgs)
    | None ->
    // AN AXIS OF LABELS the callee reads (SharedTables.FuncAxisLabelParams): the
    // instance at that array first, so that the elaboration below is its own.
    let labelInstance =
        match calleeDeclId env tFunc with
        | Some fid when env.Shared.SharingDeclSources.ContainsKey fid -> arrowArrayArgs env tFunc tArgs true
        | _ -> None
    match labelInstance with
    | Some (fid, arrays) ->
        arrowVariantHook.Value env fid arrays
        |> Result.bind (fun head -> dispatchAppOrIndex env { head with Span = tFunc.Span } tArgs)
    | None ->
    // A SHARING-PARTITION INSTANCE (the section note above
    // sharingVariantHook): an identity-sensitive callee handed ONE array
    // at two relevant positions is the call of its instance over that
    // partition, judged as an ordinary call of it (its own return type:
    // packed where the shared body is). An instance is no sharing source
    // itself, so the re-dispatch ends here.
    match sharingInstanceHead env tFunc tArgs with
    | Some headR ->
        headR |> Result.bind (fun head -> dispatchAppOrIndex env { head with Span = tFunc.Span } tArgs)
    | None ->
    // AN ARROW PARAMETER MEETS ITS ARGUMENT. A parameter the callee's body
    // applied while it was open (`let u = lambda(c) -> c(0) + 1.0`; see
    // TypeEnv.ArrowApplication) is still an open, non-generic variable:
    // the CONTEXT decides it, and this argument is that context. An array
    // or a function is bound to it and the body's applications are typed
    // against it now (dischargeArrowApp), so the call's result is the real
    // one; anything else cannot be applied and is refused here, at the
    // argument. A lambda is ONE body (not generic), so its first such call
    // decides for every later one -- a later argument of the other kind
    // meets the ordinary judgment below and is refused. (A DECLARATION's
    // arrow parameter is generic and judged per call: arrowObligationClash.)
    match bindArrowParameters env tFunc paramTys tArgs with
    | Some (i, e) ->
        if i < tArgs.Length && (List.item i tArgs).Span.StartLine > 0 then
            setCurrentExprSpan (List.item i tArgs).Span
        Error e
    | None ->
    judgeCall env tFunc paramTys retTy tArgs

/// An arrow parameter of the callee meets its argument (applyFunction): the first refusal, if any.
and private bindArrowParameters (env: TypeEnv) (tFunc: TypedExpr) (paramTys: IRType list) (tArgs: TypedExpr list)
                                : (int * TypeError) option =
    let n = min paramTys.Length tArgs.Length
    List.zip (List.truncate n paramTys) (List.truncate n tArgs)
    |> List.indexed
    |> List.tryPick (fun (i, (pTy, arg)) ->
        match env.Shared.Subst.Resolve pTy with
        | IRTInfer pid when not (env.Shared.Subst.IsPolymorphicId pid) ->
            let apps =
                env.Shared.PendingArrowApps |> List.ofSeq |> List.filter (fun a ->
                    match env.Shared.Subst.Resolve a.Head.Type with
                    | IRTInfer h -> h = pid
                    | _ -> false)
            if apps.IsEmpty then None
            else
                let desc =
                    match tFunc.Kind with
                    | TExprVar (name, _, _) -> $"'{name}'"
                    | _ -> "this function"
                let nArgs = apps |> List.map _.Args.Length |> List.max
                // A chain (`c(0)(1)`) needs what the WHOLE chain reads.
                let groups = apps |> List.map (arrowChainGroups env) |> List.maxBy List.sum
                let expectArrow = if groups.Length > 1 then arrowChainExpectation groups else arrowExpectation nArgs
                let indexShaped = apps |> List.forall (fun a -> a.Args |> List.forall (arrowArgIndexLike env))
                // The function reading's int-valued rule, said at the
                // argument that brought the function.
                let slotClash =
                    match IR.stripUnits (env.Shared.Subst.Resolve arg.Type) with
                    | FuncElem (slots, _) ->
                        apps |> List.exists (fun a ->
                            slots.Length = a.Args.Length
                            && (arrowFuncSlotClash env.Shared.Subst slots (a.Args |> List.map (_.Type))).IsSome)
                    | _ -> false
                match IR.stripUnits (env.Shared.Subst.Resolve arg.Type) with
                | IRTInfer _ -> None
                | FuncElem _ as t when slotClash ->
                    Some (i, ArgTypeMismatch (i + 1, desc, expectArrow, ppIRType t))
                | ArrayElem _ | FuncElem _ ->
                    // (An array binds at its shape, not its length.)
                    match unify env.Shared.Subst pTy (atItsShape env (env.Shared.Subst.Resolve arg.Type)) with
                    | Error e -> Some (i, e)
                    | Ok () ->
                        for a in apps do
                            env.Shared.PendingArrowApps.RemoveAll(fun x -> obj.ReferenceEquals(x, a)) |> ignore
                        let rec settle (depth: int) (a: ArrowApplication) =
                            // The rest of a chain (`c(0)(1)`), taken
                            // while this link's result is still open.
                            let children = if depth < 16 then arrowChainChildren env a else []
                            env.Shared.PendingArrowApps.RemoveAll(fun x -> obj.ReferenceEquals(x, a)) |> ignore
                            match dischargeArrowApp env a with
                            | Error _ when depth > 0 && indexShaped ->
                                Some (i, ArgTypeMismatch (i + 1, desc, expectArrow, ppIRType (env.Shared.Subst.Resolve arg.Type)))
                            | Error e -> Some (i, e)
                            // A chained link's result is what the next
                            // link applies: a view, or a function.
                            | Ok () when not children.IsEmpty -> children |> List.tryPick (settle (depth + 1))
                            | Ok () ->
                                // The body consumed the application as
                                // ONE VALUE while the head was open (its
                                // arithmetic was typed scalar): a partial
                                // read of a higher-rank array, or a
                                // function returning an array, would hand
                                // that body a shape it was not typed for.
                                match IR.stripUnits (env.Shared.Subst.Resolve a.Result) with
                                | ArrayElem _ | IRTArrow _ ->
                                    let expectation =
                                        if indexShaped then
                                            expectArrow + (if groups.Length > 1 then "" else " and reading a single value from it")
                                        else "a function returning a single value"
                                    Some (i, ArgTypeMismatch (i + 1, desc, expectation, ppIRType (env.Shared.Subst.Resolve arg.Type)))
                                | _ -> None
                        apps |> List.tryPick (settle 0)
                | t ->
                    let expectation =
                        if indexShaped then expectArrow
                        else "a function (the body applies it to arguments)"
                    Some (i, ArgTypeMismatch (i + 1, desc, expectation, ppIRType t))
        | _ -> None)

/// THE CALL JUDGMENT (applyFunction, once the arguments are prepared and no instance or arrow
/// binding has answered): the ladder of refusals, then the call.
and private judgeCall (env: TypeEnv) (tFunc: TypedExpr) (paramTys: IRType list) (retTy: IRType) (tArgs: TypedExpr list)
                      : TypeResult<TypedExpr> =
    // THE CALL JUDGMENT's ladder (docs/plans/plan-call-judgment.md). The
    // core step -- instantiate the signature, unify the copy against the
    // arguments -- is the SIXTH check below; the checks ahead of it exist
    // because each names its defect more precisely than a unify failure
    // would, and the ones after it are refinements unify does not model
    // (extents, co-iteration). Each catches a mismatch g++ rejects that
    // Blade would otherwise typecheck clean -- except the extent checks,
    // which g++ accepts and which fault at RUNTIME:
    //   irrepsClash  - BLOCK-SPEC (irreps/point-group) pairs must match
    //                  identity, not just extent.
    //   rankClash    - a rank-k compact slot is k emitted dims but ONE
    //                  slot; SymIdx<2,4> vs Idx<10> looks equal otherwise.
    //   unitClash    - unit signatures never meet at a call site
    //                  otherwise; both-sided signatures must agree.
    //   argRankClash - slot-COUNT (rankClash is per-component within a
    //                  slot); collectAppRankErrors re-runs it post-zonk
    //                  for arguments still open here.
    //
    // EVERY CLASH BELOW IS COMPUTED EAGERLY, IN THIS ORDER, BEFORE ANY IS CONSUMED -- keep it so.
    // unitClashOf stamps the span of the argument it names (atArg) while it is computed, even when
    // an earlier-consumed clash (mutClash ...) is the one reported: a refusal whose own argument
    // carries no span is then located at that stamp. Making these lazy, or reordering them, moves
    // a diagnostic.
    let irrepsClash = irrepsClashOf env paramTys tArgs
    let rankClash = indexRankClashOf env paramTys tArgs
    let atArg (i: int) = atArgOf tArgs i
    let unitClash = unitClashOf env tFunc paramTys tArgs
    // A Poly<T^r> pack param makes the arrow variadic -- its declared
    // param count says nothing about legal call-site arg counts, so
    // arity accounting stands down (monomorphization owns the call).
    let isVariadic =
        paramTys |> List.exists (fun t -> (env.Shared.Subst.Resolve t).IsIRTPoly)
    let argRankClash = firstArgRankClash env.Shared.Subst paramTys (tArgs |> List.map (_.Type))
    // A parameter written over `T^0` declares a scalar (note 5), exactly as a
    // concrete `Float64^0` does: the same refusal, ahead of the variable's
    // generic judgment.
    // A NESTED declared scalar (a tuple component, a pack element, a function
    // argument's parameter or result) is refused with its own sentence.
    let declaredClash = declaredScalarArgClash env tFunc (tArgs |> List.map (_.Type))
    let nestedScalarClash =
        match declaredClash with
        | Some (i, name, None) -> Some (i, name)
        | _ -> None
    let argRankClash =
        match declaredClash with
        | Some (i, name, Some ar) ->
            let aTy = (List.item i tArgs).Type
            Some (i, 0, ar, IRTNamed $"{name}^0", aTy)
        | _ -> argRankClash
    let rootDeclId = appRootDeclId env tFunc
    let mutClash = mutClashOf env tFunc tArgs rootDeclId
    let extentClash = extentClashOf env paramTys tArgs
    let coIterClash = coIterClashOf env tFunc tArgs rootDeclId
    let mutAliasClash = mutAliasClashOf env tFunc tArgs rootDeclId
    let mutGlobalClash = mutGlobalClashOf env tFunc tArgs rootDeclId
    // Consumed ahead of the type clashes: a write-permission violation is
    // about the caller's BINDING FORM, so it stands whatever the types do,
    // and reporting it first keeps a `let` that also needs a cast from
    // being told about the cast instead of the real problem.
    match mutClash with
    | Some (i, fname, declPos, got) ->
        atArg i
        Error (MutArgNotPassable (fname, declPos + 1, got))
    | None ->
    match mutAliasClash with
    | Some (j, fname, i, aname) ->
        atArg j
        Error (MutArgAliased (fname, i + 1, j + 1, aname))
    | None ->
    match mutGlobalClash with
    | Some (i, fname, aname) ->
        atArg i
        Error (MutArgAliasesCalleeGlobal (fname, i + 1, aname))
    | None ->
    match nestedScalarClash with
    | Some (i, name) ->
        atArg i
        Error (DeclaredScalarArray (name, $"{ppIRType (env.Shared.Subst.Resolve (List.item i tArgs).Type)} (argument {i + 1}, where the parameter's type writes `{name}^0` inside it)"))
    | None ->
    match irrepsClash, rankClash, unitClash, argRankClash with
    | Some (i, pi, ai), _, _, _ ->
        atArg i
        // O(3) member gets a named message; pg-vs-pg or a cross-member
        // pair gets the family-level twin naming the discipline instead.
        (match pi.Tag, ai.Tag with
         | Some (IrrepsTag _), Some (IrrepsTag _) ->
             Error (IrrepsIdxArgMismatch (i + 1, ppIndexType pi, ppIndexType ai))
         | _ ->
             Error (BlockSpecArgMismatch (i + 1, ppIndexType pi, ppIndexType ai)))
    | None, Some (i, slot, pi, ai), _, _ ->
        atArg i
        Error (IndexRankMismatch ($"argument {i + 1}, index slot {slot}",
                                  ppIndexType pi, max 1 pi.Rank,
                                  ppIndexType ai, max 1 ai.Rank))
    | None, None, Some unitErr, _ ->
        Error unitErr
    | None, None, None, Some (i, pr, ar, pTy, aTy) ->
        atArg i
        Error (ArgRankMismatch (i + 1, pr, ar,
                                ppIRType (env.Shared.Subst.Resolve pTy),
                                ppIRType (env.Shared.Subst.Resolve aTy)))
    | None, None, None, None ->
    // The FIFTH check: the ABSTRACT-PARAMETER conflict. Ahead of the
    // element-class one because it is the only check here that can
    // see an OPEN parameter at all -- every other check on this
    // ladder stands down on an unresolved `T^k`, which is precisely
    // how these calls used to reach g++ unjudged. See
    // firstAbstractVarConflict.
    let calleeDesc =
        match tFunc.Kind with
        | TExprVar (name, _, _) -> $"'{name}'"
        | _ -> "this function"
    match firstAbstractVarConflict env.Shared.Subst paramTys (tArgs |> List.map (_.Type)) with
    | Some (firstPos, conflictPos, firstTy, conflictTy) ->
        atArg conflictPos
        Error (GenericVarErr (abstractVarConflictMessage env.Shared.Subst calleeDesc
                                                 firstPos conflictPos firstTy conflictTy))
    | None ->
    // The SIXTH check, last because every one above it names the
    // defect more precisely: THE CALL JUDGMENT proper -- instantiate
    // the signature, unify the copy against each argument
    // (`argPairClash`, with the call's licensed coercions). This is
    // what refuses a dense array into a `SymIdx` parameter, `Nat<Lon>`
    // into `Nat<Lat>`, `Float64` into `Int64`, struct `Q` into `P`, a
    // tuple into a scalar, `Array<Int64>` into `Array<Float64>` --
    // every shape the hand-added checks above never modelled.
    //
    // Same two stand-downs as every positional check (see
    // `firstArgRankClash`): a variadic `Poly` pack, and
    // under-application. Over-application judges the prefix this
    // arrow consumes.
    //
    // WHAT is instantiated: for a DECLARED function, the variables its
    // declaration minted (FuncSigVarRange) -- what HM quantifies. A
    // lambda, a function-typed parameter or a curried head quantifies
    // nothing: its open variables belong to its environment, so the
    // judgment compares only what is already concrete there (binding
    // them would pin a lambda to its first call's types while its
    // emitted body kept the zonk default).
    // A `__`-named callee is SYNTHESIZED by an elaborator (math, ppl,
    // grad) whose calls are the elaborator's contract, not the user's
    // -- e.g. the eigh gate-off path hands a complex matrix to a
    // helper spelled over Float64 and relies on C++ templating. Same
    // `__` exemption as mutClash.
    let synthesizedCallee =
        match appRootAndOffset tFunc with
        | Some (fname, _) -> env.Shared.Builder.IsCompilerName fname
        | None -> false
    let judged : (int * TypeError) option * IRType option * IRType list =
        if isVariadic || tArgs.Length < paramTys.Length || synthesizedCallee then (None, None, [])
        else judgeCallInstance env tFunc paramTys retTy tArgs
    let (judgedClash, judgedRet, judgedCopies) = judged
    match judgedClash, coIterClash with
    // A co-iteration extent disagreement is the more specific story
    // when both fire (two arguments over different named axes walked
    // as one index space): report it, as before the judgment existed.
    // The NAME half does not outrank the judgment: a body whose
    // parameters share one signature variable is already told
    // "declared DayIdx, got HourIdx" there.
    | Some _, Some (i, err, true) ->
        atArg i
        Error err
    | Some (i, e), _ -> judgedClashError env calleeDesc paramTys tArgs judgedCopies i e
    | None, _ ->
    // The SEVENTH check, after element class because a wrong-class
    // argument that is also the wrong length should be reported as
    // the class error. See `extentClash` above for why this one is a
    // memory error rather than a typing disagreement.
    match extentClash with
    | Some (i, d, pe, ae) ->
        atArg i
        Error (ExtentArgMismatch (i + 1, d + 1, pe, ae))
    | None ->
    // The EIGHTH check, after the param-vs-arg extent one because that
    // is the more local story: an argument disagreeing with its own
    // parameter's declared extent should be told about the parameter,
    // not about the OTHER argument it is co-iterated with. Blamed on
    // the second (shorter or longer) argument, since the walk takes its
    // bound from the first.
    match coIterClash with
    | Some (i, err, _) ->
        atArg i
        Error err
    | None ->
    // The call chain's hand-offs (dispatchAppOrIndex -> applyFunction, judgeCall -> completeCall) are BOUND
    // (the result matched and rebuilt), not returned: a returned hand-off is a tail call, which makes the chain
    // tail-call critical, so F# marks the calls into it `.tail` -- and a `.tail` call into a callee with more
    // stack arguments than its caller (completeCall's 7, applyFunction's 5) goes through the runtime's tail-call
    // helper (cleanup speed finding, 2026-11-21; the same fix as TypeCheckInfer's buildApply* hand-offs).
    // TAILCALLS-OFF: the build has had tail calls off since 2026-11-30 (Blade.fsproj), so these bindings are no
    // longer needed for speed and may be removed if they are ever in the way.
    // (A literal at `y: T` or `y: T^0` beside `x: T^1` is written at the width of x's cells: it teaches
    // monomorphization its own.)
    let tArgs =
        if judgedCopies.Length > tArgs.Length then tArgs
        else
            tArgs |> List.mapi (fun i a ->
                match List.tryItem i paramTys |> Option.map (env.Shared.Subst.Resolve >> IR.stripUnits), List.tryItem i judgedCopies with
                | Some (IRTInfer v), Some copy
                        when not (env.Shared.Subst.GetDerivedSources v).IsEmpty || (letterCellsOf env tFunc).ContainsKey v ->
                    (match IR.stripUnits (env.Shared.Subst.Resolve copy) with
                     | IRTScalar et when literalOnlyElem env.Shared.Subst a |> Option.exists (fun le -> litClassOf le = litClassOf et) ->
                         retypeLiteralOnly env.Shared.Subst et a |> Option.defaultValue a
                     | _ -> a)
                // (a parameter this call just decided)
                | Some (IRTScalar et), _ when literalOnlyElem env.Shared.Subst a |> Option.exists (fun le -> le <> et && litClassOf le = litClassOf et) ->
                    retypeLiteralOnly env.Shared.Subst et a |> Option.defaultValue a
                | _ -> a)
    match completeCall env tFunc paramTys retTy tArgs isVariadic judgedRet with
    | Ok applied -> Ok applied
    | Error e -> Error e

/// THE CALL JUDGMENT proper (judgeCall's sixth check): instantiate the signature, decide what this
/// call decides, unify the copy against each argument. (clash, the instantiated result, the copies).
and private judgeCallInstance (env: TypeEnv) (tFunc: TypedExpr) (paramTys: IRType list) (retTy: IRType)
                              (tArgs: TypedExpr list) : (int * TypeError) option * IRType option * IRType list =
    let quantified, closedDecl = calleeQuantifier env tFunc
    let copied, copyIds, copyMap = instantiateOpenVarsWithMap env.Shared.Subst quantified (paramTys @ [retTy])
    let pCopies = List.truncate paramTys.Length copied
    let retCopy = List.last copied
    // A call THROUGH a generic declaration's value use (`let t = (f, 1)`, `t[0](2.5)`):
    // the use's own copy of the signature is what this call decides.
    let own =
        if closedDecl || env.Shared.GenericUseCopyVars.Count = 0 then Set.empty
        else freeInferVars env.Shared.Subst (mkFuncArrow pCopies retCopy) |> Set.filter (isValueUseVar env)
    // (Not at a type variable of a generic declaration the use stands outside of: such a
    // call decides nothing, as one of a one-value lambda does, and is judged per instance.)
    let own =
        if own.IsEmpty then own
        else
            let outside =
                env.Shared.GenericValueUses |> Seq.collect (fun u ->
                    if u.Settled || (Set.intersect own (freeInferVars env.Shared.Subst (env.Shared.Subst.Resolve u.Node.Type))).IsEmpty
                    then Set.empty else genericVarsOutside env u)
                |> Set.ofSeq
            let meetsOutside (a: TypedExpr) =
                not (Set.intersect outside (freeInferVars env.Shared.Subst (env.Shared.Subst.Resolve a.Type))).IsEmpty
            if not outside.IsEmpty && tArgs |> List.exists meetsOutside then Set.empty else own
    let copyIds, closedDecl = if own.IsEmpty then copyIds, closedDecl else Set.union copyIds own, true
    let meetsValueUse =
        not own.IsEmpty
        || (env.Shared.GenericUseCopyVars.Count > 0
            && tArgs |> List.exists (fun a ->
                match env.Shared.Subst.Resolve a.Type with
                | FuncElem _ as t -> freeInferVars env.Shared.Subst t |> Set.exists (isValueUseVar env)
                | _ -> false))
    // A LETTER IS A RANK AND AN ELEMENT TYPE (formalism 5.1): arrays over differently named axes may meet at one `T^1`, as
    // arrays of different lengths may (owner's ruling, 2026-12-26). The letter's copy then holds no name for such an axis,
    // and a body that walks the two together is refused for it (coIterClash). Only where the body has been read whole
    // (FuncCoIterRead): elsewhere the names have to agree, as nothing else would say that they do not.
    let sharedAxes =
        if copyIds.IsEmpty || tArgs.Length < 2 || not (calleeCoIterationsRead env tFunc) then Map.empty
        else
            appArgPairs pCopies (tArgs |> List.map (_.Type))
            |> List.choose (fun (_, p, a) ->
                match p, IR.stripUnits (env.Shared.Subst.Resolve a) with
                | IRTInfer pid, ArrayElem at when copyIds.Contains pid -> Some (pid, at.IndexTypes)
                | _ -> None)
            |> List.groupBy fst
            |> List.choose (fun (pid, args) -> axesOfTwoNames env (args |> List.map snd) |> Option.map (fun mixed -> (pid, mixed)))
            |> Map.ofList
    let metAt (p: IRType) (a: IRType) : IRType =
        match p with
        | IRTInfer pid when sharedAxes.ContainsKey pid ->
            (match stripUnitsDeep env.Shared.Subst (env.Shared.Subst.Resolve a) with
             | ArrayElem at -> withoutNames sharedAxes[pid] at
             | t -> t)
        | _ -> a
    let openParamRefusal = judgeOpenParams env tFunc tArgs pCopies
    let openSlotRefusal, openSlotVars = openSlotBindings env tFunc tArgs pCopies
    let decided = Set.union copyIds (genericUseCopiesOf env tArgs)
    // `y: T` beside `x: T^1` (formalism 5.1): any rank, x's element type. What this call makes the letter's cells.
    let letterCells = letterCellsOf env tFunc
    let letterOf (i: int) =
        match List.tryItem i paramTys |> Option.map (env.Shared.Subst.Resolve >> IR.stripUnits) with
        | Some (IRTInfer v) -> Map.tryFind v letterCells
        | _ -> None
    let rec cellOf (t: IRType) =
        match IR.stripUnits (env.Shared.Subst.Resolve t) with
        | ArrayElem a -> cellOf a.ElemType
        | t -> t
    let rec cellAt (fuel: int) (v: int) : IRType option =
        match Map.tryFind v copyMap |> Option.map (IRTInfer >> cellOf) with
        | Some (IRTInfer _) | None when fuel > 0 ->
            env.Shared.Subst.GetDerivedSources v |> List.tryPick (fun s ->
                match IR.stripUnits (env.Shared.Subst.Resolve (IRTInfer s)) with
                | IRTInfer leaf -> cellAt (fuel - 1) leaf
                | t -> Some (cellOf t))
        | found -> found
    // (a literal there takes the cells' width, as it takes a shared variable's)
    let atLetter (i: int) (aTy: IRType) =
        match letterOf i, literalOnlyElem env.Shared.Subst (List.item i tArgs) with
        | Some cells, Some le ->
            (match cellAt 8 cells with
             | Some (IRTScalar et) when litClassOf et = litClassOf le -> IRTScalar et
             | _ -> aTy)
        | _ -> aTy
    let clash =
        openParamRefusal |> Option.orElse openSlotRefusal |> Option.orElse (
        appArgPairs pCopies (tArgs |> List.map (_.Type))
        // (`k: T` beside `x: T^1` is x's element, whichever is written first: x's argument decides it)
        |> List.sortBy (fun (i, pTy, _) ->
            if (letterOf i).IsSome && (literalOnlyElem env.Shared.Subst (List.item i tArgs)).IsSome then 2 else
            match IR.stripUnits (env.Shared.Subst.Resolve pTy) with
            | IRTInfer v when not (env.Shared.Subst.GetDerivedSources v).IsEmpty -> 1
            | _ -> 0)
        |> List.tryPick (fun (i, pTy, aTy) ->
            let arg = List.item i tArgs
            // G275: what ADAPTS at a parameter (formalism 2.4): a
            // numeric literal, a literal-only expression and an
            // INTEGER `let static` name (it adapts its width like
            // the literal it folds to), at any depth of a tuple
            // argument; anything else is a fixed value.
            let rec litShapeOf (a: TypedExpr) : ArgLit =
                match a.Kind, IR.stripUnits (env.Shared.Subst.Resolve a.Type) with
                | TExprTuple es, _ -> ALTuple (es |> List.map litShapeOf)
                | TExprVar (n, _, _), IRTScalar (ETInt32 | ETInt64 | ETNat32 | ETNat64)
                        when Map.containsKey n env.StaticValues -> ALLeaf ETInt64
                | _, ty ->
                    match numericLiteralKind a with
                    | Some et -> ALLeaf et
                    | None when isNumericLiteralOperand a ->
                        (match ty with
                         | IRTScalar (ETInt32 | ETInt64 | ETNat32 | ETNat64) -> ALLeaf ETInt64
                         | IRTScalar (ETFloat32 | ETFloat64) -> ALLeaf ETFloat64
                         | _ -> ALNone)
                    | None -> ALNone
            argPairClash env.Shared.Subst decided true (litShapeOf arg) pTy (metAt pTy (atLetter i aTy))
            |> Option.map (fun e -> (i, e)))
        // The callee's GENERIC CASTS, judged against the
        // instance the arguments just built.
        |> Option.orElse (genericObligationClash env tFunc paramTys copyMap)
        // (GOElemAgree compares numbers, Bools and Strings; the letter's cells may be structs or tuples)
        |> Option.orElseWith (fun () ->
            letterCells |> Map.toList |> List.tryPick (fun (v, w) ->
                match cellAt 0 v, cellAt 8 w with
                | Some a, Some b when a <> b && (a.IsIRTNamed || b.IsIRTNamed || a.IsIRTTuple || b.IsIRTTuple)
                                      && (freeInferVars env.Shared.Subst a).IsEmpty && (freeInferVars env.Shared.Subst b).IsEmpty ->
                    let at = [ 0 .. paramTys.Length - 1 ] |> List.tryFind (fun i -> letterOf i = Some w) |> Option.defaultValue 0
                    Some (at, LetterElementErr ($"one letter is one element type (`T`, `T^0` and `T^k` differ in rank alone), and this call gives it two, "
                                             + $"{ppIRType a} and {ppIRType b}. Pass values of one type, or write two letters."))
                | _ -> None))
        // The callee's ARROW PARAMETERS, decided by the
        // arguments the judgment just bound their copies to:
        // an array or a function (or still open), each
        // application's result typed against it.
        |> Option.orElse (arrowObligationClash env tFunc paramTys tArgs quantified copyMap)
        // ...and those of a generic function passed AS an
        // argument, at the parameter type it meets.
        |> Option.orElse (
            tArgs |> List.indexed |> List.tryPick (fun (i, a) ->
                if i >= pCopies.Length then None
                else genericValueObligationClash env a (List.item i pCopies)
                     |> Option.map (fun e -> (i, e))))
        // ...whose own declared scalars hold there too: `dbl(x: T^0)`
        // is no `(T^1) -> T^0`, though both are written over open types.
        |> Option.orElseWith (fun () ->
            tArgs |> List.indexed |> List.tryPick (fun (i, a) ->
                match declaredScalarsOfCallee env a, env.Shared.Subst.Resolve a.Type with
                | Some (ps, ret, names), FuncElem (slots, r) when ps.Length = slots.Length ->
                    List.zip (ps @ [ret]) (slots @ [r]) |> List.tryPick (fun (annot, slot) ->
                        annot |> Option.bind (fun te -> declaredZeroClash env names te slot)
                        |> Option.map (fun (name, _) -> (i, DeclaredScalarArray (name, ppIRType (env.Shared.Subst.Resolve slot)))))
                | _ -> None))
        // ...and the applications a bound open parameter's body
        // recorded on it while it was open
        // (TypeEnv.ArrowApplication), typed now that the
        // arguments have decided it, refused at this argument.
        // One still open (a generic slot no argument reached)
        // stays pending for the body end.
        |> Option.orElse (
            openSlotVars |> List.tryPick (fun (i, recorded) ->
                let apps =
                    recorded |> List.filter (fun app ->
                        match IR.stripUnits (env.Shared.Subst.Resolve app.Head.Type) with
                        | IRTInfer _ -> false
                        | _ -> env.Shared.PendingArrowApps.Exists(fun x -> obj.ReferenceEquals(x, app)))
                for app in apps do
                    env.Shared.PendingArrowApps.RemoveAll(fun x -> obj.ReferenceEquals(x, app)) |> ignore
                apps |> List.tryPick (fun app ->
                    match dischargeArrowApp env app with
                    | Error e -> Some (i, e)
                    | Ok () -> None))))
    // ...and the instance each value use reaching this call has become.
    let clash =
        if clash.IsNone && meetsValueUse then
            settleGenericValueUses env 0 false |> List.tryHead |> Option.map (fun (at, e) ->
                relocateErrorSpan e at
                (tArgs |> List.tryFindIndex (fun a -> a.Span = at) |> Option.defaultValue 0, e))
        else clash
    propagateGenericObligations env tFunc paramTys tArgs
    // (a callee that is not generic instantiates nothing: its return is its own)
    let returnCopies = if copyIds.IsEmpty then copyIds else decided
    let instRet = instantiatedReturn env tFunc tArgs pCopies retCopy returnCopies copyMap closedDecl clash
    (clash, instRet, pCopies)

/// The call once every refusal of the judgment has passed (judgeCall): rank bounds, the result
/// type, the pack shape, index coercion, and the application itself.
and private completeCall (env: TypeEnv) (tFunc: TypedExpr) (paramTys: IRType list) (retTy: IRType) (tArgs: TypedExpr list)
                         (isVariadic: bool) (judgedRet: IRType option) : TypeResult<TypedExpr> =
    let atArg (i: int) = atArgOf tArgs i
    // Rank propagation (the INFERENCE half of argRankClash's
    // CHECKING): impose the callee param's rank as a LOWER BOUND on
    // still-unresolved argument vars, so an unannotated caller param
    // learns the callee's rank demand instead of the typechecker
    // staying quiet and codegen emitting ill-typed C++.
    (let n = min paramTys.Length tArgs.Length
     List.zip (List.truncate n paramTys) (List.truncate n tArgs)
     |> List.iter (fun (pTy, arg) ->
         let calleeRank =
             match env.Shared.Subst.Resolve pTy with
             | ArrayElem pa -> pa.IndexTypes.Length
             | IRTInfer pid -> env.Shared.Subst.GetRankLowerBound(pid) |> Option.defaultValue 0
             | _ -> 0
         if calleeRank > 0 then
             match env.Shared.Subst.Resolve arg.Type with
             | OpenVar aid -> env.Shared.Subst.AddRankLowerBound(aid, calleeRank)
             | _ -> ()))
    // A `Poly` pack's call shape (IRMono.computePolyArity reads it):
    // refused here, at the call, when monomorphization cannot read it,
    // and otherwise the parameter each argument meets.
    let callShape = if isVariadic then polyCallShape env tFunc paramTys tArgs else Ok paramTys
    let judgedRet =
        match callShape with
        | Ok argParamTys when isVariadic -> polyInstantiatedReturn env tFunc argParamTys tArgs retTy
        | _ -> judgedRet
    // The DEDUCED return's unit, built from the arguments'. See
    // `unitStampedReturnOnto`: the judgment unifies with units STRIPPED
    // (they are `unitClash`'s), so the unit a generic body derives is
    // applied from the callee's recorded transform, onto whichever
    // result the judgment chose.
    let retTy =
        unitStampedReturnOnto env
            (unitSchemeOf env tFunc)
            (tArgs |> List.map (argumentUnit env)) retTy (judgedRet |> Option.defaultValue retTy)
    match callShape with
    | Error (i, e) ->
        if i >= 0 && i < tArgs.Length && (List.item i tArgs).Span.StartLine > 0 then
            setCurrentExprSpan (List.item i tArgs).Span
        Error e
    | Ok argParamTys ->
    match filteredArgument env argParamTys tArgs with
    | Some (i, err) ->
        atArg i
        Error err
    | None ->
    match (if isVariadic then polyArgRankClash env argParamTys tArgs
                              |> Option.orElseWith (fun () -> polyGenericObligationClash env tFunc argParamTys tArgs)
           else None)
          |> Option.orElseWith (fun () -> labelReadClash env tFunc paramTys argParamTys tArgs) with
    | Some (i, err) ->
        atArg i
        Error err
    | None ->
    match coerceIndexArgs env argParamTys tArgs with
    | Error e -> Error e
    | Ok tArgs ->
    if isVariadic then
        // AN ARITY-DECIDED RESULT (D4): a pack function whose result
        // TypeCheck left open because its rank is the instance's
        // (`head [*] outer(tail)`). Each call is a different instance,
        // so it gets its own copy of the variable -- kept open, for
        // monomorphization to bind once the instance's result is
        // learned (IRMono) -- instead of sharing the declaration's,
        // which the first consumer would pin for every call. A
        // recursive call inside the declaration keeps it.
        let retTy =
            let quantified, closedDecl = calleeQuantifier env tFunc
            match IR.stripUnits (env.Shared.Subst.Resolve retTy) with
            | IRTInfer x when closedDecl && quantified x
                              && (env.Shared.Subst.GetArityConstraint x).IsNone
                              && (env.Shared.Subst.GetElemCast x).IsNone ->
                (match env.Shared.Subst.Fresh() with
                 | IRTInfer c as fresh ->
                     env.Shared.Subst.MarkPolymorphic c
                     env.Shared.Subst.CopyRankLowerBound(x, c)
                     fresh
                 | t -> t)
            | _ -> retTy
        Ok (mkTyped (TExprApp (tFunc, compareHandedFunctions env argParamTys tArgs)) retTy)
    elif tArgs.Length > paramTys.Length then
        // Curried over-application: this arrow consumes its declared
        // params; the remainder re-dispatches against the result
        // type (function curries on, array falls into indexing,
        // scalar is a plain arity error).
        let now, rest = List.splitAt paramTys.Length tArgs
        let head = mkTyped (TExprApp (tFunc, compareHandedFunctions env paramTys now)) retTy
        match env.Shared.Subst.Resolve retTy with
        | FuncElem _ | ArrayElem _ -> dispatchAppOrIndex env head rest
        | _ -> Error (ArityMismatch (paramTys.Length, tArgs.Length))
    elif tArgs.Length < paramTys.Length then
        // Not partial application: ExprApp eta-expands 0 < k < n
        // before dispatching, so this is `f()` on an n-ary function
        // or an under-applied struct field -- genuine arity errors.
        // "Too few" means fewer than the REQUIRED params: for a
        // defaults-carrying callee (whose fills the desugar already
        // handled for required <= k < total) report the required
        // count, not the full param count.
        let expectedMin =
            match tFunc.Kind with
            | TExprVar (name, _, _) ->
                (match defaultsKeyOfName env name |> Option.map env.Shared.FuncDefaults.TryGetValue with
                 | Some (true, ps) ->
                     ps |> List.takeWhile (fun (_, _, d) -> Option.isNone d) |> List.length
                 | _ -> paramTys.Length)
            | _ -> paramTys.Length
        Error (ArityMismatch (expectedMin, tArgs.Length))
    else
        // An ARRAY handed to an arrow parameter: the call is the call
        // of the declaration's ARRAY INSTANCE (see the section note
        // above arrowVariantHook), judged as an ordinary call of it.
        match arrowArrayArgs env tFunc tArgs true with
        | None -> Ok (mkTyped (TExprApp (tFunc, compareHandedFunctions env paramTys tArgs)) retTy)
        | Some (fid, arrays) ->
            arrowVariantHook.Value env fid arrays
            |> Result.bind (fun head -> dispatchAppOrIndex env { head with Span = tFunc.Span } tArgs)
            |> Result.bind (fun t -> unify env.Shared.Subst t.Type retTy |> Result.map (fun () -> t))

/// Attempt 9 of dispatchAppOrIndex: a subscript of a `T^k` parameter not yet given a shape.
// SUBSCRIPTING A `T^k` PARAMETER the body has not yet given a shape --
// `function first(m: T^1) -> T^0 = m(0)`. The caret is an exact rank
// claim, but it lives in the substitution (an arity-k var), so the head
// matched no array arm and fell to the catch-all below: `m(0)` was typed
// as a CALL with a fresh result. The emitted C++ then called an array
// (`m(0L)`, BL9002), and with a `T^0` return nothing tied that result to
// the parameter's element, so it reached IR validation unresolved
// (BL6001). An arity-k var (k >= 1) can bind to nothing but a rank-k
// array (Unify's arity invariant), so this issues the same shape demand
// every array intrinsic does (`extents(m)`, `reduce(m, ..)`) -- whose
// element var stays polymorphic, so HM specialization still makes one
// copy per element type -- and re-dispatches to the indexing arms.
and private tryCaretParamSubscript (env: TypeEnv) (tFunc: TypedExpr) (tArgs: TypedExpr list) (headTy: IRType)
                                  : TypeResult<TypedExpr> voption =
    match headTy with
    | IRTInfer vid when not (List.isEmpty tArgs)
                        && (env.Shared.Subst.GetArityConstraint vid |> Option.exists (fun k -> k >= 1)) ->
        ValueSome <|
            let k = (env.Shared.Subst.GetArityConstraint vid).Value
            requireArrayArgMinRank env tFunc "subscript" k
            |> Result.bind (fun _ ->
                match env.Shared.Subst.Resolve tFunc.Type with
                | ArrayElem _ -> dispatchAppOrIndex env tFunc tArgs
                | t -> Error (InvalidApplication t))
    | _ -> ValueNone

/// Attempt 10 of dispatchAppOrIndex: the application of a still-open variable, recorded.
// APPLYING A STILL-OPEN VARIABLE -- `function first(c) = c(0) + 1.0`,
// `let u = lambda(c) -> c(0) + 1.0`. Only arrays and functions take
// arguments (formalism 4.3), and an array IS a function of its indices
// (dimensional currying), so the application says the head is an ARROW --
// not which kind. That is decided by what reaches the head, which the body
// does not see: the argument a call passes, the row a kernel iterates.
// So the application is RECORDED (TypeEnv.ArrowApplication) with a fresh
// result, and typed once the head is known (dischargeArrowApp): at a call
// that passes it (the FuncElem arm's arrow-parameter binding), at the end
// of the declaration whose body typed it, and before zonk.
//
//   * A parameter of the DECLARATION being checked, applied to index-like
//     arguments (an integer, an index value, `_`, an open var): it becomes
//     an ARROW PARAMETER -- a generic variable, like `T`, whose kind each
//     call decides (arrowObligationClash). A function keeps this
//     declaration, whose application is a call; an array is handed to
//     its ARRAY INSTANCE (arrowVariantHook), checked with the parameter
//     typed as that array, where the application is a subscript. Its
//     result is generic too, and so is an open parameter used as the
//     argument (`pick(c, i) = c(i)`: the array's index type at an array
//     instance, the function's slot type at a function instance).
//   * The same parameter applied to an argument that cannot be an index (a
//     Float, a tuple, an array, a function) can only be a function: it is
//     the function from the argument types to a fresh result, at once.
//   * Any other open variable -- a lambda's parameter, a kernel's row
//     before buildApplyInfo binds it: recorded, discharged when bound.
//
// This used to fall to the catch-all below, which added no evidence: the
// head zonked to Float64, so an array argument was refused ("expects a
// scalar") and a scalar one died in g++ calling a double (BL9002).
//   * The RESULT of such an application of the declaration's own
//     parameter, applied again -- `c(0)(1)`: dimensional currying makes it
//     the read `c(0, 1)` of a rank-2 array, or a call of the function
//     `c(0)` returns. The application is recorded with its head the first
//     one's result, so the two are ONE CHAIN of `c`'s obligations
//     (settleDeclArrowApps), judged per call as a whole
//     (arrowObligationClash). Its result is generic like the first's.
//     (It used to fall to the catch-all below: a fresh result nothing
//     ever typed, so `let x: Bool = cc(v)` checked.) Recorded whatever
//     the arguments: a non-index argument (`c(0)(2.0)`) leaves the array
//     reading to be refused by the obligation's subscript rule.
and private tryOpenHeadApplication (env: TypeEnv) (tFunc: TypedExpr) (tArgs: TypedExpr list) (headTy: IRType)
                                  : TypeResult<TypedExpr> voption =
    match headTy with
    | IRTInfer vid when not (List.isEmpty tArgs)
                        && (env.Shared.Subst.GetArityConstraint vid).IsNone
                        && (isCurrentDeclParam env vid
                            || not (env.Shared.Subst.IsPolymorphicId vid)
                            || isOwnArrowChainResult env 0 vid) ->
        ValueSome <|
            let ownParam = isCurrentDeclParam env vid
            let chainLink = not ownParam && env.Shared.Subst.IsPolymorphicId vid && isOwnArrowChainResult env 0 vid
            let indexLike = tArgs |> List.forall (arrowArgIndexLike env)
            if ownParam && not indexLike then
                let arrow = mkFuncArrow (tArgs |> List.map (_.Type)) (env.Shared.Subst.Fresh())
                unify env.Shared.Subst tFunc.Type arrow
                |> Result.bind (fun () ->
                    match env.Shared.Subst.Resolve tFunc.Type with
                    | FuncElem _ -> dispatchAppOrIndex env tFunc tArgs
                    | t -> Error (InvalidApplication t))
            else
                // Pending array/function applications already establish index context.
                // Keep their literal coordinates Int64 before recording type-only
                // obligations, just as a known array head does in adaptLiteralArgs.
                let tArgs =
                    if not indexLike then tArgs
                    else
                        tArgs |> List.map (fun a ->
                            match literalOnlyElem env.Shared.Subst a with
                            | Some le when litClassOf le = 0 ->
                                retypeLiteralOnly env.Shared.Subst ETInt64 a |> Option.defaultValue a
                            | _ -> a)
                let r = env.Shared.Subst.Fresh()
                if ownParam || chainLink then
                    // Generic: kept open by zonk and instantiated per call.
                    env.Shared.Subst.MarkPolymorphic vid
                    (match r with
                     | IRTInfer rid ->
                         env.Shared.Subst.MarkPolymorphic rid
                         // (A NESTED function's: a literal beside it takes its width, as beside the parameter.)
                         if env.InLambdaBody then env.Shared.LetLambdaParamVars.Add rid |> ignore
                     | _ -> ())
                if indexLike then
                    for a in tArgs do
                        match env.Shared.Subst.Resolve a.Type with
                        | IRTInfer aid when (ownParam || chainLink) && isCurrentDeclParam env aid ->
                            env.Shared.Subst.MarkPolymorphic aid
                        | IRTInfer aid when (env.Shared.Subst.GetLiteralDefault aid).IsNone
                                            && not (env.Shared.Subst.IsPolymorphicId aid) ->
                            // A subscript if nothing else pins it (formalism 3.10).
                            env.Shared.Subst.MarkIndexDefault aid
                        | _ -> ()
                env.Shared.PendingArrowApps.Add { Head = tFunc; Args = tArgs; Result = r; Span = tFunc.Span; Written = true }
                Ok (mkTyped (TExprApp (tFunc, tArgs)) r)
    | _ -> ValueNone

/// Type a recorded ARROW APPLICATION (TypeEnv.ArrowApplication) against what its
/// head has become. A head nothing ever reached is read as a FUNCTION of the
/// argument types ("`c` as a function is generally a safer bet"); an array or a
/// function head types the application exactly as if it had been known when it
/// was written -- the same dispatch, partial reads and call judgment included --
/// after the function reading's int-valued rule (arrowFuncSlotClash); and the
/// application's recorded result meets the real one. Anything else is the
/// refusal a known head would have met (InvalidApplication).
and internal dischargeArrowApp (env: TypeEnv) (app: ArrowApplication) : TypeResult<unit> =
    let argTys = app.Args |> List.map (_.Type)
    match IR.stripUnits (env.Shared.Subst.Resolve app.Head.Type) with
    | IRTInfer _ ->
        unify env.Shared.Subst app.Head.Type (mkFuncArrow argTys app.Result)
    | FuncElem (slots, _) when slots.Length = argTys.Length
                               && (arrowFuncSlotClash env.Shared.Subst slots argTys).IsSome ->
        let (j, slot) = (arrowFuncSlotClash env.Shared.Subst slots argTys).Value
        Error (ArgTypeMismatch (j + 1, "the applied function", ppIRType slot,
                                "an integer index (an applied parameter read with an integer index is an array, "
                                + "or a function OF AN INTEGER: a call never converts an index to another type)"))
    | ArrayElem _ ->
        // An ARRAY: the application IS a subscript (dimensional currying), and
        // the application the body holds is replaced by the subscript typed
        // here (SharedTables.ArrowSubscripts) -- so zonk guards it, the post-zonk
        // subscript judgment checks it, and Lowering lowers it, exactly like a
        // subscript the program spelled against a known array.
        dispatchAppOrIndex env app.Head app.Args
        |> Result.bind (fun t ->
            // (Not when the typed form is still an application of this head
            // -- nothing to put in its place.)
            let selfApp =
                match t.Kind with
                | TExprApp (h, _) -> obj.ReferenceEquals(h, app.Head)
                | _ -> false
            if app.Written && not selfApp then env.Shared.ArrowSubscripts[app.Head] <- t
            unify env.Shared.Subst t.Type app.Result)
    | IRTArrow _ ->
        dispatchAppOrIndex env app.Head app.Args
        |> Result.bind (fun t -> unify env.Shared.Subst t.Type app.Result)
    // A scalar, a tuple, a user index value: nothing to apply. (Said here
    // rather than left to dispatch, whose catch-all does not judge a
    // synthesized `__` head -- a kernel's eta parameter.)
    | IRTScalar _ | IRTNat _ | IRTTuple _ as t -> Error (InvalidApplication t)
    | IRTIdxTagged (_, IRefNamed tag) as t when not (tag.StartsWith "__") -> Error (InvalidApplication t)
    // A halo window reaching a DECLARATION's applied parameter: the
    // application was re-recorded on the caller's argument by
    // arrowObligationClash (not written: its head is the synthesized
    // `__arrow`), and the window arrived. The declaration's body was typed and
    // is emitted with that application as a call or a subscript, never a
    // window read -- refused at the argument (formalism 4.3).
    | IRTIdxTagged (_, IRefNamed tag) when not app.Written && tag.StartsWith haloWinTagPrefix ->
        Error (HaloWindowEscapes ())
    // A halo window read `w(o)` written in the kernel's own body, typed while
    // the window was open: Lowering owns the read (`w + o`), and its result is
    // the neighbour's POSITION (haloWindowReadType) -- which it meets here, so
    // `f(w(1))` passes a position of I to `f`, as `a(w(1))` reads one. (Left
    // open it zonked to Float64.) A masked inner keeps its open result.
    | IRTIdxTagged (_, IRefNamed tag) when app.Written && app.Args.Length = 1 && (haloWindowReadType env tag).IsSome ->
        unify env.Shared.Subst app.Result (haloWindowReadType env tag).Value
    // Anything else (a masked-inner window read, which Lowering owns) keeps
    // what the application was typed with while open.
    | _ -> Ok ()

/// The GENERIC OBLIGATIONS of a declaration's value uses (a cast, arithmetic on a
/// type variable), judged against what each use has become, as a call's are
/// (genericObligationClash), and moved to the enclosing declaration's variables
/// where a use is still generic in them (propagateGenericObligations).
let internal judgeGenericValueUses (env: TypeEnv) (from: int) : (Span * TypeError) list =
    [ for i in from .. env.Shared.GenericValueUses.Count - 1 do
        let u = env.Shared.GenericValueUses[i]
        match env.Shared.Subst.Resolve u.Decl.Type, env.Shared.Subst.Resolve u.Node.Type with
        | FuncElem (paramTys, _), FuncElem (used, _) when paramTys.Length = used.Length ->
            match genericObligationClash env u.Decl paramTys u.CopyOf with
            | Some (_, e) -> yield (u.Node.Span, e)
            | None ->
                propagateGenericObligations env u.Decl paramTys
                    (used |> List.map (fun t -> mkTypedSpan (TExprVar ("__use_arg", 0, None)) t u.Node.Span))
        | _ -> () ]

/// The EnumIdx a pending window read of the open result `vid` will settle at,
/// when its window has arrived and runs over one (of labels or of integers).
let internal openLabelWindowRead (env: TypeEnv) (vid: int) : IRType option =
    env.Shared.PendingArrowApps |> Seq.tryPick (fun app ->
        match env.Shared.Subst.Resolve app.Result, IR.stripUnits (env.Shared.Subst.Resolve app.Head.Type) with
        | IRTInfer r, IRTIdxTagged (_, IRefNamed tag) when r = vid && app.Written && app.Args.Length = 1 ->
            (match haloWindowReadType env tag with
             | Some (IRTIdxTagged (IRTScalar ETString, _)) as t -> t
             | Some (IntTaggedIndex inner) as t when (intEnumKeysOfTag env inner).IsSome -> t
             | _ -> None)
        | _ -> None)

/// Discharge every pending arrow application whose head is no longer open
/// (or, with `all`, every one -- an open head then takes the function reading),
/// each refusal located at its application. Returns the refusals.
let internal settleArrowApps (env: TypeEnv) (all: bool) : (Span * TypeError) list =
    let pending = env.Shared.PendingArrowApps |> List.ofSeq
    let ready =
        pending |> List.filter (fun app ->
            all || (match IR.stripUnits (env.Shared.Subst.Resolve app.Head.Type) with
                    | IRTInfer _ -> false
                    | _ -> true))
    for app in ready do
        env.Shared.PendingArrowApps.RemoveAll(fun a -> obj.ReferenceEquals(a, app)) |> ignore
    ready |> List.choose (fun app ->
        match dischargeArrowApp env app with
        | Ok () -> None
        | Error e -> Some (app.Span, e))
    // One window refusal per argument: every read the callee's body makes
    // (`w(1)`, `w(-1)`) was re-recorded at the same argument.
    |> List.indexed
    |> List.distinctBy (fun (i, (s, e)) ->
        match e with
        | HaloWindowEscapes _ -> (-1, s)
        | _ -> (i, s))
    |> List.map snd

/// Settle the RANK LINKS of a typed lambda body (SharedTables.LambdaRankLinks):
/// two open parameters that met in elementwise arithmetic have one rank, so when a
/// fold made one of them an array, the other is an array over the same axes,
/// with its own element type and unit. The declaration's rule (formalism 4: two
/// generic variables mixed by arithmetic are one variable), read on rank only:
/// without it `lambda(a, b) -> reduce(a * b, (+))` over two matrices bound a row
/// to `a` and a cell to `b`. To a fixed point, since `(a * b) * c` links `a` to
/// both; a link neither side of which is decided stays for the enclosing lambda.
let internal settleLambdaRankLinks (env: TypeEnv) : unit =
    let links = env.Shared.LambdaRankLinks
    let resolved v = env.Shared.Subst.Resolve (IRTInfer v) |> IR.stripUnits
    let shapeLike (arr: IRArrayType) (openVar: int) =
        let like = mkArrayLike { arr with ElemType = env.Shared.Builder.FreshInferType() }
        unify env.Shared.Subst (IRTInfer openVar) like |> ignore
    let mutable progressed = links.Count > 0
    while progressed do
        progressed <- false
        let pending = List.ofSeq links
        links.Clear()
        for struct (l, r) in pending do
            match resolved l, resolved r with
            | ArrayElem arr, IRTInfer v
            | IRTInfer v, ArrayElem arr when not (env.Shared.Subst.IsPolymorphicId v) ->
                shapeLike arr v
                progressed <- true
            | IRTInfer a, IRTInfer b when a <> b -> links.Add(struct (l, r))
            | _ -> ()

/// R10: settle the OPEN-ARGUMENT LINKS (SharedTables.OpenArgLinks) whose argument/// is decided now (`final`: every one left). A NON-number -- a Bool, a String,
/// an index value, a struct or sum value -- decides the parameter, as the same
/// argument written with its type would have at the call; a parameter that
/// cannot take it (decided a number since) is refused at the argument. A
/// number, or an argument nothing decided, drops the link: the parameter keeps
/// exactly what the program always gave it (its default, its values). A
/// parameter generalized since (a declaration's signature variable) is never
/// bound here. Settled to a FIXED POINT: a link it binds may decide another
/// link's argument (`let g = lambda(y) -> f(y)` then `g(b)` over Bool cells:
/// `y` is decided only by the second link), so the passes repeat while one
/// settles something; only then does `final` drop the links still open.
/// Returns the refusals, each at its argument.
let internal settleOpenArgLinks (env: TypeEnv) (final: bool) : (Span * TypeError) list =
    let errs = ResizeArray<Span * TypeError>()
    let rec pass () =
      let links = List.ofSeq env.Shared.OpenArgLinks
      env.Shared.OpenArgLinks.Clear()
      let mutable progressed = false
      for (pid, aid, span) in links do
        let a = IR.stripUnits (env.Shared.Subst.Resolve (IRTInfer aid))
        let nonNumber =
            match a with
            | IRTScalar ETBool -> Some "a Bool"
            | IRTScalar ETString -> Some "a String"
            | IRTIdxTagged _ | IRTNat _ -> Some "an index value"
            | IRTNamed n ->
                (match lookupTypeDef n env with
                 | Some (TDIStruct _) | Some (TDIVariant _) -> Some $"a {Blade.Types.TypeOrigins.sourceName n} value"
                 | _ -> None)
            | _ -> None
        match a, nonNumber with
        | IRTInfer _, _ -> env.Shared.OpenArgLinks.Add((pid, aid, span))
        | _, Some what ->
            progressed <- true
            let p = env.Shared.Subst.Resolve (IRTInfer pid)
            let bindable =
                match IR.stripUnits p with
                | IRTInfer r -> not (env.Shared.Subst.IsPolymorphicId r)
                | _ -> true
            if bindable then
                match unify env.Shared.Subst (IRTInfer pid) (IRTInfer aid) with
                | Ok () -> ()
                | Error _ ->
                    errs.Add((span, TypeMismatchErr (
                                $"this argument is {what}, and the called function's parameter -- left open by its body -- "
                                + $"is {ppIRType (env.Shared.Subst.Resolve (IRTInfer pid))}: the argument would be converted, and Blade "
                                + "converts nothing implicitly. Annotate the parameter, or convert explicitly with a cast.")))
        | _ -> progressed <- true
      if progressed && env.Shared.OpenArgLinks.Count > 0 then pass ()
    pass ()
    if final then env.Shared.OpenArgLinks.Clear()
    List.ofSeq errs

/// The END OF A DECLARATION's body: its pending applications whose head is
/// still one of its own parameters become that parameter's ARROW OBLIGATIONS
/// (SharedTables.FuncArrowObligations) -- the parameter, the application's result,
/// and an open parameter used as its argument stay generic and are judged per
/// call; every pending application whose head is known now is typed. The
/// first refusal is returned, with its span stamped for locateError.
let internal settleDeclArrowAppsCore (env: TypeEnv) (funcVarId: IRId) (paramTypes: IRType list) : TypeResult<unit> =
    let rootOf (t: IRType) =
        match env.Shared.Subst.Resolve t with
        | IRTInfer r -> Some r
        | _ -> None
    let paramRoots = paramTypes |> List.choose rootOf |> Set.ofList
    // ...and every application CHAINED on one of those (`c(0)(1)`: the second
    // application's head is the first's result), transitively. Kept in the
    // pending order, which is parent first (an application's head is typed
    // before it is recorded).
    let mine =
        let pending = env.Shared.PendingArrowApps |> List.ofSeq
        let rec close (heads: Set<int>) =
            let more =
                pending
                |> List.filter (fun app ->
                    match rootOf app.Head.Type with
                    | Some h -> heads.Contains h
                    | None -> false)
                |> List.choose (fun app -> rootOf app.Result)
                |> List.filter (fun r -> not (heads.Contains r))
            if more.IsEmpty then heads else close (Set.union heads (Set.ofList more))
        let heads = close paramRoots
        pending |> List.filter (fun app ->
            match rootOf app.Head.Type with
            | Some h -> heads.Contains h
            | None -> false)
    for app in mine do
        env.Shared.PendingArrowApps.RemoveAll(fun a -> obj.ReferenceEquals(a, app)) |> ignore
    let obligations =
        mine |> List.map (fun app ->
            let h = (rootOf app.Head.Type).Value
            env.Shared.Subst.MarkPolymorphic h
            rootOf app.Result |> Option.iter env.Shared.Subst.MarkPolymorphic
            for a in app.Args do
                match rootOf a.Type with
                | Some aid when paramRoots.Contains aid -> env.Shared.Subst.MarkPolymorphic aid
                | _ -> ()
            { Head = h
              Args = app.Args |> List.map (_.Type)
              LiteralArgs = app.Args |> List.map (fun a ->
                  if (literalOnlyElem env.Shared.Subst a).IsSome then Some a else None)
              Result = app.Result })
    env.Shared.FuncArrowObligations.Remove funcVarId |> ignore
    if not obligations.IsEmpty then
        env.Shared.FuncArrowObligations[funcVarId] <- obligations
    match settleArrowApps env false with
    | [] -> Ok ()
    | (span, e) :: _ ->
        relocateErrorSpan e span
        Error e

/// R10, at a DECLARATION's end: an open-argument link whose argument has
/// become one of the declaration's own GENERIC variables (a kernel cell over a
/// generic array parameter, `method_for(b) <@> lambda(v) -> f(v)`) is never
/// decided inside the body, so it would be dropped and `f`'s parameter keep its
/// default. Its parameter's deferred NUMERIC DEMANDS (`x + x`) move to that
/// variable as generic obligations instead, judged per instance at the call
/// (`outer([true, false])` is BL3001 there, as functions/895). A demand refuses
/// only a non-number instance; no type is bound, so no numeric instance changes.
let internal moveOpenArgDemandsToGenerics (env: TypeEnv) (acc: ResizeArray<GenericObligation>) : unit =
    for (pid, aid, _) in List.ofSeq env.Shared.OpenArgLinks do
        match IR.stripUnits (env.Shared.Subst.Resolve (IRTInfer aid)), IR.stripUnits (env.Shared.Subst.Resolve (IRTInfer pid)) with
        | IRTInfer r, IRTInfer p when env.Shared.Subst.IsPolymorphicId r && not (env.Shared.Subst.IsPolymorphicId p) ->
            for kv in List.ofSeq env.Shared.OpenNumericDemands do
                match IR.stripUnits (env.Shared.Subst.Resolve (IRTInfer kv.Key)) with
                | IRTInfer q when q = p ->
                    let (opName, stringOk) = kv.Value
                    acc.Add(GONumericOperand (r, opName, stringOk))
                | _ -> ()
        | _ -> ()

/// R3: EVERY observation in the finished body of a value whose type
/// is (or is the element of) one of the declaration's signature
/// variables files GOKeyObserve under it. The inline judgments
/// record only what they can see while a node is typed, and a
/// kernel lambda's parameter is still open then (it meets the
/// variable at the apply, later); here every unification of the
/// body is done. The call judgment hands such a parameter an array
/// of integer EnumIdx values as its keys (observeEnumKeyArrayArgs);
/// an instance at the EnumIdx itself would compute on positions
/// (the post-monomorphization whitelist refuses what slips by).
let internal noteKeyObservations (env: TypeEnv) (genericObligations: ResizeArray<GenericObligation>) (body: TypedExpr) : unit =
    let polyRoot (t: IRType) =
        let pv (u: IRType) =
            match IR.stripUnits (env.Shared.Subst.Resolve u) with
            | IRTInfer v when env.Shared.Subst.IsPolymorphicId v -> Some v
            | _ -> None
        match IR.stripUnits (env.Shared.Subst.Resolve t) with
        | ArrayElem at -> pv at.ElemType
        | u -> pv u
    let note (what: string) (x: TypedExpr) =
        polyRoot x.Type |> Option.iter (fun v -> genericObligations.Add(GOKeyObserve (v, what)))
    let rec hasLitPat (p: TypedPattern) =
        match p.Kind with
        | TPatLit _ -> true
        | TPatTuple ps -> ps |> List.exists hasLitPat
        | TPatCons (h, t) -> hasLitPat h || hasLitPat t
        | TPatVariant (_, Some q, _) -> hasLitPat q
        | TPatStruct (_, flds) -> flds |> List.exists (snd >> hasLitPat)
        | TPatGuarded (q, _) -> hasLitPat q
        | _ -> false
    let rec walk (e: TypedExpr) =
        (match e.Kind with
         | TExprBinOp (_, (OpAdd | OpSub | OpMul | OpDiv | OpMod | OpCaret | OpLt | OpLe | OpGt | OpGe), l, r) ->
             note "an operator" l; note "an operator" r
         | TExprBinOp (_, (OpEq | OpNeq), l, r) when polyRoot l.Type <> polyRoot r.Type ->
             note "an equality with another type" l; note "an equality with another type" r
         | TExprUnaryOp ((OpNeg | OpCast _ | OpMath _), x) -> note "a unary operation" x
         | TExprProdSum args -> args |> List.iter (note "prodsum")
         | TExprReduce (a, { Kind = TExprSection _ }, _) -> note "a section fold" a
         | TExprGram (l, r, _) | TExprMatmul (l, r) -> note "a contraction" l; note "a contraction" r
         | TExprGramApply (l, r, x) -> note "a contraction" l; note "a contraction" r; note "a contraction" x
         | TExprSort (_, k) ->
             (match env.Shared.Subst.Resolve k.Type with
              | FuncElem (_, ret) ->
                  (match IR.stripUnits (env.Shared.Subst.Resolve ret) with
                   | IRTInfer v when env.Shared.Subst.IsPolymorphicId v -> genericObligations.Add(GOKeyObserve (v, "sort key"))
                   | _ -> ())
              | _ -> ())
         | TExprMatch (scr, cases) when cases |> List.exists (fun c -> hasLitPat c.Pattern) ->
             note "a literal pattern" scr
         // A SUBSCRIPT names a cell by its written value (formalism 3.10),
         // and the read is judged once, in this body: an instance at the
         // EnumIdx would hand it positions (gap G750).
         | TExprIndex (arr, idxs, _) | TExprApp (arr, idxs)
                 when (match env.Shared.Subst.Resolve arr.Type with ArrayElem _ -> true | _ -> false) ->
             let slots =
                 match env.Shared.Subst.Resolve arr.Type with
                 | ArrayElem at -> Blade.Zonk.subscriptSlots at idxs
                 | _ -> []
             List.iter2 (fun (a: TypedExpr) (slot: IRIndexType option) ->
                 polyRoot a.Type |> Option.iter (fun v ->
                     let axis = slot |> Option.bind _.Tag |> Option.filter (fun t -> not (t.StartsWith "__"))
                     genericObligations.Add(GOSubscript (v, axis)))) idxs slots
         | _ -> ())
        typedExprChildren e |> List.iter walk
    walk body

/// The obligations of a finished body that a CALL still decides: those whose
/// variable the body left open. `ret`: the declaration's result.
let internal openGenericObligations (env: TypeEnv) (genericObligations: ResizeArray<GenericObligation>) (ret: IRType)
                                    : GenericObligation list =
    let retVars =
        freeInferVars env.Shared.Subst (env.Shared.Subst.Resolve ret)
        |> Set.filter (fun v -> (env.Shared.Subst.GetElemCast v).IsNone)
    genericObligations
    |> Seq.filter (fun ob ->
        match ob with
        | GOCast _ -> true
        // A promotion demand matters wherever the T-typed value
        // lands, not only at the return: `let y = x + 1.0` is a
        // T-typed local an integer instance would truncate. Kept
        // while the variable is still open.
        | GOPromotion (v, _, _, _)
        | GOElemIs (v, _)
        | GOComplexPart (v, _)
        | GOLiteralFit (v, _, _)
        | GOLiteralJoin (v, _)
        | GOBroadcastElem (v, _, _, _)
        | GONumericOperand (v, _, _)
        | GOBoolOperand (v, _)
        | GOKeyObserve (v, _)
        | GOSubscript (v, _)
        | GOElemMeets (v, _, _)
        | GOFloatInstanceCast (v, _)
        | GOPowBase (v, _) ->
            (match env.Shared.Subst.Resolve (IRTInfer v) |> IR.stripUnits with
             | IRTInfer _ -> true
             | _ -> false)
        // Two variables still distinct and open: a call can still
        // give them two elements.
        | GOElemAgree (v, w, _) ->
            (match env.Shared.Subst.Resolve (IRTInfer v) |> IR.stripUnits,
                   env.Shared.Subst.Resolve (IRTInfer w) |> IR.stripUnits with
             | IRTInfer a, IRTInfer b -> a <> b
             | _ -> false)
        // Base and exponent both still open: a call decides both.
        // (One side settled by the body itself -- `Float64(x) ^ n`
        // -- is no longer this obligation's shape.)
        | GOPowExponent (v, w) ->
            (match env.Shared.Subst.Resolve (IRTInfer v) |> IR.stripUnits,
                   env.Shared.Subst.Resolve (IRTInfer w) |> IR.stripUnits with
             | IRTInfer a, IRTInfer b -> a <> b
             | _ -> false)
        | GOFractionalMath (v, _) ->
            match env.Shared.Subst.Resolve (IRTInfer v) |> IR.stripUnits with
            | IRTInfer r -> retVars.Contains r || not retVars.IsEmpty
            | _ -> false)
    |> List.ofSeq

// (The body's open-argument links around it: a parameter of a lambda in it is
// decided before the declaration's signature is closed over it -- again after
// the arrow applications, which may decide a link's argument, a window read.)
let internal settleDeclArrowApps (env: TypeEnv) (funcVarId: IRId) (paramTypes: IRType list) : TypeResult<unit> =
    let links () =
        match settleOpenArgLinks env false with
        | (span, e) :: _ ->
            relocateErrorSpan e span
            Error e
        | [] -> Ok ()
    links ()
    |> Result.bind (fun () -> settleDeclArrowAppsCore env funcVarId paramTypes)
    |> Result.bind links

/// The refusal of a lambda whose unnamed axis meets the labels of an integer
/// EnumIdx at one use and another axis at another, where a subscript reads it.
let private twoReadings (uses: Set<string option>) : TypeError option =
    if uses.Count < 2 then None else
    uses |> Set.toList |> List.tryPick id |> Option.map (fun label ->
        EnumKeyObserved
            ($"this reads an unnamed axis of a lambda's parameter by subscript, and the lambda is applied to an array over the EnumIdx type '{label}' and to one over another axis: "
             + "the subscript would name a label of one and a position of the other, in one body. Write the lambda as a `function`, which is checked at each call, or give the parameter its array type."))

/// THE LABELS A LAMBDA'S PARAMETER READS BY (formalism 3.10). A declaration read at
/// an array over an integer EnumIdx is an instance typed at it (arrowArrayArgs); a
/// lambda -- a kernel, the eta wrapper of a named one, a value that is called --
/// is one body, whose parameter `z: T^1` keeps an unnamed axis. Each use of it over
/// `roots` (`bindings`: the module's own) says what that axis counts (Subst.NoteLabelAxis); zonk then names it, so
/// a subscript there is a label. One lambda whose subscripted axis meets labels at
/// one use and another axis at another would need two bodies: refused. Answers the
/// refusals, and per parameter what its axes meet: a parameter that only hands its
/// array on (an eta wrapper's) carries the callee's own axis records, which name
/// nothing here (`declared`), and its calls are typed by what it meets.
let internal noteLabelAxes (env: TypeEnv) (declared: System.Collections.Generic.HashSet<IRId>) (bindings: TypedBinding list)
                           (roots: TypedExpr list)
                           : (Span * TypeError) list * System.Collections.Generic.Dictionary<IRId, Set<string option> list> =
    let subst = env.Shared.Subst
    let met = System.Collections.Generic.Dictionary<IRId, Set<string option> list>()
    let rec arrayOf (t: IRType) =
        match IR.stripUnits (subst.Resolve t) with
        | IRTComputation inner -> arrayOf inner
        | ArrayElem at -> Some at
        | _ -> None
    let feed (p: TypedParam) (operand: IRType) =
        let mine, rows = rowAxes subst p.Type operand
        if not mine.IsEmpty then
            let labels = rows |> List.map (fun its -> if slotIsEnumIdx env its then its.Tag else None)
            met[p.VarId] <-
                match met.TryGetValue p.VarId with
                | true, before -> List.map2 Set.add labels before
                | _ -> labels |> List.map Set.singleton
            List.zip3 mine rows labels |> List.iter (fun (mine, its, label) ->
                if mine.Tag.IsNone && mine.IxKind = IxKPlain && mine.Id <> its.Id && not (declared.Contains mine.Id) then
                    subst.NoteLabelAxis (mine.Id, label))
    let lambdas = System.Collections.Generic.Dictionary<IRId, TypedLambdaInfo>()
    let read = System.Collections.Generic.Dictionary<IRId, Span>()
    let bind (b: TypedBinding) = match b.Value.Kind with TExprLambda li -> lambdas[b.VarId] <- li | _ -> ()
    let rec walk (e: TypedExpr) =
        (match e.Kind with
         | TExprApply info ->
             Blade.Zonk.operandFeeds info |> Option.iter (List.iter (fun (a, ps, tags) ->
                 match ps, tags with
                 | [ p ], None -> feed p a.Type
                 | _ -> ()))
         | TExprApp ({ Kind = TExprVar (_, vid, _) }, args) when lambdas.ContainsKey vid && lambdas[vid].Params.Length = args.Length ->
             List.iter2 (fun p (a: TypedExpr) -> feed p a.Type) lambdas[vid].Params args
         | TExprApp ({ Kind = TExprLambda li }, args) when li.Params.Length = args.Length ->
             List.iter2 (fun p (a: TypedExpr) -> feed p a.Type) li.Params args
         | TExprBlock (stmts, _) -> for s in stmts do (match s with TStmtLet b -> bind b | _ -> ())
         | _ -> ())
        (match e.Kind with
         | TExprIndex (arr, idxs, _) | TExprApp (arr, idxs) ->
             (match arrayOf arr.Type with
              | Some at when not (idxs |> List.exists _.Kind.IsTExprTuple) ->
                  for (a, ix) in subscriptSlotPairs env at idxs do
                      if ix.Tag.IsNone && not a.Kind.IsTExprWildcard then read.TryAdd (ix.Id, a.Span) |> ignore
              | _ -> ())
         | _ -> ())
        typedExprChildren e |> List.iter walk
    bindings |> List.iter bind
    roots |> List.iter walk
    let refusals =
        [ for KeyValue (axis, span) in read do
            match twoReadings (subst.LabelAxisUses axis) with
            | Some e -> yield (span, e)
            | None -> () ]
    (refusals, met)

/// THE MODULE-END PASS of array instances (the section note above
/// arrowVariantHook). A call that handed an arrow parameter a value still OPEN
/// when it was judged -- a lambda's parameter, a kernel's eta parameter -- that
/// an ARRAY reached since (the lambda's call, the kernel's row) is re-targeted
/// now: the declaration's array instance, re-judged in the module's
/// environment, REPLACES the call before zonk (SharedTables.ArrowRetargets). Walks
/// `roots` (and nothing a replacement already covers); returns the refusals,
/// each located at its call.
let internal retargetArrowCalls (env: TypeEnv) (declared: System.Collections.Generic.HashSet<IRId>) (bindings: TypedBinding list) (roots: TypedExpr list) : (Span * TypeError) list =
    let refusals, met = noteLabelAxes env declared bindings roots
    let errors = ResizeArray<Span * TypeError>(refusals)
    // An argument over an unnamed axis that counts labels is handed over by name.
    let named (f: TypedExpr) (i: int) (a: TypedExpr) =
        let subst = env.Shared.Subst
        match IR.stripUnits (subst.Resolve a.Type), a.Kind with
        | ArrayElem at, TExprVar (_, vid, _) when met.ContainsKey vid && met[vid].Length = at.IndexTypes.Length ->
            let readsLabels =
                calleeDeclId env f |> Option.exists (fun fid ->
                    match env.Shared.FuncAxisLabelParams.TryGetValue fid with
                    | true, ps -> ps.Contains i
                    | _ -> false)
            (if readsLabels then
                met[vid] |> List.tryPick twoReadings |> Option.iter (fun e -> errors.Add((a.Span, e))))
            let axes =
                List.map2 (fun (ix: IRIndexType) uses ->
                    match ix.Tag, Set.toList uses with
                    | None, [ Some name ] -> { ix with Tag = Some name }
                    | _ -> ix) at.IndexTypes met[vid]
            if axes = at.IndexTypes then a else { a with Type = mkArrayLike { at with IndexTypes = axes } }
        | ArrayElem at, _ when at.IndexTypes |> List.exists (fun ix -> (subst.LabelAxisName ix.Id).IsSome) ->
            { a with Type = Blade.Zonk.nameLabelAxes subst at }
        | _ -> a
    let rec walk (e: TypedExpr) =
        (match e.Kind with
         | TExprApp (f, args) when not (env.Shared.ArrowRetargets.ContainsKey e) ->
             let args = List.mapi (named f) args
             // Located as the judgment at the call would be: its last
             // argument is the last expression it typed.
             let locate () =
                 resetCurrentStmtSpan ()
                 setCurrentExprSpan (match List.tryLast args with Some a -> a.Span | None -> e.Span)
             let instanceCall =
                 locate ()
                 subscriptInstanceCall env f args false (fun head -> dispatchAppOrIndex env head args)
                 |> Option.orElseWith (fun () ->
                     rankInstanceOf env f args |> Option.map (fun (fid, arrays) ->
                         locate ()
                         arrowVariantHook.Value env fid arrays
                         |> Result.bind (fun head -> dispatchAppOrIndex env { head with Span = f.Span } args)))
                 |> Option.orElseWith (fun () ->
                     arrowArrayArgs env f args false |> Option.map (fun (fid, arrays) ->
                         locate ()
                         arrowVariantHook.Value env fid arrays
                         |> Result.bind (fun head -> dispatchAppOrIndex env { head with Span = f.Span } args)))
             (match instanceCall with
              | Some typed ->
                  let r =
                      typed
                      |> Result.bind (fun t -> unify env.Shared.Subst t.Type e.Type |> Result.map (fun () -> t))
                  match r with
                  | Ok t -> env.Shared.ArrowRetargets[e] <- t
                  | Error err ->
                      let at = errorOwnSpan err |> Option.defaultWith currentExprSpan
                      errors.Add((if at.StartLine > 0 then at else e.Span), err)
              // A call judged while an argument was still OPEN against a
              // concrete parameter (SharedTables.OpenCallArgs), the argument known
              // now: judged again, exactly as if it had been written with
              // that type -- refused at the call, or (an Int64 position into
              // a `Nat<L>` parameter) re-built with the checked conversion,
              // which replaces the call like a re-target does.
              | None when args |> List.exists env.Shared.OpenCallArgs.Contains
                          && args |> List.forall (fun a ->
                                 not (env.Shared.OpenCallArgs.Contains a)
                                 || (match env.Shared.Subst.Resolve a.Type with
                                     | IRTInfer _ -> false
                                     | _ -> true)) ->
                  resetCurrentStmtSpan ()
                  setCurrentExprSpan e.Span
                  let r =
                      dispatchAppOrIndex env f args
                      |> Result.bind (fun t -> unify env.Shared.Subst t.Type e.Type |> Result.map (fun () -> t))
                  match r with
                  | Ok t ->
                      let same =
                          match t.Kind with
                          | TExprApp (f2, args2) ->
                              obj.ReferenceEquals(f2, f) && args2.Length = args.Length
                              && List.forall2 (fun (x: TypedExpr) y -> obj.ReferenceEquals(x, y)) args2 args
                          | _ -> false
                      if not same then env.Shared.ArrowRetargets[e] <- t
                  | Error err ->
                      let at = errorOwnSpan err |> Option.defaultWith currentExprSpan
                      errors.Add((if at.StartLine > 0 then at else e.Span), err)
              | None -> ())
         | _ -> ())
        typedExprChildren e |> List.iter walk
    roots |> List.iter walk
    List.ofSeq errors

/// An UNANNOTATED function parameter that its body uses directly as a
/// SUBSCRIPT (`function g(i) = A(i)`) and that nothing else pinned is an
/// INDEX, and is pinned to one once the body is typed (formalism 3.10):
///   * every such use indexes the same NAMED index type I  ->  `Nat<I>`, so
///     a call `g((3 : Lon))` or a kernel use over `range<Lon>` meets the
///     nominal rule at the call judgment instead of reading A out of bounds
///     (a string EnumIdx too: its value is a label, `g("b")`; an integer one's
///     parameter is a key, a plain integer);
///   * the uses index only untagged slots  ->  `Int64` (a `g(1.5)` call is
///     then the argument mismatch it is, not a `double` subscript in g++);
///   * the uses disagree on the tag  ->  `Int64` (the untagged-integer
///     advice at each use still applies).
/// Pinned AFTER the body so arithmetic on the parameter inside it was typed
/// while it was open, exactly as today. Only a variable the parameter's own
/// missing annotation minted is pinned (generic, as every unannotated
/// parameter is: an index use is what decides it): a `T^k`, a declared
/// signature variable, or one with a rank bound (it is an array somewhere) is
/// left alone.
let internal pinSubscriptParams (env: TypeEnv) (unannotated: bool list) (parms: TypedParam list) (body: TypedExpr) : unit =
    let candidates =
        List.zip unannotated parms
        |> List.choose (fun (un, p) ->
            match un, env.Shared.Subst.Resolve p.Type with
            | true, IRTInfer vid when (env.Shared.Subst.GetArityConstraint vid).IsNone
                                      && (env.Shared.Subst.GetRankLowerBound vid).IsNone -> Some (p.VarId, vid)
            | _ -> None)
    if not candidates.IsEmpty then
        let ids = candidates |> List.map fst |> Set.ofList
        let uses = System.Collections.Generic.Dictionary<IRId, string option list>()
        let rec walk (e: TypedExpr) =
            (match e.Kind with
             | TExprIndex (arr, args, _) ->
                 (match env.Shared.Subst.Resolve arr.Type with
                  | ArrayElem at ->
                      subscriptSlotPairs env at args
                      |> List.iter (fun (a, ix) ->
                          match a.Kind with
                          | TExprVar (_, id, _) when ids.Contains id ->
                              let tag =
                                  match ix.Tag with
                                  | Some t when not (t.StartsWith "__") && ix.IxKind = IxKPlain
                                                && (not (slotIsEnumIdx env ix) || (textEnumLabelsOfTag env t).IsSome) -> Some t
                                  | _ -> None
                              let prev = match uses.TryGetValue id with | true, l -> l | _ -> []
                              uses[id] <- tag :: prev
                          | _ -> ())
                  | _ -> ())
             | _ -> ())
            typedExprChildren e |> List.iter walk
        walk body
        for (pid, vid) in candidates do
            match uses.TryGetValue pid with
            | true, tags when not tags.IsEmpty ->
                // Still open? (a use may have pinned it meanwhile)
                (match env.Shared.Subst.Resolve (IRTInfer vid) with
                 | IRTInfer v2 ->
                     let named = tags |> List.choose id |> List.distinct
                     let pinned =
                         match named with
                         | [ t ] when (textEnumLabelsOfTag env t).IsSome -> IRTIdxTagged (IRTScalar ETString, IRefNamed t)
                         | [ t ] -> IRTIdxTagged (IRTScalar ETInt64, IRefNamed t)
                         | _ -> IRTScalar ETInt64
                     unify env.Shared.Subst (IRTInfer v2) pinned |> ignore
                 | _ -> ())
            | _ -> ()

/// Warn when a function-level `omp(p: n)` is being read as a licence for a
/// loop the function generates INTERNALLY over `p`.
///
/// THE RULE (owner, 2026-08-08): an `omp` clause licenses the EXTERNAL S-dims
/// an argument contributes -- the CALLER's co-iteration over that parameter
/// when the function is used in kernel position (`object_for(f) <@> (..)`,
/// `method_for(..) <@> f`, where the clause is surfaced onto the eta wrapper
/// from `FuncParallel`). It says nothing about loops the body itself builds:
/// those belong to the kernel of the apply that builds them, and are licensed
/// by a clause on THAT kernel.
///
/// The two are indistinguishable in the emitted C++ -- "asked for omp on the
/// inner loop and got serial" and "never asked" are byte-identical -- so the
/// misconception is silent, which is what this diagnostic is for. It fires
/// only on the actionable shape: the licensed parameter is an OPERAND of an
/// apply inside the body AND that apply's kernel carries no parallel clause of
/// its own. A body that already spells the inner licence is left alone (the
/// function-level clause is then doing its real, external job), as is a
/// parameter the body never iterates.
let checkOmpInternalLoop (env: TypeEnv) (paramNames: string list)
                         (whereClause: WhereClause option) (owner: string)
                         (body: TypedExpr) : unit =
    let licensed =
        match whereClause with
        | Some wc ->
            wc.Parallel |> List.collect (function
                | Omp o -> o.Vars |> List.map fst |> List.filter (fun v -> List.contains v paramNames)
                | _ -> [])
        | None -> []
    if not (List.isEmpty licensed) then
        // An apply whose kernel declares no parallel strategy: the only shape
        // where surfacing the misconception is actionable.
        // One-hop binding resolution, spelled locally: `resolveTypedExpr` lives
        // in the inference rec-chain far below this point, and this walk needs
        // nothing more than its `let`-bound-value hop (`let k = lambda ..` in
        // the kernel slot).
        let resolveHop (e: TypedExpr) =
            match e.Kind with
            | TExprVar (name, _, _) ->
                (match lookupVar name env with
                 | Some info -> info.TypedValue |> Option.defaultValue e
                 | None -> e)
            | _ -> e
        let unlicensedApplyOver (pname: string) (e: TypedExpr) =
            match e.Kind with
            | TExprApply info ->
                let namesParam (a: TypedExpr) =
                    match a.Kind with
                    | TExprVar (n, _, _) -> n = pname
                    | _ -> false
                let kernelAsksParallel =
                    match (resolveHop info.Kernel).Kind with
                    | TExprLambda li -> not (List.isEmpty li.Parallel)
                    | TExprVar (_, fnId, _) ->
                        (match env.Shared.FuncParallel.TryGetValue fnId with
                         | true, (_, s) -> not (List.isEmpty s)
                         | _ -> false)
                    | _ -> false
                if (info.Arrays |> List.exists namesParam) && not kernelAsksParallel
                then Some e.Span else None
            | _ -> None
        let rec findFirst (pname: string) (e: TypedExpr) : Span option =
            match unlicensedApplyOver pname e with
            | Some sp -> Some sp
            | None -> typedExprChildren e |> List.tryPick (findFirst pname)
        licensed |> List.iter (fun v ->
            match findFirst v body with
            | Some sp ->
                // BL4001 (constraint violation), the same class as the
                // names-no-parameter warning: a `where` conjunct that does not
                // mean what it was written to mean.
                emitWarning env "BL4001" sp
                    ($"omp({v}: ...) on {owner} licenses the CALLER's iteration over `{v}` (the S-dims an argument contributes when this is used as a kernel), not the loop over `{v}` built inside this body. That loop is licensed by a clause on its OWN kernel -- write `{v} <@> lambda(..) where omp(..) -> ..`. As written the inner loop is emitted SERIAL.")
            | None -> ())

/// True if any node in the typed subtree still has an UNRESOLVED type (an
/// inference variable, possibly under a unit-annotation wrapper).
///
/// NOT the right predicate for unit provisionality -- use
/// `typedExprHasProvisionalUnits` below. This one stops at a let-bound var
/// (resolved type, no children) and so cannot see an unresolved param inside
/// that var's defining expression, which is how the SAME bug was reported four
/// separate times before the chasing version replaced it at both deferral
/// sites. Currently unused; kept as the plain structural query it is.
let rec typedExprHasUnresolvedType (env: TypeEnv) (expr: TypedExpr) : bool =
    let rec tyUnresolved (t: IRType) =
        match env.Shared.Subst.Resolve t with
        | IRTInfer _ -> true
        | Tagged inner -> tyUnresolved inner
        | _ -> false
    tyUnresolved expr.Type
    || (typedExprChildren expr |> List.exists (typedExprHasUnresolvedType env))

/// Whether `test` holds somewhere in `expr`, or in the definition of a let-bound
/// name it reads (transitively).
let internal typedExprReaches (env: TypeEnv) (test: TypedExpr -> bool) (expr: TypedExpr) : bool =
    // A let-bound var's defining expression is chased at most once per walk
    // (re-chased only with MORE fuel than it was explored with, so the fuel
    // cut answers exactly as before). Without the memo every PATH to a
    // binding re-walked its whole definition, and a chain of lifted bindings
    // (`X2 = X1 * 2.0 * M1 / (M1 + M2)`, `X3 = X2 * ...`) reaches the root
    // along exponentially many paths: an apply's operands are children twice
    // (the apply's arrays and its loop former's). Let definitions form a DAG
    // -- a body sees only names bound before it -- so no path revisits its own
    // var and the per-path `seen` set the walk used to carry is subsumed.
    let explored = System.Collections.Generic.Dictionary<IRId, int>()
    let rec go (fuel: int) (e: TypedExpr) : bool =
        if fuel <= 0 then false
        else
            test e
            || (match e.Kind with
                | TExprVar (name, varId, _) ->
                    (match explored.TryGetValue varId with
                     | true, f when f >= fuel - 1 -> false
                     | _ ->
                         explored[varId] <- fuel - 1
                         match lookupVar name env with
                         | Some info when info.VarId = varId ->
                             (match info.TypedValue with
                              | Some v -> go (fuel - 1) v
                              | None -> false)
                         | _ -> false)
                | _ -> false)
            || (typedExprChildren e |> List.exists (go (fuel - 1)))
    go 64 expr

/// THE deferral trigger, shared by every "is this unit signature still
/// PROVISIONAL?" site. `typedExprHasUnresolvedType` answers a strictly weaker
/// question -- "does some NODE here still have an inference-variable type" --
/// and misses the shape that produced three separate bug reports: a value
/// reached through a LET, whose cached type is perfectly resolved and
/// nonetheless provisional.
///
///     let w = two_pi * fq        // fq unresolved => w types BARE Float64
///     cos(w * t_zero)            // judged 1 * day = day, rejects; but once
///                                // fq binds, w is 1/day and it cancels
///
/// `w`'s node is resolved and `TExprVar` has no children, so the walk stops
/// there and never sees `fq`. Chase let-bound vars into their defining
/// expression (`VarInfo.TypedValue`, matched on VarId so shadowing cannot
/// redirect the chase); a visited set plus a fuel cap keep a self-referential
/// binding from looping.
///
/// Deliberately still a walk over the SUBTREE, not a blanket "we are inside a
/// lambda": `cos(tz)` on a resolved dimensioned capture depends on nothing
/// provisional and must keep rejecting where it is written, because a lambda
/// that is never `<@>`-applied never runs a second pass to catch it.
let typedExprHasProvisionalUnits (env: TypeEnv) (expr: TypedExpr) : bool =
    let rec tyUnresolved (t: IRType) =
        match env.Shared.Subst.Resolve t with
        | IRTInfer _ -> true
        | Tagged inner -> tyUnresolved inner
        | _ -> false
    typedExprReaches env (fun e -> tyUnresolved e.Type) expr

/// A KERNEL SLOT THAT MEETS ITS CELLS BY `unify` (gap G650) -- a fold's kernel,
/// a sort key, a mask predicate -- gives a declared parameter a map kernel's
/// verdict on the cells of `operand`, asked before the unify: a parameter
/// declared with a QUANTITY refuses a bare, base-unit or other-quantity cell
/// (BL3010), which `unify` lets in, a plain parameter and each member of a tuple
/// one alike. A key or a predicate given by NAME is met with its units stripped
/// (callableRefParamMeetsCells), so a unit mismatch (BL3006) is found here too.
///
/// A named lambda held as one value takes its open parameter's type from its
/// FIRST use; that is no declared unit, so a second use over cells of another
/// unit is left as it was. Inside a lambda whose parameters are still open the
/// cells' units may be provisional (typedExprHasProvisionalUnits), and no second
/// pass reads these slots: nothing is refused there.
let internal cellSlotClash (env: TypeEnv) (tKernel: TypedExpr) (operand: TypedExpr) (cells: IRType list) : TypeError option =
    let isName = tKernel.Kind.IsTExprVar
    let rec namedLambda (fuel: int) (e: TypedExpr) : TypedLambdaInfo option =
        match argLambdaInfo env e, e.Kind with
        | Some li, _ -> Some li
        | None, TExprVar (name, vid, _) when fuel > 0 ->
            (match lookupVar name env with
             | Some { VarId = v; TypedValue = Some ({ Kind = TExprVar _ } as value) } when v = vid -> namedLambda (fuel - 1) value
             | _ -> None)
        | _ -> None
    let openAsWritten : int -> bool =
        match (if isName then namedLambda 64 tKernel else None) with
        | Some li -> fun i -> List.tryItem i li.Params |> Option.exists (_.Type.IsIRTInfer)
        | None -> fun _ -> false
    match env.Shared.Subst.Resolve tKernel.Type with
    | FuncElem (paramTys, _) ->
        let judged (judge: string -> IRType -> IRType -> TypeError option) =
            List.indexed paramTys |> List.tryPick (fun (i, paramTy) ->
                if openAsWritten i then None
                else cells |> List.tryPick (slotAndMembersClash env judge (fun () -> kernelSlotLabel env tKernel i) paramTy))
        judged (quantitySlotClash env)
        |> Option.orElseWith (fun () -> if isName then judged (unitSlotClash env) else None)
        |> Option.filter (fun _ -> not (env.InLambdaBody && typedExprHasProvisionalUnits env operand))
    | _ -> None

/// The same, as the first step of a slot's unification.
let internal cellSlotMeets (env: TypeEnv) (tKernel: TypedExpr) (operand: TypedExpr) (cells: IRType list) : TypeResult<unit> =
    match cellSlotClash env tKernel operand cells with
    | Some e -> Error e
    | None -> Ok ()

/// The key of a `sort` and the predicate of a `mask` are handed one cell, so they take ONE parameter
/// (gap G1051). A comparator of two went on to the emitter and was reported there as a compiler error, and a
/// two-parameter predicate kept every cell.
let internal takesOneCell (env: TypeEnv) (refusal: int -> string) (tKernel: TypedExpr) : TypeResult<unit> =
    let count =
        match argLambdaInfo env tKernel, env.Shared.Subst.Resolve tKernel.Type with
        | Some info, _ -> Some info.Params.Length
        | None, FuncElem (ps, _) -> Some ps.Length
        | _ -> None
    match count with
    | Some n when n <> 1 -> Error (ArgCountErr (refusal n))
    | _ -> Ok ()

/// True if the typed expression contains an unconsumed wildcard hole anywhere
/// in its subtree. A wildcard is legitimate only as a compound-index coordinate,
/// where dispatchAppOrIndex consumes it into a residual node before it reaches a
/// value-forming boundary. Any TExprWildcard still present here has escaped into
/// a value (bound to a name, returned, nested in a non-consuming call) and is an
/// error. Local check: called at value-forming boundaries, not threaded through
/// the AST.
let rec internal exprContainsWildcard (expr: TypedExpr) : bool =
    match expr.Kind with
    | TExprWildcard -> true
    | _ -> typedExprChildren expr |> List.exists exprContainsWildcard

/// Re-run the tag-check at every TExprIndex site reachable from `expr`,
/// after buildApplyInfo's kernel-parameter unification pins previously-open
/// inference variables to nominally-tagged types (the eager check in
/// dispatchAppOrIndex saw them as IRTInfer and let them through). Without
/// this, indexing through an iteration-tagged kernel parameter -- e.g.
/// `lambda(r) -> by_country(r)` where `r` iterates `Array<RegionIdx like
/// StationIdx>` but `by_country` expects CountryIdx -- would silently
/// typecheck. Walks structurally, short-circuiting on the first error.
let rec internal revalidateBodyTagChecks (env: TypeEnv) (expr: TypedExpr) : TypeResult<unit> =
    // Recurse into children first, short-circuiting on error.
    let childRes =
        typedExprChildren expr
        |> List.fold (fun acc child ->
            acc |> Result.bind (fun () -> revalidateBodyTagChecks env child))
            (Ok ())
    childRes |> Result.bind (fun () ->
        match expr.Kind with
        | TExprIndex (arr, args, _) ->
            match env.Shared.Subst.Resolve arr.Type with
            | ArrayElem at when args.Length <= at.IndexTypes.Length
                                // A per-dimension read of a product-framed
                                // group: its coordinates pair with their
                                // factors (subscriptSlotPairs), and this is
                                // the half of the judgment that sees a kernel
                                // parameter's iteration tag.
                                || (args.Length > flatSubscriptArity at.IndexTypes
                                    && args.Length = perDimSubscriptArity at.IndexTypes) ->
                checkArrayIndexTags env arr at args
                |> Result.mapError (fun e ->
                    // Located at the subscript, as the eager check would
                    // have been: this runs after the kernel's operands were
                    // inferred, so the ambient expression span is the LAST
                    // operand's (`range<I>`), not the read in the body.
                    let at =
                        match args with
                        | [ a ] when a.Span.StartLine > 0 -> a.Span
                        | _ -> expr.Span
                    if at.StartLine > 0 then setCurrentExprSpan at
                    e)
            | _ -> Ok ()
        | _ -> Ok ())

/// Scalar math intrinsics -- the canonical list lives in Grad.fs (which also
/// carries the derivative rules); StaticEval.evalBuiltin mirrors the same
/// names for static contexts.
let isMathIntrinsic (name: string) : bool = Blade.Grad.isMathIntrinsic name

/// Whitelist subset permitted on complex operands (has a std::complex overload).
let isComplexMathIntrinsic (name: string) : bool = Blade.Grad.isComplexMathIntrinsic name

/// Every intrinsic reachable as a PLAIN CALL: the Grad-listed scalar
/// intrinsics plus the ones with their own inferExpr arms (abs, which
/// preserves its operand's numeric type, and the complex accessors
/// real/imag/arg). All are arity-1 -- which is what lets
/// etaExpandFunctionKernel wrap one in kernel position without a declared
/// signature to read the arity from.
let isUnaryIntrinsic (name: string) : bool =
    isMathIntrinsic name || name = "abs" || name = "real" || name = "imag" || name = "arg"

/// BINARY plain-call intrinsics (atan2, log_base). Kept out of
/// `isUnaryIntrinsic` on purpose: that predicate is what tells
/// `etaExpandFunctionKernel` the arity is 1, so a binary name listed there
/// would eta-expand to a one-parameter lambda and then fail arity inside its
/// own body. The canonical list lives in Grad.fs beside the adjoint rules.
let isBinaryIntrinsic (name: string) : bool = Blade.Grad.isBinaryMathIntrinsic name

/// Conservative effect summary of a TYPED body (Blade.Effects; plan-fortran-
/// killer-2.md section 3 step 3). Every node contributes its OWN effect and
/// the join of its children's, over `typedExprChildren` (exhaustive over the
/// typed grammar, so no node's subtree is skipped):
///
///   - a call's head, peeled through a curried spine, is a declared function
///     (FuncEffects by binder id; the function being summarized reads as pure
///     for its own recursive calls -- assume-guarantee, sound for a join
///     lattice), a directly applied lambda (its body), or anything else --
///     a lambda-valued variable, a higher-order parameter, a qualified name
///     -- which is Unknown. Intrinsic calls never reach here as TExprApp: the
///     checker rewrites them to TExprUnaryOp / TExprBinOp / TExprFma.
///   - an apply combinator's kernel is called per cell, so it contributes
///     like a call head (its lambda body is also a child).
///   - assignment statements and expressions: Mutates. Display nodes:
///     EmitsOutput. A provider read: ReadsExternal.
///   - MayFail: indexing (BL8006), reduce (BL8003), solve/eigh (BL8007),
///     match (BL8002), constraint checks and guards (BL8001), lgamma/digamma
///     (BL8008). Honest rather than useful: nearly every array body may
///     fail, which is why REPEATABLE admits it and MOVABLE does not.
///
/// `assumed`: function parameters whose calls are read as pure (the claim
/// checker's question, recordWitnessBody).
let effectsOfBodyGiven (env: TypeEnv) (assumed: Set<IRId>) (selfId: IRId option) (body: TypedExpr) : Blade.Effects.EffectSummary =
    let rec stmtMutates (s: TypedStmt) : bool =
        match s with
        | TStmtAssign _ -> true
        | TStmtForIn (_, _, _, _, inner) -> inner |> List.exists stmtMutates
        | TStmtLet _ | TStmtExpr _ -> false
    let rec calleeSummary (head: TypedExpr) : Blade.Effects.EffectSummary =
        match head.Kind with
        | TExprApp (f, _) -> calleeSummary f
        | TExprVar (_, vid, _) when selfId = Some vid || assumed.Contains vid -> Blade.Effects.noEffects
        | TExprVar (_, vid, _) when env.Shared.DeclaredFuncIds.Contains vid ->
            (match env.Shared.FuncEffects.TryGetValue vid with
             | true, s -> s
             | _ -> Blade.Effects.unknown)
        | TExprLambda info -> go info.Body
        | _ -> Blade.Effects.unknown
    and go (e: TypedExpr) : Blade.Effects.EffectSummary =
        let own =
            match e.Kind with
            | TExprApp (f, _) -> calleeSummary f
            | TExprApply info -> calleeSummary info.Kernel
            | TExprObjectFor info -> calleeSummary info.Kernel
            | TExprAssign _ -> Blade.Effects.mutates
            | TExprBlock (stmts, _) when stmts |> List.exists stmtMutates -> Blade.Effects.mutates
            | TExprDisplayEmit _ | TExprDisplayJson _ | TExprDisplayNum _ | TExprDisplayStr _ ->
                Blade.Effects.emitsOutput
            | TExprRead _ -> Blade.Effects.readsExternal
            | TExprUnaryOp (OpMath ("lgamma" | "digamma"), _) -> Blade.Effects.mayFail
            // Integer `/` and `%` by zero abort (IR.irNodeMayAbort's twin). A
            // provably floating-point division cannot; anything not yet known
            // to be floating answers yes.
            | TExprBinOp (_, (OpDiv | OpMod), _, _) ->
                if Blade.Deduce.computesInFloats env.Shared.Subst.Resolve e then Blade.Effects.noEffects else Blade.Effects.mayFail
            // `^` with a non-literal exponent (the integer-power domain
            // checks, BL8013/BL8014) and a float -> integer cast (NaN /
            // out-of-range) abort too -- IR.irNodeMayAbort's other twins.
            | TExprBinOp (_, OpCaret, _, r) when not r.Kind.IsTExprLit -> Blade.Effects.mayFail
            | TExprUnaryOp (OpCast name, x) when
                    (match Blade.Types.castTargetOf name with
                     | Some (ETInt32 | ETInt64 | ETNat32 | ETNat64) ->
                         let rec floating (t: IRType) =
                             match IR.stripUnits (env.Shared.Subst.Resolve t) with
                             | IRTScalar (ETFloat32 | ETFloat64) -> true
                             | ArrayElem at -> floating at.ElemType
                             | _ -> false
                         floating x.Type
                     | _ -> false) -> Blade.Effects.mayFail
            | TExprIndex _ | TExprTupleIndex _ | TExprReduce _ | TExprSolve _ | TExprEigh _
            | TExprLu _ | TExprLuSolve _
            | TExprMatch _ | TExprConstraintCheck _ | TExprGuard _ -> Blade.Effects.mayFail
            | _ -> Blade.Effects.noEffects
        typedExprChildren e |> List.fold (fun acc c -> Blade.Effects.join acc (go c)) own
    go body
let effectsOfBody (env: TypeEnv) (selfId: IRId option) (body: TypedExpr) : Blade.Effects.EffectSummary =
    effectsOfBodyGiven env Set.empty selfId body

/// The witness's view of the user functions it may evaluate through (D12):
/// SharedTables.FuncWitnessBodies by binder id.
let witnessInlineFn (env: TypeEnv) (fid: IRId) : (IRId list * TypedExpr) option =
    match env.Shared.FuncWitnessBodies.TryGetValue fid with
    | true, v -> Some v
    | _ -> None

/// The body the row a function returns is read from (TypeCheckInferApply): a
/// function that reads an outer array, or has any other effect, has one too.
let rowInlineFn (env: TypeEnv) (fid: IRId) : (IRId list * TypedExpr) option =
    match env.Shared.FuncRowBodies.TryGetValue fid with
    | true, v -> Some v
    | _ -> None

/// Is an index type's name an EnumIdx (through aliases)? Its range yields
/// keys, which the claim evaluator does not sample.
let isEnumIndexTag (env: TypeEnv) (tag: string) : bool =
    let rec go (t: string) (fuel: int) =
        match Map.tryFind t env.TypeDefs with
        | Some (TDIEnumIdx _) -> true
        | Some (TDIAlias (IRTIdxTagged (_, IRefNamed t'))) when fuel > 0 && t' <> t -> go t' (fuel - 1)
        | Some (TDIIndexType (_, ix, _)) when fuel > 0 -> (match ix.Tag with Some t' when t' <> t -> go t' (fuel - 1) | _ -> false)
        | _ -> false
    go tag 8

/// Every constructor of the sum type a constructor belongs to ([] when it is
/// not one): how a claim prover knows a match names them all.
let constructorsOf (env: TypeEnv) (tag: string) : string list =
    match Map.tryFind tag env.VariantTags with
    | Some (parent, _) -> env.VariantTags |> Map.toList |> List.filter (fun (_, (p, _)) -> p = parent) |> List.map fst
    | None -> []

/// Record (or clear) a callable's witness body: only a PURE (repeatable --
/// no writes, output, external reads or unknown callees; it may fail, which
/// the witness evaluates as a panic) and NON-RECURSIVE body with no pack
/// parameter qualifies. Anything else stays opaque to the witness (trusted).
///
/// A body that calls one of its own PARAMETERS has the effects of whatever it
/// is handed. Read through, the parameter is replaced by the argument, which
/// is judged in its place (a lambda's body is walked, a named function looked
/// up here), so such a body is recorded when nothing else in it has an effect.
let recordWitnessBody (env: TypeEnv) (name: string) (fid: IRId) (paramIds: IRId list) (hasPack: bool)
                      (effects: Blade.Effects.EffectSummary) (body: TypedExpr) : unit =
    let body = Blade.Deduce.foldNests body
    let effects =
        if Blade.Effects.isRepeatable effects then effects
        else effectsOfBodyGiven env (Set.ofList paramIds) (Some fid) body
    let rec mentions (e: TypedExpr) =
        match e.Kind with
        | TExprVar (_, vid, _) when vid = fid -> true
        | _ -> typedExprChildren e |> List.exists mentions
    // A name the program assigns anywhere has no body (G448): a call may
    // reach a later value.
    if hasPack || not (Blade.Effects.isRepeatable effects) || mentions body || env.Shared.AssignedNames.Contains name then
        env.Shared.FuncWitnessBodies.Remove fid |> ignore
    else
        env.Shared.FuncWitnessBodies[fid] <- (paramIds, body)
    // which row a body returns does not depend on its effects
    if hasPack || mentions body || env.Shared.AssignedNames.Contains name then env.Shared.FuncRowBodies.Remove fid |> ignore
    else env.Shared.FuncRowBodies[fid] <- (paramIds, body)

/// How the counterexample evaluator samples a parameter of type `t`
/// (Deduce.SampleShape): a scalar, or a dense array of plain axes with its
/// element kind. `rankHint` is the rank the context knows when the type is
/// still open (an apply's kernel input rank); with none, an open variable's
/// written arity (`T^k`) or the minimum rank its body forces is used, else
/// it is sampled as a scalar, as before the evaluator reached rows.
let witnessShapeOf (env: TypeEnv) (t: IRType) (rankHint: int option) : Blade.Deduce.SampleShape =
    let elemInt (et: IRType) =
        match IR.stripUnits (env.Shared.Subst.Resolve et) with
        | IRTScalar (ETInt32 | ETInt64 | ETNat32 | ETNat64) | IRTIdxTagged (IRTScalar (ETInt32 | ETInt64 | ETNat32 | ETNat64), _) -> Ok (Some true)
        | IRTScalar (ETFloat32 | ETFloat64) | IRTIdxTagged (IRTScalar (ETFloat32 | ETFloat64), _) -> Ok (Some false)
        | IRTInfer _ -> Ok None
        | _ -> Error "a parameter whose cells are not Int or Float scalars"
    match IR.stripUnits (env.Shared.Subst.Resolve t) with
    | ArrayElem at ->
        // A plain axis, or a COMPACT group (SymIdx<r, N> / AntisymIdx<r, N>):
        // the group is sampled as the r dense logical axes it denotes, with
        // its law built into the sample (Deduce.SampleArray's `sym`).
        let compact (ix: IRIndexType) = (ix.Symmetry = SymSymmetric || ix.Symmetry = SymAntisymmetric) && ix.Rank >= 2
        let slotOk (ix: IRIndexType) = ix.IxKind = IxKPlain && ((ix.Symmetry = SymNone && ix.Rank <= 1) || compact ix)
        if at.IndexTypes |> List.forall slotOk then
            match elemInt at.ElemType with
            | Ok e ->
                // Each axis with a static extent is sampled at that extent,
                // whatever its size (the sampling budget is checked by the
                // evaluator, which leaves a claim past it unevaluated); an
                // axis without one is open.
                let extentOf (ix: IRIndexType) =
                    match ix.Extent with
                    | IRLit (IRLitInt n) when n >= 1L -> Some (int (min n (int64 System.Int32.MaxValue)))
                    | _ -> None
                let axes = at.IndexTypes |> List.collect (fun ix -> List.replicate (max 1 ix.Rank) (extentOf ix))
                let sym =
                    at.IndexTypes
                    |> List.fold (fun (pos, acc) ix ->
                        let r = max 1 ix.Rank
                        (pos + r, (if compact ix then (pos, r, (if ix.Symmetry = SymSymmetric then 1 else -1)) :: acc else acc))) (0, [])
                    |> snd |> List.rev
                Blade.Deduce.SampleArray (axes.Length, e, axes, sym)
            | Error what -> Blade.Deduce.SampleUnsupported what
        else Blade.Deduce.SampleUnsupported "a parameter with a structured (compound, sparse, ragged, Hermitian or orbit) index slot"
    | IRTInfer id ->
        let k =
            match rankHint with
            | Some k -> k
            | None ->
                match env.Shared.Subst.GetArityConstraint id with
                | Some k -> k
                | None -> defaultArg (env.Shared.Subst.GetRankLowerBound id) 0
        if k > 0 then Blade.Deduce.SampleArray (k, None, [], []) else Blade.Deduce.SampleScalar
    // A tuple of Int / Float scalars (a fold's accumulator of several
    // statistics, G449): sampled member by member.
    | IRTTuple ts when not ts.IsEmpty
                       && ts |> List.forall (fun m -> match elemInt m with Ok (Some _) -> true | _ -> false) ->
        Blade.Deduce.SampleTuple (ts |> List.map (fun m -> match elemInt m with Ok k -> k | Error _ -> None))
    // A sum type whose payloads are Int / Float scalars or tuples of them.
    | IRTNamed name when env.VariantTags |> Map.exists (fun _ (p, _) -> p = name) ->
        let payloads =
            env.VariantTags |> Map.toList |> List.filter (fun (_, (p, _)) -> p = name)
            |> List.map (fun (tag, (_, payload)) ->
                match payload with
                | None -> Some (tag, None)
                | Some pt ->
                    let members = match IR.stripUnits (env.Shared.Subst.Resolve pt) with IRTTuple ts -> ts | t -> [ t ]
                    let kinds = members |> List.map elemInt
                    if kinds |> List.forall (function Ok (Some _) -> true | _ -> false) then
                        Some (tag, Some (kinds |> List.map (function Ok k -> k | Error _ -> None)))
                    else None)
        if payloads |> List.forall Option.isSome then Blade.Deduce.SampleSum (payloads |> List.map Option.get)
        else Blade.Deduce.SampleUnsupported "a sum type whose payload is not a number or a tuple of them"
    // A cell type with a row rank from the context: the apply binds rows of
    // that rank (the checker can type an elementwise partner of a row as
    // its cell -- `a * a * b` -- while the loop still hands it the row).
    | IRTScalar _ | IRTIdxTagged _ ->
        match rankHint with
        | Some k when k > 0 ->
            (match elemInt t with
             | Ok e -> Blade.Deduce.SampleArray (k, e, [], [])
             | Error what -> Blade.Deduce.SampleUnsupported what)
        | _ -> Blade.Deduce.SampleScalar
    | _ ->
        match rankHint with
        | Some k when k > 0 -> Blade.Deduce.SampleArray (k, None, [], [])
        | _ -> Blade.Deduce.SampleScalar

/// THE VALUE OF A CLAIMED BODY, APART FROM ITS WRITES (deep review 2, the
/// claim residue). A kernel that counts its own calls -- `{ calls = calls + 1;
/// x * y }` -- makes a claim about the value it returns, and that value is a
/// function of its arguments exactly when it reads nothing the body writes.
/// Then the claim is judged on the body without those assignments, and the
/// verdict names them. Returns (the body to judge, the written names); the
/// body unchanged and no names when there is no top-level write, or when the
/// value may read one:
///   - a statement or the final value mentions a written binder;
///   - it does so through a function the checker holds a pure body for
///     (walked), or calls anything else that is a function (which may read
///     any binding: not set aside);
///   - a write sits below the top level of the body (inside an `if`, a
///     lambda, a nested block).
/// A claim whose value does read what it writes is not a function of its
/// arguments; the evaluator stops at the write, as before.
let claimValueApartFromWrites (env: TypeEnv) (body: TypedExpr) : TypedExpr * string list =
    let rec peel (x: TypedExpr) =
        match x.Kind with
        | TExprBlock ([], Some y) -> peel y
        | _ -> x
    let rec rootVar (lhs: TypedExpr) =
        match lhs.Kind with
        | TExprVar (n, id, _) -> Some (n, id)
        | TExprIndex (a, _, _) | TExprApp (a, _) | TExprField (a, _, _) | TExprTupleIndex (a, _) -> rootVar a
        | _ -> None
    let target (s: TypedStmt) =
        match s with
        | TStmtAssign (lhs, _) | TStmtExpr { Kind = TExprAssign (lhs, _) } -> Some (rootVar lhs)
        | _ -> None
    match (peel body).Kind with
    | TExprBlock (stmts, Some final) when stmts |> List.exists (fun s -> (target s).IsSome) ->
        let targets = stmts |> List.choose target
        if targets |> List.exists Option.isNone
           || stmts |> List.exists (function TStmtForIn _ -> true | _ -> false) then (body, [])
        else
            let written = targets |> List.map Option.get
            let ids = written |> List.map snd |> Set.ofList
            let kept = stmts |> List.filter (fun s -> (target s).IsNone)
            let value = { peel body with Kind = TExprBlock (kept, Some final) }
            let seen = System.Collections.Generic.HashSet<IRId>()
            let rec reads (e: TypedExpr) : bool =
                match e.Kind with
                | TExprAssign _ -> true
                | TExprBlock (ss, _) when ss |> List.exists (function TStmtAssign _ | TStmtForIn _ -> true | _ -> false) -> true
                | TExprVar (_, id, _) when ids.Contains id -> true
                | TExprVar (_, id, _) ->
                    (match env.Shared.FuncWitnessBodies.TryGetValue id with
                     | true, (_, fbody) -> if seen.Add id then reads fbody else false
                     | _ ->
                         env.Shared.DeclaredFuncIds.Contains id
                         || (match IR.stripUnits (env.Shared.Subst.Resolve e.Type) with
                             | FuncElem _ -> true
                             | _ -> false))
                | _ -> typedExprChildren e |> List.exists reads
            if reads value then (body, []) else (value, written |> List.map fst |> List.distinct)
    | _ -> (body, [])

/// The clause a verdict carries when its body's writes were set aside.
let claimWriteNote (written: string list) : string =
    match written with
    | [] -> ""
    | names ->
        let shown = names |> List.map (fun n -> $"`{n}`") |> String.concat ", "
        $"; judged on the value, which does not read what the body writes ({shown})"

/// The clause a verdict carries when the value READS what its body writes
/// (deep review 2, decision 2): the writes are followed in order, both orders
/// starting from one state; what they leave behind is not part of the claim,
/// as for writes set aside (the claim already changes how often they run).
let claimFollowedNote (judged: TypedExpr) : string =
    match Blade.Deduce.assignedNames judged with
    | [] -> ""
    | names ->
        let shown = names |> List.map (fun n -> $"`{n}`") |> String.concat ", "
        $"; the body's writes ({shown}) are followed in order, both orders starting from one state, and the state they leave is not judged"

/// The declaration-level validation of `where comm(...)` / `where anticomm(...)`
/// against the body (formalism 4): a pair the parity tables PROVE wrong
/// (CommContradictsBody and its anticomm / conj twins) or one a concrete
/// counterexample disproves (Deduce.checkSwapLaw). Shared by
/// top-level functions and impl methods (N11: an impl method's clause was
/// never validated). `deducedPairs` are the body's adjacent-pair parities.
let declSymmetryContradiction (env: TypeEnv) (owner: string) (ownerSpan: Span) (typedParams: TypedParam list)
                              (deducedPairs: Blade.Deduce.Parity list)
                              (commGroups: int list list) (antisymGroups: int list list)
                              (tBody: TypedExpr) : TypeError option =
    let claimSpan = if ownerSpan = noSpan then tBody.Span else ownerSpan
    let declContradiction (groups: int list list) (wanted: Blade.Deduce.Parity)
                          (mk: string -> string -> TypeError) =
        if List.isEmpty groups then None
        else
            List.indexed deducedPairs
            |> List.tryPick (fun (i, par) ->
                if par = wanted
                   && groups |> List.exists (fun g ->
                          List.contains i g && List.contains (i + 1) g) then
                    Some (mk (typedParams[i].Name) (typedParams[i + 1].Name))
                else None)
    // The Hermitian third (see the lambda-kernel twin): declared
    // comm OR anticomm on a body that provably CONJUGATES under the
    // swap (PConj) is the same silent-corruption refusal, gated on
    // the body's element type being provably complex AT THE DECL --
    // conj is the identity on reals, and a generic/unresolved
    // element stays trusted (a generic decl applied to complex
    // arrays is a known gap: the eta-wrapper carries no clause groups).
    let bodyElemIsComplex =
        let rec complexElem (t: IRType) =
            match IR.stripUnits (env.Shared.Subst.Resolve t) with
            | IRTScalar (ETComplex64 | ETComplex128) -> true
            | ArrayElem arr -> complexElem arr.ElemType
            | _ -> false
        complexElem tBody.Type
    let contradiction =
        [ commGroups, Blade.Deduce.PNeg, (fun a b -> CommContradictsBody (a, b))
          antisymGroups, Blade.Deduce.PInv, (fun a b -> AntisymmContradictsBody (a, b)) ]
        @ (if bodyElemIsComplex then
               [ commGroups, Blade.Deduce.PConj, (fun a b -> CommContradictsConjBody (a, b))
                 antisymGroups, Blade.Deduce.PConj, (fun a b -> AntisymmContradictsConjBody (a, b)) ]
           else [])
        |> List.tryPick (fun (g, wanted, mk) -> declContradiction g wanted mk)
        // The witnessed-asymmetry twin of the lambda-kernel seam (see
        // Deduce.checkSwapLaw): a declared comm pair the parity
        // tables leave unproved, disproved by a concrete counterexample.
        // Real elements only (the evaluator has no complex numbers);
        // a generic/unresolved element evaluates as Float.
        // Every claimed pair at every arity, comm AND anticomm: the
        // lambda-kernel seam's rule (claimed pairs = consecutive
        // members of each group; other params held fixed across the
        // swap), see swapWitnessError there.
        |> Option.orElseWith (fun () ->
            let isIntTy (t: IRType) =
                match IR.stripUnits (env.Shared.Subst.Resolve t) with
                | IRTScalar (ETInt32 | ETInt64 | ETNat32 | ETNat64) -> true
                | IRTIdxTagged (IRTScalar (ETInt32 | ETInt64), _) -> true
                | _ -> false
            let n = typedParams.Length
            // The claim is judged on the body's VALUE: writes it does not read
            // are set aside and named in the verdict (claimValueApartFromWrites).
            let (judged, written) = claimValueApartFromWrites env tBody
            let writeNote = claimWriteNote written + claimFollowedNote judged
            // A value that reads state earlier calls left is not judged (G447).
            let stale = Blade.Deduce.staleStateRead (typedParams |> List.map (_.VarId)) judged
            // Each claimed pair's outcome (Error = the refusal, which stops
            // the walk); a group's verdict is recorded once every pair of
            // every group has passed (TypeCheckIde.ClaimVerdicts).
            let pairOutcome (negate: bool) (provedLaw: Blade.Deduce.Parity)
                            (mk: string * string * string -> TypeError) (p: int, q: int)
                            : Result<string * string, TypeError> =
              // A declared function's body: captured arrays keep binder keys
              // (the identity-transparent alias rule applies at module level
              // only, as TypeCheckSupport.aliasRootOf does).
              let shapeOf (id: IRId) =
                  match typedParams |> List.tryFind (fun tp -> tp.VarId = id) with
                  | Some tp -> witnessShapeOf env tp.Type None
                  | None -> Blade.Deduce.SampleScalar
              let (a, b) = (typedParams[p], typedParams[q])
              let others = typedParams |> List.indexed |> List.filter (fun (k, _) -> k <> p && k <> q) |> List.map snd
              let refusal (w: Blade.Deduce.LawWitness) (note: string) =
                  let named =
                      w.Fixed |> List.choose (fun (id, c) ->
                          others |> List.tryFind (fun o -> o.VarId = id) |> Option.map (fun o -> (o.Name, c)))
                  let text = swapWitnessText a.Name b.Name named negate w + note
                  match w.Failure with
                  | Blade.Deduce.DiagonalNonzero _ -> AnticommDiagonalNonzero (a.Name, b.Name, text)
                  | Blade.Deduce.SwapLawFails _ -> mk (a.Name, b.Name, text)
              match stale with
              // A value that may read what earlier calls left: refused when two
              // calls in a row show the difference, else not judged.
              | Some n ->
                  (match (if bodyElemIsComplex then Blade.Deduce.LawUnevaluated "a complex element type"
                          else Blade.Deduce.checkSwapLawInSequence (witnessInlineFn env) (fun _ vid -> vid) shapeOf env.Shared.Subst.Resolve
                                  a.VarId b.VarId (others |> List.map (_.VarId)) negate (isIntTy a.Type && isIntTy b.Type) (isEnumIndexTag env) judged) with
                   | Blade.Deduce.LawRefuted w -> Error (refusal w "")
                   | _ -> Ok (ClaimVerdicts.unevaluated, ClaimVerdicts.staleReason n))
              | None ->
                let resolver (cid: IRId) =
                    match env.Shared.FuncSignParities.TryGetValue cid with
                    | true, sp -> Some sp
                    | _ -> None
                let rankOf (id: IRId) =
                    match shapeOf id with
                    | Blade.Deduce.SampleArray (r, _, _, _) -> Some r
                    | Blade.Deduce.SampleScalar -> Some 0
                    | Blade.Deduce.SampleTuple _ | Blade.Deduce.SampleSum _ | Blade.Deduce.SampleUnsupported _ -> None
                let scalarParams =
                    typedParams |> List.filter (fun x ->
                        match IR.stripUnits (env.Shared.Subst.Resolve x.Type) with
                        | IRTScalar _ | IRTIdxTagged _ -> true
                        // An OPEN parameter the evaluator samples as a scalar: the case split
                        // admits it only as a direct operand of a comparison that is an `if`
                        // condition, which no array instantiation typechecks (BL3001: "used
                        // as a scalar ... an `if` condition").
                        | IRTInfer _ -> (match shapeOf x.VarId with Blade.Deduce.SampleScalar -> true | _ -> false)
                        | _ -> false)
                    |> List.map (_.VarId)
                // Every deductive prover on the claimed pair, adjacent or not.
                let proof =
                    if q = p + 1 && p < deducedPairs.Length && deducedPairs[p] = provedLaw then
                        if Blade.Deduce.tablesPairLaw resolver (typedParams[p].VarId) (typedParams[q].VarId) tBody = provedLaw then Some Blade.Deduce.ProofMirror
                        else Some Blade.Deduce.ProofRing
                    else
                        Blade.Deduce.provePair (constructorsOf env) (witnessInlineFn env) (fun _ vid -> vid) env.Shared.Subst.Resolve resolver rankOf scalarParams
                            (typedParams[p].VarId) (typedParams[q].VarId) negate judged
                // The evaluator runs on every claimed pair, proved or not (real
                // elements only): its counterexample outranks a proof. A compiler-made
                // copy of a declaration (`f__share1`) leaves a proved comm pair to the
                // original, which evaluated the same body (anticomm keeps its diagonal run).
                let outcome =
                    if bodyElemIsComplex || (ClaimVerdicts.isDeclCopy owner && proof.IsSome && not negate) then None
                    else
                        Some (Blade.Deduce.checkSwapLaw (witnessInlineFn env) (fun _ vid -> vid) shapeOf env.Shared.Subst.Resolve a.VarId b.VarId (others |> List.map (_.VarId)) negate
                                  (isIntTy a.Type && isIntTy b.Type) (isEnumIndexTag env) judged)
                match ClaimVerdicts.decide proof negate (Blade.Deduce.isDivisionFreePolynomial judged) outcome with
                | Ok vr -> Ok vr
                | Error (w, note) -> Error (refusal w note)
            let groupPairs (groups: int list list) =
                groups
                |> List.collect (fun g -> g |> List.distinct |> List.sort |> List.pairwise)
                |> List.distinct
                |> List.filter (fun (p, q) -> not (p < 0 || q >= n || p = q))
            let rec walk negate provedLaw mk (pairs: (int * int) list) acc =
                match pairs with
                | [] -> Ok (List.rev acc)
                | pq :: rest ->
                    match pairOutcome negate provedLaw mk pq with
                    | Error e -> Error e
                    | Ok vr -> walk negate provedLaw mk rest ((pq, vr) :: acc)
            let recordGroups (kw: string) (groups: int list list) (results: ((int * int) * (string * string)) list) : unit =
                let isPack (k: int) =
                    match env.Shared.Subst.Resolve (typedParams[k].Type) with
                    | IRTPoly _ -> true
                    | _ -> false
                // A group holding a pack is the pack witness's claim
                // (TypeCheckInferDecl records it).
                groups
                |> List.filter (fun g -> not (g |> List.exists (fun k -> k >= 0 && k < n && isPack k)))
                |> List.iter (fun g ->
                  let members = g |> List.distinct |> List.sort |> List.filter (fun k -> k >= 0 && k < n)
                  // A group naming fewer than two parameters claims nothing (BL4001 says so).
                  if members.Length >= 2 then
                    let mine =
                        results |> List.choose (fun ((p, q), (v, r)) ->
                            if List.contains p members && List.contains q members then
                                Some ($"{typedParams[p].Name}, {typedParams[q].Name}", v, r)
                            else None)
                    let (v, r) = ClaimVerdicts.combine mine
                    let names = members |> List.map (fun k -> typedParams[k].Name) |> String.concat ", "
                    // An UNEVALUATED verdict warns (BL4023, ClaimVerdicts.warns).
                    ClaimVerdicts.recordVerdict env claimSpan owner $"{kw}({names})" v (if ClaimVerdicts.warns v then r else r + writeNote))
            match walk false Blade.Deduce.PInv CommContradictsWitness (groupPairs commGroups) [] with
            | Error e -> Some e
            | Ok commResults ->
                match walk true Blade.Deduce.PNeg AnticommContradictsWitness (groupPairs antisymGroups) [] with
                | Error e -> Some e
                | Ok antiResults ->
                    recordGroups "comm" commGroups commResults
                    recordGroups "anticomm" antisymGroups antiResults
                    None)
    contradiction

/// THE `where` CLAUSE OF A NESTED FUNCTION (G539): a block's `function`, or a
/// block lambda bound to a name. Its `comm` / `anticomm` groups and its parallel
/// strategies are recorded under its binder id, where checkFunctionDecl records
/// a top-level declaration's: a kernel slot takes an eta wrapper of it
/// (etaExpandFunctionKernelSeeded), which reads the clause there -- unrecorded,
/// the wrapper had none, so a commuting kernel's triangle came back a full
/// square and an `omp` nest was emitted serial. The claim gets its verdict here
/// too, as at any declaration: the wrapper's own check leaves it to this one.
/// Returns the refusal of a claim the body contradicts (BL4013).
let internal noteNestedFunctionClause (env: TypeEnv) (name: string) (nameSpan: Span) (varId: IRId)
                                      (info: TypedLambdaInfo) : TypeError option =
    if not info.CommGroups.IsEmpty then env.Shared.FuncCommGroups[varId] <- info.CommGroups
    if not info.AntisymGroups.IsEmpty then env.Shared.FuncAntisymGroups[varId] <- info.AntisymGroups
    if not info.Parallel.IsEmpty then
        env.Shared.FuncParallel[varId] <- (info.Params |> List.map (_.Name), info.Parallel)
    if info.CommGroups.IsEmpty && info.AntisymGroups.IsEmpty then None
    else
        let signResolver (calleeId: IRId) =
            match env.Shared.FuncSignParities.TryGetValue calleeId with
            | true, ps -> Some ps
            | _ -> None
        let deducedPairs = Blade.Deduce.deduceAdjacentPairs (witnessInlineFn env) signResolver info.Params info.Body
        declSymmetryContradiction env name nameSpan info.Params deducedPairs info.CommGroups info.AntisymGroups info.Body

/// The root binder of an assignment target -- `g`, `g(i)`, `s.f(i)`, `t[0]`.
let rec internal assignRootVar (t: TypedExpr) : (string * IRId) option =
    match t.Kind with
    | TExprVar (n, id, _) -> Some (n, id)
    | TExprIndex (a, _, _) -> assignRootVar a
    | TExprField (o, _, _) -> assignRootVar o
    | TExprTupleIndex (o, _) -> assignRootVar o
    | _ -> None

/// Is the binding (name, id) the one `scope` sees under that name? A body-local
/// binding (or one shadowing an outer name) has its own fresh id, so it is not.
let internal boundIn (scope: TypeEnv) (name: string, vid: IRId) : bool =
    match lookupVar name scope with
    | Some info -> info.VarId = vid
    | None -> false

/// The bindings declared OUTSIDE a callable that its typed body writes (see
/// SharedTables.FuncOuterWrites): every assignment whose root binder is the one
/// `declScope` (the environment the callable is declared in) sees under that
/// name, plus the outer writes of every declared function the body names (a
/// call, or a kernel reference that will be called), filtered the same way --
/// a callee nested inside this body writing this body's own local is not an
/// outer write here.
let outerWritesOfBody (env: TypeEnv) (declScope: TypeEnv) (body: TypedExpr) : (string * IRId) list =
    let acc = ResizeArray<string * IRId>()
    let rec stmtRoots (s: TypedStmt) =
        match s with
        | TStmtAssign (lhs, _) -> assignRootVar lhs |> Option.iter acc.Add
        | TStmtForIn (_, _, _, _, inner) -> inner |> List.iter stmtRoots
        | TStmtLet _ | TStmtExpr _ -> ()
    let rec go (e: TypedExpr) =
        match e.Kind with
        | TExprAssign (lhs, _) -> assignRootVar lhs |> Option.iter acc.Add
        | TExprBlock (stmts, _) -> stmts |> List.iter stmtRoots
        | TExprVar (_, vid, _) ->
            (match env.Shared.FuncOuterWrites.TryGetValue vid with
             | true, ws -> ws |> List.iter acc.Add
             | _ -> ())
        | _ -> ()
        typedExprChildren e |> List.iter go
    go body
    acc |> Seq.filter (boundIn declScope) |> Seq.distinct |> List.ofSeq

/// Every binder id introduced INSIDE a typed body: let / destructured lets,
/// `let`-expressions, for-in variables, lambda (and nested-function)
/// parameters, match-pattern variables.
let internal bindersInside (body: TypedExpr) : Set<IRId> =
    let acc = System.Collections.Generic.HashSet<IRId>()
    let pat (p: TypedPattern) = p.Bindings |> List.iter (fun (_, id, _) -> acc.Add id |> ignore)
    let rec stmt (s: TypedStmt) =
        match s with
        | TStmtLet b ->
            acc.Add b.VarId |> ignore
            b.SubBindings |> List.iter (fun (_, id, _) -> acc.Add id |> ignore)
        | TStmtForIn (_, id, _, _, inner) ->
            acc.Add id |> ignore
            inner |> List.iter stmt
        | TStmtAssign _ | TStmtExpr _ -> ()
    let rec go (e: TypedExpr) =
        match e.Kind with
        | TExprLet (_, id, _, _) -> acc.Add id |> ignore
        | TExprLambda info -> info.Params |> List.iter (fun p -> acc.Add p.VarId |> ignore)
        | TExprBlock (stmts, _) -> stmts |> List.iter stmt
        | TExprMatch (_, cases) -> cases |> List.iter (fun c -> pat c.Pattern)
        | _ -> ()
        typedExprChildren e |> List.iter go
    go body
    Set.ofSeq acc

/// The bindings declared OUTSIDE a callable that its typed body names (reads
/// or writes), plus those of every declared function it names, filtered to
/// the ones `declScope` sees under that name (see SharedTables.FuncOuterReads).
/// A name with its own entry (a declared function, or a let-bound lambda /
/// nested function, recorded by inferBlock) contributes that entry, so the
/// reads are transitive through any callee the checker has summarized.
let outerReadsOfBody (env: TypeEnv) (declScope: TypeEnv) (body: TypedExpr) : (string * IRId) list =
    let acc = ResizeArray<string * IRId>()
    let rec go (e: TypedExpr) =
        match e.Kind with
        | TExprVar (n, vid, _) ->
            (match env.Shared.FuncOuterReads.TryGetValue vid with
             | true, rs -> rs |> List.iter acc.Add
             | _ -> ())
            if not (env.Shared.DeclaredFuncIds.Contains vid) then acc.Add (n, vid)
        | _ -> ()
        typedExprChildren e |> List.iter go
    go body
    acc |> Seq.filter (boundIn declScope) |> Seq.distinct |> List.ofSeq

/// #17: a write from a PARALLEL body to a binding outside it is a data race
/// (assignTargetError refuses the direct, lexical form). The same write
/// reached through a CALL races just the same: a serial function that updates
/// a module-level or captured `let mut` keeps that channel when called
/// serially (a pinned feature), but called from an `omp`/`cuda` body it runs
/// in every cell at once. So the parallel body may not name a function whose
/// outer writes (FuncOuterWrites) reach a binding declared outside the body,
/// nor pass such a binding to a `mut` parameter (the callee writes it through
/// the parameter in every cell). "Outside" is decided by binder id: anything
/// that is neither one of the body's parameters (`paramIds`) nor bound inside
/// it -- so a parameter or local that merely SHADOWS the written name cannot
/// hide the race. Lambda-valued parameters carry no summary and are not
/// judged here.
let parallelCalleeWriteError (env: TypeEnv) (paramIds: IRId list) (body: TypedExpr) : TypeError option =
    let inside = Set.union (Set.ofList paramIds) (bindersInside body)
    let outside (_: string, vid: IRId) = not (Set.contains vid inside)
    let reason (fname: string) =
        $"the function `{fname}`, called from this parallel kernel's body, writes it, and the "
        + "body's cells run concurrently under `omp`/`cuda`, so the store is a data race. Pass the "
        + "array as a `mut` parameter of the kernel, or return the value from the function and "
        + "bind it outside (a reduction: `reduce`, or a fused `<&!>` fold)."
    // A curried call `h(a)(b)` is one application: flatten its spine so a
    // `mut` position indexes the right argument.
    let rec spine (h: TypedExpr) (args: TypedExpr list) =
        match h.Kind with
        | TExprApp (f, inner) -> spine f (inner @ args)
        | TExprVar (n, vid, _) -> Some (n, vid, args)
        | _ -> None
    let rec go (e: TypedExpr) : TypeError option =
        let own =
            match e.Kind with
            | TExprVar (fname, vid, _) ->
                (match env.Shared.FuncOuterWrites.TryGetValue vid with
                 | true, ws ->
                     ws |> List.tryFind outside
                     |> Option.map (fun (n, _) -> MutAssignRefused (n, reason fname))
                 | _ -> None)
            | TExprApp (h, args) ->
                (match spine h args with
                 | Some (fname, vid, allArgs) ->
                     (match env.Shared.MutParamPositions.TryGetValue vid with
                      | true, positions ->
                          positions |> List.tryPick (fun i ->
                              if i < allArgs.Length then
                                  assignRootVar (allArgs[i])
                                  |> Option.filter outside
                                  |> Option.map (fun (n, _) ->
                                      MutAssignRefused (n,
                                          $"it is passed to a `mut` parameter of `{fname}` from this parallel "
                                          + "kernel's body, whose cells run concurrently under `omp`/`cuda`, so "
                                          + "every cell writes the same array: a data race."))
                              else None)
                      | _ -> None)
                 | None -> None)
            | _ -> None
        match own with
        | Some err -> Some err
        | None -> typedExprChildren e |> List.tryPick go
    go body

/// TOP-LEVEL PURE DEFERRED ALIAS CLASSES, the checker's half (formalism 10.2
/// "Aliases and printing of deferred maps", 8.3 identity groups;
/// docs/plans/plan-identity-transpose-compute.md 2.1, the P1 entry point).
/// A module-level `let g2 = g` over a pure deferred map binds the SAME
/// deferred value -- no write through any member is possible (BL4005,
/// Lowering.refuseDeferredWritesAndUnorderedIfs) -- so the members are ONE
/// array for every identity question, and `method_for(g, g2)` under a comm
/// kernel is the identity group `method_for(g, g)` is. LANGUAGE CHANGE, no
/// knob.
///
/// Called by checkDecl for every module-level `let` with a plain-variable
/// pattern (never in a block or a callable body, whose aliases are forcing
/// COPIES). Registers, fail-closed:
///   * a ROOT: a plain `let` (not `mut`) whose typed value is a bare apply
///     combinator (`method_for(..) <@> k`, `object_for(k) <@> ..`) whose
///     evaluation is REPEATABLE (Effects: no assignment, display output,
///     external read or unknown callee anywhere in it -- a let-bound lambda or
///     a higher-order callee is Unknown) and writes nothing outside itself
///     (the G45 twins: outerWritesOfBody / parallelCalleeWriteError). A
///     writing map is computed at its definition (G45) and is no class root.
///   * an ALIAS: a plain `let` (not `mut`), no type ascription, whose value is
///     a bare unqualified variable naming a registered member of THIS module.
/// Anything else registers nothing and keeps its own spelled identity.
///
/// THE TRANSITIVE HALF of the root's purity (Codex diff look, finding 1): a
/// named deferred producer runs where it is READ, so lowering's G45 judgment
/// (Lowering.forceEffectfulModuleLets over Optimize.scheduleMayWriteIn, which
/// chases every outer name to its deferred value) forces a map that reads a
/// WRITING named map -- and then the alias is a writable copy. So every name
/// the root's value reads from outside itself must be proved inert first
/// (deferredRootReadsAdmissible): a class member already registered (its own
/// value passed this same check), a callable whose recorded outside reads are
/// all admissible in turn (its own effects are effectsOfBody's call summary,
/// Unknown when it has none), a scalar value (a
/// scalar `let` is evaluated at its let), or an array binding whose value
/// chases -- through bare-name aliases only -- to STORAGE or a virtual range:
/// an array literal, a `|> compute`, a declared function's call result (the
/// callee forces), `range<..>`. Anything else (a deferred map that is not a
/// registered root, a view, a tuple, a provider value, a name not found in
/// scope) keeps the root unregistered.
let private deferredRootReadsAdmissible (env: TypeEnv) (value: TypedExpr) : bool =
    let inside = bindersInside value
    let findVar (name: string) (vid: IRId) =
        match Map.tryFind name env.Variables with
        | Some vi when vi.VarId = vid -> Some vi
        | _ -> None
    let rec storedValue (fuel: int) (tv: TypedExpr) : bool =
        fuel > 0
        && (match tv.Kind with
            | TExprArrayLit _ | TExprLit _ | TExprCompute _ | TExprRange _ -> true
            | TExprApp (h, _) ->
                let rec head (e: TypedExpr) =
                    match e.Kind with
                    | TExprApp (f, _) -> head f
                    | TExprVar (_, fid, _) -> env.Shared.DeclaredFuncIds.Contains fid
                    | _ -> false
                head h
            | TExprVar (n, v, _) -> admissibleVar (fuel - 1) n v
            | _ -> false)
    // A CALLABLE is admissible when every outside binding it names (its
    // recorded SharedTables.FuncOuterReads, which already folds in the declared
    // functions it names) is: lowering's write analysis follows a callable
    // REFERENCE into its body and every named producer it reads, whether or
    // not the reference is called (Codex second look: a declared kernel or an
    // unused let-bound lambda reading a writing map). No entry means the
    // recording ran and found none -- for a declared function or a let-bound
    // lambda literal only; any other function-typed value (a call result, a
    // parameter) is unprovable. `seen` makes a recursive callable's own name
    // a closed cycle, not a refusal.
    and admissibleCallable (fuel: int) (seen: Set<IRId>) (vid: IRId) (isRecorded: bool) : bool =
        if seen.Contains vid then true
        else
            match env.Shared.FuncOuterReads.TryGetValue vid with
            | true, reads -> reads |> List.forall (fun (n, id) -> admissibleVarIn (fuel - 1) (seen.Add vid) n id)
            | _ -> isRecorded
    and admissibleVar (fuel: int) (name: string) (vid: IRId) : bool = admissibleVarIn fuel Set.empty name vid
    and admissibleVarIn (fuel: int) (seen: Set<IRId>) (name: string) (vid: IRId) : bool =
        if fuel <= 0 then false
        elif env.Shared.DeferredAliasRoots.ContainsKey vid then true
        elif env.Shared.DeclaredFuncIds.Contains vid then admissibleCallable fuel seen vid true
        else
            match findVar name vid with
            | None -> false
            | Some vi ->
                match IR.stripUnits (env.Shared.Subst.Resolve vi.Type) with
                | FuncElem _ ->
                    (match vi.TypedValue with
                     | Some { Kind = TExprLambda _ } -> admissibleCallable fuel seen vid true
                     | Some { Kind = TExprVar (n2, v2, _) } -> admissibleVarIn (fuel - 1) seen n2 v2
                     | _ -> false)
                | ArrayElem _ | IRTTuple _ | IRTLoop _ | IRTComputation _ -> (match vi.TypedValue with Some tv -> storedValue fuel tv | None -> false)
                | IRTScalar _ -> true
                | _ -> false
    let rec go (e: TypedExpr) : bool =
        let own =
            match e.Kind with
            | TExprVar (n, v, _) when not (inside.Contains v) -> admissibleVar 16 n v
            | _ -> true
        own && (typedExprChildren e |> List.forall go)
    go value

let recordDeferredAliasMember (env: TypeEnv) (isPlainLet: bool) (hasAscription: bool)
                              (surfaceVar: string option) (varId: IRId) (name: string)
                              (tValue: TypedExpr) : unit =
    if isPlainLet then
        match tValue.Kind, surfaceVar with
        | TExprVar (src, srcVid, _), Some surf when not hasAscription && src = surf && not (src.Contains ".") ->
            (match env.Shared.DeferredAliasRoots.TryGetValue srcVid with
             | true, (rootName, rootVid, qual) when qual = env.ModuleQualifier ->
                 env.Shared.DeferredAliasRoots[varId] <- (rootName, rootVid, qual)
             | _ -> ())
        | TExprApply _, _ ->
            let isPure =
                Blade.Effects.isRepeatable (effectsOfBody env None tValue)
                && (outerWritesOfBody env env tValue).IsEmpty
                && (parallelCalleeWriteError env [] tValue).IsNone
                && deferredRootReadsAdmissible env tValue
            let isArray =
                match IR.stripUnits (env.Shared.Subst.Resolve tValue.Type) with
                | ArrayElem at -> not at.IndexTypes.IsEmpty
                | _ -> false
            if isPure && isArray then
                env.Shared.DeferredAliasRoots[varId] <- (name, varId, env.ModuleQualifier)
        | _ -> ()

/// TOP-LEVEL STORED ALIAS CLASSES, the checker's half (docs/plans/plan-
/// identity-transpose-compute.md 2.1, "stored arrays with provable no-write
/// intervals come second"; formalism 8.3). A module-level `let B = A` over a
/// STORED array deep-copies (loops/081), so A and B are two arrays -- UNLESS
/// nothing in the program can ever write A, B or any value that may share
/// their storage: then both hold the same cells for their whole lifetime and
/// are ONE array for every identity question, so `method_for(A, B)` under a
/// comm kernel is the identity group `method_for(A, A)` is. LANGUAGE CHANGE,
/// no knob (identity is a language fact; the read-only alias PLAN,
/// Optimize.planAliasElision, decides separately whether B also SHARES A's
/// storage, and every lane reads each operand by position, so a packed
/// product over two equal copies is the same value).
///
/// Called by checkDecl for every module-level `let` with a plain-variable
/// pattern. Registers, fail-closed:
///   * a ROOT: a `let` / `let mut` whose typed value is STORED at its own site
///     (storedRootForm: an array literal, a `|> compute` of a computed value,
///     a call of a declared function -- the callee forces) and whose type is a
///     plain or compact stored array (storedAliasableType: what the read-only
///     alias plan can share);
///   * an ALIAS: a plain `let` (not `mut`), no type ascription, whose value is
///     a bare unqualified variable naming a registered member of THIS module,
///     when the module's never-written proof (env.Shared.StoredAliasNeverWritten,
///     TypeCheck.storedAliasWriteProof: a syntactic, module-wide, fail-closed
///     closure over the SURFACE declarations, an imported name's included,
///     computed before any is checked,
///     because identity is decided here and the write may come later in the
///     source) holds for the root, the alias's source and the alias.
/// Every candidate alias (a plain top-level `let B = A` of an array binding of
/// this module outside the deferred and structural classes) records its verdict in
/// Types.StoredAliasIdentity, which Lowering reports as `[alias-identity v1]`.
let recordStoredAliasMember (env: TypeEnv) (mutability: BindingMut) (hasAscription: bool)
                            (surfaceVar: string option) (varId: IRId) (name: string)
                            (tValue: TypedExpr) : unit =
    let qual = env.ModuleQualifier
    let isArrayTy (t: IRType) =
        match IR.stripUnits (env.Shared.Subst.Resolve t) with
        | ArrayElem at -> not at.IndexTypes.IsEmpty
        | _ -> false
    // ROOT registration (a root is its own member; only an alias maps away).
    (if mutability <> BindConst
        && storedAliasableType env tValue.Type
        && (storedRootForm env tValue).IsSome then
        env.Shared.StoredAliasRoots[varId] <- (name, varId, qual))
    match tValue.Kind, surfaceVar with
    | TExprVar (src, srcVid, _), Some surf
        when src = surf && not (src.Contains ".")
             && not (env.Shared.DeferredAliasRoots.ContainsKey srcVid)
             && isArrayTy tValue.Type ->
        let record (rootName: string) (rootVid: IRId) (verdict: Result<string list, string>) =
            Blade.Types.StoredAliasIdentity.record
                { AliasId = varId; Alias = name; Root = rootName; RootId = rootVid; Verdict = verdict }
        match env.Shared.StoredAliasRoots.TryGetValue srcVid with
        | true, (rootName, rootVid, rq) when rq = qual ->
            let verdict =
                if mutability <> BindLet then Error $"`{name}` is declared `let mut`: an assignable copy by declaration"
                elif hasAscription then Error $"`{name}` carries a type ascription (a declared type fixes its own elaboration)"
                elif not (storedAliasableType env tValue.Type) then Error "the array is not a plain or compact stored array"
                else
                    let rootInfo =
                        match Map.tryFind rootName env.Variables with
                        | Some vi when vi.VarId = rootVid -> vi.TypedValue
                        | _ -> None
                    match rootInfo |> Option.bind (storedRootForm env) with
                    | None -> Error $"`{rootName}` no longer resolves to its stored root"
                    | Some (how, isCall) ->
                        match env.Shared.StoredAliasNeverWritten.Value rootName isCall [ rootName; src; name ] with
                        | Error why -> Error why
                        | Ok why ->
                            let chain = if src = rootName then "" else $" through `{src}`"
                            Ok [ $"`{name}` = `{rootName}`{chain}: one array for the identity groups (formalism 8.3)"
                                 $"storage of `{rootName}`: {how}"
                                 why ]
            (match verdict with
             | Ok _ -> env.Shared.StoredAliasRoots[varId] <- (rootName, rootVid, qual)
             | Error _ -> ())
            record rootName rootVid verdict
        | true, _ -> ()
        // The structural rule already recorded this copy. A non-neutral
        // view has its own cells, so never put its base in StoredAliasRoots.
        | _ when env.Shared.StructuralViewBinders.ContainsKey varId -> ()
        | _ ->
            // An array binding of this module that is no stored root (a
            // deferred-form-free view, a provider value, a tuple element, a
            // scalar-typed name): the candidate keeps its own identity.
            match Map.tryFind src env.Variables with
            | Some vi when vi.VarId = srcVid ->
                let why =
                    match vi.TypedValue with
                    | Some tv when (storedRootForm env tv).IsSome ->
                        "the array is not a plain or compact stored array"
                    | Some _ ->
                        $"`{src}`'s value is not a form v1 proves stored at its own site (an array literal, a `|> compute` of a computed value, a call of a declared function, or a stored alias of one)"
                    | None -> $"`{src}` is not a module binding the checker can see"
                record src srcVid (Error why)
            | _ -> ()
    | _ -> ()

/// THE comm/anticomm witness's key for a CAPTURED ARRAY read (formalism 4,
/// the sampler; plan-identity-transpose-compute 2.5): reads are sampled by
/// semantic operand key, so the identity-transparent aliases of one array
/// (ordinary aliases and equal named views) share samples. A law true only because two names hold the
/// same cells is a law about one array. Every other binder keys by itself
/// (sampled independently, as before), and captured SCALARS are not routed
/// through here at all.
let witnessArrayKey (env: TypeEnv) : string -> IRId -> IRId =
    fun name vid ->
        // Use the first binder of this orientation, not the underlying
        // storage root. A negative or transposed view is a different sample.
        if env.Shared.StructuralViewBinders.ContainsKey vid && not env.InCallableBody then
            let rec representative = function
                | AIDAlias (parent, _) -> representative parent
                | AIDVariable n when n <> name ->
                    Map.tryFind n env.Variables |> Option.map _.VarId |> Option.defaultValue vid
                | _ -> vid
            // Dense ascription separates the loop operands for layout only.
            // It must not invalidate a law about captured values.
            representative (loopOperandIdentity { env with DenseAscription = false } name vid)
        else
            match aliasRootOf env name vid with
            | Some (_, rootVid) -> rootVid
            | None -> vid

/// Rejection message shared by the two orientations of the same unimplemented
/// shape: a `zip(...)` sitting beside other arrays in ONE operand pack
/// (`object_for(k) <@> (A, zip(B, C))`, `method_for(A, zip(B, C)) <@> k`).
/// A zip should contribute ONE axis and deliver k values to the kernel; the
/// object_for path instead flattened it into the pack (a silent extra outer
/// axis) and the method_for path carried it to codegen unmaterialized.
/// Single-operand zip application is the supported co-iteration form.
let zipInMultiArrayPackMsg =
    "zip cannot appear as one operand of a multi-array loop; co-iterating a zip inside an outer loop is not yet supported -- hoist the zip to its own <@>, or pass the zipped arrays as separate operands"

/// A variable is a provider-module alias when it is bound opaque to a
/// registered provider's module name (`import netcdf as nc` binds
/// nc : IRTNamed "netcdf"). Returns the registry name for dispatch.
let providerAliasName (env: TypeEnv) (alias: string) : string option =
    match lookupVar alias env with
    | Some vi ->
        (match env.Shared.Subst.Resolve(vi.Type) with
         | IRTNamed pn when (Blade.ProviderRegistry.tryFind pn).IsSome -> Some pn
         | _ -> None)
    | None -> None

/// Stamp a source expression's span onto a node built by calling a former
/// builder (inferObjectFor / inferMethodFor) DIRECTLY -- those bypass
/// inferExpr, so they miss its span back-fill and would return noSpan.
/// Consumers that need a location: the stage-3/4 BL4010 pin suggestion (which
/// otherwise has nothing to anchor on) and the editor's call-site walk.
/// Existing spans are never overwritten.
let stampSynthSpan (src: Expr) (te: TypedExpr) : TypedExpr =
    if te.Span.StartLine = 0 && src.Span.StartLine > 0 then { te with Span = src.Span } else te

/// May an elementwise kernel INHERIT the compact storage class of the array it
/// maps over? Each compact class stores one triangle and reconstructs the
/// other through a mirror involution applied to the VALUE, so a map keeps
/// the class exactly when it COMMUTES with that involution:
///
///   SymSymmetric      mirror = identity      -> any map preserves it
///   SymAntisymmetric  mirror = negation      -> needs a sign-ODD kernel
///   SymHermitian      mirror = conjugation   -> needs a conj-commuting kernel
///
/// The only UNARY seam asking this (the parity engine handles binary
/// pair-swap deduction elsewhere); `deduceOutputType`'s rank-0 elementwise
/// arm and the `<$>` functor arm copy the input's Symmetry through for ANY
/// kernel otherwise, which for an antisymmetric input is a silent
/// miscompile: the result stores a strict upper triangle and every mirrored
/// read applies NegateOnSwap, so `C <@> (v * v)` reads out(1,0) as -out(0,1)
/// when the truth is +out(0,1).
///
/// No third answer ("demote to symmetric/dense"): ITERATION is fixed by the
/// INPUT record, so an antisymmetric input drives the STRICT simplex and
/// writes C(n,r) cells -- neither the diagonal a symmetric map would need
/// nor the full square a dense one would is a shape that nest can fill.
/// Refusing is the only sound answer; an unprovable kernel is an error with
/// a decompact-first fix, not a downgrade.
///
/// `argPos` is the kernel parameter receiving the compact array's cells;
/// `signParities`/`conjCommutes` are its per-parameter summaries. `wreathLevels`
/// is the class's level list when cls = SymWreath: a wreath's mirror is the
/// PRODUCT of its per-level characters, so the answer depends on levels, not
/// the class name alone -- the one place in this file where that is true.
let compactClassInheritError
        (cls: SymmetryClass)
        (wreathLevels: (int * bool) list)
        (argPos: int)
        (paramName: string)
        (signParities: Blade.Deduce.SignParity list)
        (conjCommutes: bool list) : TypeError option =
    match StructuralTransform.inheritedMirror cls wreathLevels with
    | StructuralTransform.Preserve -> None
    | StructuralTransform.Negate ->
        (match List.tryItem argPos signParities with
         | Some Blade.Deduce.SOdd -> None
         | Some Blade.Deduce.SEven ->
             Some (AntisymMapNotOdd (paramName, "provably sign-EVEN (f(-x) = f(x))"))
         | _ -> Some (AntisymMapNotOdd (paramName, "of UNKNOWN sign parity")))
    | StructuralTransform.Conjugate ->
        (match List.tryItem argPos conjCommutes with
         | Some true -> None
         | _ -> Some (HermitianMapNotReal paramName))

/// The QUANTITY nominal a surface type annotation names, when it names one:
/// a bare quantity (`levels`) or a tagged base (`Float<speed>`,
/// `Int64<levels>`, `String<title>`, ...). Structural units (Nominal = None)
/// and non-unit names answer None.
let internal surfaceTypeQuantity (env: TypeEnv) (ty: TypeExpr) : string option =
    let quantityOf name =
        match Map.tryFind name env.Units with
        | Some (s: UnitSig) -> s.Nominal
        | None -> None
    match ty with
    | TyNamed (q, []) -> quantityOf q
    | TyNamed (_, [TyNamed (q, [])]) -> quantityOf q
    | _ -> None

/// The QUANTITY nominal a call ARGUMENT carries, judged at surface level:
/// an ascription (`20 : levels`, `v : Float<speed>`) or a variable whose
/// (resolved) type already carries the nominal. Compound expressions and
/// call results are NOT probed -- they route positionally unless ascribed.
let internal argQuantityTag (env: TypeEnv) (a: Expr) : string option =
    match a.Kind with
    | ExprKind.ExprTyped (_, ty) -> surfaceTypeQuantity env ty
    | ExprKind.ExprVar n ->
        (match lookupVar n env with
         | Some vi ->
             (match IR.getUnits (env.Shared.Subst.Resolve vi.Type) with
              | Some u -> u.Nominal
              | None -> None)
         | None -> None)
    | _ -> None

/// Well-formedness check for unit annotations in TYPE position -- the
/// annotation twin of registerUnit's rules, raising the SAME two codes:
///   BL3011: a quantity name inside a COMPOUND unit expression
///     (`Float<speed/second>`, `Float<speed^2>`). The nominal layer is
///     exactly one level deep, so only a LONE quantity name
///     (`Float<speed>`) may appear in a type argument.
///   BL3015: a name that resolves to no unit at all (`Float<meter/secnd>`).
///     Only a numeric LITERAL may appear in a unit expression undeclared;
///     an identifier must already name something. Without this the
///     annotation degrades to the BARE type, so the value silently carries
///     no unit and every later check on it passes.
/// Both are checked only where the parser already committed to unit syntax
/// (`TyUnitExpr` -- see isUnitExprArg: a lone name and `name^INT` are NOT
/// claimed, since they collide with `Float<speed>` and `T^2`). Descends
/// aggregate component positions the way boundedAggregateError does.
/// Lowering itself stays TOTAL (it degrades to the bare base type), so the
/// annotation CONSUMERS -- ascriptions, let annotations, function signatures
/// -- call this to surface the error.
/// Scalar bases whose type argument is a UNIT (or index-tag) slot -- mirrors
/// the dispatch in lowerTypeExpr. These constructors take no GENERIC
/// parameter, which is what makes the slot checkable: the only things that
/// can inhabit it are a unit, a quantity, an index-type or enum tag
/// (`Nat<LatIdx>`), and the tag wildcard `_`. A name that is none of those is
/// a misspelling, so here -- and ONLY here -- `name` and `name^INT` can be
/// rejected without colliding with `Float<speed>` and `T^2`.
/// (`Char`/`Void` take no argument at all, so they are absent.)
let internal unitSlotBases =
    Set.ofList
        [ "Int32"; "Int64"; "Float64"; "Float32"
          "Complex64"; "Complex128"; "Bool"; "Nat"; "Nat32"; "Nat64"; "String" ]

/// The refusal text for `Row^k` where `Row` is already an array type.
let internal caretOnArrayAliasMessage (name: string) (k: int) : string =
    $"`{name}^{k}`: `{name}` is already an array type, and a caret does not build arrays of arrays -- spell the shape you mean with `Array<Elem like I, ...>` (or `Elem^r` over the element type, with the combined rank)"

let rec internal unitAnnoError (env: TypeEnv) (ty: TypeExpr) : TypeError option =
    let quantityIn name =
        match Map.tryFind name env.Units with
        | Some (s: UnitSig) -> s.Nominal
        | None -> None
    let rec inUnitExpr (ue: UnitExpr) : TypeError option =
        match ue with
        | UnitNamed n ->
            match Map.tryFind n env.Units with
            | Some (s: UnitSig) ->
                s.Nominal |> Option.map (fun q -> QuantityTerminal (q, unitAnnoContext))
            | None when unitScaleConstants.ContainsKey n -> None
            | None ->
                Some (UnknownUnitName (n, unitAnnoContext, unitSpellingCandidates env.Units n))
        | UnitMul (a, b) | UnitDiv (a, b) ->
            inUnitExpr a |> Option.orElseWith (fun () -> inUnitExpr b)
        | UnitPow (a, _) -> inUnitExpr a
        // A magnitude names nothing, so neither rule can fire on it.
        | UnitOne | UnitScaleLit _ -> None
    match ty with
    | TyUnitExpr ue -> inUnitExpr ue
    // A caret on a DECLARED type (TypeLower.isDeclaredCaretHead) builds that
    // type's array. Two spellings have no such array, and lowering (which has
    // no error channel) stands down on both, so they are refused here, where
    // every annotation consumer looks: a head that is ITSELF an array type
    // (the caret does not nest arrays), and a non-literal rank (a variable
    // rank belongs to a type variable, as for `Float64^r`).
    | TyVar (name, Some k) when k >= 1 && isDeclaredArrayAlias env name ->
        Some (CaretHeadSpelling (caretOnArrayAliasMessage name k))
    | TyAbstractArray (TyVar (name, _), rankE, _) when isDeclaredCaretHead env name ->
        (match rankE.Kind with
         | ExprKind.ExprLit (LitInt k) when k >= 1L && isDeclaredArrayAlias env name ->
             Some (CaretHeadSpelling (caretOnArrayAliasMessage name (int k)))
         | ExprKind.ExprLit (LitInt _) -> None
         | _ ->
             Some (CaretHeadSpelling
                     $"`{name}^...` needs an integer literal rank: `{name}` names a declared type, so the caret builds an array of it (`{name}^1` is a rank-1 array of {name}); a variable rank belongs to a type variable -- write `T^r` for any element"))
    | TyVar (name, Some _) ->
        // `Float<speed^2>` parses as a rank-marked type var; a quantity name
        // there is the power spelling of the same terminality violation.
        // BL3015 is NOT raised from this arm -- reached from an arbitrary
        // position, an unresolvable name here is the `T^2` type-variable
        // spelling. It is raised from the unitSlotBases arm below, which
        // knows the slot cannot hold a type variable.
        quantityIn name |> Option.map (fun q -> QuantityTerminal (q, unitAnnoContext))
    | TyNamed (ctor, args) when unitSlotBases.Contains ctor ->
        args |> List.tryPick (fun arg ->
            match arg with
            | (TyNamed (argName, []) | TyVar (argName, Some _))
                    when not (Map.containsKey argName env.Units)
                         && (lookupTypeDef argName env).IsNone ->
                // `Float<secnd>`, `Float<secnd^2>`, `Int32<secnd>`: the name
                // resolves to no unit, quantity, index type, or enum, and the
                // slot admits nothing else. Any typedef at all suppresses
                // this -- the conservative direction. `Nat<_>` parses as
                // TyWildcard and never matches here.
                Some (UnknownUnitName
                        (argName, unitAnnoContext, unitSpellingCandidates env.Units argName))
            | _ -> unitAnnoError env arg)
    // CARET-FREE `T<u>` (owner ruling, 2026-08-09): `T<u>` IS `T<u>^0`, so a
    // misspelled unit under it must be the same BL3015 the caret arm below
    // raises -- otherwise the equivalence holds for programs that type and
    // breaks for programs that do not, which is the harder half to notice.
    // Same head test as that arm, routed through the same `unitSlotBases`
    // logic, so all three spellings (`Float<secnd>`, `T<secnd>`, `T<secnd>^0`)
    // answer identically.
    | TyNamed (ctor, (_ :: _ as args))
            when not (isConcreteTypeBaseName ctor)
                 && (lookupTypeDef ctor env).IsNone ->
        unitAnnoError env (TyNamed ("Float64", args))
    | TyNamed (_, args) -> args |> List.tryPick (unitAnnoError env)
    // `T<u>^k` (array-expression plan bug #8): under a caret the head is a
    // type VARIABLE, so its argument slot admits nothing but a unit -- the
    // same situation as a `unitSlotBases` base, with the variable standing in
    // for it. Routed through that arm verbatim (substituting a base name that
    // owns a unit slot) so the two spellings cannot drift: an unresolvable
    // name is BL3015 here just as in `Float<secnd>`. A concrete head keeps
    // its ordinary reading and recurses normally.
    | TyAbstractArray ((TyNamed (ctor, (_ :: _ as args))), _, _)
            when not (isConcreteTypeBaseName ctor)
                 && (lookupTypeDef ctor env).IsNone ->
        unitAnnoError env (TyNamed ("Float64", args))
    | TyAbstractArray (elem, _, _) -> unitAnnoError env elem
    | TyBounded (b, _, _) -> unitAnnoError env b
    | TyArray (elem, _) -> unitAnnoError env elem
    | TyDist (_, elem, _) -> unitAnnoError env elem
    | TyTuple ts -> ts |> List.tryPick (unitAnnoError env)
    | TyFunc (args, ret) ->
        (args |> List.tryPick (unitAnnoError env))
        |> Option.orElseWith (fun () -> unitAnnoError env ret)
    | TyConstrained (inner, _) -> unitAnnoError env inner
    | TyPoly inner -> unitAnnoError env inner
    | _ -> None

/// Only the caret-on-a-declared-type refusals of `unitAnnoError`, for the
/// annotation sites that do not run the unit checks (lambda parameters).
let rec internal caretHeadError (env: TypeEnv) (ty: TypeExpr) : TypeError option =
    match ty with
    | TyVar _ | TyAbstractArray (TyVar _, _, _) ->
        (match unitAnnoError env ty with
         | Some (CaretHeadSpelling _ as e) -> Some e
         | _ -> None)
    | TyAbstractArray (e, _, _) | TyBounded (e, _, _) | TyArray (e, _) | TyDist (_, e, _)
    | TyConstrained (e, _) | TyPoly e -> caretHeadError env e
    | TyTuple ts -> ts |> List.tryPick (caretHeadError env)
    | TyFunc (args, ret) ->
        (args |> List.tryPick (caretHeadError env))
        |> Option.orElseWith (fun () -> caretHeadError env ret)
    | TyNamed (_, args) -> args |> List.tryPick (caretHeadError env)
    | _ -> None

/// DEFAULT PARAMETER FILL (surface call-site desugar). A call omitting
/// trailing DEFAULTED parameters rewrites into an ordinary full-arity call
/// BEFORE any typing happens, so codegen and the interpreter only ever see
/// plain calls and lets -- absence resolves statically, nothing option-like
/// exists at runtime.
///
///   f(a0, a1)  with  f(x, y, s: T = d)   ==>   f(a0, a1, (d : T))
///
/// A fill is ascribed with the parameter's declared annotation, which makes
/// a defaulted QUANTITY slot an INTRODUCTION position: the ascription mints
/// the slot's nominal onto the default (with the dims check ascription
/// carries), so no BL3010 fires for the API author's own default while
/// caller-supplied bare arguments are still rejected.
///
/// When a fill references required params (the `auto_levels(z)` pattern),
/// the call wraps in a block that binds each REFERENCED supplied argument
/// exactly once -- first to a fresh temp (so every argument expression still
/// evaluates in CALLER scope; a later arg may use a name that collides with
/// an earlier param), then to the parameter's own name, which is the name
/// the default expression references:
///
///   { let __dflt7_0 = a0; let z = __dflt7_0; f(z, (auto_levels(z) : T)) }
///
/// Defaults evaluate at call entry, left-to-right, seeing the caller's
/// evaluated required-argument values.
///
/// FACTORY BY-NOMINAL ROUTING. When the callee's defaulted trailing group
/// contains QUANTITY-typed slots (Nominal = Some, distinct per slot --
/// BL3013), a trailing argument carrying a quantity nominal (an ascription
/// `20 : levels` / `v : Float<speed>`, or a variable whose type already
/// carries the nominal) routes TO THAT SLOT regardless of its position among
/// the trailing args. Untagged trailing args keep positional fill and must
/// PRECEDE every tagged one (an untagged straggler after a tag is ambiguous
/// -- BL3014); a tag matching no slot and a slot supplied twice are BL3014
/// too. A callee with no quantity slots keeps pure positional semantics --
/// quantity-typed VALUES may legitimately flow into structural slots.
///
/// Returns None when this call needs no rewriting (unknown callee, no
/// defaults, full-arity in declared order, fewer than required args, or a
/// `_` placeholder -- partial application owns those); Some (Error e) when
/// routing itself is invalid.
/// The binding identity of every free name a parameter-default list reads in
/// the scope it is DECLARED in: free name -> VarId. Recorded next to
/// `FuncDefaults` (SharedTables.FuncDefaultCaptures) so `tryFillDefaultArgs` can
/// refuse a splice whose call site binds one of those names differently.
/// The callable's own parameters are excluded -- a default may read the
/// REQUIRED ones, and those are bound by the splice itself -- and a name with
/// no binding here (an intrinsic, a function registered outside `Variables`)
/// records nothing, so it is never checked.
let internal defaultCaptureIdentities (env: TypeEnv) (parms: (string * Expr option) list) : Map<string, IRId> =
    let own = parms |> List.map fst |> Set.ofList
    parms
    |> List.choose snd
    |> List.map (collectFreeVars own)
    |> List.fold Set.union Set.empty
    |> Set.toList
    |> List.choose (fun n ->
        match Map.tryFind n env.Variables with
        | Some vi -> Some (n, vi.VarId)
        | None -> None)
    |> Map.ofList

let internal tryFillDefaultArgs (env: TypeEnv) (callSpan: Span) (func: Expr) (args: Expr list) : TypeResult<Expr> option =
    let calleeName =
        match func.Kind with
        | ExprKind.ExprVar n -> n
        | ExprKind.ExprField ({ Kind = ExprKind.ExprVar alias }, fname) -> alias + "." + fname
        | _ -> "lambda"
    // (lookup key, param infos). FuncDefaultCaptures is consulted under the
    // same key, so the two tables cannot disagree about which declaration a
    // call resolved to.
    // Keyed by the binding the head RESOLVES to (defaultsKeyOfName), so the
    // defaults consulted are those of the callable this call actually names.
    let byName (name: string) =
        match defaultsKeyOfName env name with
        | Some key ->
            (match env.Shared.FuncDefaults.TryGetValue key with
             | true, ps -> Some (Some key, ps)
             | _ -> None)
        | None -> None
    let paramInfos =
        match func.Kind with
        | ExprKind.ExprVar name -> byName name
        // Module-QUALIFIED callee (`a.f(...)`): the import binds `alias.name`
        // to the declaration's own id, so it resolves to that module's `f`
        // even when another imported module also declares one. The bare
        // field name stays as the fallback for callees with no module export
        // behind them (a provider alias, a let-bound lambda).
        | ExprKind.ExprField ({ Kind = ExprKind.ExprVar alias }, fname) ->
            byName (alias + "." + fname) |> Option.orElseWith (fun () -> byName fname)
        // Immediately-applied lambda literal: its params are right here.
        | ExprKind.ExprLambda (parms, _, _) when parms |> List.exists (_.Default.IsSome) ->
            Some (None, parms |> List.map (fun p -> (p.Name, p.Type, p.Default)))
        | _ -> None
    match paramInfos with
    | None -> None
    | Some (defaultsKey, ps) ->
        let total = ps.Length
        let required = ps |> List.takeWhile (fun (_, _, d) -> Option.isNone d) |> List.length
        let k = args.Length
        let hasWildcard =
            args |> List.exists _.Kind.IsExprWildcard
        if hasWildcard || k < required then None
        else
        let trailingSlots = ps |> List.skip required   // all defaulted (trailing rule)
        let slotQs =
            trailingSlots |> List.map (fun (_, tyOpt, _) -> tyOpt |> Option.bind (surfaceTypeQuantity env))
        let trailingArgs = if k > required then args |> List.skip required else []
        let argTags =
            // Tags engage only when the callee HAS quantity slots (see doc).
            if slotQs |> List.exists Option.isSome
            then trailingArgs |> List.map (argQuantityTag env)
            else trailingArgs |> List.map (fun _ -> None)
        let anyTagged = argTags |> List.exists Option.isSome
        // TAGS THAT ONLY CONFIRM THE POSITIONAL READING ARE A NO-OP, and saying
        // so is what makes THIS FUNCTION IDEMPOTENT. A partial call is rewritten
        // to full arity and re-inferred, which lands back here -- and the
        // rewrite appends the missing defaults UNTAGGED, because a slot with no
        // quantity (`n_segments: Float64 = 10.0`) has no tag to carry. On the
        // second pass those appended arguments read as untagged stragglers
        // after the user's tagged one and the straggler check below refused a
        // call it had itself just built: `lswosa((s, t), freqs, (0.0 : time))`
        // -- three arguments -- was reported as "argument 4 has no quantity tag"
        // (examples/lswosa.blade could not be called at all).
        //
        // The test is exact rather than a re-entry flag: routing has nothing to
        // do when every TAGGED trailing argument already sits in the slot
        // carrying its quantity and the call is complete. Reordering calls
        // (`plot(1.0, 3.0: cmap, 2.0: levels)`, functions/049) disagree with
        // their positions and still route; the genuine ambiguity
        // (`plot(1.0, 3.0: cmap, 2.0)`, functions/053) still refuses. Full
        // arity is required because a SHORT call still needs this function to
        // fill its defaults.
        let tagsConfirmPositions =
            argTags
            |> List.indexed
            |> List.forall (fun (j, t) ->
                match t with
                | Some q -> j < slotQs.Length && slotQs[j] = Some q
                | None -> true)
        if k >= total && (not anyTagged || tagsConfirmPositions) then None
        else
        // Per trailing slot, in DECLARED order: Some suppliedArg | None (use default).
        let assembled : TypeResult<Expr option list> =
            if not anyTagged then
                Ok [ for j in 0 .. trailingSlots.Length - 1 ->
                        if j < trailingArgs.Length then Some (List.item j trailingArgs) else None ]
            else
                let firstTag = argTags |> List.findIndex Option.isSome
                let straggler =
                    argTags
                    |> List.mapi (fun i t -> (i, t))
                    |> List.tryPick (fun (i, t) -> if i > firstTag && t.IsNone then Some i else None)
                match straggler with
                | Some i -> Error (FactoryAmbiguousMix (calleeName, required + i + 1))
                | None ->
                    let nPos = firstTag   // untagged prefix fills leading trailing slots positionally
                    if nPos > trailingSlots.Length then
                        Error (ArityMismatch (total, k))
                    else
                    let assignments = System.Collections.Generic.Dictionary<int, Expr>()
                    for j in 0 .. nPos - 1 do assignments[j] <- List.item j trailingArgs
                    let mutable err = None
                    trailingArgs
                    |> List.skip nPos
                    |> List.iteri (fun i a ->
                        if err.IsNone then
                            let tag = (List.item (nPos + i) argTags).Value
                            match slotQs |> List.tryFindIndex (fun q -> q = Some tag) with
                            | None ->
                                err <- Some (FactoryUnknownTag (calleeName, tag, slotQs |> List.choose id))
                            | Some j ->
                                if assignments.ContainsKey j then
                                    let (slotName, _, _) = List.item j trailingSlots
                                    err <- Some (FactoryDupFill (calleeName, tag, slotName))
                                else
                                    assignments[j] <- a)
                    match err with
                    | Some e -> Error e
                    | None ->
                        Ok [ for j in 0 .. trailingSlots.Length - 1 ->
                                match assignments.TryGetValue j with
                                | true, a -> Some a
                                | _ -> None ]
        match assembled with
        | Error e -> Some (Error e)
        | Ok slotAssign ->
        // Nothing to do (every slot supplied, already in declared order):
        // return None so the re-entry after a rewrite terminates.
        let isIdentity =
            slotAssign.Length = trailingArgs.Length
            && List.forall2
                (fun s a -> match s with Some x -> System.Object.ReferenceEquals(x, a) | None -> false)
                slotAssign trailingArgs
        if isIdentity then None
        else
        let mkFill (slot: string * TypeExpr option * Expr option) =
            let (_, tyOpt, dfltOpt) = slot
            let d = Option.get dfltOpt   // every trailing slot has a default (trailing rule)
            match tyOpt with
            | Some ty -> { d with Kind = ExprKind.ExprTyped (d, ty) }
            | None -> d
        let slotExprsAndFills =
            List.zip trailingSlots slotAssign
            |> List.map (fun (slot, assigned) ->
                match assigned with
                | Some a -> (a, false)
                | None -> (mkFill slot, true))
        let finalTrailing = slotExprsAndFills |> List.map fst
        let fills = slotExprsAndFills |> List.filter snd |> List.map fst
        let requiredArgs = args |> List.truncate required
        let requiredNames = ps |> List.truncate required |> List.map (fun (n, _, _) -> n)
        // DECLARATION-SITE MEANING. A filled default is re-inferred HERE, so
        // a free name it reads resolves in the caller's scope. That is only
        // the declaration's meaning when the caller binds that name to the
        // SAME thing; a caller parameter or local of the same spelling
        // (`function g(k) = f()` against `function f(x = k)`) is a different
        // binding, and the splice used to read it silently. Identities were
        // recorded when the callable was declared (FuncDefaultCaptures);
        // required-parameter references are the splice's own business and
        // are excluded, exactly as the recording excluded them.
        let shadowed =
            match defaultsKey |> Option.map env.Shared.FuncDefaultCaptures.TryGetValue with
            | Some (true, captures) when not (Map.isEmpty captures) ->
                List.zip trailingSlots slotAssign
                |> List.tryPick (fun ((slotName, _, dflt), assigned) ->
                    match assigned, dflt with
                    | None, Some d ->
                        collectFreeVars (Set.ofList requiredNames) d
                        |> Set.toList
                        |> List.tryPick (fun n ->
                            match Map.tryFind n captures, Map.tryFind n env.Variables with
                            | Some declId, Some vi when vi.VarId <> declId -> Some (slotName, n)
                            | _ -> None)
                    | _ -> None)
            | _ -> None
        match shadowed with
        | Some (slotName, n) -> Some (Error (DefaultParamShadowed (calleeName, slotName, n)))
        | None ->
        // Only fills can reference params, and only REQUIRED ones (scope rule).
        let referencedNames =
            let free =
                fills
                |> List.map (collectFreeVars Set.empty)
                |> List.fold Set.union Set.empty
            requiredNames |> List.filter (fun n -> Set.contains n free) |> Set.ofList
        if Set.isEmpty referencedNames then
            Some (Ok (mkExpr callSpan (ExprKind.ExprApp (func, requiredArgs @ finalTrailing))))
        else
            let uid = env.Shared.Builder.FreshId()
            let refIdx =
                requiredNames
                |> List.mapi (fun i n -> (i, n))
                |> List.filter (fun (_, n) -> Set.contains n referencedNames)
            let mkLet name annot (value: Expr) =
                StmtLet { Mutability = BindLet
                          Pattern = { Kind = PatVar name; Span = value.Span }
                          Type = annot
                          Value = value }
            let tempName i = $"__dflt{uid}_{i}"
            let tempStmts =
                refIdx |> List.map (fun (i, _) ->
                    let arg = List.item i requiredArgs
                    let (_, declared, _) = List.item i ps
                    // A supplied literal already meets its required parameter
                    // before a dependent default reads it. Preserve that
                    // contextual width in the once-evaluated temporary; an
                    // open generic slot or a fixed value supplies no new cast.
                    let annot =
                        match surfaceLiteralClass arg, declared with
                        | Some cls, Some ty ->
                            match IR.stripUnits (env.Shared.Subst.Resolve (lowerTypeExpr env ty)) with
                            | IRTScalar et when litClassOf et = cls -> Some ty
                            | _ -> None
                        | _ -> None
                    mkLet (tempName i) annot arg)
            let aliasStmts =
                refIdx |> List.map (fun (i, n) ->
                    mkLet n None (mkExpr (List.item i requiredArgs).Span (ExprKind.ExprVar (tempName i))))
            let callRequired =
                requiredArgs |> List.mapi (fun i a ->
                    if refIdx |> List.exists (fun (j, _) -> j = i)
                    then mkExpr a.Span (ExprKind.ExprVar (List.item i requiredNames))
                    else a)
            let call = mkExpr callSpan (ExprKind.ExprApp (func, callRequired @ finalTrailing))
            Some (Ok (mkExpr callSpan (ExprKind.ExprBlock (tempStmts @ aliasStmts, Some call))))

/// CHAINED FACTORY SUGAR: `f(x, y)(a : q1)(b : q2)` flattens into the single
/// call `f(x, y, a : q1, b : q2)` BEFORE dispatch, when the base callee is a
/// defaults-carrying function (env.Shared.FuncDefaults) and EVERY argument of every
/// trailing application is quantity-tagged. Comma groups and chains are
/// equivalent (`f(x)(a : q1, b : q2)` too). Genuine arrow over-application
/// never matches -- a curried function carries no defaults entry, or its
/// trailing args are not quantity-tagged -- so the existing curry/eta paths
/// keep those shapes exactly.
let internal tryFlattenFactoryChain (env: TypeEnv) (func: Expr) (args: Expr list) : (Expr * Expr list) option =
    match func.Kind with
    | ExprKind.ExprApp _ ->
        let rec collect (f: Expr) (groups: Expr list list) =
            match f.Kind with
            | ExprKind.ExprApp (inner, innerArgs) -> collect inner (innerArgs :: groups)
            | _ -> (f, groups)
        let baseFn, groups = collect func [args]
        let hasDefaults (name: string) =
            match defaultsKeyOfName env name with
            | Some key -> env.Shared.FuncDefaults.ContainsKey key
            | None -> false
        let isDefaultsCallee =
            match baseFn.Kind with
            | ExprKind.ExprVar name -> hasDefaults name
            // Module-qualified base (`plot.contourf(...)(...)`): the
            // `alias.name` binding a qualified import makes, else the bare
            // name (see tryFillDefaultArgs).
            | ExprKind.ExprField ({ Kind = ExprKind.ExprVar alias }, fname) ->
                hasDefaults (alias + "." + fname) || hasDefaults fname
            | _ -> false
        if not isDefaultsCallee then None
        else
            let trailingGroups = List.tail groups
            let allTagged =
                trailingGroups
                |> List.forall (fun g ->
                    not (List.isEmpty g)
                    && g |> List.forall (fun a -> (argQuantityTag env a).IsSome))
            if List.isEmpty trailingGroups || not allTagged then None
            else Some (baseFn, List.concat groups)
    | _ -> None

/// The variable an assignment target bottoms out in, walking through element
/// and field access: `a(i).f = v` roots at `a`.
let rec internal assignRootName (t: TypedExpr) : string option =
    match t.Kind with
    | TExprVar (name, _, _) -> Some name
    | TExprIndex (b, _, _) -> assignRootName b
    | TExprField (b, _, _) -> assignRootName b
    // g[0](i) = v: a store through a tuple projection writes the tuple's
    // member (it used to have no root, so no rule judged it at all).
    | TExprTupleIndex (b, _) -> assignRootName b
    | _ -> None

/// Whether an assignment target may be written, shared by the two sites that
/// check assignments (expression position and block-statement position) so
/// they cannot drift. `None` = the store is allowed.
///
/// Both rules close paths that used to be SILENT -- they typechecked, lowered,
/// and then mutated nothing:
///
///  1. Rebinding a whole array (`a = <array expr>`) names a NEW array; it does
///     not write into `a`'s storage. For a `mut` array PARAMETER that is a
///     silent wrong answer: the C++ ABI passes the `Array<>` wrapper by value
///     (its data pointer aliases the caller, which is what makes ELEMENT
///     writes land), so a rebind is invisible to the caller -- the emitted
///     body was literally `void bump(Array<double,1> a) { }`. `a(i) = v` is
///     the supported form and is untouched (formalism 2.7; corpus
///     functions/019).
///
///     Restricted to PARAMETERS on purpose. Rebinding a `let mut` BINDING
///     whole is a real, deliberately-tested feature with rebind semantics --
///     the name is repointed at the new array and existing aliases and views
///     keep reading the old buffer (memfree/015, 016 pin exactly that). Both
///     forms bind `MutPassable`, so the parameter set on the env is what
///     separates them.
///  2. A write THROUGH an index or field needs the same permission as a bare
///     store. The old check matched only a bare `TExprVar`, with an explicit
///     "array element assignment etc. -- allowed" fall-through, so writing
///     into a non-`mut` parameter (which binds ReadOnly) or a `let static`
///     array was accepted and then dropped.
///
/// COMPILER-minted targets are exempt from BOTH rules (IRBuilder.IsCompilerName:
/// a `__` name the author wrote is not one, G409): they are synthesized buffers, and one of them (the leading-axis fold's row
/// accumulator) assigns a whole array on purpose. Neither rule is about
/// generated code -- same `__` gate the BL4003 buffer checks use.
let internal assignTargetError (env: TypeEnv) (tL: TypedExpr) : TypeError option =
    match assignRootName tL with
    | Some name when not (env.Shared.Builder.IsCompilerName name) ->
        let isWholeArrayRebind =
            match tL.Kind with
            | TExprVar (_, vid, _) -> Set.contains vid env.MutArrayParams
            | _ -> false
        if isWholeArrayRebind then
            Some (MutAssignRefused (name,
                    "assigning a whole array rebinds the name, it does not write the array's storage, "
                    + "so a `mut` parameter's caller would see nothing change. Write the elements "
                    + "(`a(i) = ...`), or return the new array and rebind at the call site."))
        else
            // 3. A write from INSIDE a PARALLEL kernel body (`where omp(...)`
            //    / `cuda`, or anything nested in one) to a binding that lives
            //    OUTSIDE it (a captured `let mut`, a module global): the cells
            //    run concurrently, so the store is a data race (the emitted
            //    loop was `#pragma omp parallel for simd` around `g[0] = g[0]
            //    + ...`). Only the body's own bindings and its `mut`
            //    PARAMETERS may be written there. Matched by VarId, so a
            //    body-local binding that SHADOWS an outer name is its own.
            //    A SERIAL body keeps its write channel: named functions that
            //    update a module-level `let mut` are a pinned feature
            //    (memfree/004, 015, 016; functions/135, 139 pin the CSE
            //    barrier it needs).
            let capturedWrite =
                env.InParallelBody
                && env.InCallableBody
                && (match lookupVar name env, Map.tryFind name env.OuterScope with
                    | Some cur, Some outer -> cur.VarId = outer.VarId
                    | _ -> false)
            if capturedWrite then
                Some (MutAssignRefused (name,
                        "it is bound outside this parallel kernel's body, whose cells run "
                        + "concurrently under `omp`/`cuda`, so the store is a data race. Pass the "
                        + "array as a `mut` parameter (`a: mut Array<...>`), or return the value "
                        + "and bind it outside (a reduction: `reduce`, or a fused `<&!>` fold)."))
            else
            // 4. WHO MAY WRITE A PLAIN `let` (deep review D9, the user's ruling
            //    of 2026-11-14; formalism 2.7). A plain `let` is reassignable
            //    in its OWN callable, ordinary nested blocks included (a block
            //    enters no scope). A NESTED function, lambda or kernel -- and a
            //    top-level function over a module binding -- writes a binding it
            //    CAPTURES only when that binding was declared `let mut`: the
            //    declaration then says the state is shared. Whole stores and
            //    stores through an index, field or projection alike.
            //    Captured = bound outside this callable: `OuterScope` is the
            //    snapshot taken at its boundary, read by BINDER ID (a body-
            //    local binding shadowing the outer name is its own, and a
            //    local that shadows the name later hides nothing). `__`
            //    targets never reach here.
            //    THIS IS THE DIRECT HALF: the target's root IS the captured
            //    binding. A store that reaches one through a local view, an
            //    alias, a tuple member, a rebinding or a `mut` argument is the
            //    storage-provenance walk's (Lowering.refuseDeferredWritesAnd-
            //    UnorderedIfs: the same rule, judged where every such path is
            //    already followed, fail closed). Tracing views here was tried
            //    and leaked member after member (two Codex reviews).
            //    A DEFERRED map is not this rule's: it has no storage to write
            //    under either spelling, and lowering refuses the write with
            //    that reason (formalism 10.2).
            let isDeferredMap (vid: IRId) (info: VarInfo) =
                env.Shared.DeferredAliasRoots.ContainsKey vid
                || (match info.TypedValue with
                    | Some { Kind = TExprApply _ } -> true
                    | _ -> false)
            let capturedPlainLet =
                env.InCallableBody
                && (match assignRootVar tL with
                    | Some (_, vid) ->
                        env.OuterScope |> Map.exists (fun _ outer ->
                            outer.VarId = vid && outer.Assign = Assignable && not (isDeferredMap vid outer))
                    | None -> false)
            if capturedPlainLet then
                Some (MutAssignRefused (name,
                        "it is a plain `let` bound outside this function, lambda or kernel, and a "
                        + "captured binding may be written only when it was declared `let mut`. "
                        + $"Declare it `let mut {name} = ...`, or return the new value and assign it "
                        + $"in the scope that defines '{name}'."))
            else
            match lookupVar name env with
            | Some info when info.Assign = ReadOnly ->
                // A bare store onto a `let static` keeps its own long-standing
                // wording (pinned by diagnostics/007); only writes THROUGH an
                // index or field reach the new, more specific message.
                match tL.Kind with
                | TExprVar _ -> Some (ImmutableStaticAssign name)
                | _ ->
                    Some (MutAssignRefused (name,
                            "it is not writable here. Parameters are read-only unless declared "
                            + "`mut` (`x: mut Array<...>`), and `let static` is immutable everywhere."))
            | _ -> None
    | _ -> None

/// A provider binding files coordinate variables under `<mod>__dims` and data
/// variables under `<mod>__vars` (NetcdfProvider.ncFileToModule's
/// `isCoordinateVar` split; ZarrProvider's `isCoordinateArr` twin). Spelling
/// the wrong section is the common mistake -- `sample.vars.xdim` for a
/// coordinate -- so when the missing name IS declared on the sibling section,
/// name the accessor that works. Derived from the STRUCT NAME alone, so it
/// needs no provider knowledge here and stays quiet ("") for user structs.
let internal providerSectionSteering (env: TypeEnv) (structName: string) (field: string) : string =
    let sibling =
        if structName.EndsWith "__vars" then Some (structName.Substring(0, structName.Length - 6), "dims")
        elif structName.EndsWith "__dims" then Some (structName.Substring(0, structName.Length - 6), "vars")
        else None
    match sibling with
    | Some (baseName, other) ->
        match lookupTypeDef $"{baseName}__{other}" env with
        | Some (TDIStruct (_, _, fields, _)) when fields |> List.exists (fun (n, _) -> n = field) ->
            $" -- it is declared on {baseName}__{other}, so the accessor is `{baseName}.{other}.{field}`"
        | _ -> ""
    | None -> ""

/// Resolve a field ACCESS (`v.f`, `v.f(i)`) against its object's type.
///
///   `Ok (Some (ty, idx))` -- the name is a declared field.
///   `Error (StructFieldUnknown ...)` -- the type IS a struct and the name is
///       not one of its fields (BL3018).
///   `Error (FieldOfNonStruct ...)` -- the type is known and has no fields.
///   `Ok None` -- NO VERDICT: the type is still open (a kernel's parameter,
///       settled by settleOpenProjections; a generic one, BL3024), or a name
///       only a provider describes. The read answers a fresh type variable.
///
/// Before this existed both call sites defaulted a miss to `Fresh(), 0`, so
/// `sample.vars.xdim` typechecked into an array of unknown extent and failed
/// (if at all) in the provider emitter, describing a symptom.
let internal structFieldAccess (env: TypeEnv) (receiver: IRType) (field: string)
                               : Result<(IRType * int) option, TypeError> =
    let typeName, def =
        match env.Shared.Subst.Resolve receiver with
        | IRTNamed n -> n, lookupTypeDef n env
        | _ -> "", None
    match def with
    | Some (TDIStruct (_, _, fields, _)) ->
        match fields |> List.tryFindIndex (fun (n, _) -> n = field) with
        | Some idx -> Ok (Some (snd (fields[idx]), idx))
        | None ->
            Error (StructFieldUnknown (typeName, field,
                                       fields |> List.map fst,
                                       providerSectionSteering env typeName field))
    | _ ->
        match fieldlessReceiverError env receiver field with
        | Some err -> Error err
        | None -> Ok None

// Recursive-array windowing (docs/plans/plan-rec-array-windowing.md, P1;
// bench/notes/peakmem-microkernel-plan.md PM33/PM34)
//
// A block-local `let rec NAME` whose recursion reads its prefix only at
// constant lags (`prefix(n - c)`, max lag K) and whose LATER uses are all
// fixed-row reads `NAME(p, ...)` does not need its whole history: a K+1-slot
// ring holds every row a step reads, and one snapshot per read row p holds
// what the rest of the block reads. The binding then DISSOLVES -- every later
// `NAME(p, rest)` is rewritten to `__snap_<p>_NAME(rest)` before the rest of
// the block is checked -- so a use the classifier and the rewriter disagree
// on is an unbound-name compile error, never a wrong value. Demotion (the
// full buffer, exactly as before) is always sound: the window is a storage
// policy, not a semantics change. This section is the SYNTACTIC half (no
// type environment); TypeCheckInfer.recArrayWindowDecision adds the extents.

/// The physical buffers a windowed desugar emits. Shared by the emitter and
/// the tail rewriter so the two cannot spell a name differently. No counter:
/// a second binding of NAME in the same tail demotes (rebound), and sibling
/// scopes already reuse the `__rec_` buffer names.
let internal recRingName (name: string) = $"__ring_{name}"
let internal recSnapName (name: string) (p: int64) = $"__snap_{p}_{name}"

/// A literal leading ordinal, seeing through an ascription: both `traj(2)`
/// and `traj((2 : Steps))` occur.
let rec internal recLitOrdinal (e: Expr) : int64 option =
    match e.Kind with
    | ExprKind.ExprLit (LitInt v) -> Some v
    | ExprKind.ExprTyped (inner, _) -> recLitOrdinal inner
    | _ -> None

/// Every name an expression or statement BINDS anywhere inside it (lets,
/// lambda parameters, match arms, recursive arrays, for-in variables).
let rec internal recBindersOf (e: Expr) : Set<string> =
    let mutable names = Set.empty
    let add (ns: string seq) = names <- Set.union names (Set.ofSeq ns)
    Blade.Unfold.mapExprPre (fun x ->
        (match x.Kind with
         | ExprKind.ExprLambda (ps, _, _) -> add (ps |> List.map _.Name)
         | ExprKind.ExprMatch (_, cases) -> for c in cases do add (Blade.StaticEval.collectPatternBindings c.Pattern)
         | ExprKind.ExprRecArray d ->
             add (d.Name :: d.PrefixVar :: d.StepVar :: d.StepRest)
             d.SeedArm |> Option.iter (fun (s, _) -> add [ s ])
         | ExprKind.ExprBlock (ss, _) -> for s in ss do names <- Set.union names (recStmtBinders s)
         | ExprKind.ExprLet (b, _) -> add (Blade.StaticEval.collectPatternBindings b.Pattern)
         | _ -> ())
        None) e |> ignore
    names
/// recBindersOf over one statement, its own binders included.
and internal recStmtBinders (s: Stmt) : Set<string> =
    match s with
    | StmtSpanned (inner, _) -> recStmtBinders inner
    | StmtLet b -> Set.union (Blade.StaticEval.collectPatternBindings b.Pattern) (recBindersOf b.Value)
    | StmtAssign (lhs, _, rhs) -> Set.union (recBindersOf lhs) (recBindersOf rhs)
    | StmtExpr e -> recBindersOf e
    | StmtForIn (v, r, body) ->
        Set.unionMany (Set.singleton v :: recBindersOf r :: (body |> List.map recStmtBinders))

/// CONSTANT ORDINALS (G428): `NAME((len - 1 : Pos), rest...)` with `len` a
/// `let static` becomes the literal it evaluates to, so the window reads the
/// row it names. `shadowed` holds every name bound in the code being
/// rewritten: an ordinal naming one of them may not mean the static, and is
/// left as written (the window then declines).
let internal recOrdinalFolder (evalInt: Expr -> int64 option) (name: string) (shadowed: Set<string>) : Expr -> Expr option =
    let rec fold (e: Expr) : Expr option =
        match e.Kind with
        | ExprKind.ExprTyped (inner, t) -> fold inner |> Option.map (fun i -> mkExpr e.Span (ExprTyped (i, t)))
        | _ when not (Set.isEmpty (Set.intersect (collectFreeVars Set.empty e) shadowed)) -> None
        | _ -> evalInt e |> Option.map (fun v -> mkExpr e.Span (ExprLit (LitInt v)))
    let rec f (x: Expr) : Expr option =
        match x.Kind with
        | ExprKind.ExprApp (({ Kind = ExprKind.ExprVar v } as head), args)
                when v = name && not args.IsEmpty && (recLitOrdinal args.Head).IsNone ->
            match fold args.Head with
            | Some lit -> Some (mkExpr x.Span (ExprApp (head, lit :: (args.Tail |> List.map (Blade.Unfold.mapExprPre f)))))
            | None -> None
        | _ -> None
    f

/// Does the name occur anywhere in this expression (shadowing ignored)?
let internal recMentions (name: string) (e: Expr) : bool =
    let mutable found = false
    Blade.Unfold.mapExprPre (fun x ->
        match x.Kind with
        | ExprKind.ExprVar v when v = name -> found <- true; Some x
        | _ -> None) e |> ignore
    found

/// THE STEP AND THE PREFIX KEEP A NAME OF THEIR OWN. The desugar and the lag
/// scan below know both by spelling, so `lambda(n) -> prefix(n, 0)` in the step
/// `prefix :: n` was taken for a read at the step: past the built prefix, zero.
/// Where the slice or the guard binds either name again, the recursion's own
/// takes a name nothing in them uses (gap G830).
let internal recUnshadowed (def: RecArrayDef) : RecArrayDef =
    let bodies = def.SliceExpr :: Option.toList def.Guard
    let bound = bodies |> List.map recBindersOf |> Set.unionMany
    let rename (label: string) (name: string) (def: RecArrayDef) (set: string -> RecArrayDef -> RecArrayDef) =
        if not (Set.contains name bound) then def else
        let fresh =
            Seq.initInfinite (fun k -> $"__{label}{k}_{name}")
            |> Seq.find (fun f -> not (Set.contains f bound) && not (bodies |> List.exists (recMentions f)))
        let sub = Blade.Unfold.substFree (Map.ofList [ (name, mkExpr def.SliceExpr.Span (ExprVar fresh)) ])
        set fresh { def with SliceExpr = sub def.SliceExpr; Guard = Option.map sub def.Guard }
    let def = rename "step" def.StepVar def (fun f d -> { d with StepVar = f })
    rename "prefix" def.PrefixVar def (fun f d -> { d with PrefixVar = f })

/// (a) The slice's own reads: the maximum lag K at which it reads its prefix,
/// or why it cannot ride a K+1 ring. Recognises the index shapes the desugar's
/// `guardsFor` pattern-matches: `n` and `n + c` (c >= 0) read past the built
/// prefix -- zero by rule, never the buffer -- so they cost no slot; `n - c`
/// (c >= 1) is lag c. Anything else demotes: a bare `prefix` (the WHOLE
/// partly-built buffer), a fixed ordinal `prefix(3)` re-read every step (its
/// slot would have to outlive the sweep), any other index expression, or a
/// prefix read nested inside another read's index arguments (the desugar
/// rebuilds the outer read from unmapped arguments).
let internal recArrayMaxLag (def: RecArrayDef) : Result<int64, string> =
    let mutable bad : string option = None
    let mutable maxLag = 0L
    let fail r = if bad.IsNone then bad <- Some r
    let isStepVar (e: Expr) =
        match e.Kind with ExprKind.ExprVar v -> v = def.StepVar | _ -> false
    let scan (e: Expr) =
        Blade.Unfold.mapExprPre (fun x ->
            if bad.IsSome then Some x else
            match x.Kind with
            | ExprKind.ExprApp ({ Kind = ExprKind.ExprVar p }, args) when p = def.PrefixVar ->
                (match args with
                 | [] -> fail "the slice applies its prefix with no index"
                 | idx :: rest ->
                     (match idx.Kind with
                      | _ when isStepVar idx -> ()
                      | ExprKind.ExprBinOp (_, OpSub, l, { Kind = ExprKind.ExprLit (LitInt c) }) when isStepVar l ->
                          if c < 0L then () elif c > maxLag then maxLag <- c
                      | ExprKind.ExprBinOp (_, OpAdd, l, { Kind = ExprKind.ExprLit (LitInt c) }) when isStepVar l ->
                          if c < 0L && -c > maxLag then maxLag <- -c
                      | _ -> fail $"the slice reads `{def.PrefixVar}` at a leading index that is not `{def.StepVar} - c` for a constant c (a fixed or computed ordinal must outlive the sweep)")
                     if rest |> List.exists (recMentions def.PrefixVar) then
                         fail $"a `{def.PrefixVar}` read is nested inside another read's index arguments")
                Some x
            | ExprKind.ExprVar p when p = def.PrefixVar ->
                fail $"the slice uses `{def.PrefixVar}` whole (the partly built buffer)"; Some x
            | ExprKind.ExprVar v when v = def.Name || v.StartsWith "__rec" ->
                fail $"the slice names `{v}`"; Some x
            | _ -> None) e |> ignore
    scan def.SliceExpr
    (match def.SeedArm with
     | Some (_, seedExpr) when recMentions def.PrefixVar seedExpr || recMentions def.Name seedExpr ->
         fail "the seed arm names the recursion"
     | _ -> ())
    match bad with Some r -> Error r | None -> Ok maxLag

/// (b) Every LATER use of `name`: the block's remaining statements and its
/// value expression. Returns the distinct, sorted set of rows read (the
/// snapshot set), or why the rest of the block is not window-clean. Ordinals
/// are only checked non-negative here; the upper bound needs the extent.
/// Conservative throughout: any binder of `name`, any assignment through it,
/// any use other than a fixed-row read, or an annotation that mentions it
/// demotes.
let internal recArrayTailReads (name: string) (tail: Stmt list) (final: Expr option) : Result<int64 list, string> =
    let mutable bad : string option = None
    let reads = ResizeArray<int64>()
    let fail r = if bad.IsNone then bad <- Some r
    // Types can carry expressions (`Idx<extents(x)>`), which `mapExprPre`
    // does not walk: a mention there is a use this scan cannot classify.
    let typeMentions (t: TypeExpr) = (Blade.StableKey.text t).Contains ("\"" + name + "\"")
    let rec scan (e: Expr) : unit =
        Blade.Unfold.mapExprPre (fun x ->
            if bad.IsSome then Some x else
            match x.Kind with
            | ExprKind.ExprAssign (lhs, rhs) ->
                if recMentions name lhs then fail $"`{name}` is assigned through" else (scan lhs; scan rhs)
                Some x
            | ExprKind.ExprApp ({ Kind = ExprKind.ExprVar v }, args) when v = name && not args.IsEmpty ->
                (match recLitOrdinal args.Head with
                 | Some p when p >= 0L -> reads.Add p
                 | _ -> fail $"`{name}` is read at a row that is not a compile-time constant")
                args.Tail |> List.iter scan
                Some x
            | ExprKind.ExprVar v when v = name -> fail $"`{name}` is used whole (an alias, an argument or a value)"; Some x
            | ExprKind.ExprTyped (_, t) when typeMentions t -> fail $"a type annotation mentions `{name}`"; Some x
            // `mapExprPre`'s callback sees expressions only, so statements
            // inside nested blocks are walked here.
            | ExprKind.ExprBlock (ss, fin) ->
                ss |> List.iter scanStmt
                if bad.IsNone then fin |> Option.iter scan
                Some x
            | ExprKind.ExprLambda (ps, _, _)
                    when ps |> List.exists (fun p -> p.Name = name || (p.Type |> Option.exists typeMentions)) ->
                fail $"a lambda rebinds or annotates with `{name}`"; Some x
            | ExprKind.ExprLet (b, _)
                    when Set.contains name (Blade.StaticEval.collectPatternBindings b.Pattern)
                         || (b.Type |> Option.exists typeMentions) ->
                fail $"`{name}` is rebound or named in an annotation"; Some x
            | ExprKind.ExprMatch (_, cases)
                    when cases |> List.exists (fun c -> Set.contains name (Blade.StaticEval.collectPatternBindings c.Pattern)) ->
                fail $"a match arm rebinds `{name}`"; Some x
            | ExprKind.ExprRecArray d when d.Name = name || d.PrefixVar = name || d.StepVar = name || List.contains name d.StepRest ->
                fail $"a later recursive array rebinds `{name}`"; Some x
            | _ -> None) e |> ignore
    and scanStmt (s: Stmt) : unit =
        if bad.IsNone then
            match s with
            | StmtSpanned (inner, _) -> scanStmt inner
            | StmtLet b ->
                scan b.Value
                if Set.contains name (Blade.StaticEval.collectPatternBindings b.Pattern) then fail $"`{name}` is rebound later in the block"
                elif b.Type |> Option.exists typeMentions then fail $"a type annotation mentions `{name}`"
            | StmtAssign (lhs, _, rhs) ->
                if recMentions name lhs then fail $"`{name}` is assigned through" else (scan lhs; scan rhs)
            | StmtExpr e -> scan e
            | StmtForIn (v, r, body) ->
                if v = name then fail $"`{name}` is rebound later in the block"
                scan r
                body |> List.iter scanStmt
    tail |> List.iter scanStmt
    if bad.IsNone then final |> Option.iter scan
    match bad with
    | Some r -> Error r
    | None -> Ok (reads |> List.ofSeq |> List.distinct |> List.sort)

/// (c) The coverage gate (plan section 3c). "Every later read is a literal"
/// is not enough: a consumer reading (nearly) every row would get a "window"
/// no smaller than the buffer plus a copy per row. Window only when the
/// resident rows -- K + 1 ring slots plus one per snapshot -- are strictly
/// fewer than the extent AND small in absolute terms.
let internal recArrayWindowVerdict (k: int64) (snaps: int64 list) (extent: int64) : Result<unit, string> =
    match snaps |> List.tryFind (fun p -> p >= extent) with
    | Some p -> Error $"a later read is at row {p}, outside the recursion's extent {extent}"
    | None ->
        let resident = k + 1L + int64 (List.length snaps)
        if resident < extent && resident <= max 8L (extent / 4L) then Ok ()
        else Error $"dense coverage: {resident} resident rows (K + 1 = {k + 1L} ring slots, {List.length snaps} snapshots) against an extent of {extent}"

/// The tail rewrite: `NAME(p, rest...)` becomes `__snap_<p>_NAME(rest...)`
/// (the bare snapshot when `rest` is empty). Applied BEFORE the rest of the
/// block is checked, so it sees the snapshot's declared type -- the
/// annotation's trailing slots, exactly what `NAME(p)` produced.
let internal recSnapRewriter (name: string) : Expr -> Expr option =
    let rec f (x: Expr) : Expr option =
        match x.Kind with
        | ExprKind.ExprApp ({ Kind = ExprKind.ExprVar v }, args) when v = name && not args.IsEmpty ->
            match recLitOrdinal args.Head with
            | Some p ->
                let rest = args.Tail |> List.map (Blade.Unfold.mapExprPre f)
                let snapVar = mkExpr x.Span (ExprVar (recSnapName name p))
                Some (if rest.IsEmpty then snapVar else mkExpr x.Span (ExprApp (snapVar, rest)))
            | None -> None
        | _ -> None
    f

/// What `TypeCheckInfer.recArrayLower` produced: the full-materialization
/// value (today's block, checked), or the windowed statement sequence that
/// replaces the binding (checked later, as ordinary block statements).
type RecLowered =
    | RecFullTyped of TypedExpr
    | RecWindowStmts of Stmt list

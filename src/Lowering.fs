// Blade-DSL Lowering Pass: transforms AST to IR, with support for array
// identity tracking (triangular iteration), lambda capture analysis, pattern
// binding, arity polymorphism, and kernel irank/orank inference.

module Blade.Lowering

open System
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

// ============================================================================
// Lowering Context
// ============================================================================

/// Information about a bound variable
type VarInfo = {
    Id: IRId
    Identity: ArrayIdentity option
    IsMutable: bool
    Type: IRType option
    Value: IRExpr option
}

/// What a module exports to importers
type ModuleExport = {
    Variables: Map<string, VarInfo>
    Functions: Map<string, IRId>
    Types: Map<string, IRType>
    StructDefs: Map<string, (string * IRType) list>
    /// The module's units and those it imports, by bare name, and its plain type
    /// aliases: what an importer's `let static x: Alias` is folded with
    /// (StaticEval.resolveStaticsWithUnits).
    UnitDefs: Map<string, UnitSig>
    Aliases: Map<string, TypeExpr>
    StaticValues: Map<string, StaticEval.StaticValue>
    StaticFunctions: Map<string, StaticEval.StaticFuncDef>
}

/// Tracks how static functions are used (compile-time, runtime, or both),
/// for IDE diagnostics like "this static function is only ever called at
/// runtime".
[<Flags>]
type StaticUsage =
    | Unused       = 0
    | CompileTime  = 1   // called with all-static args -> evaluated at compile time
    | RunTime      = 2   // called with runtime args -> emitted as normal function call

let rec staticValueToIR (v: StaticEval.StaticValue) : IRExpr =
    match v with
    | StaticEval.SVInt n -> IRLit (IRLitInt n)
    | StaticEval.SVFloat f -> IRLit (IRLitFloat f)
    // Never reached through a consumer (StaticEval normalizes), but total:
    // a Float32 is its float32 literal, an Int32 the cast-form Int32 literal.
    | StaticEval.SVFloat32 f -> IRLit (IRLitFloat32 f)
    | StaticEval.SVInt32 n -> IRUnaryOp (IRCast (ETInt32, SrcLoc.Nowhere), IRLit (IRLitInt (int64 n)))
    | StaticEval.SVNat32 n -> IRUnaryOp (IRCast (ETNat32, SrcLoc.Nowhere), IRLit (IRLitInt (int64 n)))
    | StaticEval.SVNat64 n -> IRUnaryOp (IRCast (ETNat64, SrcLoc.Nowhere), IRLit (IRLitInt (int64 n)))
    | StaticEval.SVQuantity (x, _) -> staticValueToIR x
    | StaticEval.SVBool b -> IRLit (IRLitBool b)
    // A folded STRING is an ordinary IR literal (IR.inferExprType types it
    // ETString and CodeGen.litToCpp emits std::string). Lowering it to
    // IRLitUnit instead would silently turn a string-carrying static into
    // `void`, e.g. a spec entry `let static SIN = [("A", 1)]` would lower to
    // std::tuple<void, int64_t> and fail to compile.
    | StaticEval.SVString s -> IRLit (IRLitString s)
    | StaticEval.SVUnit -> IRLit IRLitUnit
    // (an array static is lowered from its typed literal, TDeclStatic)
    | StaticEval.SVTuple vs | StaticEval.SVArray vs -> IRTuple (vs |> List.map staticValueToIR)
    | StaticEval.SVStruct (n, fs) -> IRStructLit (n, fs |> List.map (fun (fn, v) -> (fn, staticValueToIR v)))

// The one definition of resolveUnitExpr is resolveUnitExpr; the
// single use below calls it qualified.

// TypedAST-based Lowering: translates TypedAST to IR. Since type checking
// has already been done, this is a straightforward translation without
// inference.

/// Environment for typed lowering (simplified - no type inference needed)
/// THE BORROW's SPLICE PROVENANCE (formalism 10.2; Lowering.judgeBorrows). The
/// checker folds a NAMED uncomputed map by splicing its RESOLVED producer --
/// the typed node of the binding's value itself -- into the fold
/// (TypeCheckInferReduce.tryInferReduceCompute: a single operand, the leaves
/// of a `<&!>` tree, a join leg), so the lowered fold reads the producer's
/// operands and never names the binding. Lowering records, for every binding
/// whose value is a map, the producer node's SOURCE SPAN -> the binder
/// (Producers, first writer wins), and for every lowered apply whose typed
/// node carries such a span, the lowered kernel callable -> (its operands'
/// binders, the binder) (Copies): that lowered apply IS a copy of the named
/// producer. The borrow judgment reads a deferred apply whose kernel (through
/// DerivedFuncOrigins, for a monomorphized clone) and operands match an entry
/// as a USE of that binder, in any position. Shared by every `with` copy of
/// the env (one table per program).
/// A NAMED ZIP likewise (decision G1084): a loop over `let z = zip(a, b)` walks
/// a and b and never names z. ZipMembers has the span of each member as written
/// in the zip -> z; the apply that walks such a member is a use of z.
type SpliceTable =
    { Producers: System.Collections.Generic.Dictionary<Blade.Ast.Span, IRId>
      ZipMembers: System.Collections.Generic.Dictionary<Blade.Ast.Span, IRId>
      /// the names of zips, `let z = zip(a, b)`
      NamedZips: System.Collections.Generic.HashSet<IRId>
      Copies: System.Collections.Generic.Dictionary<IRId, ResizeArray<IRId list * IRId>> }

type TypedLowerEnv = {
    Variables: Map<string, IRId>
    Functions: Map<string, IRId>
    Builder: IRBuilder
    PolyParamNames: string list
    StaticValues: Map<string, StaticEval.StaticValue>
    StaticFunctions: Map<string, StaticEval.StaticFuncDef>
    StaticUsageTracker: ref<Map<string, StaticUsage>>
    StructDefs: Map<string, (string * IRType) list>
    ImplMethods: Map<string * string, IRId>
    Interfaces: Map<string, InterfaceDecl>
    ModuleExports: Map<string, ModuleExport>
    ImportedModules: Map<string, string>
    /// Provider alias -> registered provider module name (e.g. `import
    /// netcdf as nc` records "nc" -> "netcdf").
    ProviderAliases: Map<string, string>
    /// Provider load binding name -> (provider name, store path literal),
    /// recorded at tryInvokeProvider; used at a `view |> alias.read` site to
    /// recover provider + path by walking the var-reference to its root.
    ProviderPaths: Map<string, string * string>
    /// Deferred provider reads, keyed by the receiving binding's IRId.
    /// Copied into IRModule.ProviderReads at module assembly, consumed at
    /// codegen.
    ProviderReads: Map<IRId, ProviderReadSpec>
    /// Deferred provider writes (`alias.write("path", A)`), keyed by the
    /// write binding's IRId. Copied into IRModule.ProviderWrites.
    ProviderWrites: Map<IRId, ProviderWriteSpec>
    /// Deferred random-fill constructors, keyed by the receiving binding's
    /// IRId. Value is a RandomFillSpec (fill_random modulus, or a rand key).
    /// Copied into IRModule.RandomInits at module assembly.
    RandomInits: Map<IRId, RandomFillSpec>
    /// Deferred compound-construction constructors (compound(dense, mask)),
    /// keyed by the receiving binding's IRId, value (loweredDense,
    /// loweredMask). Copied into IRModule.CompoundInits; mirrors RandomInits.
    CompoundInits: Map<IRId, IRExpr * IRExpr>
    /// Deferred sparse-construction constructors (sparse(values, keys)),
    /// keyed by the receiving binding's IRId (keys ride the binding type's
    /// IRSparseKeys extent). Copied into IRModule.SparseInits.
    SparseInits: Map<IRId, IRExpr>
    /// Lifted lambda callables accumulated during lowering of the current
    /// module: every lambda-construction site adds its IRCallable here, and
    /// at module assembly these are appended to IRModule.Functions so lifted
    /// lambdas are available alongside source-level functions. Mutable
    /// shared state -- F# record `with` updates share the underlying
    /// ResizeArray, so additions from any nested call accumulate into the
    /// module's single list. Reset per-module at the start of
    /// lowerTypedModule.
    LiftedCallables: ResizeArray<IRCallable>
    /// Block-level `let mut` bindings of ARRAY type (IRLet has no
    /// mutability slot, so it is recorded here by IRId). Copied into
    /// IRModule.MutableArrayLets; consumed by codegen and the interpreter to
    /// give such bindings copy, not alias, semantics. Mutable shared state
    /// like LiftedCallables; reset per-module.
    MutableArrayLets: ResizeArray<IRId>
    /// Binders declared `let mut` (IRModule.LetMutBinders).
    LetMutBinders: ResizeArray<IRId>
    /// The bindings of the module's `let static`s (staticsBeforeTheirReaders); of
    /// these, the tuples and arrays folded before the check (withoutUnreadTables).
    /// Reset per-module.
    StaticBindings: ResizeArray<IRId>
    StaticTables: ResizeArray<IRId>
    /// The name of the nearest enclosing binding or function the program
    /// wrote -- what an ANONYMOUS lambda or operator function lowered here
    /// prints as being `in` (IR.anonymousCallableName: `lambda in r`,
    /// `(/) in mk`). Set by every binding, function and named lambda around
    /// the expression being lowered (withLambdaScope); None at top level.
    LambdaScope: string option
    /// Lowering INSIDE a `where repro` function's body (gap G74): every lambda
    /// and operator section lifted from it is `IsRepro` too, so the repro
    /// demand vetoes the reorder licence of every fold the body runs (each
    /// lane's `foldReorderLicensed`), and an unseeded fold's seed takes the
    /// strict identity (lowerUnseededSeed).
    InRepro: bool
    /// The borrow's splice provenance (SpliceTable above), one per program.
    Splices: SpliceTable
    /// Every typed function body of the program (and module-level `let` of a
    /// lambda), by binder id: what the associativity proof of a fold kernel
    /// (Deduce.proveFoldAssociative, `foldAssocOf`) inlines a call through.
    /// Filled once by lowerTypedProgram; shared by every copy of the env.
    FoldBodies: System.Collections.Generic.Dictionary<IRId, IRId list * TypedExpr>
}

let emptyTypedEnv () : TypedLowerEnv = {
    Variables = Map.empty
    Functions = Map.empty
    Builder = IRBuilder()
    PolyParamNames = []
    StaticValues = Map.empty
    StaticFunctions = Map.empty
    StaticUsageTracker = ref Map.empty
    StructDefs = Map.empty
    ImplMethods = Map.empty
    Interfaces = Map.empty
    ModuleExports = Map.empty
    ImportedModules = Map.empty
    ProviderAliases = Map.empty
    ProviderPaths = Map.empty
    ProviderReads = Map.empty
    ProviderWrites = Map.empty
    RandomInits = Map.empty
    CompoundInits = Map.empty
    SparseInits = Map.empty
    LiftedCallables = ResizeArray<IRCallable>()
    MutableArrayLets = ResizeArray<IRId>()
    LetMutBinders = ResizeArray<IRId>()
    StaticBindings = ResizeArray<IRId>()
    StaticTables = ResizeArray<IRId>()
    LambdaScope = None
    InRepro = false
    Splices =
        { Producers = System.Collections.Generic.Dictionary<Blade.Ast.Span, IRId>()
          ZipMembers = System.Collections.Generic.Dictionary<Blade.Ast.Span, IRId>()
          NamedZips = System.Collections.Generic.HashSet<IRId>()
          Copies = System.Collections.Generic.Dictionary<IRId, ResizeArray<IRId list * IRId>>() }
    FoldBodies = System.Collections.Generic.Dictionary<IRId, IRId list * TypedExpr>()
}

/// A binding (module, block or body `let`) whose value is a map: its producer
/// node's span names the binder (SpliceTable). A block-valued initializer is
/// judged by its result, as the deferred classification is.
let noteSpliceProducer (env: TypedLowerEnv) (vid: IRId) (value: TypedExpr) =
    let rec fin (v: TypedExpr) = match v.Kind with TExprBlock (_, Some f) -> fin f | _ -> v
    let f = fin value
    match f.Kind with
    | TExprApply info when not info.IsComposeApply ->
        let named = f.Span.StartLine > 0 && not (env.Splices.Producers.ContainsKey f.Span)
        if named then env.Splices.Producers[f.Span] <- vid
        match info.Kernel.Kind, info.Loop.Kind with
        | TExprLambda { Params = first :: _ }, TExprMethodFor loop
                when first.Name.StartsWith Blade.Types.zipMemberPrefix && env.Builder.IsCompilerName first.Name ->
            env.Splices.NamedZips.Add vid |> ignore
            if named then
                for m in loop.Arrays do
                    if m.Span.StartLine > 0 then env.Splices.ZipMembers[m.Span] <- vid
        | _ -> ()
    | _ -> ()
/// A lowered apply whose typed node is a named producer (its own binding's
/// lowering or a splice of it), or which walks a named zip's members: kernel
/// callable -> (operand binders, binder).
let noteSpliceCopy (env: TypedLowerEnv) (texpr: TypedExpr) (kernel: IRExpr) (operands: TypedExpr list) (arrays: IRExpr list) =
    let copied = match env.Splices.Producers.TryGetValue texpr.Span with | true, vid -> [ vid ] | _ -> []
    let walked =
        if env.Splices.ZipMembers.Count = 0 then []
        else operands |> List.choose (fun a -> match env.Splices.ZipMembers.TryGetValue a.Span with | true, z -> Some z | _ -> None)
    match kernel with
    | IRVar (kid, _) ->
      for vid in copied @ walked |> List.distinct do
        let refs = arrays |> List.fold (fun acc a -> Set.union acc (collectVarRefsIR a)) Set.empty |> Set.toList
        (match env.Splices.Copies.TryGetValue kid with
         | true, l -> l.Add((refs, vid))
         | _ -> env.Splices.Copies[kid] <- ResizeArray [ (refs, vid) ])
    | _ -> ()

let bindTypedVar name id (env: TypedLowerEnv) : TypedLowerEnv =
    { env with Variables = Map.add name id env.Variables }

/// Lower inside the binding or function `name`: the anonymous functions in it
/// print as `lambda in <name>`. A name the program did not write (a bare
/// top-level expression's `__expr<n>`, a desugaring's carrier) is no scope --
/// the enclosing one stays.
let withLambdaScope (name: string) (env: TypedLowerEnv) : TypedLowerEnv =
    if isSynthesizedName name then env else { env with LambdaScope = Some name }

/// The operator function `op` as an anonymous callable here: `(/) in r`.
let operatorCallableName (env: TypedLowerEnv) (op: IRBinOp) : string =
    anonymousCallableName env.LambdaScope (operatorFunctionName op)

/// What an unbound lambda is, before `in <scope>`: `lambda` -- unless the
/// CHECKER wrote it (every parameter a synthesized `__` name) to lift an
/// operator over arrays (`a - mean(a)` is `method_for(zip(..)) <@>
/// lambda(__zl, __zr) -> __zl - __zr`, a broadcast's `lambda(__bx)`, a cast's
/// `lambda(__castv)`): then it is that operator's function, `(-)` / `sqrt` /
/// `Float32`, as Lowering's own operator kernels are.
let private unboundLambdaWhat (info: TypedLambdaInfo) : string =
    let checkerWritten =
        not info.Params.IsEmpty && info.Params |> List.forall (fun p -> isSynthesizedName p.Name)
    if not checkerWritten then "lambda" else
    match info.Body.Kind with
    | TExprBinOp (_, op, _, _) ->
        match op with
        | OpAdd -> operatorFunctionName IRAdd | OpSub -> operatorFunctionName IRSub
        | OpMul -> operatorFunctionName IRMul | OpDiv -> operatorFunctionName IRDiv
        | OpMod -> operatorFunctionName IRMod | OpCaret -> operatorFunctionName IRCaret
        | OpEq -> operatorFunctionName IREq | OpNeq -> operatorFunctionName IRNeq
        | OpLt -> operatorFunctionName IRLt | OpLe -> operatorFunctionName IRLe
        | OpGt -> operatorFunctionName IRGt | OpGe -> operatorFunctionName IRGe
        | OpAnd -> operatorFunctionName IRAnd | OpOr -> operatorFunctionName IROr
        | OpMath2 name -> name
        | _ -> "lambda"
    | TExprUnaryOp (op, _) ->
        match op with
        | OpNeg -> "(-)" | OpNot -> "(!)" | OpConj -> "conj"
        | OpReal -> "real" | OpImag -> "imag" | OpArg -> "arg"
        | OpMath name | OpCast name -> name
    | _ -> "lambda"

/// The place each sub-binding of a destructuring binding reads: the
/// structural path the checker stated (DSTupleAt, one projection per step),
/// or element i for the other shapes (struct fields, cons leaves, no
/// destructuring), which keep the identity mapping.
let destructureLayout (binding: TypedBinding) : int -> int list =
    match binding.Destructure with
    | DSTupleAt paths ->
        let arr = List.toArray paths
        (fun i -> if i < arr.Length then arr[i] else [ i ])
    | DSPositional | DSConsRest -> (fun i -> [ i ])

/// Value expression for destructured sub-binding #i of `binding`, reading
/// the component at `path` (element i, unless a tuple pattern stated a path).
///
/// Positional destructuring reads element i of the tuple (or, for a struct
/// scrutinee, the field carrying the sub-binding's own name). A CONS binding
/// differs at its LAST leaf: `let head :: tail = (1, 2, 3)` binds `tail` to
/// the REMAINDER (2, 3), so that leaf lowers to a re-built tuple of
/// projections 1.. rather than to projection 1 -- a plain projection there
/// would miscompile `tail` as the single element 2.
///
/// A one-element remainder degrades to the bare element, because Blade has no
/// 1-tuple (`(x)` is just `x`); TypeCheck's PatCons arm types the leaf by the
/// identical rule, so the declared type and this value always agree.
///
/// A tuple pattern's leaf reads its path as a chain of STRUCTURAL
/// projections, one per step (`let ((a, b), c) = v` reads `a` as
/// `v[0][0]`); a pattern of plain names over a nested value's flattened
/// leaves reads each leaf the same way, along that leaf's own path.
let subBindingValue (binding: TypedBinding) (isStruct: bool) (i: int) (path: int list) (name: string) : IRExpr =
    let baseVar = IRVar (binding.VarId, binding.Type)
    // Cons/pack shapes never remap (path = [i] there), so the rest-leaf test and
    // the pack reads below stay on the sub-binding index they were written for.
    let isConsBinding = match binding.Destructure with DSConsRest -> true | DSPositional | DSTupleAt _ -> false
    let isRestLeaf = isConsBinding && i = binding.SubBindings.Length - 1
    if isStruct then IRFieldAccess (baseVar, name)
    else
        match binding.Type with
        | IRTPoly _ ->
            // Cons-destructuring a parameter pack (`let head :: tail = A`): head
            // leaves are pack-element reads (IRPolyIndex, same node `A[i]`
            // lowers to), the rest leaf is the symbolic pack tail (IRPolyTail).
            if isRestLeaf then IRPolyTail (baseVar, i)
            else IRPolyIndex (baseVar, IRLit (IRLitInt (int64 i)))
        | IRTTuple ts when isRestLeaf && ts.Length > i ->
            let rest = [ for j in i .. ts.Length - 1 -> IRTupleProj (baseVar, j, false) ]
            if rest.Length = 1 then rest.Head else IRTuple rest
        | _ ->
        // The projection forms the emitters bind BY REFERENCE (a flat pack
        // member, `auto& s = __tup_N_k`) and the optimizer's plans match:
        //   * a pattern whose leaves are all at depth 1 reads element k
        //     structurally, as it always did;
        //   * a leaf of a NESTED pattern that names a non-tuple component reads
        //     the leaf by its FLAT position in the value (the flat projection,
        //     IRTupleProj's third field);
        //   * only a nested leaf naming a tuple component reads its path as a
        //     chain of structural projections.
        let nested =
            match binding.Destructure with
            | DSTupleAt paths -> paths |> List.exists (fun p -> p.Length > 1)
            | DSPositional | DSConsRest -> false
        // (flat offset, component type) of the leaf at `path` in `ty`.
        let rec locate (ty: IRType) (p: int list) (off: int) : (int * IRType) option =
            match p, IR.stripUnits ty with
            | [], t -> Some (off, t)
            | k :: rest, IRTTuple cs when k >= 0 && k < cs.Length ->
                let before = cs |> List.take k |> List.sumBy (fun c -> (IR.flattenTupleLeaves c).Length)
                locate (cs[k]) rest (off + before)
            | _ -> None
        let structural () = path |> List.fold (fun acc k -> IRTupleProj (acc, k, false)) baseVar
        match path with
        | [ k ] when not nested -> IRTupleProj (baseVar, k, false)
        | _ ->
            match locate binding.Type path 0 with
            | Some (off, compTy) when not (IR.stripUnits compTy).IsIRTTuple ->
                IRTupleProj (baseVar, off, true)
            | _ -> structural ()

/// THE ASSOCIATIVITY OF A FOLD KERNEL (ledger G444), grafted on its IR
/// callable: judged for a two-parameter callable that a `comm` clause (or a
/// deduced commutativity) would license to reorder, unless its body is a
/// builtin operator on the two parameters (CodeGenExprSupport's
/// foldKernelBuiltinOp, associative by itself). Calls inline through the
/// program's typed function bodies (`FoldBodies`).
let foldAssocOf (env: TypedLowerEnv) (ps: TypedParam list) (body: TypedExpr) (commLicensed: bool) : FoldAssociativity =
    match ps with
    | [ p0; p1 ] when commLicensed ->
        let inlineFn (fid: IRId) =
            match env.FoldBodies.TryGetValue fid with
            | true, v -> Some v
            | _ -> None
        Blade.Deduce.proveFoldAssociative inlineFn id p0 p1 body
    | _ -> FoldAssocUnjudged
/// Map a callable's parallelization-strategy list (from a function's
/// where-clause or a lambda's `Parallel` list) into the five IRCallable
/// parallelism fields: (Parallelism, IsOmpParallel, IsCudaKernel,
/// CudaBlockSize, IsMpiParallel). `paramNames` resolves an omp clause's
/// named vars to param indices. omp/cuda/mpi are mutually exclusive today,
/// so at most one of the three flags is true; all false = serial host loop.
/// Shared by lowerTypedLambda and lowerTypedFuncDecl so the extraction lives
/// in one place.
let extractParallelism (strategies: ParallelStrategy list) (paramNames: string list)
    : (int * int) list * bool * bool * int * bool =
    let omp = strategies |> List.tryPick (function Omp o -> Some o | _ -> None)
    let parallelism =
        match omp with
        | Some o ->
            o.Vars |> List.choose (fun (name, dims) ->
                paramNames |> List.tryFindIndex (fun n -> n = name)
                |> Option.map (fun idx -> (idx, dims)))
        | None -> []
    let isOmp = Option.isSome omp
    let cuda = strategies |> List.tryPick (function Cuda c -> Some c | _ -> None)
    let isCuda = Option.isSome cuda
    let cudaBlock = match cuda with Some c -> c.BlockSize | None -> 256
    let isMpi = strategies |> List.exists (function Mpi -> true | _ -> false)
    (parallelism, isOmp, isCuda, cudaBlock, isMpi)

/// `computeWrap`'s INSERT direction (docs/plan-kernel-body-materialization.md
/// sections 2 and 5, stage S2). The TExprCompute arm below owns the DROP
/// direction -- "this node materializes on its own, so the wrapper is a no-op".
/// This owns the mirror rule: inside a LAMBDA or FUNCTION body, a `let` whose
/// RHS is a bare (unforced) `IRApplyCombinator`/`IRComposeApply` must be FORCED,
/// because there is no forcing site downstream of it.
///
/// Why the body scope is load-bearing. At MODULE level the deferred protocol is
/// real: `genComputeBinding` peels `IRCompute` recursively and the consuming
/// `|> compute` materializes the producer under its own name. Inside a body
/// there is no such consumer -- `genFuncBodyScoped`'s let dispatch used to
/// register the name and emit NOTHING (the `'__v27' was not declared` bug), so
/// every downstream read named an identifier that was never declared and the
/// kernel that lived only on the dropped node was emitted and never called.
///
/// `compute` is idempotent at inference (Theme B), so a user-written `|> compute`
/// has already produced `IRCompute (IRApplyCombinator ...)` and is NOT matched
/// here -- `loops/114` (compute-elementwise-in-function-body) is unaffected.
/// The walk follows only the STATEMENT SPINE (let chains and the control-flow
/// forms a body's statements can nest in); it never descends into a combinator's
/// own operand slots, where a deferred node is the working protocol, and never
/// into a nested lambda (which is already an IRVar to its own callable by the
/// time this runs, and got this same treatment when IT was lowered).
/// S2's EXEMPTION: bindings a reduction join consumes as a deferred operand,
/// and consumes NOWHERE else (docs/plan-reduction-joins.md, "sharing by
/// naming"). `let ct = cos <@> ph` inside a kernel body, read only by the legs
/// of `object_for(<&!>) <@> (prodsum(s, ct), prodsum(ct, ct))`, must stay
/// deferred: the join inlines it as ONE per-iteration `const` in the joint
/// nest, and forcing it first would build a whole array per outer cell and
/// read it back -- the exact cost the join exists to remove.
///
/// The "nowhere else" half is what makes the exemption safe rather than a
/// guess. An id whose occurrences are not ALL join operands still has a
/// consumer that wants an array, and S2's rule (there is no forcing site
/// downstream of a body-local let) still holds for it, so it is left alone.
/// The set over SEVERAL expressions at once -- the reference accounting is
/// global, so a function body already split into its statement list must be
/// counted as one unit, not per statement (CodeGen.genFuncBodyScoped).
let joinDeferrableIdsMany (exprs: IRExpr list) : Set<IRId> =
    let joinRefs = System.Collections.Generic.Dictionary<IRId, int>()
    let allRefs = System.Collections.Generic.Dictionary<IRId, int>()
    let bump (d: System.Collections.Generic.Dictionary<IRId, int>) id =
        d[id] <- (match d.TryGetValue id with | true, n -> n + 1 | _ -> 0) + 1
    let walk (e: IRExpr) =
        e |> visitTopDown (fun e ->
            (match e with
             | IRVar (id, _) -> bump allRefs id
             | IRReduceCompute (comp, IRTuple ks, IRTuple ss) when ks.Length = ss.Length && ks.Length >= 2 ->
                // WALKER: spine -- leaves of an IRFusion tree; default [other] = "a leaf", safe because joinDeferrableIdsMany counts a join ref only for an apply/var leaf, so an unlisted leaf leaves its id forced by S2
                let rec leavesOf x =
                    match x with
                    | IRFusion (l, r) -> leavesOf l @ leavesOf r
                    | other -> [other]
                // The OPERAND slots -- `Arrays`, plus the `Loop` provenance that
                // repeats them (`method_for(zip(s, ct))` names `ct` twice, and an
                // accounting that saw only one of the two could never balance).
                // Deliberately NOT the kernel bodies: an operand a leg's kernel
                // reads as a whole ARRAY is a capture the join cannot inline.
                let bumpVars x =
                    x |> visitTopDown (fun n ->
                        (match n with IRVar (id, _) -> bump joinRefs id | _ -> ())
                        true)
                for leaf in leavesOf comp do
                    match leaf with
                    | IRApplyCombinator info ->
                        bumpVars info.Loop
                        for a in info.Arrays do
                            match a with
                            | IRVar (id, _) -> bump joinRefs id
                            | _ -> ()
                    // A leg whose LEAF is the named map itself (`reduce(<name>,
                    // op)` beside `prodsum(<name>, v)`): the typechecker keeps
                    // the name so the emitter binds the share once and this leg
                    // reads it. That read is a join reference like the slot's.
                    | IRVar (id, _) -> bump joinRefs id
                    | _ -> ()
             | _ -> ())
            true)
    exprs |> List.iter walk
    joinRefs
    |> Seq.filter (fun kv ->
        match allRefs.TryGetValue kv.Key with
        | true, total -> total = kv.Value
        | _ -> false)
    |> Seq.map _.Key
    |> Set.ofSeq

let joinDeferrableIds (expr: IRExpr) : Set<IRId> = joinDeferrableIdsMany [expr]

/// A value-keyed WRAPPER over arrays -- `A <|> B` (choice) or `A <|:> B`
/// (fallback) -- as a let's value (gap G50). It is forced where a map is: in a
/// function or lambda body always (S2 below; the C++ body emitter already
/// forced every deferring form at its let, forceDeferringForm), and at module
/// level / in a top-level block when its evaluation writes
/// (forceEffectfulModuleLets). A scalar choice is an ordinary value and is
/// never wrapped.
let isArrayWrapperValue (v: IRExpr) : bool =
    match v with
    | IRChoice _ | IRFallback _ ->
        (match stripUnits (typeOf v) with
         | ArrayElem _ -> true
         | _ -> false)
    | _ -> false

/// The location a binary operation carries. A `^` that keeps the platform libm's pow is marked there
/// (`SrcLoc.PlatformMath`), as `markMath` marks a call's name; the mark says nothing where the exponent is an integer.
let private mathSite (env: TypedLowerEnv) (op: IRBinOp) (loc: SrcLoc) : SrcLoc =
    if op = IRCaret && (env.InRepro || Blade.Toolchain.platformMath ()) then SrcLoc (loc.Span, loc.SignFree, true) else loc

// Every let of the body, wherever it stands: the statement spine, and a block
// in an EXPRESSION position too -- a call argument, an operand, a fold seed, a
// condition (K10 finding F11: the walk stopped at those; IRLift floats most
// such blocks onto the spine before S2's second run, but not a fold seed's,
// so a writing map there ran once per read in the interpreter). A node none of
// whose children changes is kept as it is.
let rec forceBareCombinatorLetsExcept (skip: Set<IRId>) (expr: IRExpr) : IRExpr =
    // TAILCALLS-OFF: grows with the depth of the IR expression; guarded by StackGuard (no span in IR: the driver reports the declaration).
    StackGuard.check "IR traversal" Blade.Ast.noSpan
    match expr with
    | IRLet (id, value, body) ->
        let value' =
            match value with
            | IRApplyCombinator _ | IRComposeApply _ when Set.contains id skip -> value
            | IRApplyCombinator _ | IRComposeApply _ -> IRCompute value
            | v when isArrayWrapperValue v && not (Set.contains id skip) -> IRCompute v
            // a stage over an array is a map (G339): evaluated at its binding
            | IRFunctorMap _ when IRLift.isArrayStage value -> IRCompute value
            | _ -> forceBareCombinatorLetsExcept skip value
        let body' = forceBareCombinatorLetsExcept skip body
        if obj.ReferenceEquals(value', value) && obj.ReferenceEquals(body', body) then expr
        else IRLet (id, value', body')
    | ExprShape ([], _) -> expr
    | ExprShape (children, rebuild) ->
        let children' = children |> List.map (forceBareCombinatorLetsExcept skip)
        if List.forall2 (fun (a: IRExpr) b -> obj.ReferenceEquals(a, b)) children children' then expr
        else rebuild children'

/// S2's second exemption: a body-local map over a CLOSED-FORM DOMAIN
/// (`range<R>` over a static struct with linear conjuncts) that nothing reads.
/// The typechecker splices such a map into the fold that consumed it
/// (tryInferReduceCompute's `overClosedFormDomain`), and the fold streams the
/// affine nest itself, so the let is left with no reader; forcing it would
/// build the sparse key view and a value buffer nobody looks at. Narrow on
/// purpose: any other dead combinator let keeps today's forcing.
let isClosedFormDomainApply (info: ApplyInfo) : bool =
    info.ArrayTypes |> List.exists (fun at ->
        at.IndexTypes |> List.exists (fun ix ->
            ix.IxKind = IxKSparse
            && (match ix.Extent with IRSparseKeys (SkDomain _) -> true | _ -> false)))

/// A NAMED ZIP is exempt as the domain maps are (`let z = zip(a, b)`, a waiting map of tuples,
/// G1084): the loops over it hold its members, so its let has no reader and would store every tuple.
/// (`zip`: such a name that no lambda captured either; the lift drops its let, IRLift.isZipValue.)
let private storesNothingUnread (zip: IRId -> bool) (id: IRId) (value: IRExpr) : bool =
    match value with
    | IRApplyCombinator info -> isClosedFormDomainApply info || zip id
    | _ -> false

/// Over a body already split into its let list (CodeGen.genFuncBodyScoped):
/// the domain-map lets no value and no return reads.
let unreadDomainMapIdsOfLets (lets: (IRId * IRExpr) list) (retExpr: IRExpr) : Set<IRId> =
    let refs = System.Collections.Generic.HashSet<IRId>()
    for e in (lets |> List.map snd) @ [ retExpr ] do
        iterIRExpr (fun n -> match n with IRVar (id, _) -> refs.Add id |> ignore | _ -> ()) e
    lets
    |> List.choose (fun (id, v) ->
        if storesNothingUnread (fun _ -> false) id v && not (refs.Contains id) then Some id else None)
    |> Set.ofList

let unreadDomainMapIds (zip: IRId -> bool) (expr: IRExpr) : Set<IRId> =
    let refs = System.Collections.Generic.HashSet<IRId>()
    let candidates = System.Collections.Generic.HashSet<IRId>()
    iterIRExpr (fun e ->
        match e with
        | IRVar (id, _) -> refs.Add id |> ignore
        | IRLet (id, value, _) when storesNothingUnread zip id value -> candidates.Add id |> ignore
        | _ -> ()) expr
    candidates |> Seq.filter (fun id -> not (refs.Contains id)) |> Set.ofSeq

let forceBareCombinatorLets (zip: IRId -> bool) (expr: IRExpr) : IRExpr =
    forceBareCombinatorLetsExcept (Set.union (joinDeferrableIds expr) (unreadDomainMapIds zip expr)) expr

/// The RETURN half of the same rule (docs/plan-kernel-body-materialization.md
/// manifestation M-D, stage S4): **the callee forces**. A callable whose return
/// expression is a bare `IRApplyCombinator`/`IRComposeApply` gets an `IRCompute`,
/// so `function f(xs) = { xs <@> lambda(x) -> x * 2.0 }` materializes inside `f`
/// instead of returning
/// `BLADE_CODEGEN_ERROR_UNEVALUATED_COMPUTATION_USED_AS_VALUE`.
///
/// WHY "THE CALLEE FORCES" AND NOT "THE CALLER'S COMPUTE REACHES INSIDE".
/// Three measured facts (plan section 1, M-D) settle it: the emitted signature
/// is ALREADY `Array<double,1> f(...)`, so the ABI promises a materialized
/// array; laziness demonstrably never crosses a named-function boundary today
/// (`reduce(mk(a), (+))` and `mk(a) <&> mk2(a)` die with the same sentinel, so
/// there is no lazy return to preserve); and `compute` is idempotent at
/// inference, so a caller-side `f(a) |> compute` stays a legal no-op. Sinking
/// the caller's `compute` into the callee would instead make the return type
/// vary by call site -- a monomorphization axis with no payoff.
///
/// SPINE, not tree. A return leaf hides behind a let chain (`{ let s = ...;
/// xs <@> k }`), an `if`, or a `match`, so all three are followed to their
/// tails. `IRForRange` is deliberately NOT followed: a for-body's tail is a
/// statement, not a return value, and forcing there would materialize a fresh
/// array per iteration and discard it. Let RHSs are `forceBareCombinatorLets`'
/// business (S2) -- this pass only ever touches tail position, so running the
/// two in sequence is exactly "force every leaf on the statement spine".
///
/// A returned TUPLE or STRUCT is a value too (K10 finding F12, ledger G349):
/// each member is a return leaf of its own (`(xs <@> k, 1.0)`,
/// `P { a = xs <@> k, b = 1.0 }`), evaluated at the construction as `|>
/// compute` would be (formalism 10.2, "a tuple is a value"). The C++ lane
/// refused such a member (BL7004, "unevaluated computation used as value"),
/// and the LLVM lane a struct's; the interpreter evaluated it.
// WALKER: spine -- follows a callable's RETURN leaves (let / if / match tails, tuple and struct members); default expr = "not a bare map in return position", safe because a map nested under any other node is that node's operand, forced by its own consumer (forceValuePositions, the fold, the loop application) or refused by it
let rec forceReturnCombinator (expr: IRExpr) : IRExpr =
    // TAILCALLS-OFF: grows with the depth of the return spine (nested tuples, let chains); guarded by StackGuard.
    StackGuard.check "IR traversal" Blade.Ast.noSpan
    match expr with
    | IRApplyCombinator _ | IRComposeApply _ -> IRCompute expr
    | IRFunctorMap _ when IRLift.isArrayStage expr -> IRCompute expr
    | IRLet (id, value, body) -> IRLet (id, value, forceReturnCombinator body)
    | IRIf (c, t, e) -> IRIf (c, forceReturnCombinator t, forceReturnCombinator e)
    | IRMatch (scrut, cases) ->
        IRMatch (scrut, cases |> List.map (fun c -> { c with Body = forceReturnCombinator c.Body }))
    | IRTuple es ->
        let es' = es |> List.map forceReturnCombinator
        if List.forall2 (fun (a: IRExpr) b -> obj.ReferenceEquals (a, b)) es es' then expr else IRTuple es'
    | IRStructLit (n, fields) ->
        let fields' = fields |> List.map (fun (f, e) -> (f, forceReturnCombinator e))
        if List.forall2 (fun (_, a: IRExpr) (_, b) -> obj.ReferenceEquals (a, b)) fields fields' then expr
        else IRStructLit (n, fields')
    | _ -> expr

/// A BARE map at the end of a let chain -- the map itself, or the tail of a
/// block `{ let k = ..; xs <@> f }` -- forced; the chain's lets are kept.
// WALKER: spine -- follows a let chain to its final value; default e = "not a bare map", safe because the caller forces only a value whose consumer reads it whole and leaves anything else as written
let rec private forceMapTail (e: IRExpr) : IRExpr =
    // TAILCALLS-OFF: grows with the length of a let chain; guarded by StackGuard.
    StackGuard.check "IR traversal" Blade.Ast.noSpan
    match e with
    | IRApplyCombinator _ | IRComposeApply _ -> IRCompute e
    | IRLet (id, v, body) ->
        let body' = forceMapTail body
        if obj.ReferenceEquals (body', body) then e else IRLet (id, v, body')
    | _ -> e

/// K10 finding F12 (ledger G349): the VALUE POSITIONS whose consumer cannot
/// take a deferred map, forced where they stand.
///   * a CALL ARGUMENT (`g(xs <@> f)`, `g({ let k = ..; xs <@> f })`): the
///     callee's signature takes an array, and laziness never crosses a call
///     boundary ("the callee forces", S4 above); the LLVM lane already forced
///     such an argument at its position and the interpreter evaluated it, the
///     C++ lane refused it (BL7004). A synthesized loop application
///     (`IRApp(IRObjectFor ..)`, a broadcast) is NOT a call: its arguments are
///     the loop's operands and stay as written (they fuse).
///   * the operand of an eager fold that is a BLOCK ending in a map
///     (`reduce({ let k = ..; xs <@> f }, (+))`): the checker builds the fused
///     terminal only for a map written in place, so the block reached the
///     eager fold, which the C++ lane refused (BL7004). A map written in place
///     is the fused terminal (IRReduceCompute) and is not touched: forcing it
///     would lose the fusion.
/// Every other node is descended generically and kept when no child changes;
/// a callable body is reached through its own declaration (forceCallableBody).
let rec forceValuePositions (expr: IRExpr) : IRExpr =
    // TAILCALLS-OFF: grows with the depth of the IR expression; guarded by StackGuard (no span in IR: the driver reports the declaration).
    StackGuard.check "IR traversal" Blade.Ast.noSpan
    let expr' =
        match expr with
        | ExprShape ([], _) -> expr
        | ExprShape (children, rebuild) ->
            let children' = children |> List.map forceValuePositions
            if List.forall2 (fun (a: IRExpr) b -> obj.ReferenceEquals (a, b)) children children' then expr
            else rebuild children'
    match expr' with
    | IRAppAt (IRObjectFor _, _, _, _) -> expr'
    | IRAppAt (fn, args, retTy, loc) ->
        let args' = args |> List.map forceMapTail
        if List.forall2 (fun (a: IRExpr) b -> obj.ReferenceEquals (a, b)) args args' then expr'
        else IRAppAt (fn, args', retTy, loc)
    | IRReduce ((IRLet _ as arr), kernel, init) ->
        let arr' = forceMapTail arr
        if obj.ReferenceEquals (arr', arr) then expr' else IRReduce (arr', kernel, init)
    | _ -> expr'

/// The body passes a callable's lowered body gets, in the order their scopes
/// compose: S2 forces every bare combinator bound by a `let` anywhere in the
/// body, the value positions are forced (F12), then S4 forces the bare
/// combinator in each RETURN leaf.
let forceCallableBody (zip: IRId -> bool) (body: IRExpr) : IRExpr =
    forceReturnCombinator (forceValuePositions (forceBareCombinatorLets zip body))

/// The name of a zip no lambda lowered so far captured (forceCallableBody's `zip`; a body's own lambdas come first).
let private uncapturedZip (env: TypedLowerEnv) (id: IRId) : bool =
    env.Splices.NamedZips.Contains id
    && not (env.LiftedCallables |> Seq.exists (fun c -> c.Captures |> List.exists (fun cap -> cap.Id = id)))

/// A LOWERING REFUSAL: the program typechecked, but a construct sits in a
/// position lowering has no rule for (`rand.<fam>(...)` or `fill_random`
/// inside a function body, an array-typed `zero` as a return value, ...).
/// Coded BL6002 and spanned at the offending expression, so `blade check`
/// (which lowers after typechecking) and `blade emit` report it where it is
/// written -- it used to be a spanless message from a bare `failwith`.
let private refuseLowering (span: Span) (message: string) : 'a =
    raise (Blade.Diagnostics.BladeDiagnosticException
            (Blade.Diagnostics.mkError "BL6002" Blade.Diagnostics.PhIRValidate span message))

/// Where an assignment is written, for the refusals about it (IRAssignAt): the
/// assignment's own span, else -- a statement form carries none, nor does the
/// store beside a struct's checks -- from its target to its value.
let private assignmentLoc (own: Span) (lhs: TypedExpr) (rhs: TypedExpr) : SrcLoc =
    SrcLoc.Of (if own.StartLine > 0 then own else Blade.Ast.mergeSpan lhs.Span rhs.Span)

/// An internal lowering invariant broke (a shape typecheck should already have
/// refused reached lowering): BL9003, spanned where the span is known.
let private loweringIce (span: Span) (message: string) : 'a =
    raise (Blade.Diagnostics.BladeDiagnosticException
            ({ Blade.Diagnostics.Codes.ice message with Code = "BL9003"; Span = span }))

/// A `lo..hi` operand with a runtime bound: typecheck recorded its axis with
/// the anonymous unknown extent, and Lowering built the range itself with
/// `hi - lo`. The loop levels take their extent from the RECORDED operand
/// types, where the unknown names nothing to evaluate -- so carry the range's
/// own extent onto every recorded index type with that axis's id (the
/// operand's type and the shared co-iteration records alike).
let private alignRangeOperandExtents (arrays: IRExpr list) (arrayTypes: IRArrayType list)
                                     (shared: IRIndexType list) : IRArrayType list * IRIndexType list =
    let byId =
        if arrays.Length <> arrayTypes.Length then Map.empty
        else
            List.zip arrays arrayTypes
            |> List.choose (fun (a, at) ->
                match a, at.IndexTypes with
                | IRRange ([rix], _), [tix] when (match tix.Extent with IRParam ("?", 0, _) -> true | _ -> false) ->
                    Some (tix.Id, rix.Extent)
                | _ -> None)
            |> Map.ofList
    if Map.isEmpty byId then (arrayTypes, shared)
    else
        let fix (ix: IRIndexType) =
            match Map.tryFind ix.Id byId with
            | Some e -> { ix with Extent = e }
            | None -> ix
        (arrayTypes |> List.map (fun at -> { at with IndexTypes = at.IndexTypes |> List.map fix }),
         shared |> List.map fix)

/// A direct cell of a plain static virtual range is its ordinal plus the
/// offset, without a materialized iota. Zonk has already proved or guarded
/// the subscript, so retain that expression (including its guard) exactly
/// once. Limit this fold to static bounds: discarding a runtime range's
/// extent could otherwise discard evaluation of its upper-bound expression.
let private lowerRangeIndex (arr: IRExpr) (indices: IRExpr list) identity : IRExpr =
    match arr, indices with
    | IRRange ([ix], offset), [index]
        when ix.IxKind = IxKPlain && ix.Rank = 1
             && (match ix.Tag with Some t -> not (t.StartsWith haloWinTagPrefix) | None -> true)
             && (tryEvalIntIR ix.Extent).IsSome
             && (offset |> Option.forall (fun e -> (tryEvalIntIR e).IsSome)) ->
        let ordinal = IRUnaryOp (IRCast (ETInt64, SrcLoc.Nowhere), index)
        match offset |> Option.bind tryEvalIntIR with
        | Some n when n <> 0L ->
            IRBinOp (IRElementwise, IRAdd, IRLit (IRLitInt n), ordinal, SrcLoc.Nowhere)
        | _ -> ordinal
    | _ -> IRIndex (arr, indices, identity)

/// THE ZERO-LEVEL APPLY (gap G64; formalism §6, "a zero-level application is
/// a call"): `object_for(f) <@> y` where f takes every operand WHOLE (no
/// S-dimension level on any operand: `SDimsPerArray` all 0) and returns a
/// scalar has no loop to run -- its value is the ONE term f(y1, .., yk). It is
/// lowered to that call, once, before the C++ / LLVM / interpreter lanes
/// split, so every lane evaluates the same call (each operand bound whole,
/// the term evaluated exactly once, its value -- signed zero included -- the
/// result) and no lane carries a zero-level nest form of its own (the C++
/// nest used to leave the whole-operand parameter unbound, BL9002; the
/// interpreter's added the term to a zero accumulator). Fail closed: a
/// resolvable lifted kernel (`IRVar`), at least one operand, one kernel
/// parameter per operand, no co-iteration, no Reynolds, a scalar result;
/// anything else keeps `IRApplyCombinator`.
let isZeroLevelWholeArrayApply (info: TypedApplyInfo) (loweredKernel: IRExpr) : bool =
    (match loweredKernel with IRVar _ -> true | _ -> false)
    && (match info.Loop.Kind with TExprObjectFor _ -> true | _ -> false)
    && not (List.isEmpty info.Arrays)
    && info.SDimsPerArray.Length = info.Arrays.Length
    && info.SDimsPerArray |> List.forall ((=) 0)
    && info.KernelInputRanks.Length = info.Arrays.Length
    // each operand's KNOWN rank is the rank its parameter takes: the kernel
    // consumes it whole (a generic `T^2` operand of a rank-1 row kernel --
    // sql-group-by/054's `rowdots` -- is a row map, not a call)
    && info.ArrayTypes.Length = info.Arrays.Length
    && List.forall2 (fun (at: IRArrayTypeG<IRExpr>) (k: int) -> k > 0 && (at.IndexTypes |> List.sumBy _.Rank) = k)
           info.ArrayTypes info.KernelInputRanks
    && not info.IsCoIteration
    && not info.HasReynolds
    && (match stripUnits info.OutputType with IRTScalar _ -> true | _ -> false)

// The binop arm of lowerTypedExpr: an integer literal operand beside an Int32 partner.
// A literal operand beside a NON-literal Int32 partner stays a bare
// IRLitInt (see the TExprLit arm): `i32 + 1` emits as it always did.
let rec private lowerIsLitIntOperand (t: TypedExpr) =
    match t.Kind with
    | TExprLit (LitInt _) -> true
    | TExprUnaryOp (OpNeg, x) -> lowerIsLitIntOperand x
    | _ -> false
let private lowerIsI32Partner (t: TypedExpr) =
    not (lowerIsLitIntOperand t)
    && (match stripUnits t.Type with
        | IRTScalar ETInt32 -> true
        | ArrayElem a -> (match stripUnits a.ElemType with IRTScalar ETInt32 -> true | _ -> false)
        | _ -> false)
// WALKER: rule -- strips the Int32 cast around an int literal under negation; default e = "keep the cast", safe because lowerTypedExpr calls it only on a literal operand and the cast is the as-written form
let rec private lowerUnwrapI32Literal (e: IRExpr) =
    match e with
    | IRUnaryOp (IRCast (ETInt32, _), (IRLit (IRLitInt _) as lit)) -> lit
    | IRUnaryOp (IRNeg, inner) -> IRUnaryOp (IRNeg, lowerUnwrapI32Literal inner)
    | _ -> e
/// Lower a TypedExpr to IRExpr
let rec lowerTypedExpr (env: TypedLowerEnv) (texpr: TypedExpr) : IRExpr =
    // TAILCALLS-OFF: grows with the depth of nested expressions; guarded by StackGuard.
    StackGuard.check "lowering" texpr.Span
    if isUnseededSeed texpr then lowerUnseededSeed env texpr else
    match texpr.Kind with
    | TExprLit lit ->
        lowerTypedLiteral texpr lit

    | TExprWildcard ->
        // A wildcard `_` is a hole, not a value. It is only meaningful where a
        // context consumes it (a compound-index coordinate marks a free axis).
        // Reaching lowering means it was used where no context interpreted it.
        refuseLowering texpr.Span "wildcard `_` is not valid here: it can only appear as a compound-index coordinate (e.g. B((a, _, c))) or in a pattern"
    
    | TExprVar (name, varId, _) ->
        // Variant constructors without payload (e.g. North) have type IRTNamed
        // Variant constructors with payload (e.g. Some) have type FuncElem ([_], IRTNamed _)
        // Neither are bound in the lowering environment. Emit the name verbatim.
        let isVariantCtor =
            not (Map.containsKey name env.Variables) &&
            not (Map.containsKey name env.Functions) &&
            match texpr.Type with
            | IRTNamed _ -> true
            | FuncElem (_, IRTNamed _) -> true
            | _ -> false
        if isVariantCtor then IRParam (name, 0, texpr.Type)
        else IRVar (varId, texpr.Type)
    
    | TExprQualified names ->
        IRParam (String.concat "." names, 0, texpr.Type)
    
    | TExprBinOp (mode, op, left, right) ->
        let l = lowerTypedExpr env left
        let r = lowerTypedExpr env right
        // (the base of a power takes no width from its exponent, formalism 2.4: a literal base keeps its cast)
        let l = if mode = Elementwise && op <> OpCaret && lowerIsLitIntOperand left && lowerIsI32Partner right then lowerUnwrapI32Literal l else l
        let r = if mode = Elementwise && lowerIsLitIntOperand right && lowerIsI32Partner left then lowerUnwrapI32Literal r else r
        lowerTypedBinOp env mode op l r left right texpr.Type (SrcLoc.Of texpr.Span)
    
    | TExprUnaryOp (op, operand) ->
        lowerTypedUnary env texpr op operand
    
    | TExprApp (func, args) when
        (match func.Type, args with
         | IRTIdxTagged (_, IRefNamed tag), [_] -> tag.StartsWith("__halowin|")
         | _ -> false) ->
        lowerTypedHaloWindowRead env texpr func args

    | TExprApp (func, args) ->
        lowerTypedCall env texpr func args
    
    | TExprIndex (array, indices, identity) ->
        let arr = lowerTypedExpr env array
        let idxs = indices |> List.map (lowerTypedExpr env)
        lowerRangeIndex arr idxs identity
    
    | TExprTupleIndex (tuple, index) ->
        let tup = lowerTypedExpr env tuple
        // A LITERAL index into a real tuple is a static projection
        // (IRTupleProj, same as destructuring emits) -- the checker's
        // cumulant(d, k) arm produces this shape once Dist has zonk-erased
        // to IRTTuple. Everything else stays on the poly-pack path.
        match tuple.Type, index.Kind with
        | IRTTuple _, TExprLit (LitInt n) -> IRTupleProj (tup, int n, false)
        | _ ->
            let idx = lowerTypedExpr env index
            IRPolyIndex (tup, idx)
    
    | TExprPolyTail (pack, drop) ->
        IRPolyTail (lowerTypedExpr env pack, drop)

    | TExprField (obj, field, _) ->
        let o = lowerTypedExpr env obj
        IRFieldAccess (o, field)
    
    | TExprLambda info ->
        lowerTypedLambda env info
    
    | TExprLet (name, varId, value, body) ->
        noteSpliceProducer env varId value
        let v = lowerBoundValue env name value
        let env' = bindTypedVar name varId env
        let b = lowerTypedExpr env' body
        IRLet (varId, v, b)
    
    | TExprMatch (scrutinee, cases) ->
        let scrut = lowerTypedExpr env scrutinee
        let cases' = cases |> List.map (lowerTypedMatchCase env)
        IRMatch (scrut, cases')
    
    | TExprIf (cond, thenBr, elseBr) ->
        IRIf (lowerTypedExpr env cond, lowerTypedExpr env thenBr, lowerTypedExpr env elseBr)
    
    | TExprTuple exprs ->
        IRTuple (exprs |> List.map (lowerTypedExpr env))
    
    | TExprComplexLit (re, im) ->
        // Lower to IRComplex, not IRTuple: complex is a scalar at IR level,
        // and flattening to a tuple of floats would let downstream code
        // reshape it as part of the surrounding rank, producing wrong-rank
        // arrays.
        IRComplex (lowerTypedExpr env re, lowerTypedExpr env im)

    | TExprFma (a, b, c) ->
        IRFma (lowerTypedExpr env a, lowerTypedExpr env b, lowerTypedExpr env c)
    
    | TExprArrayLit (elems, arrTy) ->
        let es = elems |> List.map (lowerTypedExpr env)
        IRArrayLit (es, arrTy)
    
    | TExprMethodFor info ->
        let arrays = info.Arrays |> List.map (lowerTypedExpr env)
        let (arrayTypes, shared) = alignRangeOperandExtents arrays info.ArrayTypes info.SharedIndexTypes
        IRMethodFor {
            Arrays = arrays
            Identities = info.Identities
            ArrayTypes = arrayTypes
            SDimsPerArray = info.SDimsPerArray
            TotalSDims = info.TotalSDims
            SharedIndexTypes = shared
        }
    
    | TExprObjectFor info ->
        IRObjectFor {
            Kernel = lowerTypedExpr env info.Kernel
            CommGroups = info.CommGroups
            InputRanks = info.InputRanks
            OutputRank = info.OutputRank
        }
    
    | TExprApply info when info.IsComposeApply ->
        // Slot-inverted compose application: `(o1 >>@ o2) <@> A`. TypeCheck
        // flagged this with IsComposeApply = true, storing the input arrays
        // in both `info.Arrays` and (redundantly) `info.Kernel`; the IR
        // form `IRComposeApply` carries them only in `InputArrays`.
        IRComposeApply {
            Composition = lowerTypedExpr env info.Loop
            InputArrays = info.Arrays |> List.map (lowerTypedExpr env)
            OutputType = info.OutputType
        }

    | TExprApply info ->
        lowerTypedApply env texpr info
    
    | TExprBind (l, r) ->
        IRBind (lowerTypedExpr env l, lowerTypedExpr env r)
    
    | TExprParallel (l, r) ->
        IRParallel (lowerTypedExpr env l, lowerTypedExpr env r, None)
    
    | TExprFusion (l, r) ->
        IRFusion (lowerTypedExpr env l, lowerTypedExpr env r)
    
    | TExprFunctorMap (f, c) ->
        IRFunctorMap (lowerTypedExpr env f, lowerTypedExpr env c)
    
    | TExprChoice (l, r) ->
        IRChoice (lowerTypedExpr env l, lowerTypedExpr env r)

    | TExprFallback (l, r) ->
        IRFallback (lowerTypedExpr env l, lowerTypedExpr env r)
    
    | TExprCompose (op, l, r) ->
        let lIR = lowerTypedExpr env l
        let rIR = lowerTypedExpr env r
        match op with
        | OpComposeObj -> IRComposeObj (lIR, rIR)
        | OpComposeMeth -> IRComposeMeth (lIR, rIR)
        | _ -> IRCompose (lIR, rIR)
    
    | TExprRange indexTypes ->
        IRRange (indexTypes, None)

    | TExprDotDot (lo, hi) ->
        lowerTypedDotDot env lo hi
    
    | TExprReverse indexType ->
        IRVirtualReverse indexType
    
    
    | TExprZip exprs ->
        IRZip (exprs |> List.map (lowerTypedExpr env))
    
    | TExprStack exprs ->
        IRStack (exprs |> List.map (lowerTypedExpr env))

    | TExprJoin (exprs, dim) ->
        IRJoin ((exprs |> List.map (lowerTypedExpr env)), dim)

    | TExprSubset (array, dim, lo, hi) ->
        IRSubset (lowerTypedExpr env array, dim, lowerTypedExpr env lo, lowerTypedExpr env hi)
    
    | TExprPure e ->
        IRPure (lowerTypedExpr env e)
    
    | TExprCompute e ->
        lowerTypedCompute env texpr e
    
    | TExprRead e ->
        // |> read will force the deferred provider read that load_as
        // produces; until that exists, reading lowers to the operand itself
        // (a no-op).
        lowerTypedExpr env e

    | TExprFillRandom _ ->
        // Only meaningful as an annotated top-level let-binding value, where
        // TDeclLet intercepts it (needs the binding's array type for the
        // shape, records it in RandomInits). Reaching here means it was used
        // inline / in a nested let, which has no annotation to supply the shape.
        refuseLowering texpr.Span "fill_random(mod) is only valid as an annotated top-level let-binding value (let A: Array<..> = fill_random(mod))"

    // ONE ADDRESSED SAMPLE (`__rand_sample_at`, the cell of an `_at` draw's
    // inline map -- D13): a pure function of (key, stream, sample index,
    // parameters), so it is an ordinary scalar expression.
    | TExprRandGen (kind, key, pars, weights, Some (stream, index), [], None) ->
        IRRandAt (kind,
                  [ lowerTypedExpr env key; lowerTypedExpr env stream; lowerTypedExpr env index ]
                  @ (pars |> List.map (lowerTypedExpr env)),
                  weights |> Option.map (fun (w, n) -> (lowerTypedExpr env w, n)))
    // An ADDRESSED draw anywhere but a top-level `let` (which TDeclLet
    // intercepts into the fill): its samples as the map TypeCheck built.
    | TExprRandGen (_, _, _, _, Some _, _, Some inl) -> lowerTypedExpr env inl
    | TExprRandGen _ ->
        // A SEQUENCED draw is materialized only as a top-level let-binding
        // value, where TDeclLet intercepts it (records the kind/key/params in
        // RandomInits, allocates the self-typed array): its samples depend on
        // the order they are drawn in. Reaching here means it was used inline
        // / nested.
        refuseLowering texpr.Span "a sequenced rand.<fam>(...) draw is only valid as a top-level let-binding value (let A = rand.uniform(key, n)); inside a function, use the addressed family (rand.uniform_at(key, stream, offset, n) -- each sample a pure function of its address), or draw at top level and pass the array in"

    // Anywhere but as the whole value of a top-level `let`, which TDeclLet records beside the module.
    | TExprCompound (dense, mask) ->
        IRFiltered (lowerTypedExpr env dense, lowerTypedExpr env mask, texpr.Type)
    | TExprSparse (values, keys) ->
        IRFiltered (lowerTypedExpr env values, lowerTypedExpr env keys, texpr.Type)

    | TExprGuard (cond, body) ->
        IRGuard (lowerTypedExpr env cond, lowerTypedExpr env body)
    
    | TExprMask (array, pred) ->
        IRMask (lowerTypedExpr env array, lowerTypedExpr env pred)
    
    | TExprIntersect (a, b) ->
        IRIntersect (lowerTypedExpr env a, lowerTypedExpr env b)
    
    | TExprUnion (a, b) ->
        IRUnion (lowerTypedExpr env a, lowerTypedExpr env b)
    
    | TExprUnique a ->
        IRUnique (lowerTypedExpr env a)
    
    | TExprContains (a, v) ->
        IRContains (lowerTypedExpr env a, lowerTypedExpr env v)

    | TExprDisplayEmit (head, quoted, data, metaTail, idOpt) ->
        IRDisplayEmit (head, quoted, lowerTypedExpr env data, metaTail,
                       idOpt |> Option.map (lowerTypedExpr env))

    | TExprDisplayJson (rank, data, mask) ->
        IRDisplayJson (rank, lowerTypedExpr env data, mask |> Option.map (lowerTypedExpr env))

    | TExprDisplayNum data ->
        IRDisplayNum (lowerTypedExpr env data)

    | TExprDisplayStr data ->
        IRDisplayStr (lowerTypedExpr env data)
    
    | TExprGroupBy (values, grouping) ->
        IRGroupBy (lowerTypedExpr env values, lowerTypedExpr env grouping)
    
    | TExprGroupKeys keys ->
        IRGroupKeys (keys |> List.map (lowerTypedExpr env))

    | TExprGroupBucket grouping ->
        IRGroupBucket (lowerTypedExpr env grouping)

    | TExprSegments (_, offsets, labels) ->
        IRSegments (offsets, labels)

    | TExprSegmentsGrid (_, bounds) ->
        IRSegmentsGrid bounds

    | TExprUngroupGrid (grouped, sources, bounds) ->
        IRUngroupGrid (lowerTypedExpr env grouped, sources, bounds)

    | TExprUngroup (grouped, source) ->
        IRUngroup (lowerTypedExpr env grouped, source)

    | TExprUngroupRows (rows, offsets, source) ->
        IRUngroupRows (rows |> List.map (lowerTypedExpr env), offsets, source)
    
    | TExprSort (array, key) ->
        IRSort (lowerTypedExpr env array, lowerTypedExpr env key)
    
    | TExprReduce (array, kernel, init) ->
        lowerTypedReduce env array kernel init

    | TExprProdSum args ->
        IRProdSum (args |> List.map (lowerTypedExpr env))

    | TExprTranspose (array, dim1, dim2) ->
        IRTranspose (lowerTypedExpr env array, dim1, dim2)
    | TExprDecompact (array, dim) ->
        IRDecompact (lowerTypedExpr env array, dim)
    | TExprGram (left, right, isSameArray) ->
        IRGram (lowerTypedExpr env left, lowerTypedExpr env right, isSameArray)
    | TExprGramApply (left, right, vec) ->
        IRGramApply (lowerTypedExpr env left, lowerTypedExpr env right, lowerTypedExpr env vec)
    | TExprMatmul (left, right) ->
        IRMatmul (lowerTypedExpr env left, lowerTypedExpr env right)
    | TExprEigh operand ->
        IREigh (lowerTypedExpr env operand)
    | TExprLu matrix ->
        IRLu (lowerTypedExpr env matrix)
    | TExprLuSolve (lu, piv, rhs, t) ->
        IRLuSolve (lowerTypedExpr env lu, lowerTypedExpr env piv, lowerTypedExpr env rhs, t)
    | TExprSolve (matrix, rhs) ->
        IRSolve (lowerTypedExpr env matrix, lowerTypedExpr env rhs)
    | TExprArrayNegate array ->
        IRArrayNegate (lowerTypedExpr env array)
    | TExprArrayConjugate array ->
        IRArrayConjugate (lowerTypedExpr env array)
    
    | TExprExtents array ->
        lowerTypedExtents env array
    
    | TExprZero ->
        lowerTypedZero texpr
    
    | TExprReynolds (kernel, isAntisym) ->
        IRReynolds (lowerTypedExpr env kernel, isAntisym)
    
    | TExprArity paramName ->
        IRArity (None, paramName)
    
    | TExprRank e ->
        lowerTypedRank env e
    
    | TExprStruct (typeName, fields) ->
        IRStructLit (typeName, fields |> List.map (fun (fname, e) -> fname, lowerTypedExpr env e))
    
    | TExprBlock (stmts, finalExpr) ->
        lowerTypedBlock env stmts finalExpr
    
    | TExprAssign (lhs, rhs) ->
        IRAssignAt (lowerTypedExpr env lhs, lowerTypedExpr env rhs, assignmentLoc texpr.Span lhs rhs)

    | TExprConstraintCheck (cond, code, message) ->
        // Carry the constraint's source span into IR so the runtime panic
        // can report file:line. texpr is the whole node in hand.
        IRConstraintCheck (lowerTypedExpr env cond, code, message, texpr.Span)

    | TExprBreakIf cond ->
        IRBreakIf (lowerTypedExpr env cond)
    
    | TExprSequence exprs ->
        // sequence(c1, c2, ..., cn) -> IRSequence (flat n-ary parallel)
        let lowered = exprs |> List.map (lowerTypedExpr env)
        match lowered with
        | [] -> IRLit IRLitUnit
        | [single] -> single
        | _ -> IRSequence lowered
    
    | TExprReplicate (count, body) ->
        let loweredBody = lowerTypedExpr env body
        let n =
            match count.Kind with
            | TExprLit (LitInt v) -> int v
            | _ -> 1  // fallback (TypeCheck should have caught this)
        IRSequence (List.replicate n loweredBody)
    
    | TExprAlign (exprs, specOpt) ->
        let spec =
            match specOpt with
            | Some s -> { IR.AlignSpec.Offsets = s.Offsets; Boundary = lowerBndMode s.Boundary }
            | None -> { IR.AlignSpec.Offsets = []; Boundary = IR.BndShrink }
        IRAlign (exprs |> List.map (lowerTypedExpr env), spec)
    
    | TExprSection op ->
        lowerTypedSection env op texpr.Type
    
    | TExprPartialApp (op, arg, isLeft) ->
        lowerTypedPartialApp env op (lowerTypedExpr env arg) isLeft texpr.Type

and private lowerTypedHaloWindowRead env (_texpr: TypedExpr) (func: TypedExpr) (args: TypedExpr list) : IRExpr =
    // halo window read: w(o). `w` is bound to the true CENTER ordinal by
    // the underlying range slot's VirtualRange peel (int64 w = i +
    // startOffset), so the neighbor ordinal is (w + o); BndShrink
    // guarantees in-bounds. Dense inner ("__halowin|d:"): the ordinal IS
    // the index, plain add. Compound inner ("__halowin|c:"): the
    // neighbor is the (w+o)-th PRESENT cell; IRHaloUnhash renders its
    // coordinate through the peel-emitted cidx alias, and the offset
    // must be an integer literal (nothing else can be proven in-reach).
    let tag = match func.Type with IRTIdxTagged (_, IRefNamed t) -> t | _ -> ""
    let f = lowerTypedExpr env func
    let offArg = List.head args
    if tag.StartsWith "__halowin|c:" then
        let staticOff =
            match offArg.Kind with
            | TExprLit (LitInt n) -> Some n
            | TNegIntLit n -> Some (-n)
            | _ -> None
        match staticOff with
        | Some o -> IRHaloUnhash (f, o)
        // Unreachable from a checked program: TypeCheck's window-read
        // walk (haloExtentClash's checkSite) refuses a non-literal
        // offset over a compound inner with a spanned diagnostic. Kept
        // as the invariant it now is.
        | None -> loweringIce offArg.Span "halo window read over a masked domain reached lowering with a non-literal offset (TypeCheck.checkSite should have refused it)"
    else
        IRBinOp (IRElementwise, IRAdd, f, lowerTypedExpr env offArg, SrcLoc.Nowhere)

and private lowerTypedLiteral (texpr: TypedExpr) lit : IRExpr =
    // An Int32-TYPED integer literal (round 6: the default of a literal
    // that fits Int32, or one adapted to Int32) carries its width into the
    // IR as a cast -- IRLitInt has no width and types Int64 -- so
    // exprTypeIfKnown, HM instance selection and every lane agree with the
    // checker (`inc(5)` is an Int32 instance). A bare operand of an
    // elementwise binop beside an Int32 partner is unwrapped again below
    // (IR's own "a literal adapts" rule types it there).
    // An arity-polymorphic scalar base arm can carry its declared
    // array result type. It still produces one scalar, at that array's
    // element width, rather than falling back to a wide literal.
    let literalTy = match texpr.Type with ArrayElem a -> a.ElemType | ty -> ty
    match lit, literalTy with
    | LitInt n, AnyPrimElem (ETNat32 | ETNat64 as et) -> IRUnaryOp (IRCast (et, SrcLoc.Nowhere), IRLit (IRLitInt n))
    | LitInt n, AnyPrimElem ETInt32 -> IRUnaryOp (IRCast (ETInt32, SrcLoc.Nowhere), IRLit (IRLitInt n))
    // R19 (lane a2): a float literal whose SPELLING its double cannot hold
    // (`1e400`, a nonzero `1e-400`; Ast.DegenerateFloatLiterals) is typed
    // Float64 and keeps that width: an explicit Float64 cast carrying the
    // literal's span, so the per-instance narrowing (IRMono's
    // adaptFloatLiteralsModule) never narrows it -- it refuses it there.
    | LitFloat f, AnyPrimElem ETFloat64 when DegenerateFloatLiterals.isDegenerate texpr.Span ->
        IRUnaryOp (IRCast (ETFloat64, SrcLoc.Of texpr.Span), IRLit (IRLitFloat f))
    | _ -> IRLit (lowerLiteralValued lit literalTy)

and private lowerTypedUnary env (texpr: TypedExpr) op (operand: TypedExpr) : IRExpr =
    let e = lowerTypedExpr env operand
    match op with
    | OpNeg -> IRUnaryOp (IRNeg, e)
    | OpNot -> IRUnaryOp (IRNot, e)
    | OpConj -> IRUnaryOp (IRConj, e)
    | OpReal -> IRUnaryOp (IRReal, e)
    | OpImag -> IRUnaryOp (IRImag, e)
    | OpArg -> IRUnaryOp (IRArg, e)
    | OpMath name -> IRUnaryOp (IRMath (markMath env.InRepro name), e)
    | OpCast name ->
        // The name is a numericCastTargets key (TypeCheck's cast arm) or a
        // type variable (inferTypeVarCast); a cast target is resolved to its
        // element type here, where Types.fs is in scope.
        match Blade.Types.castTargetOf name with
        | Some et -> IRUnaryOp (IRCast (et, SrcLoc.Of texpr.Span), e)
        // A TYPE-VARIABLE cast (`T(n)` in a generic body, TypeCheck's inferTypeVarCast): its target is the
        // instance's element, carried open until monomorphization resolves it (IR.typeVarCastCarrier).
        | None -> typeVarCastCarrier e operand.Type texpr.Type (SrcLoc.Of texpr.Span)

/// The arguments of a call of a generic function, each whose IR node carries no
/// type (`h(p.a)`, `h(prodsum(x, y))`: exprTypeIfKnown) bound to a name that
/// does -- when it is the only one to say what a variable of the signature is.
/// Specialization reads the instance off the arguments (IRMono.hmArgType), and
/// the checker knows it. A form over open operands is left: once the caller's
/// own instance settles them, specialization reads its type there.
and private argumentsNamingTheInstance env (calleeTy: IRType) (args: TypedExpr list) (lowered: IRExpr list) : IRExpr list =
    match calleeTy with
    | FuncElem (ps, _) when ps.Length = lowered.Length && ps |> List.exists (fun p -> not (IRMono.collectInferIds p).IsEmpty) ->
        let answered (arg: TypedExpr) (a: IRExpr) =
            (IRMono.hmArgType a).IsSome
            || (match a with
                | IRBinOp _ | IRUnaryOp _ | IRGuard _ | IRChoice _ | IRFallback _ | IRFunctorMap _ | IRCompute _ ->
                    not (IRMono.collectInferIds arg.Type).IsEmpty
                | _ -> false)
        let known =
            List.zip3 ps args lowered |> List.fold (fun acc (p, arg, a) ->
                if answered arg a then Set.union acc (IRMono.collectInferIds p) else acc) Set.empty
        List.zip3 ps args lowered |> List.map (fun (p, arg, a) ->
            match arg.Type with
            | AnyPrimElem _ | ArrayElem _ | IRTNamed _ | IRTTuple _
                    when not (answered arg a) && not (Set.isSubset (IRMono.collectInferIds p) known) ->
                let id = env.Builder.FreshId()
                IRLet (id, a, IRVar (id, arg.Type))
            | _ -> a)
    | _ -> lowered

and private lowerTypedCall env (texpr: TypedExpr) (func: TypedExpr) (args: TypedExpr list) : IRExpr =
    let f = lowerTypedExpr env func
    let as' = args |> List.map (lowerTypedExpr env) |> argumentsNamingTheInstance env func.Type args
    // If TypeCheck pinned the function position to an array type (e.g.
    // after buildApplyInfo unified a kernel param to Array<T, N>), the
    // application is structurally an index, not a function call.
    // Dispatching here (rather than leaving it to a codegen-time
    // workaround) makes the body's shape correct regardless of whether
    // the lambda is inlined or lifted to a top-level function.
    match func.Type with
    | ArrayElem _ -> lowerRangeIndex f as' None
    | _ ->
        // The call's span, for the opt-in kept inline's BL7005 (G69).
        (match f with IRVar (fid, _) -> Optimize.CallSpanTable.record fid as' texpr.Span | _ -> ())
        IRAppAt (f, as', texpr.Type, SrcLoc.Of texpr.Span)

and private lowerTypedApply env (texpr: TypedExpr) (info: TypedApplyInfo) : IRExpr =
    // Canonical apply. Symmetry info already computed during type
    // checking. Lift the kernel ONCE and reuse the lifted IRVar for the
    // loop-provenance IRObjectFor.Kernel, rather than re-lowering
    // info.Loop's embedded kernel: TypeCheck stores the same eta-lambda
    // in both info.Kernel and (inside) info.Loop's object_for, and
    // lowering both used to mint two identical __lambda_N callables,
    // each anchoring its own arity/HM specialization chain (the HM
    // clone path bypasses spec dedup) -- producing duplicate C++
    // definitions once multiple arities of a recursive poly kernel are
    // specialized. The Loop kernel is codegen-dead for a canonical apply
    // (genApplyCombinator reads only info.Kernel), so sharing the single
    // lifted id is safe and lets the existing dedup collapse the chains.
    let loweredKernel = lowerTypedExpr env info.Kernel
    let loweredLoop =
        match info.Loop.Kind, loweredKernel with
        | TExprObjectFor ofInfo, IRVar _ ->
            IRObjectFor {
                Kernel = loweredKernel
                CommGroups = ofInfo.CommGroups
                InputRanks = ofInfo.InputRanks
                OutputRank = ofInfo.OutputRank
            }
        | _ -> lowerTypedExpr env info.Loop
    let arrays = info.Arrays |> List.map (lowerTypedExpr env)
    if isZeroLevelWholeArrayApply info loweredKernel then
        // G64: a ZERO-LEVEL scalar apply IS the call (see
        // isZeroLevelWholeArrayApply). Lowered here, before the lanes
        // split, so the C++ lane, the LLVM lane and the interpreter all
        // evaluate the same `f(operands)` -- one term, the operands whole.
        IRAppAt (loweredKernel, arrays, info.OutputType, SrcLoc.Of texpr.Span)
    else
    let (arrayTypes, shared) = alignRangeOperandExtents arrays info.ArrayTypes info.SharedIndexTypes
    noteSpliceCopy env texpr loweredKernel info.Arrays arrays
    IRApplyCombinator {
        Loop = loweredLoop
        Kernel = loweredKernel
        Arrays = arrays
        Identities = info.Identities
        ArrayTypes = arrayTypes
        SharedIndexTypes = shared
        SymcomStates = info.SymcomStates
        TriangularLevels = info.TriangularLevels
        SDimsPerArray = info.SDimsPerArray
        KernelInputRanks = info.KernelInputRanks
        KernelOutputRank = info.KernelOutputRank
        KernelTDims = info.KernelTDims
        SpeedupFactor = info.SpeedupFactor
        ReynoldsSpeedup = info.ReynoldsSpeedup
        HasReynolds = info.HasReynolds
        OutputType = info.OutputType
        AlgebraRequest = info.AlgebraRequest
        IsCoIteration = info.IsCoIteration
    }

and private lowerTypedDotDot env (lo: TypedExpr) (hi: TypedExpr) : IRExpr =
    let loIR = lowerTypedExpr env lo
    let hiIR = lowerTypedExpr env hi
    // Static bounds arrive as literals (inferExpr's ExprDotDot arm folds
    // them), so the extent is a literal too.
    let extentExpr =
        match loIR, hiIR with
        | IRLit (IRLitInt a), IRLit (IRLitInt b) -> IRLit (IRLitInt (b - a))
        | _ -> IRBinOp (IRElementwise, IRSub, hiIR, loIR, SrcLoc.Nowhere)
    let idx = {
        Id = env.Builder.FreshId()
        Rank = 1
        Extent = extentExpr
        Symmetry = SymNone
        Tag = Some "__anon"; IxKind = IxKPlain
        Kind = SDimension
        Dependencies = []
    }
    let offset =
        match loIR with
        | IRLit (IRLitInt 0L) -> None
        | _ -> Some loIR
    IRRange ([idx], offset)

and private lowerTypedCompute env (texpr: TypedExpr) (e: TypedExpr) : IRExpr =
    // ALREADY-EAGER FOLD: `|> compute` over a form that materializes on its
    // own is the identity, and the IRCompute wrapper actively HIDES it.
    // The bracketed outer product `A [op] B` lowers (lowerTypedBinOp's
    // both-operands-are-arrays branch) to a completed application
    // `IRApp(IRObjectFor kernel, [IRTuple [A; B]])`, which genBinding's
    // IRApp(IRObjectFor) arm and genFuncBody's hoistLoopApps both expand
    // into a real loop nest. Wrapped in IRCompute it instead reaches
    // genComputeBinding, which dispatches only the deferred combinator
    // shapes and otherwise falls through to genScalarBinding -- rendering
    // the loop object as the LOOP_OBJECT_USED_AS_VALUE sentinel. Drop the
    // no-op wrapper so the existing expansion paths see the application.
    // Narrow on purpose: only the BARE application folds; IRLet-wrapped
    // forms (the broadcast path's hoisted scalar) already work as-is.
    //
    // CONSTANT-FILL FOLD: `replicate(N, pure(lit)) |> compute` with a
    // concrete count and a literal body is exactly an N-element array
    // literal -- lower it as IRArrayLit so it rides the array-literal
    // machinery everywhere (the general IRSequence realization is
    // main-body-only). Non-literal counts and non-constant bodies keep
    // the general combinator path.
    let computeWrap (x: IRExpr) =
        match x with
        | IRApp (IRObjectFor _, _, _) -> x
        // A literal array is already materialized. Numeric array casts
        // keep a Compute boundary during typing so literal adaptation
        // cannot change their explicit width; the lowered array now
        // carries that fixed element type itself. Expose it to the
        // ordinary literal-argument hoister before expression emission.
        | IRArrayLit _ -> x
        // `let h = lambda(c) -> m <@> k |> compute` forces the lambda, which is a
        // value already: bound plain, the name stands for its callable (gap G705)
        | IRVar _ when e.Kind.IsTExprLambda -> x
        | _ -> IRCompute x
    (match e.Kind with
     | TExprReplicate (cnt, body) ->
         (match cnt.Kind, body.Kind, texpr.Type with
          | TExprLit (LitInt n), TExprPure inner, ArrayElem arrTy
                when n >= 0L && n <= 1_000_000L
                     && (match inner.Kind with TExprLit _ -> true | _ -> false) ->
              let copies = List.replicate (int n) (lowerTypedExpr env inner)
              IRArrayLit (copies, arrTy)
          | _ -> computeWrap (lowerTypedExpr env e))
     | TExprApply _ ->
         // A zero-level apply lowers to its scalar call (G64,
         // isZeroLevelWholeArrayApply): `|> compute` of that value is
         // the value, so no wrapper.
         (match lowerTypedExpr env e with
          | IRApp (IRVar _, _, _) as call -> call
          | other -> computeWrap other)
     | _ -> computeWrap (lowerTypedExpr env e))

and private lowerTypedReduce env (array: TypedExpr) (kernel: TypedExpr) (init: TypedExpr option) : IRExpr =
    (match array.Kind, init with
     // Fused reduction terminal: the checker spliced a RESOLVED deferred
     // computation (plain apply or canonical fusion tree) as the child
     // and always filled the seed (tryInferReduceCompute). Fold without
     // materializing -- codegen emits one nest with scalar accumulators.
     | (TExprApply _ | TExprFusion _), Some seed ->
        IRReduceCompute (lowerTypedExpr env array, lowerTypedExpr env kernel,
                         lowerTypedExpr env seed)
     // The KEPT SPINE NAME (gap G235 (a), TypedAst.markKeptSpine): the
     // checker kept the spine variable (the marked wrapper's child) because
     // a capture of the fold kernel or a seed cell read forces it under its
     // own name; the fused terminal folds that snapshot.
     | TExprCompute ({ Kind = TExprVar _ } as spine), Some seed when array.Span = keptSpineSpan ->
        IRReduceCompute (lowerTypedExpr env spine, lowerTypedExpr env kernel,
                         lowerTypedExpr env seed)
     | _ ->
        let srcIR = lowerTypedExpr env array
        let kernelIR = lowerTypedExpr env kernel
        let initIR = init |> Option.map (lowerTypedExpr env)
        match srcIR with
        | IRArrayLit _ ->
            // Array-LITERAL source (`reduce([a, b, c], op)`): the fold
            // codegen NAMES its source (extents + element reads), which
            // an inline literal cannot provide -- bind it to a fresh id.
            let srcId = env.Builder.FreshId()
            IRLet (srcId, srcIR, IRReduce (IRVar (srcId, array.Type), kernelIR, initIR))
        | _ -> IRReduce (srcIR, kernelIR, initIR))

and private lowerTypedExtents env (array: TypedExpr) : IRExpr =
    // Rank-1: a single IRExtent (arr, 0). Rank-N: a tuple of
    // IRExtent (arr, i) for i in 0..N-1.
    let arr' = lowerTypedExpr env array
    match array.Type with
    // extents(gk): the grouping's per-group sizes. Not an IRExtent at all --
    // the answer is an ARRAY (one length per group), read straight off the
    // CSR offsets with no values gathered.
    | IRTGroupKeys _ -> IRGroupSizes arr'
    | ArrayElem arrTy when arrTy.IndexTypes.Length = 1 ->
        IRExtent (arr', 0)
    | ArrayElem arrTy ->
        let n = arrTy.IndexTypes.Length
        IRTuple (List.init n (fun i -> IRExtent (arr', i)))
    | _ ->
        // Typecheck should have rejected -- degenerate fallback rather
        // than crash; the IR validator will catch oddities.
        IRExtent (arr', 0)

and private lowerTypedZero (texpr: TypedExpr) : IRExpr =
    // Lower to type-appropriate zero literal based on resolved type
    // (through a unit annotation or index tag, which erase; a complex
    // zero is built at its own width -- the untyped `0` it used to be
    // has no `complex + int` overload in C++ and no value in the
    // interpreter).
    match zeroLiteralOf texpr.Type with
    | Some lit -> lit
    | None ->
    match texpr.Type with
    // A GENERIC zero (`a + zero` in `addz(a: T^0)`: inferBinOp bound
    // the zero to T) has no literal yet -- a `0.0` here was every
    // instance's zero, `int64 + double` at an Int64 one (g++ -Werror,
    // BL9002). Keep the type on the node: HM monomorphization
    // substitutes it per instance, and resolveTypedZerosModule turns it
    // into that instance's literal (a variable still open there takes
    // the old Float64 default).
    | IRTInfer _ | IRTUnitAnnotated (IRTInfer _, _) -> IRZero texpr.Type
    | ArrayElem _ ->
        // An array-typed zero that reached lowering sits in a position
        // the binding-site materialization (inferLetBindingValue's zero
        // arm) does not cover -- emitting IRZero here would render as a
        // scalar `0` under an array type (a null pointer). Fail loudly.
        refuseLowering texpr.Span "zero at an array type is only materialized at an annotated let binding (`let A: Array<...> = zero`). In other positions (a function's return expression, a call argument), bind it first: `let z: Array<...> = zero` and use `z`."
    | other -> IRZero other  // a struct / tuple zero: IRMono.resolveTypedZerosModule gives it its value (IR.zeroValueOf)

and private lowerTypedRank env (e: TypedExpr) : IRExpr =
    // Resolve rank statically from the typed expression's type -- but
    // ONLY when the type is actually resolved. Inside a generic body an
    // abstract parameter's type is still an inference var here, and the
    // old blanket `| _ -> 0` fallback baked `IRLit 0` into the body that
    // every HM specialization then shared: `match rank(x)` answered the
    // rank-0 arm at every rank, silently. An unresolved operand now
    // lowers to the SYMBOLIC IRRank (every lane already handles it), and
    // the constant-match fold resolves it per specialization, once the
    // clone's types are concrete (IRMono.foldConstIntMatch).
    let rec rankOfType (t: IRType) : int option =
        match t with
        | ArrayElem at -> Some (at.IndexTypes |> List.sumBy _.Rank)
        | IRTInfer _ -> None
        | IRTUnitAnnotated (inner, _) -> rankOfType inner
        | _ -> Some 0
    (match rankOfType e.Type with
     | Some rank -> IRLit (IRLitInt (int64 rank))
     | None -> IRRank (lowerTypedExpr env e))

/// THE SEED OF AN UNSEEDED FOLD (gap G74; TypedAst.unseededSeedSpan marks the
/// checker's synthesized `(+)` seed). An unseeded fold's value is the left
/// fold of its cells. The mark becomes the IR node `IRUnseededSeed (base,
/// type, inRepro)` -- the BASE seed lowered exactly as before, and whether the
/// fold sits in a `where repro` body -- which carries the provenance through
/// monomorphization to `resolveUnseededSeedsModule` (before the optimizer):
/// once the producer's effects and the fold's effective licence are known, it
/// gives every OBLIGATORILY SERIAL route the EXACT `(+)` identity
/// (IR.addIdentityLiteralOf: `-0.0`, `-0.0f`, `(-0.0, -0.0)`, `0`), so every
/// form that keeps the seed (the walk's row callable, the ordered scatter,
/// the row-owned pull, the row action, the strict cell chains, the
/// interpreter) runs the head-peeled chain bit for bit (formalism 2.4's
/// identity insertion), and every licensed route the base seed byte for byte
/// (the licence's signed zero, G40).
and lowerUnseededSeed env (texpr: TypedExpr) : IRExpr =
    let baseSeed = lowerTypedExpr env { texpr with Span = Blade.Ast.noSpan }
    IRUnseededSeed (baseSeed, texpr.Type, env.InRepro)

/// Lower the value of the binding `name` (a top-level or block `let`, an
/// expression `let`): a lambda bound directly is no longer anonymous -- it
/// prints as `name` -- and the anonymous functions anywhere else in the value
/// print as `lambda in name`.
and lowerBoundValue env (name: string) (value: TypedExpr) : IRExpr =
    match value.Kind with
    | TExprLambda info when not (isSynthesizedName name) -> lowerTypedLambdaAs env (Some name) info
    | _ -> lowerTypedExpr (withLambdaScope name env) value

/// Lower a typed lambda
and lowerTypedLambda env (info: TypedLambdaInfo) : IRExpr =
    lowerTypedLambdaAs env None info

/// Lower a typed lambda that `boundTo` names, when a `let` binds it directly.
/// What it prints as (IRCallable.SourceName -- both lanes' panic frames, plan
/// subjects, diagnostics): that binding's name; a self-bound lambda's own
/// name; otherwise `lambda in <scope>` (the nearest enclosing binding or
/// function), or `lambda` where there is none -- `(-) in <scope>` for the
/// checker's operator-lifting lambdas (unboundLambdaWhat). Never its emitted
/// `__lambda_<id>`. The lambda's own name is the scope of the anonymous
/// functions in its body.
and lowerTypedLambdaAs env (boundTo: string option) (info: TypedLambdaInfo) : IRExpr =
    let shownName =
        match boundTo, info.SelfBinding with
        | Some n, _ -> n
        | None, Some (selfName, _) when not (isSynthesizedName selfName) -> selfName
        | None, _ -> anonymousCallableName env.LambdaScope (unboundLambdaWhat info)
    let mutable paramEnv = { env with LambdaScope = Some shownName }
    let paramInfos = info.Params |> List.map (fun p ->
        paramEnv <- bindTypedVar p.Name p.VarId paramEnv
        { Name = p.Name; Type = p.Type; Index = p.Index; VarId = p.VarId; Stated = p.Stated } : IRParam)

    let captures = info.Captures |> List.map (fun c ->
        { Id = c.VarId; Name = c.Name; Type = c.Type; IsMutable = c.IsMutable } : CaptureInfo)

    let body' = lowerTypedExpr paramEnv info.Body

    // A body shape that is value-position-illegal as a standalone function
    // return is wrapped in IRCompute -- bare IRApplyCombinator/IRComposeApply,
    // the combinator forms that need a destination to materialize into.
    // genFuncBody's return-position match handles `IRCompute(IRApplyCombinator
    // _)` by synthesizing an internal let binding and running the full
    // combinator codegen; use-site rendering is identical either way, so the
    // wrap doesn't change behavior at existing use sites.
    //
    // S2 forces a `let` INSIDE the body whose RHS is a bare combinator; S4
    // generalizes the wrap above from "the body's TOP node" to "each RETURN
    // leaf" (behind a let chain / if / match), which is the same rule this
    // site always intended. `forceCallableBody` is the pair, and the two
    // callable-construction sites now share it verbatim.
    let bodyWrapped = forceCallableBody (uncapturedZip env) body'

    // Build unified IRCallable. info.ReturnType comes from TypeCheck, so the
    // lambda has a concrete return type; we trust that annotation. Lambda-level
    // parallelism flows TypedLambdaInfo.Parallel -> here via the shared
    // extractor (same logic a function's where-clause uses).
    let (lamParallelism, lamIsOmp, lamIsCuda, lamBlock, lamIsMpi) =
        extractParallelism info.Parallel (info.Params |> List.map _.Name)
    // A named, recursive lambda (`let const name = lambda ...` whose body
    // refers to itself) carries a self-binding: give the lifted callable the
    // real name and the id the body's self-reference resolves to, so the
    // emitted top-level C++ function can call itself. An anonymous lambda
    // gets the default synthesized "__lambda_<id>" name and a fresh id.
    let lamOpts =
        match info.SelfBinding with
        | Some (selfName, selfId) ->
            // (a nested `function pk(xs: Poly<T>)` takes an instance per arity, as a top-level one)
            let pack = info.Params |> List.tryFind _.Type.IsIRTPoly
            { defaultLambdaOptions with
                NameOverride = Some selfName; IdOverride = Some selfId
                IsArityPoly = pack.IsSome; ArityParam = pack |> Option.map _.Name }
        | None -> defaultLambdaOptions
    // A `where anticomm(a, b)` group is an axis group exactly like a comm
    // group (same fusion, same triangular iteration), so it rides CommGroups
    // for every grouping consumer, with the separate AntisymGroups list
    // carrying the one extra bit: the simplex is STRICT (no diagonal, sign
    // flip on swapped reads). IsCommutative stays the user's comm
    // declaration: an antisym kernel is NOT commutative.
    let callable =
        { mkCallable env.Builder lamOpts paramInfos bodyWrapped info.ReturnType
                     captures info.IsCommutative (info.CommGroups @ info.AntisymGroups)
                     lamParallelism lamIsOmp lamIsCuda lamBlock lamIsMpi
            with AntisymGroups = info.AntisymGroups
                 // The apply seam's per-parameter sign summary rides along
                 // the same way, so codegen and the interpreter can hand
                 // IRLoopStructure.deduceWreathTie the values typecheck judged from.
                 SignParities = info.SignParities
                 SourceName = shownName
                 // a lambda in a `where repro` body inherits the demand (G74)
                 IsRepro = env.InRepro
                 FoldAssoc = foldAssocOf env info.Params info.Body (info.IsCommutative || not (List.isEmpty info.CommGroups)) }
    // Emit IRVar(callable.Id, funcType): the callable lives in
    // LiftedCallables -> module.Functions, and the IRVar carries just the
    // function type for type-inference and consumer dispatch. Consumers use
    // `resolveCallable` to walk back when they need params/body/captures.
    // The function type uses the regular params only -- captures are an
    // implementation detail of the lifted function's signature.
    env.LiftedCallables.Add(callable)
    let funcType =
        let paramTypes = callable.Params |> List.map _.Type
        mkFuncArrow paramTypes callable.RetType
    IRVar (callable.Id, funcType)

/// Lower a typed match case
and lowerTypedMatchCase env (case: TypedMatchCase) : IRMatchCase =
    let pat = lowerTypedPattern case.Pattern
    // the names the pattern binds are variables of the guard and the body (a name of a struct or a
    // sum type that is no variable here is a constructor: the TExprVar arm)
    let env = case.Pattern.Bindings |> List.fold (fun env (name, id, _) -> bindTypedVar name id env) env
    let guard = case.Guard |> Option.map (lowerTypedExpr env)
    let body = lowerTypedExpr env case.Body
    { Pattern = pat; Guard = guard; Body = body }

/// Convert AST literal to IR literal (without wrapping in IRLit)
and lowerLiteralToIRLit lit : IRLit =
    match lit with
    | LitInt n -> IRLitInt n
    | LitFloat f -> IRLitFloat f
    | LitBool b -> IRLitBool b
    | LitString s -> IRLitString s
    | LitChar c -> IRLitInt (int64 c)
    | LitUnit -> IRLitUnit

/// Lower a value-position literal, reconciling the source value with the
/// resolved element type (mirrors `TExprZero`). A numeric literal that flexed
/// to a wider type (e.g. an int literal pinned to Float64) emits the matching
/// constructor so it stays consistent with `CarriedType`/CodeGen. An unpinned
/// (`IRTInfer`) or non-scalar type falls back to the natural constructor: the
/// literal stays a scalar value and any consuming op broadcasts it.
and lowerLiteralValued lit (ty: IRType) : IRLit =
    match lit with
    | LitInt n ->
        match ty with
        | AnyPrimElem ETFloat32 -> IRLitFloat32 (float32 n)
        | AnyPrimElem ETFloat64 -> IRLitFloat (float n)
        | _ -> IRLitInt n
    | LitFloat f ->
        match ty with
        | AnyPrimElem (ETInt32 | ETInt64 | ETNat32 | ETNat64) -> IRLitInt (int64 f)  // defensive; narrowing normally rejected
        // A literal in a Float32 position carries its WIDTH into the IR
        // (see IRLitFloat32's doc): the value is rounded here, once, so
        // every consumer -- codegen, the interpreter, typeOf -- agrees on
        // the same float32 quantity.
        | AnyPrimElem ETFloat32 -> IRLitFloat32 (float32 f)
        | _ -> IRLitFloat f
    | _ -> lowerLiteralToIRLit lit

/// Lower a typed pattern
and lowerTypedPattern (pat: TypedPattern) : IRPattern =
    match pat.Kind with
    | TPatWild -> IRPatWild
    | TPatVar (_, varId) -> IRPatVar varId
    | TPatLit lit -> IRPatLit (lowerLiteralToIRLit lit)
    | TPatTuple pats -> IRPatTuple (pats |> List.map lowerTypedPattern)
    | TPatCons (h, t) -> IRPatCons (lowerTypedPattern h, lowerTypedPattern t)
    | TPatVariant (tag, payload, isEnum) -> 
        IRPatVariant (tag, hash tag, payload |> Option.map lowerTypedPattern, isEnum)
    | TPatStruct (typeName, fields) ->
        // Field names are KEPT (they used to be dropped here, collapsing the
        // pattern to a positional tuple): the C++ lane needs them to emit
        // `.x` rather than `std::get<0>` on a real struct, and BOTH lanes
        // need them for a pattern whose field order differs from the
        // declaration's.
        IRPatStruct (typeName, fields |> List.map (fun (n, p) -> (n, lowerTypedPattern p)))
    | TPatGuarded (p, _) -> lowerTypedPattern p

/// Lower a typed block into nested IRLet
and lowerTypedBlock env (stmts: TypedStmt list) (finalExpr: TypedExpr option) : IRExpr =
    match stmts, finalExpr with
    | [], Some e -> lowerTypedExpr env e
    | [], None -> IRLit IRLitUnit
    | stmt :: rest, _ ->
        match stmt with
        // PRINT REPLAY (rec-print-replay v1): the ring sweep's row marker
        // `let __replay_row_<x> = ring(slot)` (TypeCheckInfer.recArrayLower,
        // replayRows) becomes the effectful row node naming x.
        | TStmtLet binding when binding.Name.StartsWith Blade.IR.recReplayRowPrefix
                                && binding.SubBindings.IsEmpty && binding.PostChecks.IsEmpty
                                && env.Variables.ContainsKey (binding.Name.Substring Blade.IR.recReplayRowPrefix.Length) ->
            let target = env.Variables[binding.Name.Substring Blade.IR.recReplayRowPrefix.Length]
            let row = lowerTypedExpr env binding.Value
            let env' = bindTypedVar binding.Name binding.VarId env
            IRLet (binding.VarId, IRReplayRow (target, row), lowerTypedBlock env' rest finalExpr)
        | TStmtLet binding ->
            noteSpliceProducer env binding.VarId binding.Value
            let isUninitBuffer =
                binding.Name.StartsWith Blade.IR.recUninitBufferPrefix && env.Builder.IsCompilerName binding.Name
            let value =
                match binding.Type with
                // A let-rec buffer the desugar proved needs no zero fill
                // (`IR.recUninitBufferPrefix`, formalism 7.5): bind the
                // UNFILLED pool instead of lowering the checked zero former.
                // The former was still type-checked against the declared
                // annotation, so the binding's type is the annotation's.
                | ArrayElem { IndexTypes = { Extent = IRSparseKeys (SkDomain _) } :: _ }
                    when isUninitBuffer && binding.Value.Kind.IsTExprZero ->
                    IRUninit binding.Type
                | ArrayElem at when isUninitBuffer
                                    && at.IndexTypes |> List.forall (fun ix ->
                                           ix.IxKind = IxKPlain && ix.Symmetry = SymNone && ix.Rank = 1
                                           && (Blade.IRPrint.tryEvalIntIR ix.Extent).IsSome) ->
                    IRUninit binding.Type
                | _ -> lowerBoundValue env binding.Name binding.Value
            // A named, recursive lambda binding (`let const f = lambda ... f
            // ...`, incl. the nested-`function` desugar) lifts to a
            // module-level callable whose id IS binding.VarId, so `f`
            // resolves to that callable everywhere. The lowered value is
            // then a bare self-reference IRVar(binding.VarId); wrapping it
            // in an IRLet would create a degenerate self-alias and a stray
            // main-local shadow of the top-level function, so skip the
            // IRLet -- the callable was already registered above.
            let isSelfBoundLambda =
                match binding.Value.Kind with
                | TExprLambda info ->
                    (match info.SelfBinding with Some (_, id) -> id = binding.VarId | None -> false)
                | _ -> false
            // IRLet has no mutability slot, so record mut ARRAY lets in the
            // module side table -- codegen/interp give them copy semantics
            // (a mut binding initialized from an existing array must not
            // alias its storage).
            (match binding.Type with
             | ArrayElem _ when binding.IsMutable ->
                 env.MutableArrayLets.Add binding.VarId
             | _ -> ())
            if binding.IsLetMut then env.LetMutBinders.Add binding.VarId
            if not (Blade.IR.isSynthesizedName binding.Name) then env.Builder.LetNames[binding.VarId] <- binding.Name
            let env' = bindTypedVar binding.Name binding.VarId env
            if isSelfBoundLambda then
                lowerTypedBlock env' rest finalExpr
            elif binding.SubBindings.IsEmpty && binding.PostChecks.IsEmpty then
                let body = lowerTypedBlock env' rest finalExpr
                IRLet (binding.VarId, value, body)
            else
                // Destructuring let inside a block (`let (x, y) = p`): chain
                // a projection IRLet per pattern leaf after the primary
                // binding -- without these the leaf VarIds dangle.
                let isStruct = match binding.Type with IRTNamed _ -> true | _ -> false
                let pathOf = destructureLayout binding
                let env'' = binding.SubBindings |> List.fold (fun e (name, subId, _) -> bindTypedVar name subId e) env'
                let body = lowerTypedBlock env'' rest finalExpr
                // Constraint guards run right after the destructure, before
                // the rest of the block; one with an id below the binding's
                // reads what the binding copies, and runs first.
                // One with an id before the leaves' is about the whole value, and
                // runs before they read it.
                let chainChecks scope checks rest =
                    List.foldBack (fun (checkId, tCheck) acc ->
                        IRLet (checkId, lowerTypedExpr scope tCheck, acc)) checks rest
                let before, after = binding.PostChecks |> List.partition (fun (checkId, _) -> checkId < binding.VarId)
                let beforeLeaves, afterLeaves =
                    after |> List.partition (fun (checkId, _) ->
                        binding.SubBindings |> List.forall (fun (_, subId, _) -> checkId < subId))
                let withChecks = chainChecks env'' afterLeaves body
                let indexedSubs =
                    binding.SubBindings |> List.mapi (fun i (name, subId, _subTy) -> (i, name, subId))
                let chained =
                    List.foldBack (fun (i, name, subId) acc ->
                        let projExpr = subBindingValue binding isStruct i (pathOf i) name
                        IRLet (subId, projExpr, acc)) indexedSubs withChecks
                chainChecks env before (IRLet (binding.VarId, value, chainChecks env'' beforeLeaves chained))
        | TStmtAssign (lhs, rhs) ->
            let target = lowerTypedExpr env lhs
            let value = lowerTypedExpr env rhs
            let rest' = lowerTypedBlock env rest finalExpr
            let dummyId = env.Builder.FreshId()
            IRLet (dummyId, IRAssignAt (target, value, assignmentLoc Blade.Ast.noSpan lhs rhs), rest')
        | TStmtExpr e ->
            let lowered = lowerTypedExpr env e
            let rest' = lowerTypedBlock env rest finalExpr
            // Wrap in IRLet with a dummy id to preserve side effects
            let dummyId = env.Builder.FreshId()
            IRLet (dummyId, lowered, rest')
        | TStmtForIn (varName, varId, lo, hi, bodyStmts) ->
            // Only an internal domain nest can carry the reserved tile marker.
            match Blade.TypeCheckDomainInduction.tileWork varName with
            | Some work ->
                Blade.OptimizePlans.updatePlans (fun plans ->
                    { plans with FrontTiles = Map.add varId work plans.FrontTiles })
            | None -> ()
            match Blade.TypeCheckDomainInduction.bandWork varName with
            | Some work ->
                Blade.OptimizePlans.updatePlans (fun plans ->
                    { plans with FrontBands = Map.add varId work plans.FrontBands })
            | None -> ()
            match Blade.TypeCheckDomainInduction.frontInteriorCells varName with
            | Some cells ->
                Blade.OptimizePlans.updatePlans (fun plans ->
                    { plans with FrontInteriors = Map.add varId cells plans.FrontInteriors })
            | None -> ()
            let loIR = lowerTypedExpr env lo
            let hiIR = lowerTypedExpr env hi
            let innerEnv = bindTypedVar varName varId env
            let bodyIR = lowerTypedBlock innerEnv bodyStmts None
            let rest' = lowerTypedBlock env rest finalExpr
            let dummyId = env.Builder.FreshId()
            IRLet (dummyId, IRForRange (varId, loIR, hiIR, bodyIR), rest')

/// Convert AST boundary mode to IR boundary mode
and lowerBndMode (mode: Ast.BoundaryMode) : IR.BoundaryMode =
    match mode with
    | Ast.BndShrink -> IR.BndShrink
    | Ast.BndPad _ -> IR.BndPad (IRLit (IRLitInt 0L))
    | Ast.BndPeriodic -> IR.BndPeriodic
    | Ast.BndReflect -> IR.BndReflect

/// Lower a sectioned operator to a lambda
and lowerTypedSection env (op: BinOp) (funcTy: IRType) : IRExpr =
    let aId = env.Builder.FreshId()
    let bId = env.Builder.FreshId()
    let (irOp, isComm) =
        match op with
        | OpAdd -> (IRAdd, true) | OpSub -> (IRSub, false)
        | OpMul -> (IRMul, true) | OpDiv -> (IRDiv, false)
        | OpMod -> (IRMod, false) | OpCaret -> (IRCaret, false)
        // atan2/log_base are order-sensitive, hence not commutative. No surface
        // SECTION syntax reaches them (they are call-shaped, not operators),
        // but map them anyway so the `_ -> IRAdd` fallback below can never
        // silently turn one into an addition.
        | OpMath2 name -> (IRMath2 (markMath env.InRepro name), false)
        | OpEq -> (IREq, true) | OpNeq -> (IRNeq, true)
        | OpLt -> (IRLt, false) | OpLe -> (IRLe, false)
        | OpGt -> (IRGt, false) | OpGe -> (IRGe, false)
        | OpAnd -> (IRAnd, true) | OpOr -> (IROr, true)
        | _ -> (IRAdd, true)
    // Extract the resolved param/return types from the typed section's
    // function type instead of hardcoding Float64: TypeCheck.inferExpr
    // ExprSection types sections polymorphically (`a -> a -> a`), and
    // subsequent unifications in consumer-position handlers bind that fresh
    // `a` to the actual context type. By zonk time the section's funcTy
    // carries the resolved scalar type. Float64 is only a fallback for
    // sections whose type genuinely couldn't be resolved.
    let (paramTy, retTy) =
        match funcTy with
        | IRTArrow (slots, r, _) when slots.Length = 2 ->
            // Both slots should resolve to the same scalar; read the first
            // as canonical.
            let first =
                match slots[0] with
                | SVal t -> t
                | SIdx _ | SIdxVirt _ -> IRTScalar ETFloat64
            (first, r)
        | _ -> (IRTScalar ETFloat64, IRTScalar ETFloat64)
    let body = IRBinOp(IRElementwise, irOp, IRVar (aId, paramTy), IRVar (bId, paramTy), mathSite env irOp SrcLoc.Nowhere)
    let parms : IRParam list =
        [{ Name = "a"; Type = paramTy; Index = 0; VarId = aId; Stated = [] }
         { Name = "b"; Type = paramTy; Index = 1; VarId = bId; Stated = [] }]
    // Comparison and logical ops produce bool regardless of operand type;
    // arithmetic ops produce the operand element type. retTy from funcTy
    // should already encode this, but recompute defensively so a malformed
    // funcTy doesn't put a wrong return type on the lifted callable.
    let retType =
        match irOp with
        | IREq | IRNeq | IRLt | IRLe | IRGt | IRGe | IRAnd | IROr ->
            IRTScalar ETBool
        | _ -> retTy
    let commGroups = if isComm then [[0; 1]] else []
    let callable =
        { mkLambdaCallable env.Builder parms body retType [] isComm commGroups [] false false 256 false
            with SourceName = operatorCallableName env irOp
                 // inside a `where repro` body it is a repro kernel (G74)
                 IsRepro = env.InRepro }
    env.LiftedCallables.Add(callable)
    let funcType =
        let paramTypes = callable.Params |> List.map _.Type
        mkFuncArrow paramTypes callable.RetType
    IRVar (callable.Id, funcType)

/// Lower a partial operator application to a lambda
and lowerTypedPartialApp env (op: BinOp) (argExpr: IRExpr) (isLeft: bool) (funcTy: IRType) : IRExpr =
    // Inlines argExpr into the lifted kernel with NO captures -- only safe
    // when argExpr is a literal or references module-level ids. The
    // array<->scalar broadcast path hoists computed scalars into a let and
    // threads them as captures instead (lowerTypedBinOp). Source operand
    // sections (`(s +)`, `(* s)`) never reach here: the parser desugars them
    // to the lambda they abbreviate (ParserGrammar.mkOperandSection), which
    // captures like every lambda, so nothing produces TExprPartialApp.
    lowerTypedPartialAppWith env op argExpr isLeft funcTy []

and lowerTypedPartialAppWith env (op: BinOp) (argExpr: IRExpr) (isLeft: bool) (funcTy: IRType) (captures: CaptureInfo list) : IRExpr =
    let paramId = env.Builder.FreshId()
    let irOp =
        match op with
        | OpAdd -> IRAdd | OpSub -> IRSub
        | OpMul -> IRMul | OpDiv -> IRDiv
        | OpMod -> IRMod | OpCaret -> IRCaret
        | OpEq -> IREq | OpNeq -> IRNeq
        | OpLt -> IRLt | OpLe -> IRLe
        | OpGt -> IRGt | OpGe -> IRGe
        | OpAnd -> IRAnd | OpOr -> IROr
        // Reachable from lowerTypedBinOp's array<->scalar broadcast path:
        // without this arm a broadcast `atan2(A, c)` that ever reached lowering
        // directly would emit `A + c`. TypeCheck re-synthesizes the array forms
        // as an explicit kernel today, so this is a backstop, not a live path.
        | OpMath2 name -> IRMath2 (markMath env.InRepro name)
        | _ -> IRAdd
    // Same resolved-type extraction as lowerTypedSection: pull the partial
    // application's param/return scalar types from the typed function type
    // (`a -> a`, or `a -> Bool` for comparisons), reading slot 0 as the
    // param type. argExpr was already lowered and carries its own type via
    // the IR, so it doesn't need consulting here.
    let (paramTy, retTy) =
        match funcTy with
        | IRTArrow (slots, r, _) when slots.Length = 1 ->
            let p =
                match slots[0] with
                | SVal t -> t
                | SIdx _ | SIdxVirt _ -> IRTScalar ETFloat64
            (p, r)
        | _ -> (IRTScalar ETFloat64, IRTScalar ETFloat64)
    let body =
        if isLeft then IRBinOp (IRElementwise, irOp, argExpr, IRVar (paramId, paramTy), mathSite env irOp SrcLoc.Nowhere)
        else IRBinOp (IRElementwise, irOp, IRVar (paramId, paramTy), argExpr, mathSite env irOp SrcLoc.Nowhere)
    let parms : IRParam list =
        [{ Name = "x"; Type = paramTy; Index = 0; VarId = paramId; Stated = [] }]
    let retType =
        match irOp with
        | IREq | IRNeq | IRLt | IRLe | IRGt | IRGe | IRAnd | IROr ->
            IRTScalar ETBool
        | _ -> retTy
    let callable =
        { mkLambdaCallable env.Builder parms body retType captures false [] [] false false 256 false
            with SourceName = operatorCallableName env irOp
                 // inside a `where repro` body it is a repro kernel (G74)
                 IsRepro = env.InRepro }
    env.LiftedCallables.Add(callable)
    let funcType =
        let paramTypes = callable.Params |> List.map _.Type
        mkFuncArrow paramTypes callable.RetType
    IRVar (callable.Id, funcType)

/// Lower typed binary operations
and lowerTypedBinOp env mode op l r (leftExpr: TypedExpr) (rightExpr: TypedExpr) resultType (loc: SrcLoc) =
    // The loops made below walk every axis of an operand, the ones a map's kernel
    // contributed to it included (IR.operandAxes, gap G1146).
    let readAs (e: IRExpr) = match e with IRVar (id, t) -> IRVar (id, operandAxes t) | e -> e
    let l, r, resultType = readAs l, readAs r, operandAxes resultType
    let irMode = match mode with Elementwise -> IRElementwise | Outer -> IROuter
    
    // Check if both operands are arrays -- if so, synthesize object_for loop
    let isArithOp = match op with
                    | OpAdd | OpSub | OpMul | OpDiv | OpMod | OpCaret
                    | OpEq | OpNeq | OpLt | OpLe | OpGt | OpGe
                    | OpAnd | OpOr | OpMath2 _ -> true
                    | _ -> false
    let leftIsArray = match leftExpr.Type with ArrayElem _ -> true | _ -> false
    let rightIsArray = match rightExpr.Type with ArrayElem _ -> true | _ -> false
    
    if isArithOp && leftIsArray && rightIsArray then
        // Synthesize: object_for(lambda(x, y) -> x [op] y)(A, B)
        let irOp = match op with
                   | OpAdd -> IRAdd | OpSub -> IRSub | OpMul -> IRMul
                   | OpDiv -> IRDiv | OpMod -> IRMod | OpCaret -> IRCaret
                   | OpEq -> IREq | OpNeq -> IRNeq
                   | OpLt -> IRLt | OpLe -> IRLe | OpGt -> IRGt | OpGe -> IRGe
                   | OpAnd -> IRAnd | OpOr -> IROr
                   | OpMath2 name -> IRMath2 (markMath env.InRepro name) | _ -> IRAdd
        // A kernel param takes its operand's element type: the primitive
        // (through a unit annotation or index tag, which erase), or -- inside
        // a generic body -- the signature's element VARIABLE, kept open so HM
        // monomorphization clones the kernel per instance and substitutes it
        // (IRMono.specializeHMFunction's needsClone). Defaulting that variable
        // to Float64 computed an Int64 instance's `a * b` in double: wrong
        // past 2^53, narrowed on the way back. Float64 remains the fallback
        // only for a non-primitive element (a struct), which codegen refuses
        // downstream anyway.
        let kernelElemOf (t: IRType) : IRType =
            match t with
            | ArrayElem a ->
                match a.ElemType with
                | AnyPrimElem et -> IRTScalar et
                | InferElem _ as v -> v
                // A unit-carrying generic element (`T<m>^1`): the unit erases
                // like a concrete element's does; the variable stays open.
                | IRTUnitAnnotated (InferElem _ as v, _) -> v
                | _ -> IRTScalar ETFloat64
            | _ -> IRTScalar ETFloat64
        let elemTypeL = kernelElemOf leftExpr.Type
        let elemTypeR = kernelElemOf rightExpr.Type
        let aId = env.Builder.FreshId()
        let bId = env.Builder.FreshId()
        let body = IRBinOp(IRElementwise, irOp, IRVar (aId, elemTypeL), IRVar (bId, elemTypeR), loc)
        let parms : IRParam list = [
            { Name = "__a"; Type = elemTypeL; Index = 0; VarId = aId; Stated = [] }
            { Name = "__b"; Type = elemTypeR; Index = 1; VarId = bId; Stated = [] }
        ]
        // Comparison/logical ops produce bool; arithmetic ops keep the left
        // operand's element type (matches IRBinOp typing conventions).
        let kernelRetType =
            match irOp with
            | IREq | IRNeq | IRLt | IRLe | IRGt | IRGe | IRAnd | IROr ->
                IRTScalar ETBool
            | _ -> elemTypeL
        let commGroups = if mode = Elementwise then [[0; 1]] else []
        let lambdaInfo =
            { mkLambdaCallable env.Builder parms body kernelRetType [] false commGroups [] false false 256 false
                with SourceName = operatorCallableName env irOp
                     // inside a `where repro` body it is a repro kernel (G74)
                     IsRepro = env.InRepro }
        env.LiftedCallables.Add(lambdaInfo)
        // Kernel slot references the lifted callable via IRVar;
        // genObjectForApplication uses resolveCallable + wrapper to consume it.
        let kernelFuncType =
            let paramTypes = lambdaInfo.Params |> List.map _.Type
            mkFuncArrow paramTypes lambdaInfo.RetType
        let inputRanks = match mode with Outer -> [1; 1] | Elementwise -> [0; 0]
        let objInfo : ObjectForInfo = {
            Kernel = IRVar (lambdaInfo.Id, kernelFuncType)
            CommGroups = commGroups
            InputRanks = inputRanks
            OutputRank = 0
        }
        IRApp(IRObjectFor objInfo, [IRTuple [l; r]], resultType)
    elif mode = Elementwise && isArithOp && (leftIsArray <> rightIsArray) then
        // Array<->scalar broadcast: `A > 2.0`, `A + a`, `2.0 / A`. The op is
        // T^0 -> T^0 -> T^0; co-iteration peels the array operand down to
        // T^0 and the scalar already matches that rank, so iterate the
        // array with the scalar held fixed via a 1-param partial-application
        // kernel (lambda(x) -> x op s, or lambda(x) -> s op x); isLeft
        // selects the side. Comparisons/logicals produce Bool elements;
        // arithmetic keeps the result type's element type.
        let kernelRet =
            match op with
            | OpEq | OpNeq | OpLt | OpLe | OpGt | OpGe | OpAnd | OpOr -> IRTScalar ETBool
            | _ ->
                match IR.stripUnits resultType with
                | ArrayElem a -> a.ElemType
                | _ -> IRTScalar ETFloat64
        let (arrayIR, scalarIR, scalarTy, fixedIsLeft, funcTy) =
            if leftIsArray then
                // A op scalar  ->  lambda(x) -> x op scalar   (fixed arg on right, isLeft = false)
                let elemTy = (match leftExpr.Type with ArrayElem a -> a.ElemType | _ -> IRTScalar ETFloat64)
                (l, r, rightExpr.Type, false, mkFuncArrow [elemTy] kernelRet)
            else
                // scalar op A  ->  lambda(x) -> scalar op x   (fixed arg on left, isLeft = true)
                let elemTy = (match rightExpr.Type with ArrayElem a -> a.ElemType | _ -> IRTScalar ETFloat64)
                (r, l, leftExpr.Type, true, mkFuncArrow [elemTy] kernelRet)
        match scalarIR with
        | IRLit _ ->
            // Literal fixed arg (`A > 2.0`): a literal cannot dangle and
            // needs no hoisting.
            let kernelVar = lowerTypedPartialApp env op scalarIR fixedIsLeft funcTy
            let objInfo : ObjectForInfo = {
                Kernel = kernelVar
                CommGroups = []
                InputRanks = [0]
                OutputRank = 0
            }
            IRApp(IRObjectFor objInfo, [arrayIR], resultType)
        | _ ->
            // Computed or variable fixed arg (`a - mymean(a)` inside a
            // function body): inlining it into the lifted kernel leaves any
            // function-local VarIds inside it DANGLING (BL6001) and would
            // recompute the scalar per element. Hoist it into a let so it
            // evaluates once, and thread the let-bound var into the kernel
            // as a proper CAPTURE -- the capture-forwarding machinery closes
            // the scope at every consumer site.
            let sVar = env.Builder.FreshId()
            let cap : CaptureInfo = {
                Id = sVar
                Name = $"__bc_s{sVar}"
                Type = scalarTy
                IsMutable = false
            }
            let kernelVar = lowerTypedPartialAppWith env op (IRVar (sVar, scalarTy)) fixedIsLeft funcTy [cap]
            let objInfo : ObjectForInfo = {
                Kernel = kernelVar
                CommGroups = []
                InputRanks = [0]
                OutputRank = 0
            }
            IRLet (sVar, scalarIR, IRApp(IRObjectFor objInfo, [arrayIR], resultType))
    else
    
    match op with
    | OpAdd -> IRBinOp (irMode, IRAdd, l, r, loc)
    | OpSub -> IRBinOp (irMode, IRSub, l, r, loc)
    | OpMul -> IRBinOp (irMode, IRMul, l, r, loc)
    | OpDiv -> IRBinOp (irMode, IRDiv, l, r, loc)
    | OpMod -> IRBinOp (irMode, IRMod, l, r, loc)
    | OpCaret -> IRBinOp (irMode, IRCaret, l, r, mathSite env IRCaret loc)
    | OpEq -> IRBinOp (irMode, IREq, l, r, loc)
    | OpNeq -> IRBinOp (irMode, IRNeq, l, r, loc)
    | OpLt -> IRBinOp (irMode, IRLt, l, r, loc)
    | OpLe -> IRBinOp (irMode, IRLe, l, r, loc)
    | OpGt -> IRBinOp (irMode, IRGt, l, r, loc)
    | OpGe -> IRBinOp (irMode, IRGe, l, r, loc)
    | OpAnd -> IRBinOp (irMode, IRAnd, l, r, loc)
    | OpOr -> IRBinOp (irMode, IROr, l, r, loc)
    | OpMath2 name -> IRBinOp (irMode, IRMath2 (markMath env.InRepro name), l, r, loc)

    | OpApply ->
        // For <@>, symmetry info should already be in TExprApply
        // This case handles when we still have raw binop (shouldn't happen in typed AST)
        IRApplyCombinator {
            Loop = l
            Kernel = r
            Arrays = []; Identities = []; ArrayTypes = []; SharedIndexTypes = []
            SymcomStates = []
            TriangularLevels = []
            SDimsPerArray = []
            KernelInputRanks = []
            KernelOutputRank = 0
            KernelTDims = []
            SpeedupFactor = 1L
            ReynoldsSpeedup = 1L
            HasReynolds = false
            OutputType = IRTUnit
            AlgebraRequest = None; IsCoIteration = false
        }
    
    | OpBind -> IRBind (l, r)
    | OpParallel -> IRParallel (l, r, None)
    | OpFusion -> IRFusion (l, r)
    | OpArrayProd ->
        // <*> : merge two method_for array lists into one
        match l, r with
        | IRMethodFor m1, IRMethodFor m2 ->
            IRMethodFor {
                Arrays = m1.Arrays @ m2.Arrays
                Identities = m1.Identities @ m2.Identities
                ArrayTypes = m1.ArrayTypes @ m2.ArrayTypes
                SDimsPerArray = m1.SDimsPerArray @ m2.SDimsPerArray
                TotalSDims = m1.TotalSDims + m2.TotalSDims
                SharedIndexTypes = []
            }
        | _ -> IRArrayProduct (l, r)  // fallback for non-method_for operands
    | OpFunctor -> IRFunctorMap (l, r)
    | OpChoice -> IRChoice (l, r)
    | OpFallback -> IRFallback (l, r)
    | OpComposeObj -> IRComposeObj (l, r)
    | OpComposeMeth -> IRComposeMeth (l, r)
    | OpCompose -> IRCompose (l, r)
    | OpCons -> IRTupleCons (l, r)

/// Lower a TypedFunctionDecl to IRFuncDef
let lowerTypedFuncDecl (env: TypedLowerEnv) (decl: TypedFunctionDecl) : IRFuncDef * TypedLowerEnv =
    // Check for arity polymorphism by inspecting param types
    let polyParamNames = decl.Params |> List.choose (fun p ->
        match p.Type with
        | IRTPoly _ -> Some p.Name
        | _ -> None)
    let isArityPoly = not polyParamNames.IsEmpty

    // Extract parallelism from the where-clause strategy list via the shared
    // extractor (same logic a lambda's Parallel list uses): omp -> per-param
    // (index, level) detail + flag, cuda -> flag + block size, mpi -> flag.
    let declParallel = match decl.WhereClause with Some wc -> wc.Parallel | None -> []
    let (parallelism, isOmpParallel, isCudaKernel, cudaBlockSize, isMpiParallel) =
        extractParallelism declParallel (decl.Params |> List.map _.Name)

    // Bind parameters in environment for body lowering
    // The anonymous functions in the body print as `lambda in <name>`.
    // `where repro` covers the WHOLE body: the lambdas and sections lifted
    // from it inherit the demand (gap G74; TypedLowerEnv.InRepro).
    let declRepro = (match decl.WhereClause with Some wc -> wc.Repro | None -> false) || env.InRepro
    // The body sees its own callable too. Without this binding, a self-call
    // returning IRTNamed takes lowerTypedExpr's variant-constructor arm (G509).
    let selfEnv = bindTypedVar decl.Name decl.FuncId env
    let mutable paramEnv = withLambdaScope decl.SourceName { selfEnv with PolyParamNames = polyParamNames; InRepro = declRepro }
    let irParams = decl.Params |> List.map (fun p ->
        paramEnv <- bindTypedVar p.Name p.VarId paramEnv
        { Name = p.Name; Type = p.Type; Index = p.Index; VarId = p.VarId; Stated = p.Stated } : IRParam)

    // A function body is a body in exactly the sense lowerTypedLambda's wrap is
    // about: a `let` bound to a bare combinator has no forcing site downstream
    // (S2), and neither does the RETURN expression (S4, manifestation M-D) --
    // `function f(xs) = { xs <@> lambda(x) -> x * 2.0 }` used to return the
    // UNEVALUATED_COMPUTATION_USED_AS_VALUE sentinel. Same pair as the lambda
    // site, so the two share `forceCallableBody`.
    let body = forceCallableBody (uncapturedZip env) (lowerTypedExpr paramEnv decl.Body)

    // Source-level functions live at top level and have no enclosing scope to
    // capture from, so Captures = []. The function-only metadata (name, id,
    // static, arity-poly) is supplied via CallableOptions; everything else is
    // shared with the lambda-construction path through mkCallable.
    let funcOpts : CallableOptions =
        { NameOverride = Some decl.Name
          IdOverride   = Some decl.FuncId
          IsStatic     = decl.IsStatic
          IsArityPoly  = isArityPoly
          ArityParam   = polyParamNames |> List.tryHead }
    let funcDef =
        { mkCallable env.Builder funcOpts irParams body decl.ReturnType []
                     (not decl.CommGroups.IsEmpty) decl.CommGroups
                     parallelism isOmpParallel isCudaKernel cudaBlockSize isMpiParallel
            with
                // `where repro`, grafted here exactly as lowerTypedLambda
                // grafts AntisymGroups: this is the one construction site
                // that still sees the clause.
                IsRepro = declRepro
                NativeBody =
                    decl.WhereClause
                    |> Option.bind (fun wc ->
                        wc.Custom |> List.tryPick (function
                            | (n, [ kernel ]) when n = Blade.Constraints.nativeBodyConjunct -> Some kernel
                            | _ -> None))
                // A function used as a fold kernel: is it associative (G444)?
                FoldAssoc = foldAssocOf env decl.Params decl.Body (not decl.CommGroups.IsEmpty)
                // The effect summary, from the same typed declaration -- the
                // shared legality fact fusion's splice reads (IRMono.pureBody).
                Effects = decl.Effects
                // What it prints as: an array instance (`walk__arrow1`) is
                // its origin's declaration and says the origin's name.
                SourceName = decl.SourceName }

    let env' = bindTypedVar decl.Name decl.FuncId env
    (funcDef, env')

/// Lower a TypedTypeDef to IRTypeDef (types already resolved by TypeCheck)
let lowerTypedTypeDef (_env: TypedLowerEnv) (ttd: TypedTypeDef) : IRTypeDef =
    match ttd with
    | TTDAlias (name, _, resolved) ->
        IRTDAlias (name, resolved)
    | TTDIndexType (name, idx) ->
        // Map to IRTDIndexType so CodeGen.genTypeDefs emits a typedef
        // (using Name = int64_t;) and ETIndexRef Name renders as the alias.
        // The definition reads no array: a compound or run-time sparse axis names
        // its mask or keys in the record of each type that USES it, so an alias
        // nobody uses demands neither (the optimizer's census reads the operands
        // of declared types, OptimizeStorage).
        match idx.Extent with
        | IRCompoundMask _ -> IRTDIndexType (name, { idx with Extent = IRParam ("compound", 0, IRTNat None) })
        | IRSparseKeys (SkRuntime _) -> IRTDIndexType (name, { idx with Extent = IRParam ("sparse", 0, IRTNat None) })
        | _ -> IRTDIndexType (name, idx)
    | TTDEnumIdx (name, idx, values) ->
        IRTDEnumIdx (name, idx, values)
    | TTDStruct (name, _, fields) ->
        IRTDStruct (name, fields)
    | TTDVariant (name, _, variants) ->
        IRTDVariant (name, variants)
    | TTDMutualGroup _ ->
        // Lowered by lowerTypedDecl's TDeclType arm into one IRTDAlias per
        // member; reaching here is an internal invariant violation.
        loweringIce noSpan "TTDMutualGroup lowers via lowerTypedDecl (one alias per member)"

/// Lower a typed binding
let lowerTypedBinding (env: TypedLowerEnv) (binding: TypedBinding) : IRBinding * TypedLowerEnv =
    noteSpliceProducer env binding.VarId binding.Value
    let value = lowerBoundValue env binding.Name binding.Value
    let env' = bindTypedVar binding.Name binding.VarId env
    let irBinding = {
        Id = binding.VarId
        Name = binding.Name
        Type = binding.Type
        Value = value
        IsConst = not binding.IsMutable
        IsMutable = binding.IsMutable
    }
    (irBinding, env')

/// Lower a typed declaration (may produce multiple bindings for destructuring)
let lowerTypedDecl (env: TypedLowerEnv) (decl: TypedDecl) : (Choice<IRFuncDef, IRBinding, IRTypeDef> list * TypedLowerEnv) =
    match decl with
    | TDeclLet binding ->
        let (irBinding, env') = lowerTypedBinding env binding
        // Emit sub-bindings for destructured patterns (tuple, cons, struct)
        let isStruct = match binding.Type with IRTNamed _ -> true | _ -> false
        let pathOf = destructureLayout binding
        let subIRBindings = binding.SubBindings |> List.mapi (fun i (name, subId, subTy) ->
            let projExpr = subBindingValue binding isStruct i (pathOf i) name
            { Id = subId; Name = name; Type = subTy; Value = projExpr; IsConst = true; IsMutable = false })
        let env'' = binding.SubBindings |> List.fold (fun e (name, subId, _) -> bindTypedVar name subId e) env'
        // Constraint guards run right after the destructure. Their IRIds were
        // allocated by the checker after the sub-binding ids, so the module's
        // id-ordered emission places them correctly.
        let checkBindings =
            binding.PostChecks |> List.mapi (fun i (checkId, tCheck) ->
                { Id = checkId; Name = $"__mg_check{i}"; Type = IRTUnit
                  Value = lowerTypedExpr env'' tCheck; IsConst = true; IsMutable = false })
        // (a check with an id below the binding's reads what the binding copies)
        let before, after = checkBindings |> List.partition (fun c -> c.Id < irBinding.Id)
        ((before @ [irBinding] @ subIRBindings @ after) |> List.map Choice2Of3, env'')
    
    | TDeclFunction funcDecl ->
        let (funcDef, env') = lowerTypedFuncDecl env funcDecl
        ([Choice1Of3 funcDef], env')
    
    | TDeclStatic binding ->
        // Static values: use pre-evaluated value if available, else lower
        // normally. The fast path is for plain `let static x` only -- a
        // destructured static's primary is the synthetic "_" and its leaves
        // are emitted as constants from the sub-binding loop below.
        let (primary, env') =
            match (if binding.SubBindings.IsEmpty then Map.tryFind binding.Name env.StaticValues else None) with
            | Some (StaticEval.SVCells _) ->
                // The checker typed it as the literal of its folded cells.
                env.StaticTables.Add binding.VarId
                lowerTypedBinding env binding
            // (a struct's too: its fields have the width and the array type they declare)
            | Some (StaticEval.SVStruct _) -> lowerTypedBinding env binding
            | Some sv ->
                // The binding's CHECKED width decides a numeric static's IR
                // form (round 6): a Float32 static is the float32 literal of
                // its (already float-rounded) fold, an Int32 static the Int32
                // literal -- the cast form core's Lowering gives every
                // standalone Int32 literal. StaticEval folded it at that width.
                let narrow =
                    match IR.stripUnits binding.Type, sv with
                    | IRTScalar ETFloat32, StaticEval.SVFloat f ->
                        Some (IRLit (IRLitFloat32 (float32 f)), binding.Type)
                    | IRTScalar ETInt32, StaticEval.SVInt n ->
                        Some (IRUnaryOp (IRCast (ETInt32, SrcLoc.Nowhere), IRLit (IRLitInt (int64 (int32 n)))), binding.Type)
                    | IRTScalar (ETNat32 | ETNat64 as et), StaticEval.SVInt n ->
                        Some (IRUnaryOp (IRCast (et, SrcLoc.Nowhere), IRLit (IRLitInt n)), binding.Type)
                    | IRTScalar ETNat64, StaticEval.SVNat64 _ -> Some (staticValueToIR sv, binding.Type)
                    | _ -> None
                let irValue, ty =
                    match narrow with
                    | Some (v, t) -> v, t
                    | None ->
                    staticValueToIR sv,
                    (match sv with
                     | StaticEval.SVInt _ -> IRTScalar ETInt64
                     | StaticEval.SVFloat _ -> IRTScalar ETFloat64
                     | StaticEval.SVBool _ -> IRTScalar ETBool
                     | StaticEval.SVString _ -> IRTScalar ETString
                     | _ -> IRTUnit)
                let bd = { Id = binding.VarId; Name = binding.Name; Type = ty; Value = irValue; IsConst = true; IsMutable = false }
                let env' = bindTypedVar binding.Name binding.VarId env
                (bd, env')
            | _ ->
                // Fallback: lower as normal binding
                let (irBinding, env') = lowerTypedBinding env binding
                (irBinding, env')

        // Emit sub-bindings for destructured patterns. The static evaluator's
        // bindPattern has already populated env.StaticValues with each
        // sub-name -> value mapping for tuple destructuring; prefer those
        // direct constants, falling back to tuple projection of the primary
        // binding for shapes the static evaluator didn't reach.
        let isStruct = match binding.Type with IRTNamed _ -> true | _ -> false
        let pathOf = destructureLayout binding
        let (subIRBindings, envFinal) =
            binding.SubBindings |> List.mapi (fun i (name, subId, subTy) -> (i, name, subId, subTy))
            |> List.fold (fun (acc, e) (i, name, subId, subTy) ->
                let bd =
                    // The component of the folded tuple, which the checker typed as a literal.
                    let rec literalOf (e: TypedExpr) (path: int list) =
                        match path, e.Kind with
                        | [], _ -> Some e
                        | i :: rest, TExprTuple es when i < es.Length -> literalOf es[i] rest
                        | _ -> None
                    match Map.tryFind name env.StaticValues with
                    | Some (StaticEval.SVCells _ | StaticEval.SVStruct _) when (literalOf binding.Value (pathOf i)).IsSome ->
                        { Id = subId; Name = name; Type = subTy; Value = lowerTypedExpr env (literalOf binding.Value (pathOf i)).Value
                          IsConst = true; IsMutable = false }
                    | Some sv when not (StaticEval.holdsArray sv) ->
                        // Direct static constant -- preferred path for
                        // statically-evaluated tuple destructuring.
                        let irValue = staticValueToIR sv
                        { Id = subId; Name = name; Type = subTy; Value = irValue
                          IsConst = true; IsMutable = false }
                    | _ ->
                        // Projection fallback -- same shape as TDeclLet's branch.
                        let projExpr = subBindingValue binding isStruct i (pathOf i) name
                        { Id = subId; Name = name; Type = subTy; Value = projExpr
                          IsConst = true; IsMutable = false }
                (acc @ [bd], bindTypedVar name subId e)
            ) ([], env')
        for bd in primary :: subIRBindings do env.StaticBindings.Add bd.Id
        // (its bound guards, G775: after the bindings they read, as a `let`'s)
        let checkBindings =
            binding.PostChecks |> List.mapi (fun i (checkId, tCheck) ->
                { Id = checkId; Name = $"__mg_check{i}"; Type = IRTUnit
                  Value = lowerTypedExpr envFinal tCheck; IsConst = true; IsMutable = false })
        ([Choice2Of3 primary] @ (subIRBindings |> List.map Choice2Of3) @ (checkBindings |> List.map Choice2Of3), envFinal)
    
    | TDeclType (TTDMutualGroup members) ->
        // One transparent alias typedef per member; the joint constraint is
        // emitted at binding sites, not in the type defs.
        (members |> List.map (fun (n, ty) -> Choice3Of3 (IRTDAlias (n, ty))), env)

    | TDeclType ttd ->
        let irTd = lowerTypedTypeDef env ttd
        ([Choice3Of3 irTd], env)
    
    | TDeclUnit _ ->
        // Nothing to emit: the checker resolved every unit, and the types carry them.
        ([], env)
    
    | TDeclImport _ ->
        // Handled specially in lowerTypedModule (needs module export threading)
        ([], env)
    
    | TDeclInterface ifaceDecl ->
        let env' = { env with Interfaces = Map.add ifaceDecl.Name ifaceDecl env.Interfaces }
        ([], env')
    
    | TDeclImpl _ ->
        // Methods are already type-checked; lower each as a function
        // Handled in lowerTypedModule for proper function list accumulation
        ([], env)

/// Check if a typed expression is a provider call (e.g. NetCDF.load("path"))
let isProviderCall (env: TypedLowerEnv) (texpr: TypedExpr) : bool =
    match texpr.Kind with
    | TExprApp ({ Kind = TExprField ({ Kind = TExprVar (alias, _, _) }, "load", _) }, [arg]) ->
        Map.containsKey alias env.ProviderAliases
        && (match arg.Kind with TExprLit (LitString _) -> true | _ -> false)
    | _ -> false

/// Try to invoke a provider for a binding value. Returns types, binding, and updated env.
let tryInvokeProvider (env: TypedLowerEnv) (binding: TypedBinding) : (IRTypeDef list * IRBinding * TypedLowerEnv) option =
    match binding.Value.Kind with
    | TExprApp ({ Kind = TExprField ({ Kind = TExprVar (alias, _, _) }, "load", _) }, [arg]) ->
        match Map.tryFind alias env.ProviderAliases, arg.Kind with
        | Some pname, TExprLit (LitString path) ->
            match Blade.ProviderRegistry.tryFind pname with
            | None -> None
            | Some spec ->
                let providerModule = spec.LoadAsModule env.Builder binding.Name path
                // The binding value becomes unit (types are injected separately)
                let bd = {
                    Id = binding.VarId
                    Name = binding.Name
                    Type = IRTUnit
                    Value = IRLit IRLitUnit
                    IsConst = true
                    IsMutable = false
                }
                let env' = bindTypedVar binding.Name binding.VarId env
                let env' = { env' with ProviderPaths = Map.add binding.Name (pname, path) env'.ProviderPaths }
                Some (providerModule.Types, bd, env')
        | _ -> None
    | _ -> None

/// Detect a deferred compound read: `let data = NetCDF.load_compound(var, mask) |> read`.
/// Recovers everything genReadCompoundVar needs from the typed argument shape:
/// the file path (via the variable reference's root provider binding recorded in
/// ProviderPaths), the variable and mask names (the outer field of each provider
/// field access, e.g. `sample.vars.B` -> "B"), and their array types. The
/// presence of a mask is what marks this a compound (vs plain dense) read.
let tryCompoundRead (env: TypedLowerEnv) (binding: TypedBinding) : ProviderReadSpec option =
    let rec rootName (e: TypedExpr) =
        match e.Kind with
        | TExprVar (n, _, _) -> Some n
        | TExprField (inner, _, _) -> rootName inner
        | _ -> None
    let fieldName (e: TypedExpr) =
        match e.Kind with
        | TExprField (_, f, _) -> Some f
        | _ -> None
    match binding.Value.Kind with
    | TExprRead inner ->
        (match inner.Kind with
         | TExprApp ({ Kind = TExprField ({ Kind = TExprVar _ }, "load_compound", _) }, [tVar; tMask]) ->
             (match rootName tVar, fieldName tVar, fieldName tMask with
              | Some root, Some varName, Some maskName when Map.containsKey root env.ProviderPaths ->
                  (match tVar.Type, tMask.Type with
                   | ArrayElem varArr, ArrayElem maskArr ->
                       let (pname, path) = env.ProviderPaths[root]
                       Some { Provider = pname
                              FilePath = path
                              VarName = varName
                              VarType = varArr
                              MaskName = Some maskName
                              MaskType = Some maskArr
                              Window = None
                              Streamed = false
                              AllowMissing = false }
                   | _ -> None)
              | _ -> None)
         | _ -> None)
    | _ -> None

/// Detect a deferred dense read: `let A = sample.vars.A |> read`. The dense
/// (maskless) analog of tryCompoundRead -- a provider VAR field access piped to
/// `read`, with NO mask. Recovers the file path (via the var's root provider
/// binding in ProviderPaths), the variable name (the outer field, e.g.
/// `sample.vars.A` -> "A"), and the array type. genBinding materializes it via
/// genReadVar (the no-mask arm of the ProviderReads intercept). Distinct from a
/// compound read: that wraps a `load_compound(...)` application; this wraps a
/// plain field access, so the two matchers are mutually exclusive.
let tryPlainRead (env: TypedLowerEnv) (binding: TypedBinding) : ProviderReadSpec option =
    let rec rootName (e: TypedExpr) =
        match e.Kind with
        | TExprVar (n, _, _) -> Some n
        | TExprField (inner, _, _) -> rootName inner
        | _ -> None
    match binding.Value.Kind with
    | TExprRead inner ->
        (match inner.Kind with
         | TExprField (_, varName, _) ->
             (match rootName inner with
              | Some root when Map.containsKey root env.ProviderPaths ->
                  (match inner.Type with
                   | ArrayElem varArr ->
                       let (pname, path) = env.ProviderPaths[root]
                       Some { Provider = pname
                              FilePath = path
                              VarName = varName
                              VarType = varArr
                              MaskName = None
                              MaskType = None
                              Window = None
                              Streamed = false
                              AllowMissing = false }
                   | _ -> None)
              | _ -> None)
         | _ -> None)
    | _ -> None

/// Detect a streamed read: `let A = s.vars.A |> alias.stream`. Mirrors
/// tryPlainRead (dense whole-variable spec) but marks the spec Streamed:
/// codegen emits no materialization -- consuming nests inline fiber reads.
let tryStreamRead (env: TypedLowerEnv) (binding: TypedBinding) : ProviderReadSpec option =
    let rec rootName (e: TypedExpr) =
        match e.Kind with
        | TExprVar (n, _, _) -> Some n
        | TExprField (inner, _, _) -> rootName inner
        | _ -> None
    match binding.Value.Kind with
    | TExprApp ({ Kind = TExprField ({ Kind = TExprVar (alias, _, _) }, "stream", _) }, [inner])
        when Map.containsKey alias env.ProviderAliases ->
        (match inner.Kind with
         | TExprField (_, varName, _) ->
             (match rootName inner with
              | Some root when Map.containsKey root env.ProviderPaths ->
                  (match inner.Type with
                   | ArrayElem varArr ->
                       let (pname, path) = env.ProviderPaths[root]
                       Some { Provider = pname
                              FilePath = path
                              VarName = varName
                              VarType = varArr
                              MaskName = None
                              MaskType = None
                              Window = None
                              Streamed = true
                              AllowMissing = false }
                   | _ -> None)
              | _ -> None)
         | _ -> None)
    | _ -> None

/// Detect the masked read's hidden RAW read (ProviderDesugar.rawReadVerb):
/// `let __present_raw_t = s.vars.t |> alias.<raw>`. A dense whole-variable
/// spec like tryPlainRead's, marked AllowMissing: the boundary rule's cells
/// reach the presence mask instead of refusing the read. The verb's name is
/// not lexable, so no program can spell this read itself.
let tryRawRead (env: TypedLowerEnv) (binding: TypedBinding) : ProviderReadSpec option =
    let rec rootName (e: TypedExpr) =
        match e.Kind with
        | TExprVar (n, _, _) -> Some n
        | TExprField (inner, _, _) -> rootName inner
        | _ -> None
    match binding.Value.Kind with
    | TExprApp ({ Kind = TExprField ({ Kind = TExprVar (alias, _, _) }, verb, _) }, [inner])
        when verb = Blade.ProviderDesugar.rawReadVerb && Map.containsKey alias env.ProviderAliases ->
        (match inner.Kind with
         | TExprField (_, varName, _) ->
             (match rootName inner with
              | Some root when Map.containsKey root env.ProviderPaths ->
                  (match inner.Type with
                   | ArrayElem varArr ->
                       let (pname, path) = env.ProviderPaths[root]
                       Some { Provider = pname
                              FilePath = path
                              VarName = varName
                              VarType = varArr
                              MaskName = None
                              MaskType = None
                              Window = None
                              Streamed = false
                              AllowMissing = true }
                   | _ -> None)
              | _ -> None)
         | _ -> None)
    | _ -> None

/// Detect a windowed packed read: `let W = alias.read_window(s.vars.C, lo, hi)`.
/// The checker guarantees the shape (provider alias, packed operand, literal
/// integer bounds) and typed the binding as the WINDOW array (leading packed
/// extent hi-lo); this recovers store/var via the operand's root provider
/// binding, mirroring tryPlainRead, and records the window in the spec.
let tryWindowRead (env: TypedLowerEnv) (binding: TypedBinding) : ProviderReadSpec option =
    let rec rootName (e: TypedExpr) =
        match e.Kind with
        | TExprVar (n, _, _) -> Some n
        | TExprField (inner, _, _) -> rootName inner
        | _ -> None
    match binding.Value.Kind with
    | TExprApp ({ Kind = TExprField ({ Kind = TExprVar (alias, _, _) }, "read_window", _) }, [inner; tLo; tHi])
        when Map.containsKey alias env.ProviderAliases ->
        (match inner.Kind, tLo.Kind, tHi.Kind with
         | TExprField (_, varName, _), TExprLit (LitInt lo), TExprLit (LitInt hi) ->
             (match rootName inner with
              | Some root when Map.containsKey root env.ProviderPaths ->
                  (match binding.Type with
                   | ArrayElem winArr ->
                       let (pname, path) = env.ProviderPaths[root]
                       Some { Provider = pname
                              FilePath = path
                              VarName = varName
                              VarType = winArr
                              MaskName = None
                              MaskType = None
                              Window = Some (lo, hi)
                              Streamed = false
                              AllowMissing = false }
                   | _ -> None)
              | _ -> None)
         | _ -> None)
    | _ -> None

/// Detect a provider write: `let _ = alias.write("path", A)`. Recovers the
/// source binding, its array type, and dimension names -- named index types
/// when the array's index Ids match module-level IRTDIndexType defs,
/// synthesized dim<i> otherwise. The binding lowers to a unit placeholder;
/// codegen emits a flatten prologue + the provider's writer at the
/// ProviderWrites intercept.
let tryProviderWrite (env: TypedLowerEnv) (typeDefs: IRTypeDef list) (binding: TypedBinding) : ProviderWriteSpec option =
    match binding.Value.Kind with
    | TExprApp ({ Kind = TExprField ({ Kind = TExprVar (alias, _, _) }, "write", _) }, [tPath; tValue]) ->
        (match Map.tryFind alias env.ProviderAliases, tPath.Kind, tValue.Kind with
         | Some pname, TExprLit (LitString path), TExprVar (srcName, srcId, _) ->
             (match tValue.Type with
              | ArrayElem arrTy ->
                  // Dimension names, best source first: (a) the source is
                  // itself a provider read, ask its provider for the store's
                  // names; (b) a module-level named index type with a
                  // matching Id; (c) the slot's own index TAG; (d) dim<i>.
                  //
                  // (c) exists because (b) misses the case it was written for.
                  // A named index type reaches an array through
                  // `lowerIndexType`, which "stamps a fresh Id per use"
                  // (TypeEnv's own note at the provider-axis registration), so
                  // `it.Id = idx.Id` does not hold for a user-declared alias
                  // and never did: `type LatIdx = Idx<2>` written out as
                  // `nc.write("out.nc", A)` produced "dim0", discarding the
                  // one name the program actually stated. The Tag survives
                  // that re-stamping -- it is the axis's NOMINAL identity, the
                  // same field `unify` refuses to co-iterate across -- so it is
                  // the reliable carrier of the declared name.
                  let fromSourceStore =
                      match Map.tryFind srcId env.ProviderReads with
                      | Some rspec ->
                          (match Blade.ProviderRegistry.tryFind rspec.Provider with
                           | Some p -> p.VarDimNames rspec.FilePath rspec.VarName
                           | None -> None)
                      | None -> None
                  // A tag only names a dimension if it names it UNIQUELY.
                  // `Array<T like LatIdx, LatIdx>` is one dimension used
                  // twice, but the writers emit one dimension DEFINITION per
                  // slot (netcdf's `nc_def_dim` would fail NC_ENAMEINUSE on
                  // the repeat), so a repeated tag names no slot and every
                  // slot carrying it falls through to dim<i> -- exactly
                  // today's behaviour for that shape. Reusing one dimid
                  // across slots is the writers' question, not this one's.
                  let repeatedTags =
                      arrTy.IndexTypes
                      |> List.choose _.Tag
                      |> List.countBy id
                      |> List.choose (fun (t, n) -> if n > 1 then Some t else None)
                      |> Set.ofList
                  // `__`-prefixed tags are the compiler's own sentinels and
                  // provenance keys (`__anon`, `__orbidx`, `__icaxis|lat@...`)
                  // -- not names a user wrote, and not names a store should
                  // carry. An icechunk axis still gets its real name from
                  // (a), which asks the provider.
                  let nominalTag (idx: IRIndexType) =
                      match idx.Tag with
                      | Some t when not (t.StartsWith "__") && not (Set.contains t repeatedTags) -> Some t
                      | _ -> None
                  let dimNames =
                      match fromSourceStore with
                      | Some names when names.Length = arrTy.IndexTypes.Length -> names
                      | _ ->
                          arrTy.IndexTypes |> List.mapi (fun i idx ->
                              typeDefs
                              |> List.tryPick (function
                                  | IRTDIndexType (n, it) when it.Id = idx.Id -> Some n
                                  | _ -> None)
                              |> Option.orElseWith (fun () -> nominalTag idx)
                              |> Option.defaultValue $"dim{i}")
                  Some { Provider = pname
                         FilePath = path
                         VarName = srcName
                         SourceId = srcId
                         SourceType = arrTy
                         DimNames = dimNames }
              | _ -> None)
         | _ -> None)
    | _ -> None

/// What a binding or a function of the module reads when it runs, through the functions it names.
let private readsThroughCallables (callables: IRCallable list) : IRExpr -> Set<IRId> =
    let bodies = System.Collections.Generic.Dictionary<IRId, Lazy<Set<IRId>>>()
    for c in callables do bodies[c.Id] <- lazy (IR.collectVarRefsIR c.Body)
    fun value ->
        let mutable reached = Set.empty
        let pending = System.Collections.Generic.Stack<Set<IRId>>([ IR.collectVarRefsIR value ])
        while pending.Count > 0 do
            for id in pending.Pop () do
                if not (reached.Contains id) then
                    reached <- reached.Add id
                    match bodies.TryGetValue id with
                    | true, body -> pending.Push body.Value
                    | _ -> ()
        reached

/// The module's bindings, each `let static` in front of the first binding that reads it, directly
/// or through a function it calls (gap G866). A static is a constant, so it may be made earlier
/// than it is written; one that reads an ordinary binding stays where it is.
let private staticsBeforeTheirReaders (statics: Set<IRId>) (callables: IRCallable list) (bindings: IRBinding list) : IRBinding list =
    let writtenLate = bindings |> List.skipWhile (fun b -> statics.Contains b.Id) |> List.exists (fun b -> statics.Contains b.Id)
    if not writtenLate then bindings else
    let reads = readsThroughCallables callables
    let ordinary = bindings |> List.choose (fun b -> if statics.Contains b.Id then None else Some b.Id) |> Set.ofList
    let constant = bindings |> List.filter (fun b -> statics.Contains b.Id && (Set.intersect ordinary (reads b.Value)).IsEmpty)
    let placed = System.Collections.Generic.HashSet<IRId>()
    let ordered = ResizeArray<IRBinding>()
    let rec place (b: IRBinding) =
        if placed.Add b.Id then
            let read = reads b.Value
            for s in constant do
                if read.Contains s.Id then place s
            ordered.Add b
    for b in bindings do place b
    List.ofSeq ordered

/// The program without the tables of tuples or text (a representation's spec, a list of labels)
/// that nothing reads when it runs and that do not print (an internal name, or one that `--print`
/// or a session's demand leaves out): they served the compiler, and not every back end can hold one. IRModule.StaticTables
/// then names the unread tables that are left, those that only print (decision G865).
let private withoutUnreadTables (modules: IRModule list) : IRModule list =
    if modules |> List.forall _.StaticTables.IsEmpty then modules else
    let holdsNumbers (b: IRBinding) =
        match IR.stripUnits b.Type with
        | ArrayElem at -> (match IR.stripUnits at.ElemType with IRTScalar ETString | IRTTuple _ | IRTNamed _ -> false | _ -> true)
        | _ -> true
    let isTuple (b: IRBinding) = match IR.stripUnits b.Type with IRTTuple _ -> true | _ -> false
    let read =
        lazy
            (modules |> List.map (fun m ->
                Set.unionMany
                    [ m.Functions |> List.map (fun f -> IR.collectVarRefsIR f.Body) |> Set.unionMany
                      m.Bindings |> List.map (fun b -> IR.collectVarRefsIR b.Value) |> Set.unionMany
                      m.CompoundInits |> Map.toList |> List.map (fun (_, (d, k)) -> Set.union (IR.collectVarRefsIR d) (IR.collectVarRefsIR k)) |> Set.unionMany
                      m.SparseInits |> Map.toList |> List.map (snd >> IR.collectVarRefsIR) |> Set.unionMany ])
             |> Set.unionMany)
    modules |> List.map (fun m ->
        let unread (b: IRBinding) =
            m.StaticTables.Contains b.Id && (not (holdsNumbers b) || isTuple b) && not (read.Value.Contains b.Id)
        let kept = m.Bindings |> List.filter (fun b -> holdsNumbers b || not (unread b) || Blade.PrintSelection.mayPrint b.Name)
        { m with Bindings = kept; StaticTables = kept |> List.filter unread |> List.map _.Id |> Set.ofList })

/// Lower a typed module
let lowerTypedModule (env: TypedLowerEnv) (modul: TypedModule) (rawDecls: Located<Decl> list option) : IRModule * ModuleExport =
    // Fresh LiftedCallables / MutableArrayLets for this module. Lifted lambdas
    // and mut-let records from a previous module's lowering must not leak into
    // this one.
    let env = { env with LiftedCallables = ResizeArray<IRCallable>()
                         MutableArrayLets = ResizeArray<IRId>()
                         LetMutBinders = ResizeArray<IRId>()
                         StaticBindings = ResizeArray<IRId>()
                         StaticTables = ResizeArray<IRId>() }
    // The module-level `let mut` binders (block / body lets are recorded as
    // they are lowered).
    for d in modul.Decls do
        match d with
        | TDeclLet b when b.IsLetMut ->
            env.LetMutBinders.Add b.VarId
            for (_, subId, _) in b.SubBindings do env.LetMutBinders.Add subId
        | _ -> ()
    // Phase 0: Resolve static values/functions from raw declarations
    let mutable declaredUnits : Map<string, UnitSig> = Map.empty
    let mutable currentEnv =
        match rawDecls with
        | Some decls ->
            // (the units of the modules this one imports, as the checker had them)
            let importedUnits =
                StaticEval.importedEntries true (fun m -> Map.tryFind m env.ModuleExports |> Option.map _.UnitDefs) decls
            let importedAliases = StaticEval.importedEntries true (fun m -> Map.tryFind m env.ModuleExports |> Option.map _.Aliases) decls
            match StaticEval.resolveStaticsWithUnits importedUnits importedAliases Map.empty decls with
            // Failures were already reported as compile errors by the
            // type-checker's pre-pass; unfolded statics lower as runtime
            // bindings here regardless.
            | Ok (staticEnv, _) ->
                declaredUnits <- staticEnv.Units |> Map.filter (fun n _ -> not (n.Contains "."))
                let tracker = ref Map.empty
                for fname in staticEnv.CalledFunctions.Value do
                    tracker.Value <- Map.add fname StaticUsage.CompileTime tracker.Value
                { env with
                    StaticValues = staticEnv.Values
                    StaticFunctions = staticEnv.Functions
                    StaticUsageTracker = tracker }
            | Error _ -> env
        | None -> env
    
    let mutable funcs = []
    let mutable bindings = []
    let mutable types = []
    
    for decl in modul.Decls do
        match decl with
        // Handle imports: resolve module exports
        | TDeclImport (qname, style) ->
            let fullName = String.concat "." qname
            match style with
            | ImportQualified aliasOpt ->
                let alias = aliasOpt |> Option.defaultValue (List.last qname)
                match Map.tryFind fullName currentEnv.ModuleExports with
                | Some exports ->
                    currentEnv <- { currentEnv with ImportedModules = Map.add alias fullName currentEnv.ImportedModules }
                    for kv in exports.Variables do
                        let qualName = $"{alias}.{kv.Key}"
                        currentEnv <- bindTypedVar qualName kv.Value.Id currentEnv
                    for kv in exports.Functions do
                        currentEnv <- { currentEnv with Functions = Map.add $"{alias}.{kv.Key}" kv.Value currentEnv.Functions }
                    for kv in exports.StructDefs do
                        currentEnv <- { currentEnv with StructDefs = Map.add kv.Key kv.Value currentEnv.StructDefs }
                    for kv in exports.StaticValues do
                        currentEnv <- { currentEnv with StaticValues = Map.add $"{alias}.{kv.Key}" kv.Value currentEnv.StaticValues }
                    for kv in exports.StaticFunctions do
                        currentEnv <- { currentEnv with StaticFunctions = Map.add $"{alias}.{kv.Key}" kv.Value currentEnv.StaticFunctions }
                | None ->
                    // Check if this is a provider-module import (e.g. `import netcdf as nc`)
                    match qname with
                    | [pname] when (Blade.ProviderRegistry.tryFind pname).IsSome ->
                        currentEnv <- { currentEnv with ProviderAliases = Map.add alias pname currentEnv.ProviderAliases }
                    | _ ->
                        eprintfn "Warning: module '%s' not found in typed pipeline" fullName
            | ImportSelective names ->
                match Map.tryFind fullName currentEnv.ModuleExports with
                | Some exports ->
                    for name in names do
                        match Map.tryFind name exports.Variables with
                        | Some varInfo -> currentEnv <- bindTypedVar name varInfo.Id currentEnv
                        | None -> ()
                        match Map.tryFind name exports.Functions with
                        | Some funcId -> currentEnv <- { currentEnv with Functions = Map.add name funcId currentEnv.Functions }
                        | None -> ()
                        match Map.tryFind name exports.StaticValues with
                        | Some sv -> currentEnv <- { currentEnv with StaticValues = Map.add name sv currentEnv.StaticValues }
                        | None -> ()
                        match Map.tryFind name exports.StaticFunctions with
                        | Some sf -> currentEnv <- { currentEnv with StaticFunctions = Map.add name sf currentEnv.StaticFunctions }
                        | None -> ()
                        match Map.tryFind name exports.StructDefs with
                        | Some fields -> currentEnv <- { currentEnv with StructDefs = Map.add name fields currentEnv.StructDefs }
                        | None -> ()
                | None ->
                    eprintfn "Warning: module '%s' not found for selective import in typed pipeline" fullName
        
        // Handle impl blocks: methods already type-checked as TypedFunctionDecl
        | TDeclImpl timpl ->
            for method in timpl.Methods do
                let (fd, env') = lowerTypedFuncDecl currentEnv method
                funcs <- funcs @ [fd]
                currentEnv <- env'
                currentEnv <- { currentEnv with
                                    Functions = Map.add method.Name fd.Id currentEnv.Functions
                                    ImplMethods = Map.add (timpl.TypeName, method.Name) fd.Id currentEnv.ImplMethods }
                currentEnv <- bindTypedVar method.Name fd.Id currentEnv
        
        // All other declarations go through lowerTypedDecl
        // But first check for provider calls (e.g. let sample = NetCDF.load("sample.nc"))
        | TDeclLet binding when (tryCompoundRead currentEnv binding).IsSome ->
            // Deferred compound read (`load_compound(var, mask) |> read`): no
            // C++ is emitted here. genBinding materializes it via
            // genReadCompoundVar when it sees the binding's IRId in
            // ctx.ProviderReads. Value is a unit placeholder.
            let spec = (tryCompoundRead currentEnv binding).Value
            let bd = {
                Id = binding.VarId
                Name = binding.Name
                Type = binding.Type
                Value = IRLit IRLitUnit
                IsConst = true
                IsMutable = binding.IsMutable
            }
            bindings <- bindings @ [bd]
            currentEnv <- bindTypedVar binding.Name binding.VarId currentEnv
            currentEnv <- { currentEnv with ProviderReads = Map.add binding.VarId spec currentEnv.ProviderReads }
        | TDeclLet binding when (tryPlainRead currentEnv binding).IsSome ->
            // Deferred dense read (`sample.vars.A |> read`): materialized in
            // codegen via genReadVar (the no-mask arm of the ProviderReads
            // intercept). Mirrors the compound arm above; the matchers are
            // mutually exclusive (compound wraps a load_compound app, this
            // wraps a plain field access).
            let spec = (tryPlainRead currentEnv binding).Value
            let bd = {
                Id = binding.VarId
                Name = binding.Name
                Type = binding.Type
                Value = IRLit IRLitUnit
                IsConst = true
                IsMutable = binding.IsMutable
            }
            bindings <- bindings @ [bd]
            currentEnv <- bindTypedVar binding.Name binding.VarId currentEnv
            currentEnv <- { currentEnv with ProviderReads = Map.add binding.VarId spec currentEnv.ProviderReads }
        | TDeclLet binding when (tryStreamRead currentEnv binding).IsSome ->
            // Streamed read (`alias.stream(view)`): a deferred-read binding
            // whose spec is marked Streamed -- codegen emits the stream-open
            // prologue only; nests inline the fiber reads.
            let spec = (tryStreamRead currentEnv binding).Value
            let bd = {
                Id = binding.VarId
                Name = binding.Name
                Type = binding.Type
                Value = IRLit IRLitUnit
                IsConst = true
                IsMutable = binding.IsMutable
            }
            bindings <- bindings @ [bd]
            currentEnv <- bindTypedVar binding.Name binding.VarId currentEnv
            currentEnv <- { currentEnv with ProviderReads = Map.add binding.VarId spec currentEnv.ProviderReads }
        | TDeclLet binding when (tryRawRead currentEnv binding).IsSome ->
            // The masked read's hidden raw half (ProviderDesugar): a deferred
            // dense read exempt from the boundary rule; the presence mask and
            // the compound that follow it are ordinary bindings.
            let spec = (tryRawRead currentEnv binding).Value
            let bd = {
                Id = binding.VarId
                Name = binding.Name
                Type = binding.Type
                Value = IRLit IRLitUnit
                IsConst = true
                IsMutable = binding.IsMutable
            }
            bindings <- bindings @ [bd]
            currentEnv <- bindTypedVar binding.Name binding.VarId currentEnv
            currentEnv <- { currentEnv with ProviderReads = Map.add binding.VarId spec currentEnv.ProviderReads }
        | TDeclLet binding when (tryWindowRead currentEnv binding).IsSome ->
            // Windowed packed read (`alias.read_window(view, lo, hi)`): same
            // deferred-read mechanics as the arms below; the spec carries the
            // window and the binding's type is the window array.
            let spec = (tryWindowRead currentEnv binding).Value
            let bd = {
                Id = binding.VarId
                Name = binding.Name
                Type = binding.Type
                Value = IRLit IRLitUnit
                IsConst = true
                IsMutable = binding.IsMutable
            }
            bindings <- bindings @ [bd]
            currentEnv <- bindTypedVar binding.Name binding.VarId currentEnv
            currentEnv <- { currentEnv with ProviderReads = Map.add binding.VarId spec currentEnv.ProviderReads }
        | TDeclLet binding when (tryProviderWrite currentEnv types binding).IsSome ->
            // Deferred provider write: codegen emits the flatten prologue +
            // the provider's writer when it sees the binding's IRId in
            // ctx.ProviderWrites. Mirrors the read intercepts above.
            let spec = (tryProviderWrite currentEnv types binding).Value
            let bd = {
                Id = binding.VarId
                Name = binding.Name
                Type = IRTUnit
                Value = IRLit IRLitUnit
                IsConst = true
                IsMutable = false
            }
            bindings <- bindings @ [bd]
            currentEnv <- bindTypedVar binding.Name binding.VarId currentEnv
            currentEnv <- { currentEnv with ProviderWrites = Map.add binding.VarId spec currentEnv.ProviderWrites }
        | TDeclLet binding when (match binding.Value.Kind with TExprFillRandom _ -> true | _ -> false) ->
            // Random-fill constructor: materialized in codegen via allocate<>
            // + the runtime fill_random (the RandomInits intercept in
            // genBinding). The modulus is lowered and recorded.
            let modIR =
                match binding.Value.Kind with
                | TExprFillRandom m -> lowerTypedExpr currentEnv m
                | _ -> IRLit (IRLitInt 1L)  // unreachable: guarded by the `when` above
            let bd = {
                Id = binding.VarId
                Name = binding.Name
                Type = binding.Type
                Value = IRLit IRLitUnit
                IsConst = true
                IsMutable = binding.IsMutable
            }
            bindings <- bindings @ [bd]
            currentEnv <- bindTypedVar binding.Name binding.VarId currentEnv
            currentEnv <- { currentEnv with RandomInits = Map.add binding.VarId (FillModulus modIR) currentEnv.RandomInits }
        | TDeclLet binding when (match binding.Value.Kind with TExprRandGen _ -> true | _ -> false) ->
            // rand.<fam>(key, params.., shape): materialized via allocate<> +
            // the runtime blade_rand fill (RandomInits/RandGen intercept).
            // The key and the family's runtime Float64 params are lowered in
            // the CURRENT env (so they may reference earlier bindings, exactly
            // as the key may) and recorded. Mirrors the fill_random arm.
            //
            // The categorical weights array lowers in the same env for the same
            // reason -- it is always an earlier binding -- and carries the
            // checker-pinned static extent through unchanged.
            let kind, keyIR, parIRs, weightsIR, addressIR =
                match binding.Value.Kind with
                | TExprRandGen (k, key, pars, weights, address, _, _) ->
                    k,
                    lowerTypedExpr currentEnv key,
                    (pars |> List.map (lowerTypedExpr currentEnv)),
                    (weights |> Option.map (fun (w, n) -> (lowerTypedExpr currentEnv w, n))),
                    (address |> Option.map (fun (s, o) -> (lowerTypedExpr currentEnv s, lowerTypedExpr currentEnv o)))
                | _ -> "uniform", IRLit (IRLitInt 0L), [], None, None  // unreachable: guarded by the `when` above
            let bd = {
                Id = binding.VarId
                Name = binding.Name
                Type = binding.Type
                Value = IRLit IRLitUnit
                IsConst = true
                IsMutable = binding.IsMutable
            }
            bindings <- bindings @ [bd]
            currentEnv <- bindTypedVar binding.Name binding.VarId currentEnv
            currentEnv <- { currentEnv with RandomInits = Map.add binding.VarId (RandGen (kind, keyIR, parIRs, weightsIR, addressIR)) currentEnv.RandomInits }
        | TDeclLet binding when (match binding.Value.Kind with TExprCompound _ -> true | _ -> false) ->
            // Compound-construction constructor: materialized via P0
            // (genCompoundIndexFromMask) + a dense->compact scatter (the
            // CompoundInits intercept). Dense and mask are lowered and
            // recorded. Mirrors the fill_random arm.
            let denseIR, maskIR =
                match binding.Value.Kind with
                | TExprCompound (d, m) -> lowerTypedExpr currentEnv d, lowerTypedExpr currentEnv m
                | _ -> IRLit IRLitUnit, IRLit IRLitUnit  // unreachable: guarded by the `when` above
            let bd = {
                Id = binding.VarId
                Name = binding.Name
                Type = binding.Type
                Value = IRLit IRLitUnit
                IsConst = true
                IsMutable = binding.IsMutable
            }
            bindings <- bindings @ [bd]
            currentEnv <- bindTypedVar binding.Name binding.VarId currentEnv
            currentEnv <- { currentEnv with CompoundInits = Map.add binding.VarId (denseIR, maskIR) currentEnv.CompoundInits }
        | TDeclLet binding when (match binding.Value.Kind with TExprSparse _ -> true | _ -> false) ->
            // Sparse-construction constructor: materialized via the sparse
            // index build + a straight pool copy (values are already in key
            // order, no scatter). Mirrors the compound arm above.
            let valuesIR =
                match binding.Value.Kind with
                | TExprSparse (v, _) -> lowerTypedExpr currentEnv v
                | _ -> IRLit IRLitUnit  // unreachable: guarded by the `when` above
            let bd = {
                Id = binding.VarId
                Name = binding.Name
                Type = binding.Type
                Value = IRLit IRLitUnit
                IsConst = true
                IsMutable = binding.IsMutable
            }
            bindings <- bindings @ [bd]
            currentEnv <- bindTypedVar binding.Name binding.VarId currentEnv
            currentEnv <- { currentEnv with SparseInits = Map.add binding.VarId valuesIR currentEnv.SparseInits }
        | TDeclLet binding when isProviderCall currentEnv binding.Value ->
            match tryInvokeProvider currentEnv binding with
            | Some (providerTypes, bd, env') ->
                types <- types @ providerTypes
                for td in providerTypes do
                    match td with
                    | IRTDStruct (name, fields) ->
                        currentEnv <- { currentEnv with StructDefs = Map.add name fields currentEnv.StructDefs }
                    | _ -> ()
                bindings <- bindings @ [bd]
                currentEnv <- env'
            | None ->
                // Provider invocation failed -- fall through to normal lowering
                let (items, env') = lowerTypedDecl currentEnv (TDeclLet binding)
                currentEnv <- env'
                for item in items do
                    match item with
                    | Choice1Of3 fd ->
                        funcs <- funcs @ [fd]
                        currentEnv <- { currentEnv with Functions = Map.add fd.Name fd.Id currentEnv.Functions }
                        currentEnv <- bindTypedVar fd.Name fd.Id currentEnv
                    | Choice2Of3 bd -> bindings <- bindings @ [bd]
                    | Choice3Of3 td ->
                        types <- types @ [td]
                        match td with
                        | IRTDStruct (name, fields) ->
                            currentEnv <- { currentEnv with StructDefs = Map.add name fields currentEnv.StructDefs }
                        | _ -> ()

        | _ ->
            let (items, env') = lowerTypedDecl currentEnv decl
            currentEnv <- env'
            for item in items do
                match item with
                | Choice1Of3 fd ->
                    funcs <- funcs @ [fd]
                    currentEnv <- { currentEnv with Functions = Map.add fd.Name fd.Id currentEnv.Functions }
                    currentEnv <- bindTypedVar fd.Name fd.Id currentEnv
                | Choice2Of3 bd ->
                    bindings <- bindings @ [bd]
                | Choice3Of3 td ->
                    types <- types @ [td]
                    match td with
                    | IRTDStruct (name, fields) ->
                        currentEnv <- { currentEnv with StructDefs = Map.add name fields currentEnv.StructDefs }
                    | _ -> ()
    
    // Build static function usage report
    let usageReport =
        currentEnv.StaticFunctions |> Map.map (fun name _ ->
            match Map.tryFind name currentEnv.StaticUsageTracker.Value with
            | Some u when u = (StaticUsage.CompileTime ||| StaticUsage.RunTime) -> "both"
            | Some u when u = StaticUsage.CompileTime -> "compile-time"
            | Some u when u = StaticUsage.RunTime -> "runtime"
            | _ -> "unused")
    
    // Build exports
    let exportVars =
        currentEnv.Variables
        |> Map.filter (fun name _ -> not (name.Contains(".")))
        |> Map.map (fun _ id -> { Id = id; Identity = None; IsMutable = false; Type = None; Value = None } : VarInfo)
    let exportFuncs =
        currentEnv.Functions
        |> Map.filter (fun name _ -> not (name.Contains(".")))
    let moduleExport : ModuleExport = {
        Variables = exportVars
        Functions = exportFuncs
        Types = Map.empty
        StructDefs = currentEnv.StructDefs
        UnitDefs = declaredUnits
        Aliases = rawDecls |> Option.map StaticEval.typeAliasesOf |> Option.defaultValue Map.empty
        StaticValues = currentEnv.StaticValues |> Map.filter (fun name _ -> not (name.Contains(".")))
        StaticFunctions = currentEnv.StaticFunctions |> Map.filter (fun name _ -> not (name.Contains(".")))
    }
    
    let irModule = {
        Name = modul.Name |> Option.map (String.concat ".") |> Option.defaultValue ""
        Types = types
        // Source-level functions plus all lambdas lifted to module
        // scope during lowering. Use sites reference these callables
        // via IRVar(callable.Id, funcType); the single canonical
        // definition lives here in module.Functions.
        Functions = funcs @ (currentEnv.LiftedCallables |> List.ofSeq)
        Bindings = staticsBeforeTheirReaders (Set.ofSeq currentEnv.StaticBindings) (funcs @ List.ofSeq currentEnv.LiftedCallables) bindings
        StaticFunctionUsage = usageReport
        ProviderReads = currentEnv.ProviderReads
        ProviderWrites = currentEnv.ProviderWrites
        RandomInits = currentEnv.RandomInits
        CompoundInits = currentEnv.CompoundInits
        SparseInits = currentEnv.SparseInits
        MutableArrayLets = Set.ofSeq currentEnv.MutableArrayLets
        LetMutBinders = Set.ofSeq currentEnv.LetMutBinders
        // Nothing is synthesized-from-another at lowering time; the
        // copy-producing passes (shapeMonomorphizeModule) fill this in.
        DerivedFuncOrigins = Map.empty
        FunctionAliasNames = Set.empty
        StaticTables = Set.ofSeq currentEnv.StaticTables
    }
    (irModule, moduleExport)

/// The C++ spelling of a module name as an identifier prefix: `units.SI` ->
/// `units__SI`. The same function names a binding (whose IR name is the
/// dotted `units.SI.x`, which CodeGenState.sanitizeCppName renders
/// `units__SI__x`) and a function (`units__SI__f`), so both kinds of module
/// member share one scheme.
let moduleCppPrefix (moduleName: string) : string = moduleName.Replace(".", "__")

/// The qualifier of the module at `index` in a multi-module program.
let private moduleQualifier (index: int) (moduleName: string) : string =
    if moduleName = "" then $"m{index}" else moduleName

/// MODULE NAMESPACING. Every module of a program lands in ONE C++ translation
/// unit (CodeGen merges them) and in one interpreter environment, and nothing
/// used to qualify their names: `Util.scale + Util2.scale` passed the checker
/// and died in g++ as a redeclaration of `double scale`, and a main-module
/// `let scale` collided with an imported module's `scale` the same way. (Worse
/// than a redeclaration is the silent case: a main-module FUNCTION parameter
/// named `scale` shadowed the imported global inside that function.)
///
/// So every module but the LAST -- the entry (main) module, which every path
/// that assembles a program puts last: ModuleResolve's dependency order, the
/// multi-file corpus harness, `ide check`'s dependency prepend -- has its
/// members renamed here, ONCE, after every lowering and optimization pass, so
/// the C++ lane and the interpreter consume the same names:
///   - a top-level binding `x` of module `M` becomes `M.x`: that is also its
///     print LABEL in both lanes (`M.x = ...`) and its `--print` spelling, and
///     sanitizeCppName renders it `M__x` in C++;
///   - a function `f` becomes `M__f` (functions never print). Lifted lambdas
///     (`__lambda_<id>`) are id-unique already and keep their names.
/// Every reference is IRId-based (IRVar), and codegen's VarNames map is filled
/// from these Name fields, so the rename is total by construction. The main
/// module is untouched, so a single-module program emits byte-identical C++.
///
/// TYPES are not renamed: a type name declared by two modules of one program
/// is refused by the checker (BL2009, TypeCheck.checkProgram) until type
/// identity is module-qualified.
let qualifyModuleNames (program: IRProgram) : IRProgram =
    match program.Modules with
    | [] | [ _ ] -> program
    | modules ->
        { program with
            Modules =
                modules |> List.mapi (fun i m ->
                    if Blade.Types.TypeOrigins.isMainModule i modules.Length then m
                    else
                        let q = moduleQualifier i m.Name
                        let fp = moduleCppPrefix q
                        { m with
                            Functions =
                                m.Functions |> List.map (fun f ->
                                    if f.Name.StartsWith "__lambda_" then f
                                    else { f with Name = $"{fp}__{f.Name}" })
                            Bindings =
                                m.Bindings |> List.map (fun b ->
                                    // `_(a,b)` tuple carriers are emitted by id
                                    // (bindingCppName) and never print.
                                    if b.Name.StartsWith "_(" then b
                                    else { b with Name = $"{q}.{b.Name}" }) }) }

/// G190 (e): a module binding whose whole value is a FUNCTION reference
/// (`let bomb_alias = bomb`, directly or through another such alias) and that
/// nothing assigns is that function, a pure renaming (a function value is
/// immutable): every read of the alias reads the function itself. A body
/// emitted at namespace scope (a callee of a kernel that captures an enclosing
/// parameter) used to spell the alias, a `std::function` local of main() it
/// cannot see (BL9002 at g++); naming the function instead also gives the
/// main-locality fixpoint its reference edge. The alias binding itself stays.
let private inlineModuleFunctionAliases (m: IRModule) : IRModule =
    // DECLARED functions only: a module `let op = lambda(..) -> ..` keeps its
    // own name (its call stays an unresolved function-value call, which the
    // write and totality analyses already judge -- sql-joins/019)
    let funcIds =
        m.Functions
        |> List.filter (fun f -> not (f.Name.StartsWith "__lambda") && not (f.Name.StartsWith "lambda"))
        |> List.map (_.Id) |> Set.ofList
    if Set.isEmpty funcIds then m else
    let assigned = System.Collections.Generic.HashSet<IRId>()
    let noteAssigns (e: IRExpr) =
        for r in e :: Optimize.embeddedExtentExprs e do
            iterIRExpr (fun n ->
                match n with
                | IRAssign (LVVar id, _) -> assigned.Add id |> ignore
                | _ -> ()) r
    // EVERY executable payload (Codex diff review: a reassignment inside a
    // random fill's parameter lives in a side table, not a binding value)
    for root in Optimize.compactionRoots m.Functions m do
        match root with
        | Optimize.CompactionRoot.RootBindingValue b -> noteAssigns b.Value
        | Optimize.CompactionRoot.RootSideOperand (_, _, e) -> noteAssigns e
        | Optimize.CompactionRoot.RootFunctionBody f -> noteAssigns f.Body
        | Optimize.CompactionRoot.RootType (_, t) -> for x in Optimize.irTypeExtentExprs t do noteAssigns x
        | _ -> ()
    let aliasOf =
        m.Bindings
        |> List.fold (fun (acc: Map<IRId, IRId>) b ->
            match b.Value with
            | IRVar (fid, _) when not (assigned.Contains b.Id) ->
                if funcIds.Contains fid then Map.add b.Id fid acc
                else match Map.tryFind fid acc with
                     | Some root -> Map.add b.Id root acc
                     | None -> acc
            | _ -> acc) Map.empty
    if Map.isEmpty aliasOf then m else
    let targets = aliasOf |> Map.toList |> List.map snd |> Set.ofList
    let rw =
        mapIRExpr (fun e ->
            match e with
            | IRVar (id, ty) when aliasOf.ContainsKey id -> IRVar (aliasOf[id], ty)
            // `bomb_alias |> compute`: computing a function value is the value
            // itself (the interpreter has no force for a bare function name)
            | IRCompute (IRVar (fid, ty)) when targets.Contains fid -> IRVar (fid, ty)
            | e -> e)
    { m with
        Bindings = m.Bindings |> List.map (fun b -> if aliasOf.ContainsKey b.Id then b else { b with Value = rw b.Value })
        Functions = m.Functions |> List.map (fun f -> { f with Body = rw f.Body }) }

/// Lower a typed program (with optional raw program for static evaluation)
/// Packed storage whose cell count does not fit int64 is a USER error at the
/// declaration that needs it (BL4003), not an internal one. A compact group's
/// count is a binomial -- C(n+r-1, r) symmetric/Hermitian, C(n, r)
/// antisymmetric, the iterated fold for an OrbIdx class -- and an absurd
/// extent or rank pushes it past int64. Every pool sizer computes it through
/// OrbRank's exactly-checked arithmetic, which used to surface the overflow as
/// an exception the driver could only report as BL9001 ("internal compiler
/// error ... please report it"). Checked here, once literal extents are known
/// (after shape monomorphization), over every top-level binding's type and
/// every function's parameter and return types; the whole array's cell count
/// (the compact groups times the dense extents) has to fit too.
let private refuseUncountableStorage (modules: IRModule list) : unit =
    let groupCells (ix: IRIndexType) : Result<int64, string> option =
        match ix.Extent with
        | IROrbitClass (levels, IRLit (IRLitInt n), _) ->
            Some (Blade.OrbRank.cellCountChecked (orbRankLevels levels) n
                  |> Result.mapError (fun e -> $"the class's iterated binomial over {n}: {e}"))
        | IRLit (IRLitInt n) ->
            let r = max 1 ix.Rank
            match ix.Symmetry with
            | SymSymmetric | SymHermitian when r >= 2 ->
                Some (Blade.OrbRank.binomChecked (n + int64 r - 1L) r |> Result.mapError (fun e -> $"C({n + int64 r - 1L}, {r}): {e}"))
            | SymAntisymmetric when r >= 2 ->
                Some (Blade.OrbRank.binomChecked n r |> Result.mapError (fun e -> $"C({n}, {r}): {e}"))
            | _ ->
                // A dense group: n per axis.
                Some ([ 1 .. r ] |> List.fold (fun acc _ -> acc |> Result.bind (fun a -> Blade.OrbRank.mulChecked a n)) (Ok 1L))
        | _ -> None
    // (whether a computation, whose value may never be stored, wraps the array)
    let rec arrays (waiting: bool) (t: IRType) : (IRArrayType * bool) list =
        match stripUnits t with
        | ArrayElem at -> (at, waiting) :: arrays waiting at.ElemType
        | IRTTuple ts -> ts |> List.collect (arrays waiting)
        | IRTComputation inner -> arrays true inner
        | _ -> []
    let check (owner: string) (shown: string) (deferred: bool) (t: IRType) =
        for (at, waiting) in arrays deferred t do
            let compact =
                at.IndexTypes |> List.exists (fun ix ->
                    ix.Rank >= 2 && ix.Symmetry <> SymNone || not (List.isEmpty (orbitLevelsOf ix)))
            // a plain STORED array of literal lengths too (gap G736): a waiting map or a range holds no cells
            let stored = not waiting && not at.IsVirtual && at.IndexTypes |> List.forall (fun ix -> ix.IxKind = IxKPlain && ix.Extent.IsIRLit)
            if compact || stored then
                let total =
                    if at.IndexTypes |> List.exists (fun ix -> ix.Extent = IRLit (IRLitInt 0L)) then Ok 0L else
                    at.IndexTypes |> List.choose groupCells
                    |> List.fold (fun acc r -> acc |> Result.bind (fun a -> r |> Result.bind (Blade.OrbRank.mulChecked a))) (Ok 1L)
                match total with
                | Ok _ -> ()
                | Error detail ->
                    let msg =
                        if compact then
                            $"the packed storage of {shown} ({ppIRType (mkArrayLike at)}) has more cells than a 64-bit count can hold ({detail}): a compact array this large cannot be allocated. Reduce the extent or the symmetry rank."
                        else
                            $"{shown} ({ppIRType (mkArrayLike at)}) has more cells than a 64-bit count can hold ({detail}), so it cannot be allocated. Reduce the lengths of its axes."
                    raise (Blade.Diagnostics.BladeDiagnosticException
                            (Blade.Diagnostics.mkError "BL4003" Blade.Diagnostics.PhConstraints (IR.declSpanOf owner) msg))
    for m in modules do
        for b in m.Bindings do check b.Name $"'{b.Name}'" (isDeferredValueForm b.Value) b.Type
        for f in m.Functions do
            for p in f.Params do check f.Name $"parameter '{p.Name}' of '{f.SourceName}'" false p.Type
            check f.Name $"the result of '{f.SourceName}'" false f.RetType

/// THE SORT KEY'S RESULT TYPE after monomorphization (gap G126): the type
/// check refuses a complex / tuple / array key it can see, but a key whose
/// result is still a type variable there (`function ordered(a: T^1) = sort(a,
/// lambda(x) -> x)` called on a complex array) is fixed only by the instance.
/// Checked once every instance is concrete, the same BL3033 the checker gives.
let private refuseUnorderableSortKeys (modules: IRModule list) : unit =
    let funcs = modules |> List.collect _.Functions |> List.map (fun f -> (f.Id, f)) |> Map.ofList
    let unorderable (t: IRType) =
        match stripUnits t with
        | IRTScalar (ETComplex64 | ETComplex128) | IRTTuple _ | ArrayElem _ -> true
        | IRTIdxTagged (inner, _) -> (match stripUnits inner with IRTScalar (ETComplex64 | ETComplex128) -> true | _ -> false)
        | _ -> false
    let checkExpr (owner: string) (e: IRExpr) =
        // A key named through a local alias (`let key = lambda ..` then
        // `sort(xs, key)`, Codex review round 2): the lets of this body, so
        // the alias chain resolves to the callable.
        let letValues = System.Collections.Generic.Dictionary<IRId, IRExpr>()
        iterIRExpr (fun n -> match n with IRLet (id, v, _) -> letValues[id] <- v | _ -> ()) e
        // a key no callable resolves -- a function PARAMETER, an `if` or a
        // match choosing between lambdas, a projection -- answers by its own
        // function type's result (K10 finding F7, ledger G351: it answered
        // None and the refusal was skipped; the back ends then refused the
        // program with an internal-sounding BL7004)
        let typedRet (k: IRExpr) =
            match resolveCallable k with
            | Some c -> Some c.RetType
            | None ->
                match stripUnits (typeOf k) with
                | FuncElem (_, r) -> Some r
                | _ -> None
        // WALKER: spine -- follows a sort key's let aliases to the callable; default typedRet = the resolved callable's or the key's own function type's result, so no key is skipped
        let rec callableRet (seen: Set<IRId>) (k: IRExpr) =
            match k with
            | IRVar (kid, _) ->
                (match Map.tryFind kid funcs with
                 | Some f -> Some f.RetType
                 | None ->
                     match letValues.TryGetValue kid with
                     | true, v when not (seen.Contains kid) -> callableRet (seen.Add kid) v
                     | _ -> typedRet k)
            | _ -> typedRet k
        iterIRExpr (fun n ->
            match n with
            | IRSort (_, key) ->
                let ret = callableRet Set.empty key
                match ret with
                | Some r when unorderable r ->
                    raise (Blade.Diagnostics.BladeDiagnosticException
                            (Blade.Diagnostics.mkError "BL3033" Blade.Diagnostics.PhTypes (IR.declSpanOf owner)
                                $"sort(A, key): the key must return a real, integer, Bool or String scalar -- the types sort's order is defined for -- but at this instance it returns {ppIRType r}. A complex value has no order, and a tuple or array key is not supported."))
                | _ -> ()
            | _ -> ()) e
    for m in modules do
        for b in m.Bindings do checkExpr b.Name b.Value
        for f in m.Functions do checkExpr f.Name f.Body

/// ONE EVALUATION CONTRACT FOR AN EFFECTFUL NAMED DEFERRED MAP (gap G45;
/// formalism §10.2's closing paragraph). A `let` bound to a bare map
/// (`method_for(..) <@> k`, an `object_for` application) whose evaluation
/// WRITES -- its kernel, a callee, or a named deferred producer it reads
/// assigns storage outside itself -- is evaluated ONCE, COMPLETELY, at its
/// definition, in ascending storage order, exactly as `|> compute` would:
/// every later read (two folds, a print, a partial view) reads the stored
/// array. That was already the rule in a FUNCTION or LAMBDA body, where S2
/// (forceBareCombinatorLets) forces every body-local map at its let for want
/// of a downstream forcing site; at MODULE level and in a top-level block the
/// map stayed deferred and ran once per READ, so the same two folds printed
/// 36 / counter 8 in a block and 20 / counter 4 once the block was extracted
/// into a function. A pure map keeps the deferred protocol everywhere (its
/// evaluation count is unobservable, and fusion depends on it).
///
/// The exemption is S2's own, so the two scopes keep ONE rule: a map read
/// ONLY as the operands of reduction joins stays deferred (sharing by naming:
/// the join inlines it per joint cell, and the C++ reduction-join emitter
/// needs the leg unforced), so a writing one is refused by the join rule
/// (refuseWritingJoinLegs, BL4005, which runs AFTER this pass) in a function
/// body and at module level alike. A writing map with any other reader -- an
/// alias, a view, a tuple, a plain fold -- is forced, and a join that reaches
/// it through that reader reads the stored array: no writing leg. (An unread
/// closed-form domain map, S2's second exemption, is never left unread when
/// it writes: the fold splice declines a named writing producer --
/// tryInferReduceCompute's namedWritingProducer -- so the fold reads it.)
/// A writing value-keyed WRAPPER over arrays (choice / fallback,
/// isArrayWrapperValue) is forced by the same rule (gap G50: the interpreter
/// re-ran its writing side per fold in a block or body while both compiled
/// lanes ran it once); guard and sequence keep the deferred protocol, and a
/// join over a writing wrapper it reads only as operands is still refused
/// (mutability-errors/023). The write judgment is the shared scheduling
/// predicate (an unresolvable callee counts as a write: forcing a map that
/// does not write changes no value, only its schedule).
let private forceEffectfulModuleLets (programFuncs: IRCallable list) (m: IRModule) : IRModule =
    let writes = Optimize.scheduleMayWriteIn programFuncs m
    let exempt = joinDeferrableIdsMany (m.Bindings |> List.map _.Value)
    // G50: a writing value-keyed wrapper (choice / fallback) obeys the same
    // rule as a writing map -- once, at its definition
    let isBareMap (v: IRExpr) =
        match v with
        | IRApplyCombinator _ | IRComposeApply _ -> true
        | v -> isArrayWrapperValue v
    // every block of a binding's value, wherever it stands: the statement
    // spine as S2 walks a body, and a block in an EXPRESSION position too (a
    // call argument, an operand, a fold seed -- K10 finding F5: the walk
    // stopped at those, the writing map stayed deferred, BL9002 in C++). A
    // node none of whose children changes is kept as it is.
    let rec spine (e: IRExpr) : IRExpr =
        // TAILCALLS-OFF: grows with the depth of the IR expression; guarded by StackGuard (no span in IR: the driver reports the declaration).
        StackGuard.check "IR traversal" Blade.Ast.noSpan
        match e with
        | IRLet (id, value, body) ->
            let value' =
                if isBareMap value && not (exempt.Contains id) && writes value then IRCompute value
                else spine value
            let body' = spine body
            if obj.ReferenceEquals(value', value) && obj.ReferenceEquals(body', body) then e
            else IRLet (id, value', body')
        | ExprShape ([], _) -> e
        | ExprShape (children, rebuild) ->
            let children' = children |> List.map spine
            if List.forall2 (fun (a: IRExpr) b -> obj.ReferenceEquals(a, b)) children children' then e
            else rebuild children'
    let bindings =
        m.Bindings |> List.map (fun b ->
            if isBareMap b.Value then
                if not (exempt.Contains b.Id) && writes b.Value then { b with Value = IRCompute b.Value } else b
            else { b with Value = spine b.Value })
    { m with Bindings = bindings }

/// The program-wide context the write refusals share: every callable, every
/// let-bound value (ids are unique per program), the assignable block lets,
/// let-alias chasing, the callee resolver and the shared write analysis's facts
/// (Optimize.exprMayWriteWith / callableWriteSummaryWith).
let private programWriteContext (modules: IRModule list) =
    let funcs =
        modules |> List.collect _.Functions |> List.map (fun f -> (f.Id, f)) |> Map.ofList
    // Every let-bound value in the program (ids are unique per program): a leg
    // that NAMES a deferred computation, an alias of one, or an alias of a
    // callable resolves through it.
    let lets = System.Collections.Generic.Dictionary<IRId, IRExpr>()
    // the lets of the extents types carry too (a range bound may bind its
    // own scratch: round 4 wave 6, the shared write analysis's roots)
    let noteLets (e: IRExpr) =
        for r in e :: Optimize.embeddedExtentExprs e do
            iterIRExpr (fun n -> match n with IRLet (id, v, _) -> lets[id] <- v | _ -> ()) r
    for m in modules do
        for b in m.Bindings do
            lets[b.Id] <- b.Value
            noteLets b.Value
        for f in m.Functions do noteLets f.Body
        // the side tables' payloads bind lets too (a random fill's parameter
        // block): G190 (c) judges their calls (Codex diff review round 3)
        for root in Optimize.compactionRoots m.Functions m do
            match root with
            | Optimize.CompactionRoot.RootSideOperand (_, _, e) -> noteLets e
            | _ -> ()
    let mutableLets = modules |> List.fold (fun acc m -> Set.union acc m.MutableArrayLets) Set.empty
    // WALKER: spine -- follows let aliases of a name; default e = "end of the chain", safe because resolve then answers None and the WriteFacts count an unresolved callee as a write (UnknownIsWrite = true, programWriteContext)
    let rec chaseAlias (seen: Set<IRId>) (e: IRExpr) : IRExpr =
        match e with
        | IRVar (id, _) when not (funcs.ContainsKey id) && not (seen.Contains id) ->
            (match lets.TryGetValue id with
             | true, (IRVar _ as v) -> chaseAlias (seen.Add id) v
             | _ -> e)
        | _ -> e
    let resolve (e: IRExpr) =
        match chaseAlias Set.empty e with
        | IRVar (id, _) -> Map.tryFind id funcs
        | _ -> None
    // `let mut a = Z` over a dense, ragged or dependent-index array
    // deep-copies Z in every lane.
    let copied (id: IRId) =
        mutableLets.Contains id
        && (match lets.TryGetValue id with
            | true, (IRVar (_, ty)) ->
                (match stripUnits ty with
                 | ArrayElem at -> isPlainOrRaggedCopyIndexList at.IndexTypes
                 | _ -> false)
            | _ -> false)
    let facts : Optimize.WriteFacts =
        { Resolve = resolve
          OuterLet = (fun id -> match lets.TryGetValue id with | true, v -> Some v | _ -> None)
          CopiedLet = copied
          UnknownIsWrite = true
          KeepsNothing = (fun _ -> false)
          MovesInto = (fun _ -> None)
          Callbacks = (fun _ -> None) }
    (funcs, lets, mutableLets, chaseAlias, resolve, facts)

/// THE REPRO DEMAND ON EACH FOLD USE (gap G80). A fold performed in a `where
/// repro` body declines reordering WHATEVER ITS KERNEL (formalism 2.4: the
/// body "declines reordered folds"), but every lane's licence predicate
/// (`CodeGenExprSupport.foldReorderLicensed`, which the LLVM lane's
/// `foldFmfLicensed` / `foldFmfDecorable` read) consults the KERNEL's
/// `IsRepro`: a kernel lifted from the body carries it (TypedLowerEnv.InRepro),
/// a callable declared ELSEWHERE -- `reduce(xs, add)` with `add` a top-level or
/// imported function, a lambda lifted outside the body -- does not. So in the
/// body of every `IsRepro` callable of the program, each `reduce` (stored and
/// fused; a join's kernels leg by leg) whose kernel names such a binary
/// callable -- directly, or through `let k = add` aliases (local or
/// top-level, any chain) -- is pointed, FOR THAT USE ONLY, at the callable's
/// REPRO TWIN: an exact copy (same parameters, parameter ids, body, captures,
/// clauses and SourceName; a fresh id and emitted name; `IsRepro`) placed
/// right after its origin IN THE MODULE THAT DEFINES IT and recorded in
/// `DerivedFuncOrigins` (so codegen emits it at its origin's program point,
/// a main-local `std::function` included). Sharing the parameter ids keeps
/// every nested closure the body lifts valid -- a lambda inside the kernel
/// capturing its parameter captures the twin's (shape monomorphization's
/// copies share ids the same way); the SourceName keeps a panic's frame, and
/// `copyTwinDeclSpans` its declaration location, those of the origin. Every
/// clause is copied, so a `where omp` request is still a request, declined
/// by the repro veto with its census line. The twin's body is compiled
/// strict too (contraction off), as the body that runs it is; the origin's
/// other uses keep their licence. A function-typed PARAMETER kernel has no
/// callable to point at -- both compiled lanes refuse such a fold anyway
/// (BL7004 deferred, a pre-existing BL9002 stored) -- and is left as written.
/// Runs over the WHOLE PROGRAM after monomorphization, before every
/// per-module pass; a no-op in the reproducible build, where every fold is
/// strict. Returns the program and the (twin id, origin id) pairs.
let reproFoldUsesProgram (irModules: IRModule list) (builder: IRBuilder) : IRModule list * (IRId * IRId) list =
    let allFuncs = irModules |> List.collect _.Functions
    if Blade.Toolchain.fpReproEnabled () || not (allFuncs |> List.exists _.IsRepro) then irModules, []
    else
    let funcs = allFuncs |> List.map (fun f -> (f.Id, f)) |> Map.ofList
    let twins = System.Collections.Generic.Dictionary<IRId, IRCallable>()   // origin id -> its repro twin
    // a NAME bound to a callable -- `let k = add` in a body or at module level,
    // through any chain of such lets -- is that callable here
    let aliasOf =
        let acc = System.Collections.Generic.Dictionary<IRId, IRId>()
        let note (id: IRId) (v: IRExpr) = match v with IRVar (g, FuncElem _) -> acc[id] <- g | _ -> ()
        for m in irModules do
            for b in m.Bindings do note b.Id b.Value
            for f in m.Functions do iterIRExpr (fun e -> match e with IRLet (id, v, _) -> note id v | _ -> ()) f.Body
        let rec chase (seen: Set<IRId>) (id: IRId) =
            match acc.TryGetValue id with
            | true, g when not (seen.Contains g) && not (funcs.ContainsKey id) -> chase (seen.Add id) g
            | _ -> id
        chase Set.empty
    // WALKER: spine -- points a binary callable kernel (through aliases) at its repro twin; default k = "not a named callable", safe because every emitter licence resolves only an IRVar kernel (IR.resolveCallable), so the fold stays serial
    let rec variantOf (k: IRExpr) : IRExpr =
        match k with
        | IRTuple ks -> IRTuple (ks |> List.map variantOf)
        | IRVar (id0, (FuncElem (paramTys, _) as fty)) when paramTys.Length = 2 ->
            let id = aliasOf id0
            (match Map.tryFind id funcs with
             | Some c when not c.IsRepro && c.Params.Length = 2 ->
                 let twin =
                     match twins.TryGetValue id with
                     | true, w -> w
                     | _ ->
                         let cid = builder.FreshId()
                         let w = { c with Id = cid; Name = $"{c.Name}__repro{cid}"; IsRepro = true }
                         twins[id] <- w
                         w
                 IRVar (twin.Id, fty)
             | _ -> k)
        | _ -> k
    let rewriteBody (body: IRExpr) =
        body |> mapIRExpr (fun e ->
            match e with
            | IRReduce (src, k, init) -> IRReduce (src, variantOf k, init)
            | IRReduceCompute (comp, k, init) -> IRReduceCompute (comp, variantOf k, init)
            | _ -> e)
    let rewritten =
        irModules |> List.map (fun m ->
            { m with Functions = m.Functions |> List.map (fun f -> if f.IsRepro then { f with Body = rewriteBody f.Body } else f) })
    if twins.Count = 0 then irModules, []
    else
        let placed =
            rewritten |> List.map (fun m ->
                let mine = m.Functions |> List.choose (fun f -> match twins.TryGetValue f.Id with | true, w -> Some (f.Id, w) | _ -> None)
                if mine.IsEmpty then m
                else
                    { m with
                        Functions = m.Functions |> List.collect (fun f -> match twins.TryGetValue f.Id with | true, w -> [ f; w ] | _ -> [ f ])
                        DerivedFuncOrigins = mine |> List.fold (fun acc (oid, w) -> Map.add w.Id oid acc) m.DerivedFuncOrigins })
        placed, (twins |> Seq.map (fun kv -> (kv.Value.Id, kv.Key)) |> List.ofSeq)

/// The repro twins' DECLARATION SPANS (gap G80 / G76): a twin is located
/// where its origin is declared, in every lane. Run on the FINAL program
/// (after module qualification, which prefixes a non-main module's names):
/// the twin's emitted name gets its origin's recorded span.
let copyTwinDeclSpans (program: IRProgram) (pairs: (IRId * IRId) list) : unit =
    if not pairs.IsEmpty then
        let byId = program.Modules |> List.collect _.Functions |> List.map (fun f -> (f.Id, f)) |> Map.ofList
        for (tid, oid) in pairs do
            match Map.tryFind tid byId, Map.tryFind oid byId with
            | Some t, Some o ->
                let s = IR.declSpanOf o.Name
                let s = if s.StartLine > 0 then s else IR.declSpanOf o.SourceName
                IR.recordDeclSpan t.Name s
            | _ -> ()

/// The kernel-invariant hoist's minted callables (gap G151): each takes the
/// span of the declaration its code stood in per cell -- the kernel, or the
/// function / binding the nest stands in (Optimize.HoistDeclSource) -- keyed by
/// its FINAL name, after module qualification, as `copyTwinDeclSpans` does.
/// Mint order: a source is never a callable minted later.
let copyHoistDeclSpans (program: IRProgram) (pairs: (IRId * Optimize.HoistDeclSource) list) : unit =
    if not pairs.IsEmpty then
        let fns = program.Modules |> List.collect _.Functions |> List.map (fun f -> (f.Id, f)) |> Map.ofList
        let bs = program.Modules |> List.collect _.Bindings |> List.map (fun b -> (b.Id, b)) |> Map.ofList
        for (mid, src) in pairs do
            match Map.tryFind mid fns with
            | Some m ->
                let s =
                    match src with
                    | Optimize.HoistDeclSource.LocatedAsCallable oid ->
                        (match Map.tryFind oid fns with
                         | Some o ->
                            let s = IR.declSpanOf o.Name
                            if s.StartLine > 0 then s else IR.declSpanOf o.SourceName
                         | None -> Blade.Ast.noSpan)
                    | Optimize.HoistDeclSource.LocatedAsBinding bid ->
                        (match Map.tryFind bid bs with
                         | Some b -> IR.declSpanOf b.Name
                         | None -> Blade.Ast.noSpan)
                IR.recordDeclSpan m.Name s
            | None -> ()

/// The span of the ONE declaration that names each of `unplaced`, directly or through
/// others of them; `noSpan` for one that declarations at two places name, because which of
/// them is running is not known. One that nothing names is not in the answer.
/// `spanOf` places every other function.
let placesOf (modules: IRModule list) (unplaced: Map<IRId, IRCallable>) (spanOf: IRCallable -> Span) : Map<IRId, Span> =
    if unplaced.IsEmpty then Map.empty else
    let named (es: IRExpr list) =
        let acc = System.Collections.Generic.HashSet<IRId>()
        for e in es do
            for x in e :: Optimize.embeddedExtentExprs e do
                x |> iterIRExpr (fun n -> match n with IRVar (id, _) when unplaced.ContainsKey id -> acc.Add id |> ignore | _ -> ())
        List.ofSeq acc
    let bodyNames = unplaced |> Map.map (fun _ f -> named [ f.Body ])
    let owners =
        modules |> List.collect (fun m ->
            (m.Bindings |> List.map (fun b -> (declSpanOf b.Name, named (Optimize.bindingPayload m b @ Optimize.irTypeExtentExprs b.Type))))
            @ (m.Functions |> List.filter (fun f -> not (unplaced.ContainsKey f.Id)) |> List.map (fun f -> (spanOf f, named [ f.Body ]))))
    let places = System.Collections.Generic.Dictionary<IRId, Span>()
    for (span, ids) in owners do
        let seen = System.Collections.Generic.HashSet<IRId>()
        let work = System.Collections.Generic.Stack<IRId>(ids)
        while work.Count > 0 do
            let id = work.Pop()
            if seen.Add id then
                places[id] <-
                    (match places.TryGetValue id with
                     | true, s when (s.File, s.StartLine) <> (span.File, span.StartLine) -> noSpan
                     | _ -> span)
                for k in bodyNames[id] do work.Push k
    places |> Seq.map (|KeyValue|) |> Map.ofSeq

/// WHERE A GENERATED ROUTINE STANDS (gap G1206). A guard is located at the declaration being
/// emitted, and a routine an elaborator made (`__math_1` for `m.inv`) is one the source does
/// not hold, so a guard in its body had no line. It takes the line of the one declaration that
/// uses it (IR.recordRoutineSpan) -- or of the CALL, where the routine was made for one: the
/// math module makes a copy of a routine that can refuse for each line that calls it, and its
/// body has that call's span (`made`, by the routine's source name; the same name may stand in
/// two modules, so the span counts only inside the declaration). Run on the FINAL program,
/// like `copyTwinDeclSpans`.
let placeRoutines (made: Map<string, Span list>) (program: IRProgram) : unit =
    let isDeclared (f: IRCallable) = (declSpanOf f.Name).StartLine > 0 || (declSpanOf f.SourceName).StartLine > 0
    let routines =
        program.Modules |> List.collect _.Functions
        |> List.filter (fun f -> Blade.ElabShapes.domainOfGenerated f.SourceName <> "" && not (isDeclared f))
        |> List.map (fun f -> (f.Id, f)) |> Map.ofList
    let spanOf (f: IRCallable) = guardSpanOf f.Name f.SourceName
    // a lifted lambda has no line yet (CodeGenLoopNest.placeLambdas runs later): a call inside one is looked for
    // through it, in the declaration that holds it
    let lambdas =
        program.Modules |> List.collect _.Functions
        |> List.filter (fun f -> isAnonymousCallable f && not (routines.ContainsKey f.Id) && (spanOf f).StartLine = 0)
        |> List.map (fun f -> (f.Id, f))
    placesOf program.Modules (lambdas |> List.fold (fun m (id, f) -> Map.add id f m) routines) spanOf
    |> Map.filter (fun id _ -> routines.ContainsKey id)
    |> Map.iter (fun id decl ->
        let call =
            Map.tryFind routines[id].SourceName made |> Option.defaultValue []
            |> List.tryFind (fun s -> s.File = decl.File && s.StartLine >= decl.StartLine && s.StartLine <= decl.EndLine)
        recordRoutineSpan routines[id].Name (defaultArg call decl))

/// Every EXECUTABLE expression of a module: function bodies, binding values
/// and the side-table payloads each back end and the interpreter run at a
/// binding's site -- random fills (the modulus; a generator's key,
/// parameters, weights and address), compound constructors (dense source and
/// mask) and sparse constructors (the values). Provider specs carry no
/// expression.
let moduleExecutablePayloads (m: IRModule) : IRExpr list =
    [ for f in m.Functions do yield f.Body
      for b in m.Bindings do yield b.Value
      for kv in m.RandomInits do
          match kv.Value with
          | FillModulus e -> yield e
          | RandGen (_, key, pars, weights, address) ->
              yield key
              yield! pars
              match weights with Some (w, _) -> yield w | None -> ()
              match address with Some (s, o) -> yield s; yield o | None -> ()
      for kv in m.CompoundInits do
          let (d, k) = kv.Value
          yield d
          yield k
      for kv in m.SparseInits do yield kv.Value ]

/// `moduleExecutablePayloads`'s surface, rewritten: `body` over function
/// bodies and binding values, `side` over the side-table payloads.
let mapModuleExecutablePayloads (body: IRExpr -> IRExpr) (side: IRExpr -> IRExpr) (m: IRModule) : IRModule =
    { m with
        Functions = m.Functions |> List.map (fun f -> { f with Body = body f.Body })
        Bindings = m.Bindings |> List.map (fun b -> { b with Value = body b.Value })
        RandomInits =
            m.RandomInits |> Map.map (fun _ spec ->
                match spec with
                | FillModulus e -> FillModulus (side e)
                | RandGen (kind, key, pars, weights, address) ->
                    RandGen (kind, side key, pars |> List.map side,
                             weights |> Option.map (fun (w, n) -> (side w, n)),
                             address |> Option.map (fun (s, o) -> (side s, side o))))
        CompoundInits = m.CompoundInits |> Map.map (fun _ (d, k) -> (side d, side k))
        SparseInits = m.SparseInits |> Map.map (fun _ e -> side e) }

// an axis whose length is one number (that of the groups is: one cell per group, stored densely)
let private isPlainAxis (ix: IRIndexType) = ix.Rank = 1 && ix.Symmetry = SymNone && (ix.IxKind = IxKPlain || ix.IxKind = IxKGroupOuter)

// the component of a tuple type a path names; None = "not that tuple", safe because nothing is stated there
let rec private componentAt (path: int list) (t: IRType) : IRType option =
    match path, stripUnits t with
    | [], t -> Some t
    | i :: rest, IRTTuple ts when i < ts.Length -> componentAt rest ts[i]
    | _ -> None

// the axes of the array at `path` in a type: each with its length, None where only the run knows it
let private axesOfType (path: int list) (t: IRType) : (IRIndexType * int64 option) list option =
    match componentAt path t with
    | Some (ArrayElem at) -> Some (at.IndexTypes |> List.map (fun ix -> (ix, tryEvalIntIR ix.Extent)))
    | _ -> None

// the axes of the array at `path` in a value: each with its length, None where
// only the run knows it. An `if` / `match` is typed by its first arm; its
// length is the run's as soon as one arm's is.
// `callee` answers for a call: each axis is as long as the result the callee states
// or builds, or as the argument of the parameter that shares its extent. The type
// written on the call itself says nothing: where a length is compared, that type is
// the claim the comparison is about (compareStatedLengths types the value so).
// the value positions of a block and the components of a tuple; the default reads the node's own type
let rec private axesOfValueWith (callee: IRId -> IRCallable option) (moduleTypes: Map<IRId, IRType>) (path: int list) (e: IRExpr) : (IRIndexType * int64 option) list option =
    StackGuard.check "stated lengths" Blade.Ast.noSpan
    let axesOfValue = axesOfValueWith callee
    let ofType = axesOfType path
    let ownType () = (try Some (typeOf e) with ex when not (Blade.Failure.mustSurface ex) -> None) |> Option.bind ofType
    let either a b =
        match a, b with
        | Some xs, Some ys when List.length xs = List.length ys ->
            Some (List.map2 (fun (ix, m: int64 option) (_, n) -> (ix, (if m = n then m else None))) xs ys)
        | _ -> a
    match path, e with
    | i :: rest, IRTuple es when i < es.Length -> axesOfValue moduleTypes rest es[i]
    | _, IRVar (id, ty) -> ofType (Map.tryFind id moduleTypes |> Option.defaultValue ty)
    | _, IRIf (_, a, b) -> either (axesOfValue moduleTypes path a) (axesOfValue moduleTypes path b)
    | _, IRMatch (_, first :: rest) -> rest |> List.fold (fun acc c -> either acc (axesOfValue moduleTypes path c.Body)) (axesOfValue moduleTypes path first.Body)
    | _, IRLet (_, _, body) | _, IRCompute body -> axesOfValue moduleTypes path body
    | _, IRApp (IRVar (id, _), args, _) when (callee id).IsSome ->
        let f = (callee id).Value
        // the argument's length, at the axis of a parameter the result's extent is
        let ofArgument (extent: IRExpr) =
            if extent = IRParam ("?", 0, IRTNat None) then None
            else
                List.zip (List.truncate args.Length f.Params) (List.truncate f.Params.Length args)
                |> List.tryPick (fun (p, a) ->
                    match stripUnits p.Type with
                    | ArrayElem pt ->
                        pt.IndexTypes |> List.tryFindIndex (fun ix -> isPlainAxis ix && ix.Extent = extent)
                        |> Option.bind (fun k ->
                            match axesOfValue moduleTypes [] a with
                            | Some axes when axes.Length = pt.IndexTypes.Length -> snd (axes[k])
                            | _ -> None)
                    | _ -> None)
        let built = lazy (axesOfValueWith (fun _ -> None) moduleTypes path f.Body)
        (match ofType f.RetType with
         | Some axes ->
            let ofBody (k: int) =
                match built.Value with
                | Some xs when xs.Length = axes.Length -> snd (xs[k])
                | _ -> None
            Some (axes |> List.mapi (fun k (ix, n) ->
                let known =
                    n
                    |> Option.orElseWith (fun () -> ofArgument ix.Extent)
                    |> Option.orElseWith (fun () -> ofBody k)
                (ix, known)))
         | None -> built.Value)
    | _ -> ownType ()

let private axesOfValue = axesOfValueWith (fun _ -> None)

// the value position of a block; default = "no choice", safe because the check then stays
let rec private isChosenValue (v: IRExpr) = match v with IRIf _ | IRMatch _ -> true | IRLet (_, _, b) -> isChosenValue b | _ -> false
// WALKER: spine -- the call of a KNOWN function a block or a `|> compute` hands on; default = "no call", safe because the check then stays
let rec private isCalledValue (callee: IRId -> IRCallable option) (v: IRExpr) =
    match v with
    | IRApp (IRVar (id, _), _, _) -> (callee id).IsSome
    | IRLet (_, _, b) | IRCompute b -> isCalledValue callee b
    | _ -> false

/// What an extent expression is, where the types settle it: a literal, the static
/// extent of the array it reads, or a component of the tuple `extents` answers. A
/// name that holds a CHOICE (`given`) has the length all its arms have; one that
/// holds a CALL has the length of the call's result (axesOfValueWith), which is
/// how the state of a leading-axis fold keeps the length of its seed.
let rec private settledExtent (callee: IRId -> IRCallable option) (moduleTypes: Map<IRId, IRType>) (given: Map<IRId, IRExpr>) (e: IRExpr) : int64 option =
    // WALKER: spine -- the components between a length check and the name it reads; default = "no name"
    let rec givenAt (path: int list) (e: IRExpr) =
        match e with
        | IRTupleProj (x, i, _) -> givenAt (i :: path) x
        | IRVar (id, _) -> Map.tryFind id given |> Option.map (fun v -> (path, v))
        | _ -> None
    // the shapes lowerTypedExtents builds; the default asks tryEvalIntIR, and None = "only the run knows", safe because the check then stays
    match e with
    | IRTupleProj (IRTuple es, i, _) when i < es.Length -> settledExtent callee moduleTypes given es[i]
    | IRExtent (arr, k) ->
        let ofValue (path, v) = axesOfValueWith callee moduleTypes path v |> Option.bind (List.tryItem k) |> Option.bind snd
        (match givenAt [] arr with
         | Some (path, v) when isChosenValue v -> axesOfValue moduleTypes path v |> Option.bind (List.tryItem k) |> Option.bind snd
         | called ->
             (match (try Some (stripUnits (typeOf arr)) with ex when not (Blade.Failure.mustSurface ex) -> None) with
              | Some (ArrayElem at) when k < at.IndexTypes.Length -> tryEvalIntIR at.IndexTypes[k].Extent
              | _ -> None)
             |> Option.orElseWith (fun () -> called |> Option.bind ofValue))
    | _ -> tryEvalIntIR e

/// `extents(a)` of the checker's length comparison, `extents(a)[k] == n` with the
/// code BL8011 (TypeCheckSupport.lengthChecks): the array read, the axis,
/// and the stated length.
[<return: Struct>]
let internal (|StatedLengthCheck|_|) (e: IRExpr) =
    match e with
    | IRConstraintCheck (IRBinOp (_, IREq, read, IRLit (IRLitInt n), _), "BL8011", _, _) ->
        (match read with
         | IRExtent (a, axis)
         | IRTupleProj (IRTuple [ IRExtent (a, axis) ], 0, _) -> ValueSome (struct (a, axis, n))
         | IRTupleProj (IRTuple es, k, _) when k < es.Length ->
            (match es[k] with IRExtent (a, axis) -> ValueSome (struct (a, axis, n)) | _ -> ValueNone)
         | _ -> ValueNone)
    | _ -> ValueNone

/// The calls whose result has a name only for its length to be compared on the way to
/// one assignment (`let v = f(k)`, the comparisons, `s = v`, nothing else naming v):
/// such an assignment takes what `s = f(k)` takes, and no copy more (gap G1050).
let private comparedCalls (body: IRExpr) : System.Collections.Generic.Dictionary<IRId, IRExpr> =
    let calls = System.Collections.Generic.Dictionary<IRId, IRExpr * int>()
    // WALKER: spine -- the comparisons between the name and its assignment; default None = "not that shape", safe because the assignment is then judged by the name and copies
    let rec reads (id: IRId) (n: int) (e: IRExpr) : int option =
        match e with
        | IRLet (_, StatedLengthCheck (struct (IRVar (v, _), _, _)), rest) when v = id -> reads id (n + 1) rest
        | IRAssign (IRVar _, IRVar (v, _)) | IRLet (_, IRAssign (IRVar _, IRVar (v, _)), _) when v = id && n > 0 -> Some (n + 1)
        | _ -> None
    body |> iterIRExpr (fun n ->
        match n with
        | IRLet (id, (IRApp _ as call), rest) -> reads id 0 rest |> Option.iter (fun k -> calls[id] <- (call, k))
        | _ -> ())
    let named = System.Collections.Generic.Dictionary<IRId, int>()
    if calls.Count > 0 then
        body |> iterIRExpr (fun n ->
            match n with
            | IRVar (id, _) when calls.ContainsKey id -> named[id] <- (match named.TryGetValue id with | true, k -> k + 1 | _ -> 1)
            | _ -> ())
    let kept = System.Collections.Generic.Dictionary<IRId, IRExpr>()
    for KeyValue (id, (call, k)) in calls do if named[id] = k then kept[id] <- call
    kept

/// THE COMPARISON GOES AHEAD OF WHAT TAKES THE VALUE (gaps G720, G1050). A value the
/// checker compares is held under a name, `{ let v = value; <checks>; v }`
/// (TypeCheckSupport.compareStatedLengths).
/// A NAME a tuple, a struct or a call takes is compared itself, ahead of it: they
/// share its array, where a value of their own is a copy (formalism 2.7). The value
/// an assignment takes is named and compared ahead of the assignment, a statement
/// of its own: a name is assigned as itself, a call's result as `s = f(k)` assigns
/// it (comparedCalls), and a map is computed by a `let` (the generator has no form
/// for one inside an assigned block).
let private checksAhead : IRExpr -> IRExpr =
    let wrap (checks: (IRId * IRExpr) list) (body: IRExpr) = List.foldBack (fun (id, check) acc -> IRLet (id, check, acc)) checks body
    // WALKER: spine -- the comparisons in front of a value; the default is the value itself
    let rec leading (e: IRExpr) : (IRId * IRExpr) list * IRExpr =
        match e with
        | IRLet (id, (StatedLengthCheck _ as check), rest) ->
            let (checks, last) = leading rest
            ((id, check) :: checks, last)
        | _ -> ([], e)
    let taken (m: IRExpr) : (IRId * IRExpr) list * IRExpr =
        match m with
        | IRLet (id, IRVar (source, _), rest) ->
            (match leading rest with
             | (((_ :: _) as checks), IRVar (r, ty)) when r = id ->
                let ofSource = mapIRExpr (fun e -> match e with IRVar (v, t) when v = id -> IRVar (source, t) | _ -> e)
                (checks |> List.map (fun (c, check) -> (c, ofSource check)), IRVar (source, ty))
             | _ -> ([], m))
        | _ ->
            match leading m with
            | (((_ :: _) as checks), ((IRVar _ | IRTuple _ | IRStructLit _ | IRApp _) as v)) -> (checks, v)
            | _ -> ([], m)
    let ahead (members: IRExpr list) (build: IRExpr list -> IRExpr) (asIs: IRExpr) : IRExpr =
        let parts = members |> List.map taken
        match parts |> List.collect fst with
        | [] -> asIs
        | checks -> wrap checks (build (List.map snd parts))
    // WALKER: spine -- a place whose own evaluation does nothing; default false = "may do something", safe because the assignment then stays as it is
    let rec isPlace (e: IRExpr) =
        match e with
        | IRVar _ -> true
        | IRFieldAccess (x, _) | IRTupleProj (x, _, _) -> isPlace x
        | IRIndex (x, positions, _) -> isPlace x && positions |> List.forall (fun p -> p.IsIRVar || p.IsIRLit)
        | _ -> false
    // `held` as statements that end in one assignment: what goes ahead of it, and the assignment
    let assignedLast (held: IRExpr) : ((IRId * IRExpr) list * IRExpr) option =
        match leading held with
        | (((_ :: _) as checks), (IRAssign _ as assign)) -> Some (checks, assign)
        | ([], IRLet (id, v, rest)) ->
            (match leading rest with
             | (((_ :: _) as checks), (IRAssign (_, IRVar (r, _)) as assign)) when r = id -> Some ((id, v) :: checks, assign)
             | _ -> None)
        | _ -> None
    mapIRExpr (fun n ->
        match n with
        | IRTuple es -> ahead es IRTuple n
        | IRStructLit (name, fs) -> ahead (List.map snd fs) (fun vs -> IRStructLit (name, List.zip (List.map fst fs) vs)) n
        | IRAppAt (h, args, ty, loc) -> ahead args (fun args -> IRAppAt (h, args, ty, loc)) n
        | IRAssign (target, (IRLet (id, value, rest) as held)) when isPlace target ->
            (match taken held, leading rest with
             | (((_ :: _) as checks), v), _ -> wrap checks (withAssignParts n (target, v))
             | _, (((_ :: _) as checks), (IRVar (r, _) as v)) when r = id -> IRLet (id, value, wrap checks (withAssignParts n (target, v)))
             | _ -> n)
        // (the assignment is a statement: what follows it follows the name too)
        | IRLet (dummy, (IRLet _ as held), body) ->
            (match assignedLast held with
             | Some (before, assign) -> wrap before (IRLet (dummy, assign, body))
             | None -> n)
        | _ -> n)

/// THE LENGTH CHECKS AN INSTANCE SETTLES (gap G720). The checker compares a value
/// with the length a type states where it cannot know the value's
/// (TypeCheckSupport.compareStatedLengths, BL8011); in a generic body that is
/// before the instance's types are known. A check whose two lengths are equal
/// literals now is dropped, with the name that held the value for it; one that is
/// left goes ahead of what takes the value (checksAhead). Runs after the
/// monomorphizers; a program without such a check comes back unchanged.
let settleLengthChecks (irModules: IRModule list) : IRModule list =
    let isLengthCheck (e: IRExpr) = match e with IRConstraintCheck (IRBinOp (_, IREq, _, IRLit (IRLitInt _), _), "BL8011", _, _) -> true | _ -> false
    let holds (test: IRExpr -> bool) = irModules |> List.exists (fun m -> moduleExecutablePayloads m |> Seq.exists (existsIRExpr test))
    if not (holds isLengthCheck) then irModules else
    let settledAhead = List.map (mapModuleExecutablePayloads checksAhead checksAhead)
    let moduleTypes = irModules |> List.collect _.Bindings |> List.map (fun b -> (b.Id, b.Type)) |> Map.ofList
    let callables = irModules |> List.collect _.Functions |> List.map (fun f -> (f.Id, f)) |> Map.ofList
    let callee (id: IRId) = Map.tryFind id callables
    let given =
        let acc = System.Collections.Generic.Dictionary<IRId, IRExpr>()
        let tells (v: IRExpr) = isChosenValue v || isCalledValue callee v
        for m in irModules do
            for b in m.Bindings do if tells b.Value then acc[b.Id] <- b.Value
            for p in moduleExecutablePayloads m do
                iterIRExpr (fun e -> match e with IRLet (id, v, _) when tells v -> acc[id] <- v | _ -> ()) p
        acc |> Seq.map (fun kv -> (kv.Key, kv.Value)) |> Map.ofSeq
    let settled (e: IRExpr) =
        match e with
        | IRConstraintCheck (IRBinOp (_, IREq, l, IRLit (IRLitInt n), _), _, _, _) when isLengthCheck e -> settledExtent callee moduleTypes given l = Some n
        | _ -> false
    if not (holds settled) then settledAhead irModules
    else
        let dropped = System.Collections.Generic.HashSet<IRId>()
        let rec subjectOf (e: IRExpr) =
            // WALKER: spine -- the array a length check reads; default = "no name held it", safe because the let around it then stays
            match e with
            | IRBinOp (_, _, l, _, _) -> subjectOf l
            | IRTupleProj (IRTuple (x :: _), _, _) | IRTupleProj (x, _, _) | IRExtent (x, _) -> subjectOf x
            | IRVar (id, _) -> dropped.Add id |> ignore
            | _ -> ()
        let drop =
            mapIRExpr (fun e ->
                match e with
                | IRLet (_, (IRConstraintCheck (cond, _, _, _) as c), rest) when settled c -> subjectOf cond; rest
                | IRLet (id, v, IRVar (id', _)) when id = id' && dropped.Contains id -> v
                | _ -> e)
        irModules |> List.map (fun m ->
            let m = { m with Bindings = m.Bindings |> List.filter (fun b -> not (settled b.Value)) }
            mapModuleExecutablePayloads drop drop m)
        |> settledAhead

/// THE LENGTH A PARAMETER STATES, AGAINST ONE ONLY THE RUN KNOWS (gap G560). A
/// literal length is ground truth to every lane -- loop bounds, allocations,
/// subscripts -- and the checker compares it with another LITERAL only (BL3016,
/// `staticExtentClash`): a run-time length met it unchecked, and the compiled
/// lanes read past the end of a shorter array, or stopped short in a longer one.
///
/// A call, or a kernel's application, that hands such an array to an axis whose
/// type states a length (IRParam.Stated) is pointed, FOR THAT USE ONLY, at the
/// callable's COMPARING TWIN: an exact copy, as reproFoldUsesProgram's twins are
/// (parameter ids shared), whose body first compares the lengths. The arguments
/// stay as they were written, so whoever owns one still does. A mismatch is
/// BL8011, the co-iteration check's code, in every lane, which all read this one
/// tree. An array of ANOTHER literal length, which only a generic function's
/// instance can bring here, is such a mismatch too: a check that fails where the
/// call runs, not a refusal, since the body may ask for the length first.
///
/// A FUNCTION VALUE handed to a slot that does not state the length (`ap(f: T^1 ->
/// Float64, v: T^1) = f(v)`) is the twin that compares all of them; a call THROUGH
/// a function value compares what the value's own type states, at the call.
///
/// A length the COMPILER put in a type -- a specialization's, a leading-axis
/// fold's state -- is never compared, and a program with no such use
/// comes back as it was, down to the ids the builder mints. Runs over the whole
/// program after the monomorphizers (every argument's type is final) and before
/// the judgments and the optimizer.
///
/// A function value that is STORED or handed back (a field, a tuple's component,
/// an arm, a result) may be called by a name nobody can follow, at a type that no
/// longer states the length. Where the program has such a call with a length to
/// compare, the value is the twin that compares it. A function's call of ITSELF
/// is compared where it is: the twin and the function would each have to be
/// declared before the other.
let compareDeclaredLengths (irModules: IRModule list) (builder: IRBuilder) : IRModule list * (IRId * IRId) list =
    // (a call through a struct's field is judged by the field's type, which `typeOf`
    // reads from the program's struct declarations: no earlier step registered them)
    let structs = irModules |> List.collect (fun m -> m.Types |> List.filter _.IsIRTDStruct)
    if not structs.IsEmpty then IR.setStructFieldsCache structs
    let funcs = irModules |> List.collect _.Functions |> List.map (fun f -> (f.Id, f)) |> Map.ofList
    // what a module-level name is DECLARED at: an occurrence may be typed at the
    // slot it is handed to (a parameter default)
    let moduleTypes = irModules |> List.collect _.Bindings |> List.map (fun b -> (b.Id, b.Type)) |> Map.ofList
    let isLambda (f: IRCallable) = f.Name.StartsWith "__lambda"
    // the lengths parameter i of `f` states and its type here still has
    let rec statedAt (f: IRCallable) (i: int) : StatedLength list =
        let p = f.Params[i]
        (if p.Stated.IsEmpty then forwardedAt f p else p.Stated)
        |> List.filter (fun s ->
            match componentAt s.Path p.Type with
            | Some (ArrayElem at) -> s.Axis < at.IndexTypes.Length && isPlainAxis at.IndexTypes[s.Axis] && tryEvalIntIR at.IndexTypes[s.Axis].Extent = Some s.Length
            | _ -> false)
    // a NAMED kernel reaches its slot as the wrapper `lambda(__k) -> f(__k)`:
    // what f's parameter states, the wrapper's does
    and forwardedAt (f: IRCallable) (p: IRParam) : StatedLength list =
        // WALKER: spine -- the call an eta wrapper is; default e = "not a wrapper", safe because a user lambda's stated lengths are on its own parameters
        let rec peel (e: IRExpr) = match e with IRLet (_, _, b) -> peel b | IRCompute x -> peel x | e -> e
        match (if isLambda f then peel f.Body else IRLit IRLitUnit) with
        | IRApp (IRVar (id, _), args, _) when id <> f.Id ->
            (match Map.tryFind id funcs, args |> List.tryFindIndex (function IRVar (v, _) -> v = p.VarId | _ -> false) with
             | Some g, Some k when k < g.Params.Length && not (isLambda g) -> statedAt g k
             | _ -> [])
        | _ -> []
    let axesOf = axesOfValue moduleTypes
    // is the length `ax` has not known to be the stated one? (One named axis on
    // both sides is one axis: its length is the name's.)
    let unmet (declared: IRIndexType) (s: StatedLength) (ax: IRIndexType, n: int64 option) =
        isPlainAxis ax
        && (match n with
            | Some n -> n <> s.Length
            | None -> not (declared.Tag.IsSome && declared.Tag = ax.Tag && not (declared.Tag.Value.StartsWith "__")))
    // `stated` of a slot of type `slot` against the trailing axes of what it is handed
    let gapsAgainst (slot: IRType) (stated: StatedLength list) (axesAt: int list -> (IRIndexType * int64 option) list option) : StatedLength list =
        stated |> List.filter (fun s ->
            match componentAt s.Path slot with
            | Some (ArrayElem pt) ->
                (match axesAt s.Path with
                 | Some axes when axes.Length >= pt.IndexTypes.Length && (s.Path.IsEmpty || axes.Length = pt.IndexTypes.Length) ->
                     unmet pt.IndexTypes[s.Axis] s (List.item (axes.Length - pt.IndexTypes.Length + s.Axis) axes)
                 | _ -> false)
            | _ -> false)
    let gapsOf (slot: IRType) (stated: StatedLength list) (handed: IRExpr) : StatedLength list =
        gapsAgainst slot stated (fun path -> axesOf path handed)
    let gapsAt (f: IRCallable) (i: int) (handed: IRExpr) : (int * StatedLength) list =
        match statedAt f i with
        | [] -> []
        | stated -> gapsOf f.Params[i].Type stated handed |> List.map (fun s -> (i, s))
    // a name bound to a callable is that callable, through any chain of such lets
    let aliasOf =
        let acc = System.Collections.Generic.Dictionary<IRId, IRId>()
        let note (id: IRId) (v: IRExpr) = match v with IRVar (g, FuncElem _) -> acc[id] <- g | _ -> ()
        for m in irModules do
            for b in m.Bindings do note b.Id b.Value
            for f in m.Functions do iterIRExpr (fun e -> match e with IRLet (id, v, _) -> note id v | _ -> ()) f.Body
        let rec chase (seen: Set<IRId>) (id: IRId) =
            match acc.TryGetValue id with
            | true, g when not (seen.Contains g) && not (funcs.ContainsKey id) -> chase (seen.Add id) g
            | _ -> id
        chase Set.empty
    // the declaration whose code is being rewritten: where a check in a lambda is reported
    let mutable here = Blade.Ast.noSpan
    // the function whose body is being rewritten, and whether one now compares its own calls
    let mutable within : IRId = -1
    let mutable heldHere = false
    // (origin, what is compared) -> the twin's id and where its checks are reported
    let twins = System.Collections.Generic.Dictionary<IRId * (int * StatedLength) list, IRId * Blade.Ast.Span>()
    let twinOf (f: IRCallable) (gaps: (int * StatedLength) list) : IRId =
        match twins.TryGetValue ((f.Id, gaps)) with
        | true, (t, _) -> t
        | _ ->
            let own =
                let s = IR.declSpanOf f.Name
                if s.StartLine > 0 then s else IR.declSpanOf f.SourceName
            let t = builder.FreshId()
            twins[(f.Id, gaps)] <- (t, (if own.StartLine > 0 then own else here))
            t
    // `body` after the comparison of `subject` (a name of type `ty`) with `s`. The
    // name is read at a type whose compared axis is open, so the extent is the
    // array's stored length and not the stated one.
    let checkedBefore (what: string) (span: Blade.Ast.Span) (subject: IRId) (ty: IRType) (s: StatedLength) (body: IRExpr) : IRExpr =
        // the type on the path to the compared axis; anything else is kept
        let rec opened (path: int list) (t: IRType) : IRType =
            match path, stripUnits t with
            | [], ArrayElem at ->
                mkArrayLike { at with IndexTypes = at.IndexTypes |> List.mapi (fun k ix -> if k = s.Axis then { ix with Extent = IRParam ("?", 0, IRTNat None) } else ix) }
            | i :: rest, IRTTuple ts -> IRTTuple (ts |> List.mapi (fun k t -> if k = i then opened rest t else t))
            | _, t -> t
        let arr = s.Path |> List.fold (fun e i -> IRTupleProj (e, i, false)) (IRVar (subject, opened s.Path ty))
        let part = match s.Path with [] -> "" | path -> " (component " + (path |> List.map (fun i -> string (i + 1)) |> String.concat ".") + ")"
        let cond = IRBinOp (IRElementwise, IREq, IRExtent (arr, s.Axis), IRLit (IRLitInt s.Length), SrcLoc.Nowhere)
        IRLet (builder.FreshId(), IRConstraintCheck (cond, "BL8011", $"extent mismatch: {what} is declared with length {s.Length} on axis {s.Axis + 1}{part}, and the array it is given has another length", span), body)
    let parameterOf (f: IRCallable) (i: int) =
        let p = f.Params[i]
        // (a nested function or a lambda bound to a name goes by that name)
        let anonymous = isLambda f && (f.SourceName = "lambda" || f.SourceName.StartsWith "lambda in " || f.SourceName.StartsWith "(")
        if anonymous || builder.IsCompilerName p.Name then $"parameter {i + 1} of the kernel" else $"parameter '{p.Name}' of {f.SourceName}"
    let compared (f: IRCallable) (span: Blade.Ast.Span) (gaps: (int * StatedLength) list) : IRExpr =
        List.foldBack (fun (i, s) rest ->
            let p = f.Params[i]
            checkedBefore (parameterOf f i) span p.VarId p.Type s rest) gaps f.Body
    // the lengths parameter i of `f` states and a slot's type for it does not
    let unstatedBy (slotP: IRType) (f: IRCallable) (i: int) : StatedLength list =
        statedAt f i |> List.filter (fun s ->
            match componentAt s.Path f.Params[i].Type, componentAt s.Path slotP with
            | Some (ArrayElem pt), Some (ArrayElem st) when pt.IndexTypes.Length = st.IndexTypes.Length ->
                unmet pt.IndexTypes[s.Axis] s (st.IndexTypes[s.Axis], tryEvalIntIR st.IndexTypes[s.Axis].Extent)
            | _ -> true)
    // A FUNCTION VALUE at a slot of type `slot`: the twin that compares every
    // length its parameters state and the slot does not.
    // WALKER: spine -- the value positions of a block; the default leaves the value as it is, and a call through it compares what its type states
    let rec asValue (slot: IRType) (e: IRExpr) : IRExpr =
        StackGuard.check "stated lengths" Blade.Ast.noSpan
        match e, stripUnits slot with
        | IRVar (id, (FuncElem _ as fty)), FuncElem (ps, _) ->
            (match Map.tryFind (aliasOf id) funcs with
             | Some f when f.Params.Length = ps.Length ->
                let gaps =
                    ps |> List.mapi (fun i slotP -> unstatedBy slotP f i |> List.map (fun s -> (i, s)))
                    |> List.concat
                if gaps.IsEmpty then e else IRVar (twinOf f gaps, fty)
             | _ -> e)
        | IRIf (c, a, b), FuncElem _ -> IRIf (c, asValue slot a, asValue slot b)
        | IRLet (id, v, b), FuncElem _ -> IRLet (id, v, asValue slot b)
        | _ -> e
    let handFunctions (slots: IRType list) (args: IRExpr list) =
        args |> List.mapi (fun i a -> if i < slots.Length then asValue slots[i] a else a)
    // the calls through a name no callable is known for: the slots of the type
    // each is made at, and what it hands over. A stored function may be the one called.
    let unfollowedCalls =
        lazy (
            let acc = System.Collections.Generic.List<IRType list * IRExpr list>()
            let note (e: IRExpr) =
                match e with
                | IRApp (IRVar (id, _), _, _) when funcs.ContainsKey (aliasOf id) -> ()
                | IRApp (IRParam _, _, _) -> ()   // a constructor or intrinsic head
                | IRApp (head, args, _) ->
                    (match (try Some (stripUnits (typeOf head)) with ex when not (Blade.Failure.mustSurface ex) -> None) with
                     | Some (FuncElem (slots, _)) when slots.Length = args.Length -> acc.Add ((slots, args))
                     | _ -> ())
                | _ -> ()
            for m in irModules do
                for e in moduleExecutablePayloads m do iterIRExpr note e
            List.ofSeq acc)
    // A function value that is stored or handed back, in a node's own child
    // position: the twin that compares what such a call would not (a call
    // compares what the type it is made at states).
    let asStored (e: IRExpr) : IRExpr =
        match e with
        | IRVar (id, (FuncElem _ as fty)) ->
            (match Map.tryFind (aliasOf id) funcs with
             | Some f when f.Params |> List.indexed |> List.exists (fun (i, _) -> not (statedAt f i).IsEmpty) ->
                let gaps =
                    unfollowedCalls.Value
                    |> List.filter (fun (_, args) -> args.Length = f.Params.Length)
                    |> List.collect (fun (slots, args) ->
                        List.zip slots args |> List.mapi (fun i (slot, a) ->
                            gapsOf f.Params[i].Type (unstatedBy slot f i) a |> List.map (fun s -> (i, s)))
                        |> List.concat)
                    |> List.distinct |> List.sort
                if gaps.IsEmpty then e else IRVar (twinOf f gaps, fty)
             | _ -> e)
        | _ -> e
    // The lengths compared where the call is, and not in a twin.
    let comparedInPlace (whatAt: int -> string) (gaps: StatedLength list list) (args: IRExpr list) (withArgs: IRExpr list -> IRExpr) : IRExpr =
        heldHere <- true
        // the arguments in their order: each up to the last one compared is named first
        let last = gaps |> List.findIndexBack (fun g -> not g.IsEmpty)
        let held =
            args |> List.mapi (fun i a ->
                match a with
                | IRVar (id, ty) -> (None, a, id, ty)
                | _ when i > last || a.IsIRLit -> (None, a, -1, IRTUnit)
                | _ ->
                    let id, ty = builder.FreshId(), typeOf a
                    (Some (id, a), IRVar (id, ty), id, ty))
        let body =
            List.foldBack2 (fun (i, (_, _, id, ty)) gs rest ->
                List.foldBack (checkedBefore (whatAt i) here id ty) gs rest)
                (List.indexed held) gaps (withArgs (held |> List.map (fun (_, a, _, _) -> a)))
        List.foldBack (fun (bound, _, _, _) rest -> match bound with Some (id, v) -> IRLet (id, v, rest) | None -> rest) held body
    // A call THROUGH a function value, or of a constructor: its type states what
    // its parameters or its payload do.
    let throughValue (fty: IRType) (call: IRExpr) (args: IRExpr list) (withArgs: IRExpr list -> IRExpr) : IRExpr =
        match stripUnits fty with
        | FuncElem (slots, _) ->
            let args' = handFunctions slots args
            // (`path`: the way to the array through a tuple's components, innermost first)
            let rec statedBy (path: int list) (slot: IRType) : StatedLength list =
                match stripUnits slot with
                | ArrayElem at -> at.IndexTypes |> List.indexed |> List.choose (fun (k, ix) -> if isPlainAxis ix then tryEvalIntIR ix.Extent |> Option.map (fun n -> { Path = List.rev path; Axis = k; Length = n }) else None)
                | IRTTuple ts -> ts |> List.mapi (fun i t -> statedBy (i :: path) t) |> List.concat
                | _ -> []
            let gaps = args' |> List.mapi (fun i a -> if i < slots.Length then gapsOf slots[i] (statedBy [] slots[i]) a else [])
            if gaps |> List.forall List.isEmpty then (if List.forall2 (fun a b -> obj.ReferenceEquals (a, b)) args args' then call else withArgs args')
            else comparedInPlace (fun i -> $"parameter {i + 1} of the function value") gaps args' withArgs
        | _ -> call
    let rewriteNode (e: IRExpr) : IRExpr =
        match e with
        | IRAppAt (head, args, retTy, loc) ->
            (match (match head with IRVar (id, _) -> Map.tryFind (aliasOf id) funcs | _ -> None), head with
             | Some f, IRVar _ when f.Id = within ->
                let args' = handFunctions (f.Params |> List.map _.Type) args
                let gaps = args' |> List.mapi (fun i a -> if i < f.Params.Length then gapsAt f i a |> List.map snd else [])
                let withArgs (xs: IRExpr list) = IRAppAt (head, xs, retTy, loc)
                if gaps |> List.exists (fun g -> not g.IsEmpty) then comparedInPlace (parameterOf f) gaps args' withArgs
                elif List.forall2 (fun a b -> obj.ReferenceEquals (a, b)) args args' then e
                else withArgs args'
             | Some f, IRVar (_, fty) ->
                let args' = handFunctions (f.Params |> List.map _.Type) args
                (match args |> List.truncate f.Params.Length |> List.mapi (gapsAt f) |> List.concat with
                 | [] -> if List.forall2 (fun a b -> obj.ReferenceEquals (a, b)) args args' then e else IRAppAt (head, args', retTy, loc)
                 | gaps -> IRAppAt (IRVar (twinOf f gaps, fty), args', retTy, loc))
             | _ ->
                match (try Some (typeOf head) with ex when not (Blade.Failure.mustSurface ex) -> None) with
                | Some fty -> throughValue fty e args (fun args' -> IRAppAt (head, args', retTy, loc))
                | None -> e)
        | IRStructLit (name, fields) -> IRStructLit (name, fields |> List.map (fun (n, v) -> (n, asStored v)))
        | IRTuple es -> IRTuple (List.map asStored es)
        | IRIf (c, a, b) -> IRIf (c, asStored a, asStored b)
        | IRMatch (s, cases) -> IRMatch (s, cases |> List.map (fun c -> { c with Body = asStored c.Body }))
        // `f >> g`: `f` is handed what the composition is, `g` what `f` returns
        | IRCompose (first, second) ->
            let second =
                match second with
                | IRVar (id, fty) ->
                    (match Map.tryFind (aliasOf id) funcs, (match first with IRVar (g, _) -> Map.tryFind (aliasOf g) funcs | _ -> None) with
                     | Some f, Some g when f.Params.Length = 1 ->
                        (match gapsAgainst f.Params[0].Type (statedAt f 0) (fun path -> axesOfType path g.RetType) with
                         | [] -> second
                         | gaps -> IRVar (twinOf f (gaps |> List.map (fun s -> (0, s))), fty))
                     | _ -> asStored second)
                | _ -> second
            IRCompose (asStored first, second)
        | IRApplyCombinator ({ Kernel = IRVar (id, fty) } as info) ->
            (match Map.tryFind (aliasOf id) funcs with
             | Some f when f.Params.Length = info.Arrays.Length ->
                (match info.Arrays |> List.mapi (gapsAt f) |> List.concat with
                 | [] -> e
                 | gaps -> IRApplyCombinator { info with Kernel = IRVar (twinOf f gaps, fty) })
             | _ -> e)
        // the first stage of a chain meets the arrays, as a kernel does
        | IRComposeApply info ->
            // WALKER: spine -- the first stage of a chain; default = the chain as it is, a named chain included
            let rec firstStage (c: IRExpr) =
                match c with
                | IRComposeObj (a, b) -> IRComposeObj (firstStage a, b)
                | IRObjectFor ({ Kernel = IRVar (id, fty) } as o) ->
                    (match Map.tryFind (aliasOf id) funcs with
                     | Some f when f.Params.Length = info.InputArrays.Length ->
                        (match info.InputArrays |> List.mapi (gapsAt f) |> List.concat with
                         | [] -> c
                         | gaps -> IRObjectFor { o with Kernel = IRVar (twinOf f gaps, fty) })
                     | _ -> c)
                | _ -> c
            IRComposeApply { info with Composition = firstStage info.Composition }
        | _ -> e
    let rewrite = mapIRExpr rewriteNode
    // the function a body hands back
    // WALKER: spine -- the result of a block; default e = the node as it is, safe because the arms of a choice and the parts of a tuple are rewriteNode's
    let rec returned (e: IRExpr) : IRExpr =
        match e with
        | IRLet (id, v, body) ->
            let body' = returned body
            if obj.ReferenceEquals (body, body') then e else IRLet (id, v, body')
        | _ -> asStored e
    let rewritten =
        irModules |> List.map (fun m ->
            let m = mapModuleExecutablePayloads id rewrite m
            { m with
                Functions = m.Functions |> List.map (fun f -> here <- IR.declSpanOf f.Name; { f with Body = (within <- f.Id; returned (rewrite f.Body)) })
                Bindings = m.Bindings |> List.map (fun b -> here <- IR.declSpanOf b.Name; within <- -1; { b with Value = rewrite b.Value }) })
    if twins.Count = 0 then (if heldHere then rewritten else irModules), []
    else
        let made = twins |> Seq.map (fun kv -> (fst kv.Key, snd kv.Key, fst kv.Value, snd kv.Value)) |> List.ofSeq
        let placed =
            rewritten |> List.map (fun m ->
                let twinsOf (f: IRCallable) =
                    made |> List.choose (fun (origin, gaps, t, span) ->
                        if origin = f.Id then Some { f with Id = t; Name = $"{f.Name}__lengths{t}"; Body = compared f span gaps } else None)
                { m with
                    Functions = m.Functions |> List.collect (fun f -> f :: twinsOf f)
                    DerivedFuncOrigins = m.Functions |> List.fold (fun acc f -> twinsOf f |> List.fold (fun acc w -> Map.add w.Id f.Id acc) acc) m.DerivedFuncOrigins })
        placed, (made |> List.map (fun (origin, _, t, _) -> (t, origin)))

/// THE SHAPE OF A DEFERRED MAP, READ FROM ITS OPERANDS (gap G234; formalism
/// 10.2, the G218 rule): an EXTENT read of a deferred map evaluates nothing --
/// a static extent is a literal of its type, and a RUN-TIME extent (a map over
/// a compound) is the extent of the operand it maps cell for cell. The C++
/// lane and the interpreter forced the map to read
/// `d.idx->cardinality` / its stored extents (BL8013 at d); the LLVM lane read
/// the operand's (the agreed outcome). One rewrite before the lane split, over
/// MAIN-LEVEL code (module binding values; kernels are lifted callables, never
/// inside a binding value, so a capture that reads only `extents(d)` inside a
/// kernel still forces d, G214): `extents(d, k)` of a deferred ELEMENTWISE map
/// (one operand, or a zip co-iteration: every kernel input and the output a
/// cell, no Reynolds, an unsymmetric output of the operand's rank) whose
/// extent at k is not static becomes `extents(o, k)` of its first operand o,
/// through deferred aliases and chains of such maps, when o is a STORED binding
/// (not deferred). Anything else keeps the force (a range with a run-time
/// bound, a projection of a deferred tuple, a block value: staged, G234).
// (the extent of a deferred map is static at `dim`: read from its type)
let deferredExtentStaticAt (e: IRExpr) (dim: int) =
    match (try stripUnits (typeOf e) with _ -> IRTUnit) with
    | ArrayElem at when dim >= 0 && dim < at.IndexTypes.Length -> (tryEvalIntIR (at.IndexTypes[dim].Extent)).IsSome
    | _ -> false
// The STORED operand a deferred elementwise map reads its run-time extent
// from (the rewrite below; the borrow's R8 reads the same answer).
let deferredExtentSourceOf (values: System.Collections.Generic.Dictionary<IRId, IRExpr>) (deferred: Set<IRId>) (e0: IRExpr) : IRExpr option =
    let shapeOf (e: IRExpr) =
        match stripUnits (typeOf e) with
        | ArrayElem at -> Some at
        | _ -> None
    let sameShape (a: IRExpr) (b: IRExpr) =
        match shapeOf a, shapeOf b with
        | Some x, Some y ->
            x.IndexTypes.Length = y.IndexTypes.Length
            && (x.IndexTypes |> List.sumBy _.Rank) = (y.IndexTypes |> List.sumBy _.Rank)
            && x.IndexTypes |> List.forall (fun ix -> ix.Symmetry = SymNone)
        | _ -> false
    // WALKER: whitelist -- the stored operand of a deferred elementwise map; default None = "no stored source", safe because resolveDeferredExtentsModule then keeps `extents(d)` (the force) unchanged
    let rec source (seen: Set<IRId>) (e: IRExpr) : IRExpr option =
        match e with
        | IRVar (id, _) when deferred.Contains id && not (seen.Contains id) ->
            (match values.TryGetValue id with
             | true, (IRVar _ as alias) -> source (seen.Add id) alias
             | true, IRApplyCombinator info
                when (info.Arrays.Length = 1 || info.IsCoIteration)
                     && not info.Arrays.IsEmpty
                     && info.KernelInputRanks |> List.forall ((=) 0)
                     && info.KernelOutputRank = 0
                     && not info.HasReynolds
                     && sameShape e info.Arrays.Head ->
                (match info.Arrays.Head with
                 | IRVar (oid, _) as op when deferred.Contains oid -> source (seen.Add id) op
                 | IRVar _ as op -> Some op
                 | _ -> None)
             | _ -> None)
        | _ -> None
    source Set.empty e0
let resolveDeferredExtentsModule (modul: IRModule) : IRModule =
    let values = System.Collections.Generic.Dictionary<IRId, IRExpr>()
    for b in modul.Bindings do values[b.Id] <- b.Value
    let deferred = computeDeferredIds modul.Bindings
    let rewrite (e: IRExpr) : IRExpr =
        e |> rewriteTopDown (fun e ->
            match e with
            | IRExtent ((IRVar _ as a), dim) when not (deferredExtentStaticAt a dim) ->
                ValueSome (match deferredExtentSourceOf values deferred a with
                           | Some o -> IRExtent (o, dim)
                           | None -> e)
            | _ -> ValueNone)
    { modul with Bindings = modul.Bindings |> List.map (fun b -> { b with Value = rewrite b.Value }) }

/// THE UNSEEDED-SEED RESOLUTION (gap G74): every `IRUnseededSeed` of the
/// module's EXECUTABLE payloads (`moduleExecutablePayloads`: bodies, binding
/// values and side tables) becomes an ordinary seed, after monomorphization
/// (types concrete), after `reproFoldUsesProgram` and BEFORE the optimizer
/// (whose passes and plans read literal seeds); a surviving mark is an
/// internal error. The seed is the EXACT identity (`addIdentityLiteralOf`)
/// on every route that carries NO reorder licence -- the facts each compiled
/// lane's effective licence reads (C++ `licensedFold = foldReorderLicensed
/// callable && not mapBodyWrites`, LLVM `foldFmfLicensed`'s
/// `FoldOperandWrites`): the reproducible build; a `where repro` body (the
/// node's flag); a repro-vetoed kernel (`foldKernelReproVetoed`'s shapes,
/// the G80 twins included); a deferred computation that MAY WRITE (the shared
/// write analysis with callbacks joined, `Optimize.scheduleMayWriteWithCallbacksIn`,
/// asked of the code the emitters will see: constant-scrutinee matches
/// folded as the optimizer's first pass folds them) -- and the BASE seed,
/// byte for byte, on a licensed route, INCLUDING a licensed fold some lane
/// emits serially for want of a vector form (a streamed-source,
/// multi-level or mixed-operator join: formalism 6.4, its zero is the
/// licence's). A join's seeds share its computation's verdict (a writing leg
/// is refused at lowering, BL4005); a mark outside any fold node (none is
/// built today) is judged by the build and its flag alone. Tested on the
/// witnesses in `blade test orbit-scatter` (route leg) and the base-vs-head
/// emission sweep (`bench/harness/emission-sweep.ps1`), not proved in
/// general.
let resolveUnseededSeedsModule (programFuncs: IRCallable list) (modul: IRModule) : IRModule =
    let hasMark (e: IRExpr) =
        // (a range's bound may be a fold: `0..reduce(a * 2, (+))`)
        e |> IRLift.existsWithTypeChannel _.IsIRUnseededSeed
    if not (moduleExecutablePayloads modul |> List.exists hasMark) then modul
    else
    let funcs = (programFuncs @ modul.Functions) |> List.map (fun f -> (f.Id, f)) |> Map.ofList
    // The write analysis asks of the code the EMITTERS will see: the
    // optimizer's first pass folds constant-scrutinee matches (a dead arm's
    // write disappears there -- the second Codex look of W4B-D, finding 3:
    // `match 0 with | 0 -> x | _ -> { G(0) = 1.0; x }` is licensed in both
    // emitters), so the analysis runs over the module with that same fold
    // applied to its bodies and bindings (side-table payloads are not folded
    // by the optimizer, and are judged as written). No other pre-emission
    // pass removes a write (each consults the shared write analysis and
    // declines on one); that is tested on the witnesses, not proved.
    // ...and so must every OTHER module's callables the analysis resolves: an
    // imported kernel's dead writing arm is folded away by ITS module's
    // optimizer before emission too (the third Codex look of W4B-D). The
    // caller passes the whole-program snapshot ALREADY folded
    // (`foldedProgramFuncs`); this module's own entries are refolded here
    // (its per-module passes ran since the snapshot), and the analysis --
    // the callback table included -- sees only folded records.
    let folded = IRMono.foldConstMatchesModule modul
    let mayWrite = Optimize.scheduleMayWriteWithCallbacksIn programFuncs folded
    let repro = Blade.Toolchain.fpReproEnabled ()
    // `foldKernelReproVetoed`'s two shapes, over this module's callables
    // WALKER: whitelist -- mirrors foldKernelReproVetoed (CodeGenExprSupport.foldKernelReproVetoed); default false = "not a repro-vetoed callable", the same answer the emitter gives for any kernel resolveCallable cannot resolve
    let rec kernelRepro (k: IRExpr) =
        match k with
        | IRTuple ks -> ks |> List.exists kernelRepro
        | IRVar (id, _) ->
            (match Map.tryFind id funcs with
             | Some c ->
                 c.IsRepro
                 || (match c.Body with
                     | CallOfNamed (g, _, _, _) -> (match Map.tryFind g funcs with Some cg -> cg.IsRepro | None -> false)
                     | _ -> false)
             | None -> false)
        | _ -> false
    // the identity at the MARK's type (the fold's accumulator type, carried
    // through HM substitution and IRMono's open-seed arm); the base value's
    // own type only when the mark's says nothing (a still-open variable) --
    // a generic base can be IRMono's Float64 fallback zero, whose type is not
    // the fold's (a Complex128 instance kept (-0.0, -0.0) this way)
    let identityOf (b: IRExpr) (ty: IRType) =
        match addIdentityLiteralOf ty with
        | Some l -> l
        | None ->
            match exprTypeIfKnown b |> Option.bind addIdentityLiteralOf with
            | Some l -> l
            | None -> b
    // A `(*)` fold's synthesized seed is its exact identity on every route
    // (one carries no sign to lose); only the `(+)` zero takes the strict
    // route's -0.0.
    // WALKER: whitelist -- a literal one under casts; default false = "not a one", safe because the seed then takes the (+) route's resolution, which is the existing behaviour
    let rec isOneLiteral (b: IRExpr) =
        match b with
        | IRLit (IRLitInt 1L) | IRLit (IRLitFloat 1.0) | IRLit (IRLitFloat32 1.0f) -> true
        | IRUnaryOp (IRCast _, x) -> isOneLiteral x
        | _ -> false
    let pick (strict: unit -> bool) (seed: IRExpr) =
        match seed with
        | IRUnseededSeed (b, _, _) when isOneLiteral b -> b
        | IRUnseededSeed (b, ty, r) -> if r || strict () then identityOf b ty else b
        | other -> other
    // DESIGN-FINDING NOTE 4 (ruled 2026-12-19): a fold with no starting value
    // over no cells fails (BL8003), stored or deferred, in every lane. The
    // synthesized seed stands in for the empty case only where the fold is
    // PROVED to have a cell -- every axis of every leaf a literal extent of at
    // least one (a closed-form domain: its static count) -- and is otherwise
    // wrapped in `IRNonEmptySeed`, the guard the lanes read. An unknown type
    // is not a proof.
    let provedNonEmpty (comp: IRExpr) =
        let rec arraysOf (t: IRType) : IRArrayType list option =
            match stripUnits t with
            | ArrayElem at -> Some [ at ]
            | IRTTuple ts ->
                let parts = ts |> List.map arraysOf
                if parts |> List.forall Option.isSome then Some (parts |> List.collect Option.get) else None
            | _ -> None
        let axisHasCell (ix: IRIndexType) =
            match ix.IxKind, ix.Extent with
            | IxKPlain, IRLit (IRLitInt n) -> n >= 1L && ix.Dependencies.IsEmpty
            | IxKSparse, IRSparseKeys (SkDomain plan) -> plan.Card >= 1L
            | _ -> false
        // the leaves' types, through the lift prelude's lets and a fused tree
        // WALKER: spine -- follows a fold's computation to its leaves' carried types; default = "a leaf, typed by exprTypeIfKnown", safe because an unknown type is no proof (the fold keeps its guard)
        let rec leafTypes (e: IRExpr) : IRType list option =
            match e with
            | IRLet (_, _, body) -> leafTypes body
            | IRFusion (l, r) ->
                (match leafTypes l, leafTypes r with
                 | Some a, Some b -> Some (a @ b)
                 | _ -> None)
            | _ -> exprTypeIfKnown e |> Option.map List.singleton
        match leafTypes comp |> Option.bind (fun ts -> arraysOf (IRTTuple ts)) with
        | Some ats when not ats.IsEmpty ->
            ats |> List.forall (fun at -> not at.IndexTypes.IsEmpty && at.IndexTypes |> List.forall axisHasCell)
        | _ -> false
    let resolve (foldDead: bool) (e: IRExpr) =
        match e with
        | IRReduceCompute (comp, k, init) when hasMark init ->
            let strict = lazy (repro || kernelRepro k || mayWrite (if foldDead then IRMono.foldConstMatchesExpr comp else comp))
            let strictFor () = strict.Value
            let guarded = lazy (not (provedNonEmpty comp))
            let pickLeg (seed: IRExpr) =
                match seed with
                | IRUnseededSeed _ when guarded.Value -> IRNonEmptySeed (pick strictFor seed)
                | _ -> pick strictFor seed
            (match init with
             | IRTuple ss -> IRReduceCompute (comp, k, IRTuple (ss |> List.map pickLeg))
             | _ -> IRReduceCompute (comp, k, pickLeg init))
        | _ -> e
    let leftover (e: IRExpr) =
        match e with
        | IRUnseededSeed (b, _, _) when isOneLiteral b -> b
        | IRUnseededSeed (b, ty, r) -> if repro || r then identityOf b ty else b
        | _ -> e
    let rewriteWith (foldDead: bool) (x: IRExpr) = x |> IRLift.mapWithTypeChannel (resolve foldDead) |> IRLift.mapWithTypeChannel leftover
    let resolved = mapModuleExecutablePayloads (rewriteWith true) (rewriteWith false) modul
    // FAIL CLOSED: no mark survives anywhere a back end or the interpreter
    // executes (the first W4B-D cut missed the side tables -- a random key or
    // parameter, a compound's mask -- review finding 1)
    if moduleExecutablePayloads resolved |> List.exists hasMark then
        Blade.Failure.internalError "lowering" $"an unseeded-fold seed survived its resolution in module {modul.Name} (gap G74)"
    resolved
/// A JOIN WHOSE LEG WRITES (gap G43, BL4005). A join -- a `<&!>` / `<&>`
/// tree, or a reduction join `object_for(<&!>) <@> (reduce(..), ..)` -- runs
/// its legs side by side, one joint cell at a time, and legs naming the same
/// named deferred computation evaluate it ONCE per joint cell (formalism
/// §10.2). That schedule is the join's meaning for values; it was never a
/// promise about effects, and the lanes kept three different ones (the C++
/// lane shared the cell, the LLVM lane interleaved one evaluation per leg,
/// the interpreter ran the legs one after another), so a leg whose map kernel
/// or fold kernel WRITES a captured binding printed three different answers.
/// A serial write is an ordered side effect (§5.2), and a join has no single
/// order to give it: refused, like a write in a parallel body. The fix is to
/// force the writing map first (`|> compute`: one evaluation, stored) or fold
/// the legs separately. A joined evaluation must be PROVED free of observable
/// writes: an unresolvable callee or function-typed kernel counts as a write
/// (Optimize.exprMayWriteWith). Spanned at the enclosing declaration.
///
/// The bounds of a leg's ranges and the seeds of a join of folds are no part of the
/// traversal: they are evaluated before it, leg by leg (decision G601,
/// IRLift.orderJoinBounds), and may write. What is judged of such a leg is the rest of it.
/// A join of maps keeps the whole judgment, and so does a fold over a fused tree
/// (`reduce(p <&!> q, op, s)`): it spells the maps p and q in place, beside the lets that
/// bind them, and a bound that writes would write twice.
let private refuseWritingJoinLegs (modules: IRModule list) : unit =
    let (_, lets, mutableLets, chaseAlias, resolve, facts) = programWriteContext modules
    ignore mutableLets
    // An unresolved call head counts as a write here too: a joined evaluation
    // must be PROVED free of observable writes, not merely not seen writing.
    let writes (e: IRExpr) = Optimize.exprMayWriteWith facts e
    // The joint computation, through let aliases of a named tree.
    // WALKER: spine -- follows let aliases of a named join tree; default e = "the computation itself", safe because refuseWritingJoinLegs splits it with leavesOf and judges every leaf with exprMayWriteWith (unknown = write)
    let rec resolveComp (seen: Set<IRId>) (e: IRExpr) : IRExpr =
        match e with
        | IRVar (id, _) when not (seen.Contains id) ->
            (match lets.TryGetValue id with
             | true, ((IRVar _ | IRFusion _ | IRParallel _) as v) -> resolveComp (seen.Add id) v
             | _ -> e)
        | _ -> e
    // WALKER: spine -- leaves of a fusion/parallel tree; default [other] = "a leaf", safe because refuseWritingJoinLegs judges each leaf whole with Optimize.exprMayWriteWith (UnknownIsWrite)
    let rec leavesOf (e: IRExpr) : IRExpr list =
        match e with
        | IRFusion (l, r) | IRParallel (l, r, _) -> leavesOf l @ leavesOf r
        | other -> [ other ]
    // A destructuring `let (a, b) = <join>` binds a hidden tuple whose name has
    // no surface span: locate it at the first name the pattern binds.
    let projSpans =
        modules |> List.collect _.Bindings
        |> List.choose (fun b ->
            match b.Value with
            | ProjOfNamed (src, _, _, _) -> Some (src, b.Name)
            | _ -> None)
    let spanOf (owner: string) (ownerId: IRId option) =
        let s = IR.declSpanOf owner
        if s <> Blade.Ast.noSpan then s
        else
            match ownerId |> Option.bind (fun id -> projSpans |> List.tryFind (fun (src, _) -> src = id)) with
            | Some (_, n) -> IR.declSpanOf n
            | None -> s
    // (located at the JOIN, which is what is refused; the leg's write is a note)
    let refuse (owner: string) (ownerId: IRId option) (writers: IRExpr list) =
        let atWrite =
            match writers |> List.tryPick (Optimize.writeSiteOf facts []) with
            | Some site -> Blade.Diagnostics.withNoteAt site "the write is here"
            | None -> id
        raise (Blade.Diagnostics.BladeDiagnosticException
                (atWrite <| Blade.Diagnostics.mkError "BL4005" Blade.Diagnostics.PhConstraints (spanOf owner ownerId)
                    "a leg of this join writes a captured binding: a join (`<&!>`, `<&>`, or a reduction join) runs its legs side by side, one joint cell at a time, and evaluates a named computation its legs share once per cell (formalism 10.2), so the order and count of the leg's writes have no single meaning. Force the writing map first (`|> compute`: one evaluation, stored, in order) or fold the legs separately."))
    // a leg of a join of folds without the bounds of its ranges, or of those of a map it
    // reads under a name: what its cells run
    // WALKER: spine -- a map, the maps it names; default [ e ] = "the leg whole", safe because it is then judged with its bounds
    let rec cellsOf (seen: Set<IRId>) (e: IRExpr) : IRExpr list =
        match e with
        | IRApplyCombinator info ->
            let named, others =
                info.Arrays |> List.filter (fun a ->
                    match a with
                    | IRRange (ixs, _) -> not (ixs |> List.forall (fun ix -> ix.IxKind = IxKPlain))
                    | _ -> true)
                |> List.partition (function IRVar (id, _) -> not (seen.Contains id) && (match lets.TryGetValue id with | true, (IRApplyCombinator _ | IRVar _) -> true | _ -> false) | _ -> false)
            IRApplyCombinator { info with Loop = IRLit IRLitUnit; Arrays = others; ArrayTypes = []; SharedIndexTypes = []; OutputType = IRTUnit }
            :: (named |> List.collect (cellsOf seen))
        | IRVar (id, _) when not (seen.Contains id) ->
            (match lets.TryGetValue id with
             | true, ((IRApplyCombinator _ | IRVar _) as v) -> cellsOf (seen.Add id) v
             | _ -> [ e ])
        | _ -> [ e ]
    let check (owner: string) (ownerId: IRId option) (root: IRExpr) =
        // (the tree of a join of folds is judged with the folds)
        let folded = System.Collections.Generic.HashSet<IRExpr>(HashIdentity.Reference)
        // WALKER: spine -- the fusion tree of a join of folds; default = "a leg", safe because every join that is not noted here is judged whole
        let rec underFold (e: IRExpr) =
            match e with
            | IRFusion (l, r) | IRParallel (l, r, _) ->
                folded.Add e |> ignore
                underFold l
                underFold r
            | _ -> ()
        root |> iterIRExpr (function IRReduceCompute (comp, _, _) -> underFold (snd (IRLift.peelLetChain comp)) | _ -> ())
        iterIRExpr (fun n ->
            match n with
            | IRFusion _ | IRParallel _ when folded.Contains n -> ()
            | IRFusion _ | IRParallel _ ->
                match leavesOf n |> List.filter writes with
                | [] -> ()
                | writers -> refuse owner ownerId writers
            | IRReduceCompute (comp, kernel, _) ->
                let leaves = leavesOf (resolveComp Set.empty comp)
                let joined =
                    leaves.Length >= 2
                    || (match kernel with IRTuple ks -> ks.Length >= 2 | _ -> false)
                if joined then
                    // the per-leg fold kernels of a reduction join, or the ONE
                    // scalar kernel a fused tree applies per leaf, and every leaf
                    let kernels = match kernel with IRTuple ks -> ks | k -> [ k ]
                    let cells = if kernel.IsIRTuple then leaves |> List.collect (cellsOf Set.empty) else leaves
                    match (kernels @ cells) |> List.filter writes with
                    | [] -> ()
                    | writers -> refuse owner ownerId writers
            | _ -> ()) root
    for m in modules do
        for b in m.Bindings do check b.Name (Some b.Id) b.Value
        for f in m.Functions do check f.Name None f.Body
    // G41 (Codex finding 18): a PARALLEL kernel (`where omp` / cuda) whose body
    // writes storage outside itself through a local VIEW or ALIAS (`let t =
    // G(0); t(0) = ...`) -- the front end's BL4005 check is lexical, so it sees
    // the local name and lets it through; the cells then race. Judged with the
    // same storage-provenance analysis, refusing only what it can see (calls
    // are the front end's to judge, so an unresolved head is not assumed to
    // write here). Located at the store, or the call that makes it (G305); the
    // declaration that applies the kernel is a note.
    // CALLBACKS (Codex finding 20): a parallel kernel that calls a
    // function-valued parameter of its enclosing function is judged through
    // the ARGUMENTS every call site passes for that parameter: each must
    // resolve to a callable, and the worst of them stands in for the callback.
    // An argument that does not resolve leaves the callback unresolved, which
    // a parallel body may not have (UnknownIsWrite: proof required).
    let allFuncs = modules |> List.collect _.Functions
    // ONE shared collector (Optimize.callbackTable): the least fixpoint of the
    // function values every callback parameter and alias may hold -- module
    // bindings keep their identity, indirect calls feed every target, and
    // only a genuine escape makes a callback unknown.
    let callbackArgs =
        Optimize.callbackTable resolve allFuncs (modules |> List.collect (fun m -> m.Bindings |> List.map (fun b -> (b.Id, b.Value))))
    // Every candidate is joined at each application (Codex finding 22): the
    // walker applies EACH argument a call site passes for the callback.
    let parallelFacts =
        { facts with
            KeepsNothing = (fun _ -> false)
            MovesInto = (fun _ -> None)
            Callbacks = (fun id ->
                let key =
                    match chaseAlias Set.empty (IRVar (id, IRTUnit)) with
                    | IRVar (j, _) -> j
                    | _ -> id
                match Map.tryFind key callbackArgs with
                | Some l when not l.IsEmpty -> Some l
                | _ -> None)
            UnknownIsWrite = true }
    let users =
        modules |> List.collect _.Bindings
        |> List.map (fun b -> (b, collectVarRefsIR b.Value))
    for m in modules do
        for f in m.Functions do
            // PARAMETER-AWARE (Codex finding 21): a write to the kernel's own
            // parameter -- a `mut` array parameter, the caller's to grant --
            // is judged by the front end's mut-parameter policy, not here; only
            // writes to storage captured from OUTSIDE the body are a race.
            if (f.IsOmpParallel || f.IsCudaKernel) && (Optimize.callableWriteSummaryWith parallelFacts f).External then
                let span =
                    match users |> List.tryFind (fun (_, refs) -> Set.contains f.Id refs) with
                    | Some (b, _) -> spanOf b.Name (Some b.Id)
                    | None ->
                        // a kernel lifted out of a FUNCTION: locate it at that function
                        match allFuncs |> List.tryFind (fun g -> g.Id <> f.Id && Set.contains f.Id (collectVarRefsIR g.Body)) with
                        | Some g when IR.declSpanOf g.Name <> Blade.Ast.noSpan -> IR.declSpanOf g.Name
                        | _ -> IR.declSpanOf f.Name
                let at (d: Blade.Diagnostics.Diagnostic) =
                    match Optimize.writeSiteOf parallelFacts f.Params f.Body with
                    | Some site when span.StartLine > 0 -> { d with Span = site } |> Blade.Diagnostics.withNoteAt span "the parallel kernel is applied here"
                    | Some site -> { d with Span = site }
                    | None -> d
                raise (Blade.Diagnostics.BladeDiagnosticException
                        (at <| Blade.Diagnostics.mkError "BL4005" Blade.Diagnostics.PhConstraints span
                            "a parallel kernel (`where omp` / cuda) writes storage captured from outside it -- through a local view or alias (a `let` bound to, or rebound to, a slice or element view of a captured array) or through a callback it calls (a function-valued parameter whose argument writes, or one that cannot be resolved): its cells run concurrently, so the store is a data race. Write through a fresh local array, pass a callback that writes nothing outside itself, or return the value and fold it."))
/// GAP G247: a kernel APPLIED inside a function whose callable captures a
/// binding of ANOTHER function's body that this function does not receive --
/// `function outer() = { let scale = 2.0; let f = lambda(x) -> x * scale;
/// function apply(scale: Float64, a) = { method_for(a) <@> f |> compute }; ..}`
/// -- had no meaning the lanes shared: the C++ lane inlined f and read
/// apply's same-named parameter (or named an undeclared `scale`), the
/// interpreter could not resolve the capture, the LLVM lane computed it. The
/// capture is not forwarded into the nested function (its lifted signature
/// carries the closure, not what the closure captured), so until that
/// forwarding exists the shape is refused here, BL7004, in every lane
/// (fail closed; the forwarding is the open part of gap G247). A capture is
/// FOREIGN to a function when some other function's body binds it (a let or
/// a parameter) and this one neither binds it nor receives it as a parameter
/// or a capture; a capture bound nowhere known is not judged.
let private refuseForeignKernelCaptures (modules: IRModule list) : unit =
    let funcs = modules |> List.collect _.Functions
    // THIS program's callables, through let aliases (programWriteContext's
    // resolver; never the ambient analysis context, which a fresh process
    // leaves empty and a previous compilation leaves stale -- Codex diff review)
    let (_, _, _, _, resolve, _) = programWriteContext modules
    let owners = System.Collections.Generic.Dictionary<IRId, Set<IRId>>()
    let own (id: IRId) (fid: IRId) =
        owners[id] <- (match owners.TryGetValue id with | true, s -> Set.add fid s | _ -> Set.singleton fid)
    for f in funcs do
        for p in f.Params do own p.VarId f.Id
        iterIRExpr (fun n ->
            match n with
            | IRLet (id, _, _) -> own id f.Id
            | IRForRange (vid, _, _, _) -> own vid f.Id
            | _ -> ()) f.Body
    for f in funcs do
        let received =
            Set.union (f.Params |> List.map _.VarId |> Set.ofList)
                      (f.Captures |> List.map _.Id |> Set.ofList)
        iterIRExpr (fun n ->
            match n with
            | IRApplyCombinator info ->
                // a `reynolds(f)` wrapper is peeled first (resolveKernel's rule)
                (match resolve (fst (IR.peelReynolds info.Kernel)) with
                 | Some kf ->
                     for c in kf.Captures do
                         match owners.TryGetValue c.Id with
                         | true, s when not (s.Contains f.Id) && not (received.Contains c.Id) ->
                             let span =
                                 let sp = IR.declSpanOf f.SourceName
                                 if sp <> Blade.Ast.noSpan then sp else IR.declSpanOf f.Name
                             raise (Blade.Diagnostics.BladeDiagnosticException
                                     (Blade.Diagnostics.Codes.backendRefusal span
                                         ($"'{f.SourceName}': a kernel it applies is a closure that captures `{c.Name}`, a binding of an enclosing function which '{f.SourceName}' does not receive (a nested function receives the closure, not what the closure captured; gap G247) -- pass `{c.Name}` to '{f.SourceName}' as a parameter, or apply the kernel in the function that defines it")))
                         | _ -> ()
                 | None -> ())
            | _ -> ()) f.Body

/// The value class R11's argument judgment compares (refuseArgumentConversions):
/// a scalar's element, a non-number kind, a tuple's components, an array's
/// element, a function, a halo window -- or OPEN (not judged).
type private ValueClass =
    | VCNum of ElemType
    | VCBool
    | VCString
    | VCUnit
    | VCNamed of string
    | VCTuple of ValueClass list
    | VCArray of ValueClass
    | VCFunc
    | VCWindow
    | VCOpen

// ---- R11's argument judgment: its pieces (refuseArgumentConversions below) ----
/// What the judgment reads, built once per run of refuseArgumentConversions.
type private ArgConv =
    { Funcs: Map<IRId, IRCallable>
      ProgramLets: System.Collections.Generic.Dictionary<IRId, IRExpr>
      Resolve: IRExpr -> IRCallable option
      StructFields: Map<string, (string * IRType) list>
      /// acClassOfTypes over the program's type definitions
      Cls: IRType -> ValueClass
      /// IRBuilder.IsCompilerName
      IsCompilerName: string -> bool
      ConstIntIds: Set<IRId>
      ModuleLets: System.Collections.Generic.Dictionary<IRId, IRExpr>
      AssignedIds: Lazy<System.Collections.Generic.HashSet<IRId>> }

// A named type is a CLASS of its own only when it is a struct or a sum type;
// an alias is its target; anything else (an index or EnumIdx name) is open.
// (the closure the judgment calls for every class, built once per run)
let private acClassOfTypes (typeDefs: IRTypeDef list) : IRType -> ValueClass =
    let aliasOf (n: string) =
        typeDefs |> List.tryPick (fun td -> match td with IRTDAlias (a, ty) when a = n -> Some ty | _ -> None)
    let isNominal (n: string) =
        typeDefs |> List.exists (fun td ->
            match td with
            | IRTDStruct (a, _) | IRTDVariant (a, _) -> a = n
            | _ -> false)
    let rec cls (t: IRType) : ValueClass =
        match t with
        | IRTUnitAnnotated (inner, _) -> cls inner
        | IRTIdxTagged (_, IRefNamed tag) when tag.StartsWith "__halowin|" -> VCWindow
        | IRTIdxTagged (inner, _) -> cls inner
        | IRTScalar ETBool -> VCBool
        | IRTScalar ETString -> VCString
        | IRTScalar ETUnit -> VCUnit
        | IRTScalar et -> VCNum et
        | IRTTuple ts -> VCTuple (ts |> List.map cls)
        | IRTNamed n ->
            (match aliasOf n with
             | Some ty when ty <> t -> cls ty
             | _ -> if isNominal n then VCNamed n else VCOpen)
        | ArrayElem a -> VCArray (cls a.ElemType)
        | FuncElem _ | IRTArrow _ -> VCFunc
        | _ -> VCOpen
    cls
// The type the monomorphizers specialized from (exprTypeIfKnown: an `abs`
// of an integer is an integer there, where the reconstructing `typeOf`
// answers Float64), else the reconstruction (tuples, struct fields).
let private acTyOf (e: IRExpr) : IRType option =
    match exprTypeIfKnown e with
    | Some t -> Some t
    | None -> try Some (typeOf e) with _ -> None
// The cell an array or a deferred computation yields.
let rec private acCellOf (t: IRType) : IRType option =
    match stripUnits t with
    | IRTComputation inner -> acCellOf inner
    | ArrayElem a -> Some a.ElemType
    | _ -> None
// An EXPLICIT cast the user wrote (`Float64(1e100)`) is a fixed-width
// VALUE, never a literal that adapts (G275, Codex round 4):
// `saved(Float64(1e100) + Float64(1e100))` into a Float32 parameter was
// handed over unjudged and narrowed to an infinity. Judged by PROVENANCE,
// not by location: the parser marks the span object of every cast
// application it builds (Ast.UserCasts), and the cast node carries that
// span. Every other cast around a literal still adapts -- the IR's own
// (an Int32 literal's width, a static's, the degenerate-literal marker)
// and the AST casts an elaborator or the AD pipeline synthesizes at a
// DECLARATION's span (`PplElaborate.asF64 (fLit 0.0)`, a fold seed over
// Float32 cells: a located cast the user never wrote).
let private acUserCast (_et: ElemType) (loc: SrcLoc) (_x: IRExpr) =
    not (isNull loc) && Blade.Ast.UserCasts.isUserCast loc.Span
// WALKER: whitelist -- literal trees with no user cast; default false = "a fixed value", safe because acClashArg, acJudgeFold and the struct arm of acJudgeKernelSlots then apply the stricter numeric judgment
let rec private acIsLiteral (e: IRExpr) =
    match e with
    | IRLit _ -> true
    | IRUnaryOp (IRNeg, x) -> acIsLiteral x
    | IRUnaryOp (IRCast (et, loc), x) -> not (acUserCast et loc x) && acIsLiteral x
    | IRBinOp (_, (IRAdd | IRSub | IRMul | IRDiv | IRMod | IRCaret), l, r, _) -> acIsLiteral l && acIsLiteral r
    | IRComplex (re, im) -> acIsLiteral re && acIsLiteral im
    // a synthesized seed (resolved to the instance's own identity later)
    | IRUnseededSeed _ | IRZero _ -> true
    | _ -> false
// A literal tree with no USER cast in it: an explicit cast
// (`Int64(4294967296)`) is a fixed-width VALUE, which the narrowing proof
// judges (G275); the compiler's own width casts around a literal (`1` at
// Int32 inside `(46341 ^ (1 + 1)) / 2`) keep the tree a literal.
// WALKER: whitelist -- literal trees with no user cast; default false = "not a literal", safe because acClashArg and acJudgeCall then refuse an Int64 -> Int32 narrowing unless fitsInt32 proves it
let rec private acIsPlainLiteral (e: IRExpr) =
    match e with
    | IRLit _ -> true
    | IRUnaryOp (IRNeg, x) -> acIsPlainLiteral x
    | IRUnaryOp (IRCast (et, loc), x) -> not (acUserCast et loc x) && acIsPlainLiteral x
    | IRBinOp (_, (IRAdd | IRSub | IRMul | IRDiv | IRMod | IRCaret), l, r, _) -> acIsPlainLiteral l && acIsPlainLiteral r
    | _ -> false
let private acIsFloat = function ETFloat32 | ETFloat64 -> true | _ -> false
let private acIsInt = function ETInt32 | ETInt64 | ETNat32 | ETNat64 -> true | _ -> false
let private acIsComplex = function ETComplex64 | ETComplex128 -> true | _ -> false
let private acLossyOnly (src: ElemType) (dst: ElemType) =
    (acIsFloat src && acIsInt dst)
    || (src = ETFloat64 && dst = ETFloat32)
    || (acIsComplex src && not (acIsComplex dst))
    || (src = ETComplex128 && dst = ETComplex64)
    || (src <> dst && acIsInt src && acIsInt dst && (isUnsigned src || isUnsigned dst))
// G275: a numeric WIDENING (Float32 into Float64, Int32 into Int64, an
// integer into a float, Complex64 into Complex128, a real into a complex)
// converts as surely as a lossy one (formalism 2.4: a fixed non-literal
// argument meets its parameter without conversion). Refused here too, on
// the concrete instance types: what the checker could not see when it
// typed the call -- a lambda value's parameter decided by a later call or
// by its default, a generic body's call at a narrower instance, a fold
// kernel's result fed back into a wider accumulator, a callable chosen by
// an expression in a kernel slot. Int64 into Int32 is the narrowing proof
// below (calls only), not this judgment.
let private acWidening (src: ElemType) (dst: ElemType) =
    src <> dst && (acIsInt src || acIsFloat src || acIsComplex src)
    && IR.promoteElemType src dst = Some dst
let private acLossy (src: ElemType) (dst: ElemType) = acLossyOnly src dst || acWidening src dst
let private acElemName (e: ElemType) = ppIRType (IRTScalar e)
let rec private acClassName (c: ValueClass) =
    match c with
    | VCNum e -> acElemName e
    | VCBool -> "Bool"
    | VCString -> "String"
    | VCUnit -> "unit"
    | VCNamed n -> Blade.Types.TypeOrigins.sourceName n
    | VCTuple cs -> "(" + (cs |> List.map acClassName |> String.concat ", ") + ")"
    | VCArray c -> $"an array of {acClassName c}"
    | VCFunc -> "a function"
    | VCWindow -> "a halo window"
    | VCOpen -> "an open type"
let private acArticle (c: ValueClass) =
    match c with
    | VCArray _ | VCFunc | VCWindow | VCOpen -> acClassName c
    | VCTuple _ -> "a tuple " + acClassName c
    | VCNum ETInt32 | VCNum ETInt64 -> "an " + acClassName c + " value"
    | _ -> "a " + acClassName c + " value"
/// The first disagreement of an argument class with its slot's class:
/// Some (numericLossy, argClass, slotClass), or None when they agree (or
/// either is open, or the shapes are ones this judgment does not compare:
/// an array and a non-array -- an array is a function of its indices).
/// `numeric` judges numeric widths (a lossy conversion only).
let rec private acClash (numeric: bool) (a: ValueClass) (p: ValueClass) : (bool * ValueClass * ValueClass) option =
    match a, p with
    | VCOpen, _ | _, VCOpen -> None
    | VCNum x, VCNum y -> if numeric && acLossy x y then Some (true, a, p) else None
    // a window IS its centre ordinal (an Int64) everywhere but a function slot
    | VCWindow, VCNum _ | VCNum _, VCWindow -> None
    | VCArray x, VCArray y -> acClash numeric x y
    // An array handed to a NUMBER parameter: only its element is judged
    // (a numeric array may be lifted over the parameter); an array of
    // non-numbers meets no number either way.
    | VCArray x, VCNum _ ->
        let rec elemOf (c: ValueClass) = match c with VCArray e -> elemOf e | c -> c
        (match elemOf x with
         | VCNum _ | VCOpen -> None
         | _ -> Some (false, a, p))
    | VCArray _, _ | _, VCArray _ -> None
    | VCTuple xs, VCTuple ys ->
        if xs.Length <> ys.Length then None
        else List.zip xs ys |> List.tryPick (fun (x, y) -> acClash numeric x y)
    | VCFunc, VCFunc -> None
    | x, y when x = y -> None
    | _ -> Some (false, a, p)
// G275: an ARGUMENT judged component by component (a tuple argument's
// literals and integer statics adapt, its fixed components do not): a
// literal is judged by class only (it adapts to its parameter: IRMono), an
// integer let static name adapts its WIDTH but never its class, anything
// else is a fixed value.
// `proven` is the call's narrowing proof (fitsInt32) for an Int64
// COMPONENT of a tuple handed to an Int32 one (a whole Int64 argument is the
// call arm's own check); `literalClass` judges a literal's CLASS (an integer
// literal is no float, a real literal no complex) except at an
// elaborator-synthesized (`__`) callee, whose calls are its contract.
let private acClassOf (e: ElemType) = if acIsInt e then 0 elif acIsFloat e then 1 elif acIsComplex e then 2 else -1
// WALKER: whitelist -- per-component argument judgment; default = acClash true (the full numeric judgment), the strictest answer; only tuples, literals and integer statics get the lenient arms
let rec private acClashArg (constIntIds: Set<IRId>) (proven: IRExpr -> bool) (literalClass: bool) (arg: IRExpr) (a: ValueClass) (p: ValueClass)
                 : (bool * ValueClass * ValueClass) option =
    // (an Int64 component reaching an Int32 one through a NAMED or computed
    // tuple has no per-component expression to prove: refused)
    let rec narrowsInTuple (x: ValueClass) (y: ValueClass) =
        match x, y with
        | VCTuple xs, VCTuple ys when xs.Length = ys.Length ->
            List.exists2 (fun u v -> (u = VCNum ETInt64 && v = VCNum ETInt32) || narrowsInTuple u v) xs ys
        | _ -> false
    match arg, a, p with
    | IRTuple es, VCTuple xs, VCTuple ys when es.Length = xs.Length && xs.Length = ys.Length ->
        List.zip3 es xs ys |> List.tryPick (fun (e, x, y) ->
            match x, y with
            | VCNum ETInt64, VCNum ETInt32
                    when not (acIsPlainLiteral e)
                         && not (match e with IRVar (id, _) -> constIntIds.Contains id | _ -> false)
                         && not (proven e) -> Some (true, x, y)
            | _ -> acClashArg constIntIds proven literalClass e x y)
    | _, VCTuple _, VCTuple _ when narrowsInTuple a p -> Some (true, a, p)
    | _ when acIsLiteral arg ->
        (match a, p with
         | VCNum x, VCNum y when literalClass && acClassOf x >= 0 && acClassOf y >= 0 && acClassOf x <> acClassOf y -> Some (true, a, p)
         | _ -> acClash false a p)
    | IRVar (id, _), VCNum x, VCNum y when constIntIds.Contains id ->
        if acIsInt x && not (acIsInt y) then Some (true, a, p) else None
    | _ -> acClash true a p
// The let values of a body, so a local alias chain resolves to its callable.
let private acCalleeOf (ac: ArgConv) (letValues: System.Collections.Generic.Dictionary<IRId, IRExpr>) (f: IRExpr) : IRCallable option =
    // WALKER: rule -- resolves a NAME (through local aliases) to its callable; default None = "not a name", safe because every other caller falls back to the expression's type, and the one that does not (the function-argument judgment, G275) needs a definition only for a lambda value whose type may be stale, which a non-name argument (an `if`, a block, a projection) never is: the checker unifies its arms with the slot's arrow type at the call (BL3001; K10 finding F8, probes in the lane report)
    let rec go (fuel: int) (e: IRExpr) =
        match e with
        | IRVar (id, _) when fuel > 0 ->
            (match Map.tryFind id ac.Funcs with
             | Some c -> Some c
             | None ->
                 match letValues.TryGetValue id with
                 | true, (IRVar _ as v) -> go (fuel - 1) v
                 | _ -> ac.Resolve e)
        | _ -> None
    go 64 f
// An operator section's lifted callable is named after its operator:
// `(+) in <scope>` (IRCallable.SourceName).
// (and is binary: a synthesized one-parameter kernel can carry such a name)
let private acIsSection (c: IRCallable) =
    c.Params.Length = 2 && System.Text.RegularExpressions.Regex.IsMatch(c.SourceName, @"^\([^\w\s()]+\)")
let private acCalleeName (c: IRCallable option) (f: IRExpr) =
    match c with
    | Some c when c.SourceName.StartsWith "lambda" || acIsSection c -> $"called {c.SourceName}"
    | Some c -> $"called '{c.SourceName}'"
    | None -> (match f with IRVar _ -> "called function value" | _ -> "called value")
// The first located node of an expression (a call, an operator, a cast).
let private acFirstLoc (e: IRExpr) : SrcLoc =
    let mutable found = SrcLoc.Nowhere
    iterIRExpr (fun n ->
        if found.Span.StartLine = 0 then
            match n with
            | IRAppAt (_, _, _, l) | IRBinOp (_, _, _, _, l) | IRUnaryOp (IRCast (_, l), _)
                when not (isNull l) && l.Span.StartLine > 0 -> found <- l
            | _ -> ()) e
    found
let private acStaticInt (e: IRExpr) : bigint option =
    match e with
    | IRLit (IRLitInt v) -> Some (bigint v)
    | NegIntLit v -> Some (-(bigint v))
    | _ -> None
// A body's loop bounds and let values, each id bound exactly ONCE in it
// (a binder seen twice -- a cloned body -- proves nothing).
let private acBodyFacts (body: IRExpr) =
    let bounds = System.Collections.Generic.Dictionary<IRId, (bigint * bigint) option>()
    let lets = System.Collections.Generic.Dictionary<IRId, IRExpr option>()
    iterIRExpr (fun n ->
        match n with
        | IRForRange (vid, lo, hi, _) ->
            let r =
                match acStaticInt lo, acStaticInt hi with
                | Some l, Some h when l < h -> Some (l, h - 1I)
                | _ -> None
            bounds[vid] <- (if bounds.ContainsKey vid then None else r)
        | IRLet (id, v, _) -> lets[id] <- (if lets.ContainsKey id then None else Some v)
        | _ -> ()) body
    (bounds, lets)
let private acInt32Lo = bigint System.Int32.MinValue
let private acInt32Hi = bigint System.Int32.MaxValue
let private acFitsInt32 (ac: ArgConv) (facts: Lazy<System.Collections.Generic.Dictionary<IRId, (bigint * bigint) option>
                            * System.Collections.Generic.Dictionary<IRId, IRExpr option>>) (arg: IRExpr) : bool =
    let bounds, lets = facts.Value
    // WALKER: whitelist -- static Int64 range of literals, bounded loop vars, lets and +/- literal; default None = "unproven", safe because acFitsInt32 is then false and acJudgeCall refuses BL3020
    let rec rangeOf (fuel: int) (e: IRExpr) : (bigint * bigint) option =
        if fuel <= 0 then None
        else
        match e with
        | IRLit (IRLitInt v) -> Some (bigint v, bigint v)
        | IRVar (id, _) when not (ac.AssignedIds.Value.Contains id) ->
            (match bounds.TryGetValue id with
             | true, r -> r
             | _ ->
                 match lets.TryGetValue id with
                 | true, Some v -> rangeOf (fuel - 1) v
                 | true, None -> None
                 | _ ->
                     match ac.ModuleLets.TryGetValue id with
                     | true, v -> rangeOf (fuel - 1) v
                     | _ -> None)
        | IRBinOp (_, (IRAdd | IRSub as op), l, r, _) ->
            (match acStaticInt l, acStaticInt r with
             | _, Some c ->
                 rangeOf (fuel - 1) l |> Option.map (fun (a, b) -> if op = IRAdd then (a + c, b + c) else (a - c, b - c))
             | Some c, None ->
                 rangeOf (fuel - 1) r |> Option.map (fun (a, b) -> if op = IRAdd then (c + a, c + b) else (c - b, c - a))
             | None, None -> None)
        | _ -> None
    match rangeOf 64 arg with
    | Some (a, b) -> a >= acInt32Lo && b <= acInt32Hi
    | None -> false

/// One root (a binding value, a callable body, a side payload, an extent)
/// judged in one sweep of refuseArgumentConversions: its names and let values.
type private ArgConvBody =
    { Ac: ArgConv
      DeclName: string
      SourceName: string
      Instance: string
      Body: IRExpr
      LetValues: System.Collections.Generic.Dictionary<IRId, IRExpr>
      Facts: Lazy<System.Collections.Generic.Dictionary<IRId, (bigint * bigint) option>
                  * System.Collections.Generic.Dictionary<IRId, IRExpr option>> }

// A node without a location is reported at its declaration, else (a
// lifted lambda the span table does not name) at the first located
// node of the body it is in -- never without a location.
// (`lambda in r` / `lambda in lambda in r`: a lambda's source name
// names the binding it is written in)
let private acSpanOf (rb: ArgConvBody) (loc: SrcLoc) =
    let rec ownerSpan (n: string) =
        let s = IR.declSpanOf n
        if s.StartLine > 0 then s
        elif n.StartsWith "lambda in " then ownerSpan (n.Substring "lambda in ".Length)
        else Blade.Ast.noSpan
    let fallbackSpan () =
        let s = IR.declSpanOf rb.DeclName
        if s.StartLine > 0 then s
        else
        let s = IR.declSpanOf rb.SourceName
        if s.StartLine > 0 then s
        else
        let s = (acFirstLoc rb.Body).Span
        if s.StartLine > 0 then s
        else ownerSpan rb.SourceName
    if not (isNull loc) && loc.Span.StartLine > 0 then loc.Span else fallbackSpan ()
let private acRefuse (rb: ArgConvBody) (code: string) (loc: SrcLoc) (msg: string) : 'a =
    raise (Blade.Diagnostics.BladeDiagnosticException
            (Blade.Diagnostics.mkError code (Blade.Diagnostics.Codes.phaseOfCode code) (acSpanOf rb loc) (msg + rb.Instance)))
let private acArgMessage (i: int) (pname: string) (what: string) (lossyNum: bool) (a: ValueClass) (p: ValueClass) =
    let castHint =
        match a with
        | VCBool -> " -- convert it explicitly with a numeric cast (`Int64(b)` or `Float64(b)` is 1 or 0), or annotate the parameter"
        | _ -> " -- pass a value of the parameter's type, or annotate the parameter with the argument's type"
    if lossyNum then
        let loss =
            match a, p with
            | VCNum x, VCNum y when acWidening x y -> $"widening it to {acElemName y}"
            | VCNum ETInt64, VCNum ETInt32 ->
                "wrapping it into the narrower integer when it does not fit (an Int64 value -- a tuple component included -- meets an Int32 only where it is statically proven to fit: an integer literal, a `let rec` step ordinal, through `let` aliases and `+` / `-` of an integer literal)"
            | VCNum (ETInt32 | ETInt64 | ETNat32 | ETNat64), VCNum (ETInt32 | ETInt64 | ETNat32 | ETNat64) -> "wrapping it into the narrower integer"
            | _ -> "losing precision"
        // G275 (the lead's ruling): a lambda VALUE (aliased, wrapped in
        // a block, passed) is monomorphic at its binding -- its open
        // parameter is decided by a DIRECT call or its default, never
        // by a call through the value -- so the remedy names both ways
        // to give the parameter the argument's width.
        let remedy =
            match a, p with
            | VCNum x, VCNum y when acWidening x y ->
                $" -- annotate the parameter with the argument's type (`{pname}: {acElemName x}`), or convert the argument explicitly (`{acElemName y}(..)`); a lambda kept as a value (an alias, a block, a tuple member, an argument) is monomorphic at its binding, so call it directly by the name it is bound to if that call should decide its parameter"
            | VCNum ETInt64, VCNum ETInt32 -> $" -- convert it explicitly at the call (`Int32(..)`), or declare the parameter Int64"
            | _ -> " -- convert it explicitly at the call, or annotate the parameter"
        $"argument {i + 1} of this call is {acArticle a}, but parameter `{pname}` of the {what} is {acClassName p} (a parameter the callee's body left open is decided by its first use or its default, never by a later argument): the call would convert it, {loss}, and Blade converts nothing implicitly (formalism 2.4){remedy}"
    else
        match a, p with
        | VCWindow, VCFunc ->
            Blade.TypeEnv.formatTypeError (Blade.Unify.HaloWindowEscapes ())
        | _, VCFunc ->
            $"argument {i + 1} of this call is {acArticle a}, but parameter `{pname}` of the {what} is a function its body applies: {acArticle a} is not a function, and a call converts nothing"
        | (VCBool | VCString | VCUnit | VCNamed _ | VCTuple _ | VCFunc | VCWindow), VCNum _ ->
            $"argument {i + 1} of this call is {acArticle a}, but parameter `{pname}` of the {what} is {acClassName p} (a parameter the callee's body left open is decided by its first use or its default, never by a later argument): {acClassName a} is not a number, and Blade converts nothing implicitly{castHint}"
        | _ ->
            $"argument {i + 1} of this call is {acArticle a}, but parameter `{pname}` of the {what} is {acClassName p} (a parameter the callee's body left open is decided by its first use or its default, never by a later argument): a call converts nothing{castHint}"
let private acCodeOf (lossyNum: bool) = if lossyNum then "BL3020" else "BL3001"
// A kernel's signature: its DEFINITION's (resolved through aliases),
// else the kernel expression's own function type (a callable returned
// by a call, projected from a tuple, chosen by an `if`). An operator
// SECTION is lifted over Float64 parameters whatever it folds: its
// operands are the checker's fold / operator judgment, not this one.
// WALKER: evaluator -- a kernel's signature by definition, composition, else its own type (total over IR nodes); default None = "not a function type", where acJudgeSlot / acJudgeFold have no slot to judge
let rec private acKernelSig (rb: ArgConvBody) (k: IRExpr) : (string list * IRType list * IRType * IRExpr option * string) option =
    match acCalleeOf rb.Ac rb.LetValues k with
    | Some c when acIsSection c -> None
    | Some c -> Some (c.Params |> List.map _.Name, c.Params |> List.map _.Type, c.RetType, Some c.Body, acCalleeName (Some c) k)
    | None ->
        match k with
        // a COMPOSED kernel (f <$> (L <@> g) is L <@> (g then f)):
        // its parameters are the first stage's, its result the last's
        | IRCompose (first, second) ->
            (match acKernelSig rb first, acKernelSig rb second with
             | Some (n, ps, _, b, w), Some (_, _, r, _, _) -> Some (n, ps, r, b, w)
             | Some (n, ps, _, b, w), None -> Some (n, ps, IRTInfer 0, b, w)
             | _ -> None)
        | _ ->
        match acTyOf k |> Option.map stripUnits with
        | Some (FuncElem (ps, r)) -> Some (ps |> List.mapi (fun i _ -> $"#{i + 1}"), ps, r, None, acCalleeName None k)
        // (an arrow of value slots: a kernel the checker synthesized)
        | Some (IRTArrow (slots, r, _)) when slots |> List.forall (function SVal _ -> true | _ -> false) ->
            let ps = slots |> List.choose (function SVal t -> Some t | _ -> None)
            Some (ps |> List.mapi (fun i _ -> $"#{i + 1}"), ps, r, None, acCalleeName None k)
        | _ -> None
// One value handed to parameter i of a kernel.
let private acJudgeSlot (rb: ArgConvBody) (k: IRExpr) (i: int) (given: ValueClass) (numeric: bool) (role: string) =
    let cls = rb.Ac.Cls
    match acKernelSig rb k with
    | Some (names, ps, _, _, what) when i < ps.Length ->
        (match acClash numeric given (cls (ps[i])) with
         | Some (lossyNum, a, p) -> acRefuse rb (acCodeOf lossyNum) SrcLoc.Nowhere (acArgMessage i (names[i]) (what + role) lossyNum a p)
         | None ->
             // G276: a kernel SLOT has no call-site narrowing proof
             // (fitsInt32 is a call's): an Int64 cell handed to an Int32
             // parameter wraps, whatever expression chose the kernel.
             let rec narrows (g: ValueClass) (q: ValueClass) =
                 match g, q with
                 | VCNum ETInt64, VCNum ETInt32 -> true
                 | VCArray x, VCArray y -> narrows x y
                 | VCArray x, (VCNum _ as y) -> narrows x y
                 | VCTuple xs, VCTuple ys when xs.Length = ys.Length -> List.exists2 narrows xs ys
                 | _ -> false
             if numeric && narrows given (cls (ps[i])) then
                 acRefuse rb "BL3020" SrcLoc.Nowhere
                     ($"each value handed to parameter `{names[i]}` of the {what}{role} is an Int64, and the parameter is an Int32: "
                      + "a kernel slot would wrap every value into the narrower integer, and Blade converts nothing implicitly (formalism 2.4) -- "
                      + "declare the parameter Int64, or convert the array first (`Int32(xs)`)"))
    | _ -> ()
// A fold: each cell into the kernel's second parameter, the seed (or,
// unseeded, the first cell) into its accumulator, and the kernel's
// result into its next accumulator.
let private acJudgeFold (rb: ArgConvBody) (k: IRExpr) (cell: IRType) (init: IRExpr option) =
    let cls = rb.Ac.Cls
    // A COMPARISON section folded over NUMBERS returns a Bool that the
    // fold feeds back into its numeric accumulator (`reduce(xs, (<), 0)`
    // computes `acc < x` with acc a Bool after the first step). Sections
    // are otherwise the checker's (kernelSig skips them); a comparison
    // fold over Bools (`reduce(bs, (==))`) stays legal.
    (match acCalleeOf rb.Ac rb.LetValues k with
     | Some c when acIsSection c ->
         let op = let i = c.SourceName.IndexOf ')' in c.SourceName.Substring(1, i - 1)
         match op, cls cell with
         | ("<" | "<=" | ">" | ">=" | "==" | "!="), VCNum _ ->
             acRefuse rb "BL3001" SrcLoc.Nowhere
                 $"arithmetic is defined on numbers only: the fold kernel ({op}) returns a Bool, which the fold feeds back into its accumulator as the next left operand, beside a number -- Blade converts nothing implicitly; fold with a kernel that returns the accumulator's type"
         | _ -> ()
     | _ -> ())
    match acKernelSig rb k with
    | Some (names, ps, ret, kbody, what) when ps.Length = 2 ->
        acJudgeSlot rb k 1 (cls cell) true " (a fold kernel)"
        (match init with
         | Some i ->
             (match acTyOf i with
              | Some it -> acJudgeSlot rb k 0 (cls it) (not (acIsLiteral i)) " (a fold kernel, its seed)"
              | None -> ())
         | None -> acJudgeSlot rb k 0 (cls cell) true " (a fold kernel, its first cell as the accumulator)")
        match acClash true (cls ret) (cls (ps[0])) with
        | Some (lossyNum, a, p) ->
            // at the kernel's own body (its result is the defect)
            let loc = match kbody with Some b -> acFirstLoc b | None -> SrcLoc.Nowhere
            acRefuse rb (acCodeOf lossyNum) loc
                $"the {what} (a fold kernel) returns {acArticle a}, but its accumulator parameter `{names[0]}` is {acClassName p}: each step's result would be converted into the next, and Blade converts nothing implicitly (formalism 2.4) -- annotate the kernel's parameters"
        | None ->
            // G275 (Codex round 4): the FEEDBACK edge has no narrowing
            // proof either -- an Int64 result fed into an Int32
            // accumulator wraps (a tuple state component included).
            let rec narrows (g: ValueClass) (q: ValueClass) =
                match g, q with
                | VCNum ETInt64, VCNum ETInt32 -> true
                | VCTuple xs, VCTuple ys when xs.Length = ys.Length -> List.exists2 narrows xs ys
                | _ -> false
            if narrows (cls ret) (cls (ps[0])) then
                let loc = match kbody with Some b -> acFirstLoc b | None -> SrcLoc.Nowhere
                acRefuse rb "BL3020" loc
                    ($"the {what} (a fold kernel) returns an Int64 value, but its accumulator parameter `{names[0]}` is an Int32: each step's result would be wrapped into the next, "
                     + "and Blade converts nothing implicitly (formalism 2.4) -- declare the accumulator Int64, or convert the result explicitly (`Int32(..)`)")
    | _ -> ()
// A DEFERRED binding's value (an alias chain of deferred stages); a
// materialized one (`|> compute`) is a stored array: the emitter
// resolves only its deferred computations, so the walk stops there.
let private acDeferredValue (rb: ArgConvBody) (id: IRId) : IRExpr option =
    let v =
        match rb.LetValues.TryGetValue id with
        | true, v -> Some v
        | _ -> match rb.Ac.ProgramLets.TryGetValue id with | true, v -> Some v | _ -> None
    match v with
    | Some (IRCompute _) -> None
    | v -> v
// The kernel an `@>>` right stage contributes: the emitter's
// extractInlinableKernel (a map's kernel, through named deferred stages;
// a functor-wrapped stage's inner kernel, composed BEFORE the wrapper,
// so the value goes to that kernel first).
// WALKER: whitelist -- mirrors extractInlinableKernel (CodeGenBinding.extractInlinableKernel, Loops.extractInlinableKernel); default None = "no inlinable stage kernel", the same shapes neither lane inlines
let rec private acStageKernel (rb: ArgConvBody) (fuel: int) (e: IRExpr) =
    match e with
    | IRApplyCombinator info -> Some info.Kernel
    // (a wrapped stage contributes its WHOLE composition, the inner
    // kernel first and the wrapper after it: extractInlinableKernel's
    // IRCompose(k, f))
    | IRFunctorMap (f, inner) -> acStageKernel rb fuel inner |> Option.map (fun k -> IRCompose (k, f))
    | IRVar (id, _) when fuel > 0 -> acDeferredValue rb id |> Option.bind (acStageKernel rb (fuel - 1))
    | _ -> None
// the numbers-only operand judgment (check 1d), at the node's span:
// the LAST sweep, so a call that hands a parameter the wrong value
// is named first (the callee's body is typed at that parameter)
let private acJudgeOperands (rb: ArgConvBody) (n: IRExpr) =
    match numbersOnlyClashes n with
    | msg :: _ ->
        let m = System.Text.RegularExpressions.Regex.Match(msg, @"^(BL\d{4}): (.*)$", System.Text.RegularExpressions.RegexOptions.Singleline)
        let loc = match n with IRBinOp (_, _, _, _, l) -> l | _ -> SrcLoc.Nowhere
        if m.Success then acRefuse rb (m.Groups[1].Value) loc (m.Groups[2].Value)
    | [] ->
    // The mixing rule's twin of that judgment, in an INSTANCE of a generic function: two
    // parameters or captures of two number types, one a float. The checker judges an instance at
    // its call (GenericObligation), except where a nested function reads a kernel's parameter,
    // whose type the call does not know: `lambda(u) -> { let m = lambda(z) -> z + u; m(1) }` over
    // floats. Names only: a computed operand may still hold a literal at its class's wide width,
    // which adaptFloatLiteralsModule narrows later.
    match n with
    | IRBinOp (IRElementwise, (IRAdd | IRSub | IRMul | IRDiv | IRMod | IREq | IRNeq | IRLt | IRLe | IRGt | IRGe as op), l, r, loc) when rb.Instance <> "" ->
        let fixedReal (e: IRExpr) =
            match e with
            | IRVar (id, ty) when not (rb.LetValues.ContainsKey id || rb.Ac.ProgramLets.ContainsKey id) ->
                (match rb.Ac.Cls ty with
                 | VCNum et when acIsFloat et || acIsInt et -> Some et
                 | _ -> None)
            | _ -> None
        (match fixedReal l, fixedReal r with
         | Some a, Some b when a <> b && (acIsFloat a || acIsFloat b) ->
             acRefuse rb "BL3020" loc
                 ($"implicit numeric conversion: {acArticle (VCNum a)} meets {acArticle (VCNum b)} in `{Blade.IRPrint.ppBinOp op}`, and Blade converts nothing "
                  + "implicitly (`1` is an integer, `1.0` a float) -- convert one of them with the type in call position")
         | _ -> ())
    | _ -> ()
// EVERY CALL (the FIRST sweep): each argument against its parameter, then the
// call's result against the callee's return.
let private acJudgeCall (rb: ArgConvBody) (f: IRExpr) (args: IRExpr list) (retTy: IRType) (loc: SrcLoc) =
    let cls = rb.Ac.Cls
    let callee = acCalleeOf rb.Ac rb.LetValues f
    let what = acCalleeName callee f
    let slots : (string * IRType) list option =
        match callee with
        | Some c -> Some (c.Params |> List.map (fun p -> (p.Name, p.Type)))
        | None ->
            match acTyOf f |> Option.map stripUnits with
            | Some (FuncElem (ps, _)) -> Some (ps |> List.mapi (fun i p -> ($"#{i + 1}", p)))
            | _ -> None
    // An operator SECTION bound as a value (`let f = (+)`) is lifted
    // over Float64 parameters whatever it is applied to: its
    // arguments are judged against the operator itself.
    let sectionOp =
        match callee with
        | Some c when acIsSection c ->
            let i = c.SourceName.IndexOf ')'
            if i > 1 then Some (c.SourceName.Substring(1, i - 1)) else None
        | _ -> None
    match sectionOp with
    | Some op ->
        let rec scalarOf (c: ValueClass) = match c with VCArray e -> scalarOf e | c -> c
        args |> List.iteri (fun i arg ->
            match acTyOf arg |> Option.map (cls >> scalarOf) with
            | Some (VCOpen | VCNum _) | None -> ()
            | Some VCString when op = "+" -> ()
            | Some VCBool when op = "&&" || op = "||" -> ()
            | Some a ->
                match op with
                | "+" | "-" | "*" | "/" | "%" | "^" ->
                    let castHint =
                        match a with
                        | VCBool -> " -- convert it explicitly with a numeric cast (`Int64(b)` or `Float64(b)` is 1 or 0)"
                        | _ -> " -- pass a number"
                    acRefuse rb "BL3001" loc $"arithmetic is defined on numbers only: the section `({op})` is applied to {acArticle a} (argument {i + 1}), and Blade converts nothing implicitly{castHint}"
                | "&&" | "||" ->
                    acRefuse rb "BL3001" loc $"a logical operator takes Bools only: the section `({op})` is applied to {acArticle a} (argument {i + 1}), and Blade converts nothing implicitly"
                | _ -> ())
    | None ->
        match slots with
        | Some ps ->
            List.zip (List.truncate ps.Length args) (List.truncate args.Length ps)
            |> List.iteri (fun i (arg, (pname, pTy)) ->
                // (a float literal in it is still a double here: judged as it will adapt)
                match IRMono.literalAdaptedScalar arg |> Option.orElseWith (fun () -> acTyOf arg) with
                | Some aTy ->
                    match acClashArg rb.Ac.ConstIntIds (fun e -> acFitsInt32 rb.Ac rb.Facts e) (match callee with Some c -> not (rb.Ac.IsCompilerName c.SourceName) | None -> true) arg (cls aTy) (cls pTy) with
                    | Some (lossyNum, a, p) -> acRefuse rb (acCodeOf lossyNum) loc (acArgMessage i pname what lossyNum a p)
                    // INTEGER NARROWING at a call (an Int64 argument into an
                    // Int32 parameter, declared or decided by an earlier call
                    // or a generic): the call wrapped it silently. Refused
                    // unless the argument is proven to fit (fitsInt32). Judged
                    // at calls only: a kernel slot's parameter types may not be
                    // the ones its emitted body computes in (a fold kernel
                    // inlined over its cells).
                    | None when not (acIsPlainLiteral arg)
                                && (let rec scalarOf (c: ValueClass) = match c with VCArray e -> scalarOf e | c -> c
                                    scalarOf (cls aTy) = VCNum ETInt64 && scalarOf (cls pTy) = VCNum ETInt32)
                                && not (cls aTy = VCNum ETInt64 && acFitsInt32 rb.Ac rb.Facts arg) ->
                        acRefuse rb "BL3020" loc
                            ($"argument {i + 1} of this call is {acArticle (cls aTy)}, but parameter `{pname}` of the {what} is {acClassName (cls pTy)} (a parameter the callee's body left open is decided by its first use or its default, never by a later argument): "
                             + "the call would convert it, wrapping it into the narrower integer when it does not fit, and Blade converts nothing implicitly (formalism 2.4); "
                             + "an Int64 argument is passed to an Int32 parameter only where it is statically proven to fit (an integer literal, or a loop ordinal bounded by a static extent -- a `let rec` step -- "
                             + "through `let` aliases and `+` / `-` of an integer literal) -- convert it at the call (`Int32(x)`), or declare the parameter Int64")
                    | None ->
                        // A FUNCTION ARGUMENT: the slot's parameter types are
                        // what the callee will hand the function's own
                        // definition (resolved through aliases), and its
                        // return what the callee expects back.
                        match stripUnits pTy, acCalleeOf rb.Ac rb.LetValues arg with
                        | FuncElem (sps, sret), Some g when sps.Length = g.Params.Length && not (acIsSection g) ->
                            List.zip sps g.Params
                            |> List.iteri (fun j (sp, gp) ->
                                match acClash true (cls sp) (cls gp.Type) with
                                | Some (lossyNum, a, p) ->
                                    let gName = (acCalleeName (Some g) arg).Replace("called ", "")
                                    acRefuse rb (acCodeOf lossyNum) loc
                                        ($"argument {i + 1} of this call is the function {gName}, and the {what} will call it with {acArticle a} as argument {j + 1}, but its parameter `{gp.Name}` is {acClassName p} (a parameter its body left open is decided by its first use or its default): "
                                         + "Blade converts nothing implicitly -- annotate the function's parameter with the type the callee passes")
                                | None -> ())
                            match acClash true (cls g.RetType) (cls sret) with
                            | Some (lossyNum, r, t) ->
                                acRefuse rb (acCodeOf lossyNum) loc
                                    $"argument {i + 1} of this call is a function returning {acArticle r}, but the {what} expects one returning {acClassName t}: Blade converts nothing implicitly"
                            | None -> ()
                        | _ -> ()
                | None -> ())
            // the call's result, against the callee's own return
            match callee with
            | Some c when args.Length = ps.Length ->
                (match acClash true (cls c.RetType) (cls retTy) with
                 | Some (lossyNum, r, t) ->
                     acRefuse rb (acCodeOf lossyNum) loc
                         ($"this call is typed {acClassName t}, but the {what} returns {acArticle r} (its body was typed before this call, at its first use or its parameters' defaults): "
                          + "the result would be converted, and Blade converts nothing implicitly (formalism 2.4) -- annotate the callee's parameters, or convert explicitly")
                 | None -> ())
            | _ -> ()
        | None -> ()
// KERNEL SLOTS (the SECOND sweep): every node that applies a callable
// without an IRAppAt hands a value to a parameter of the kernel's
// signature (kernelSig: its definition, else its own function type).
let private acJudgeKernelSlots (rb: ArgConvBody) (n: IRExpr) =
    let cls = rb.Ac.Cls
    match n with
    | IRReduce (arr, k, init) ->
        (match acTyOf arr |> Option.bind acCellOf with
         | Some cell -> acJudgeFold rb k cell init
         | None -> ())
    // The FUSED terminal: a fold over a deferred map (or a fusion tree of
    // maps). Each leaf's map is the IRApplyCombinator child the map arm
    // judges; its cells are folded by the leaf's own kernel and seed (a
    // reduction join: one tuple entry per leaf), or, for ONE leaf, by the
    // shared kernel. A shared kernel over several leaves folds the TUPLE
    // of their values, which the checker types as one tuple state.
    | IRReduceCompute (comp, kernel, init) ->
        // WALKER: spine -- fusion/compute leaves of a fused fold; default [e] = "a leaf", safe because IRReduceCompute holds only apply/fusion/kept-spine-var comps (as lowerTypedReduce builds them) and a leaf is typed via acTyOf
        let rec leaves (e: IRExpr) =
            match e with
            | IRFusion (l, r) -> leaves l @ leaves r
            | IRCompute inner -> leaves inner
            | e -> [ e ]
        let ls = leaves comp
        let leafCell (e: IRExpr) =
            match e with
            | IRApplyCombinator info -> acCellOf info.OutputType
            | _ -> acTyOf e |> Option.bind acCellOf
        // (every leaf folds into its OWN scalar accumulator, a shared
        // kernel and seed included: CodeGenBinding's one accumulator per
        // leaf, acc = kernel(acc, cell))
        let pairs =
            let seeds =
                match init with
                | IRTuple is when is.Length = ls.Length -> is |> List.map Some
                | i -> ls |> List.map (fun _ -> Some i)
            match kernel with
            | IRTuple ks when ks.Length = ls.Length -> List.zip3 ls ks seeds
            | IRTuple _ -> []
            | k -> List.zip3 ls (ls |> List.map (fun _ -> k)) seeds
        for (leaf, k, i) in pairs do
            match leafCell leaf with
            | Some cell -> acJudgeFold rb k cell i
            | None -> ()
    // `wrapper <$> comp`: the wrapper receives each cell comp yields.
    | IRFunctorMap (wrapper, comp) ->
        (match acTyOf comp |> Option.bind acCellOf with
         | Some cell -> acJudgeSlot rb wrapper 0 (cls cell) true " (a `<$>` wrapper, given each cell)"
         | None -> ())
    // `left @>> right`: right's kernel receives each value left yields.
    | IRComposeMeth (left, right) ->
        (match acStageKernel rb 1000000 right, acTyOf left |> Option.bind acCellOf with
         | Some k, Some cell -> acJudgeSlot rb k 0 (cls cell) true " (an `@>>` stage, given each value of the stage before it)"
         | _ -> ())
    // `reynolds(k)`: the kernel's values over the permutations of its
    // arguments are SUMMED (with multiplicities, a sign for anticomm), so
    // its result must be a number whatever its parameters are.
    | IRReynolds (k, _) ->
        // (only a kernel of two or more parameters is summed over permutations;
        // a unary reynolds is the kernel itself: CodeGenLoopNest / Interp)
        (match acKernelSig rb k with
         | Some (_, ps, ret, kbody, what) when ps.Length >= 2 ->
             let rec elemOf (c: ValueClass) = match c with VCArray e -> elemOf e | c -> c
             (match elemOf (cls ret) with
              | VCNum _ | VCOpen -> ()
              | r ->
                  let loc = match kbody with Some b -> acFirstLoc b | None -> SrcLoc.Nowhere
                  let castHint = match r with VCBool -> " -- convert it explicitly in the kernel (`Int64(b)` or `Float64(b)` is 1 or 0)" | _ -> " -- return a number"
                  acRefuse rb "BL3001" loc
                      ($"arithmetic is defined on numbers only: reynolds(..) sums the values of the {what} over the permutations of its arguments, and it returns {acArticle r}; Blade converts nothing implicitly{castHint}"))
         | _ -> ())
    // `object_for(f) >>@ object_for(g)`: g receives what f returns.
    | IRComposeObj (IRObjectFor lo, IRObjectFor ro) ->
        (match acKernelSig rb lo.Kernel with
         | Some (_, _, ret, _, _) -> acJudgeSlot rb ro.Kernel 0 (cls ret) true " (a `>>@` stage, given what the stage before it returns)"
         | None -> ())
    | IRMask (arr, k) | IRSort (arr, k) ->
        (match acTyOf arr |> Option.bind acCellOf with
         | Some cell -> acJudgeSlot rb k 0 (cls cell) true " (a per-element kernel)"
         | None -> ())
    | IRApplyCombinator info when not info.HasReynolds ->
        (match acKernelSig rb info.Kernel with
         | Some (names, ps, ret, kbody, what) when ps.Length = info.Arrays.Length
                                                  && info.KernelInputRanks.Length = info.Arrays.Length
                                                  && info.ArrayTypes.Length = info.Arrays.Length ->
             List.zip3 info.Arrays info.ArrayTypes (List.zip3 names ps info.KernelInputRanks)
             |> List.iteri (fun i (arr, at, (pname, pTy, irank)) ->
                 // a range / halo operand's cells are index values (Int64
                 // ordinals or a window), never a Bool, a String or a struct
                 match arr with
                 | IRRange _ | IRVirtualReverse _ -> ()
                 | _ ->
                     // a cell (input rank 0) or a row (an array of the operand's element)
                     let given = if irank = 0 then cls at.ElemType else VCArray (cls at.ElemType)
                     match acClash true given (cls pTy) with
                     | Some (lossyNum, a, pc) -> acRefuse rb (acCodeOf lossyNum) SrcLoc.Nowhere (acArgMessage i pname (what + " (a map kernel)") lossyNum a pc)
                     | None -> ())
             // ...and the kernel's RESULT against the map's cells (a kernel
             // whose tail call was typed at a cell's type while the callee
             // returns its parameters' default)
             match stripUnits info.OutputType with
             | ArrayElem oa when info.KernelOutputRank = 0 ->
                 (match acClash true (cls ret) (cls oa.ElemType) with
                  | Some (lossyNum, r, t) ->
                      // WALKER: spine -- locates a kernel's tail call for a diagnostic; default Nowhere = "no located tail", safe because acJudgeKernelSlots falls back to acFirstLoc then the declaration (location only)
                      let rec tailLoc (e: IRExpr) =
                          match e with
                          | IRAppAt (_, _, _, l) when not (isNull l) && l.Span.StartLine > 0 -> l
                          | IRLet (_, _, b) -> tailLoc b
                          | IRCompute inner -> tailLoc inner
                          | _ -> SrcLoc.Nowhere
                      let loc = match kbody with Some b -> (let l = tailLoc b in if l.Span.StartLine > 0 then l else acFirstLoc b) | None -> SrcLoc.Nowhere
                      acRefuse rb (acCodeOf lossyNum) loc
                          ($"the map's cells are {acClassName t}, but its kernel returns {acArticle r} (a lambda whose parameter its body left open is typed at its first use or its default, never by a later argument): "
                           + "the value would be converted, and Blade converts nothing implicitly (formalism 2.4) -- annotate the lambda's parameter with the cell's type, or convert explicitly")
                  | None -> ())
             | _ -> ()
         | _ -> ())
    // G275: a REYNOLDS map sums its kernel over the PERMUTATIONS of its
    // arguments, so every operand's cell is handed to every parameter
    // (the positional pairing above is one permutation of many).
    | IRApplyCombinator info when info.HasReynolds ->
        let rec unReynolds (k: IRExpr) = match k with IRReynolds (inner, _) -> unReynolds inner | k -> k
        let k = unReynolds info.Kernel
        (match acKernelSig rb k with
         | Some (names, ps, _, _, what) when ps.Length = info.Arrays.Length
                                             && info.KernelInputRanks.Length = info.Arrays.Length
                                             && info.ArrayTypes.Length = info.Arrays.Length
                                             && ps.Length >= 2 ->
             for (arr, at, irank) in List.zip3 info.Arrays info.ArrayTypes info.KernelInputRanks do
                 match arr with
                 | IRRange _ | IRVirtualReverse _ -> ()
                 | _ ->
                     let given = if irank = 0 then cls at.ElemType else VCArray (cls at.ElemType)
                     List.zip names ps |> List.iteri (fun i (pname, pTy) ->
                         match acClash true given (cls pTy) with
                         | Some (lossyNum, a, pc) ->
                             acRefuse rb (acCodeOf lossyNum) SrcLoc.Nowhere
                                 (acArgMessage i pname (what + " (a reynolds kernel, which receives every operand at every parameter)") lossyNum a pc)
                         | None -> ())
         | _ -> ())
    // `comp >>= cont`: the continuation's parameter receives comp's value.
    | IRBind (comp, cont) ->
        (match acTyOf comp with
         | Some ct ->
             let given = match stripUnits ct with IRTComputation inner -> inner | t -> t
             acJudgeSlot rb cont 0 (cls given) true " (a `>>=` continuation)"
         | None -> ())
    // A struct literal's field values against the declared field types.
    | IRStructLit (typeName, fields) ->
        (match Map.tryFind typeName rb.Ac.StructFields with
         | Some declared ->
             for (fname, fe) in fields do
                 match List.tryFind (fun (n, _) -> n = fname) declared, acTyOf fe with
                 | Some (_, fty), Some aty ->
                     (match acClash (not (acIsLiteral fe)) (cls aty) (cls fty) with
                      | Some (lossyNum, a, p) ->
                          acRefuse rb (acCodeOf lossyNum) SrcLoc.Nowhere
                              $"the field `{fname}` of a {Blade.Types.TypeOrigins.sourceName typeName} literal is given {acArticle a}, but it is declared {acClassName p}: Blade converts nothing implicitly"
                      | None -> ())
                 | _ -> ()
         | None -> ())
    | _ -> ()
// One root in one sweep (0: every call, 1: every kernel slot, 2: every operand).
let private acCheck (ac: ArgConv) (phase: int) (declName: string) (sourceName: string) (instance: string) (body: IRExpr) =
    let letValues = System.Collections.Generic.Dictionary<IRId, IRExpr>()
    iterIRExpr (fun n -> match n with IRLet (id, v, _) -> letValues[id] <- v | _ -> ()) body
    let facts = lazy (acBodyFacts body)
    let rb : ArgConvBody =
        { Ac = ac; DeclName = declName; SourceName = sourceName; Instance = instance; Body = body
          LetValues = letValues; Facts = facts }
    // (R20, review round 3: a `<$>` / `@>>` stage over a REYNOLDS map
    // applies to the symmetrized VALUE, after the permutation sum -- the
    // emitters' IR.composeFunctorWrappers -- so its result is never summed
    // and needs no numbers-only judgment of its own; only the reynolds
    // KERNEL's values are summed (the IRReynolds arm below). Every boundary
    // between stages stays a judged argument binding: the IRFunctorMap and
    // IRComposeMeth arms.)
    iterIRExpr (fun n ->
        // the numbers-only operand judgment (check 1d), at the node's span:
        // the LAST sweep, so a call that hands a parameter the wrong value
        // is named first (the callee's body is typed at that parameter)
        if phase = 2 then
            acJudgeOperands rb n
        else
        match n with
        | IRAppAt (f, args, retTy, loc) when phase = 0 ->
            acJudgeCall rb f args retTy loc
        | _ when phase = 0 -> ()
        // KERNEL SLOTS (the SECOND sweep): every node that applies a callable
        // without an IRAppAt hands a value to a parameter of the kernel's
        // signature (kernelSig: its definition, else its own function type).
        | _ -> acJudgeKernelSlots rb n) body

/// R11, THE NUMBERS-ONLY JUDGMENT AT EVERY INSTANCE (formalism 2.4: arithmetic
/// is defined on numbers only, and Blade converts nothing implicitly). Runs once
/// every function is concrete (after the arity, HM and shape monomorphizers) and
/// BEFORE the optimizer, which inlines calls and so erases the boundaries judged
/// here. Two judgments, over every binding value and every callable body:
///
///   * EVERY CALL (each IRApp, whatever spelling produced it: a declared
///     function, a let-bound lambda, an alias chain, a section, a block lambda,
///     a lambda applied where it is written, a function-typed parameter) hands
///     each argument to a parameter OF THE CALLEE'S DEFINITION (resolved through
///     let aliases; a function-typed parameter's own slot type otherwise). The
///     type checker unifies an argument with its parameter everywhere except
///     where it deliberately leaves a single-value callee's open parameter alone
///     (TypeCheckSupport's lambdaishHead arm: an open-argument LINK, so a numeric
///     result never changes) -- so after monomorphization a call is the one place
///     a value can meet a parameter of another class, and C++ would convert it
///     (a Bool into an Int32 parameter computes 1 + 1; a Bool into a function
///     slot dies in g++). Refused at the call's span: a non-number meeting a
///     number, a number meeting a non-number, two different non-number classes,
///     a non-function meeting a function slot -- BL3001; a LOSSY numeric
///     conversion (a float into an integer, Float64 into Float32, complex into
///     real), which g++ refused anyway -- BL3020. Also the call's RESULT: the
///     type the checker gave the call against the callee's return (an Int64
///     cell handed to a lambda whose parameter defaulted to Float64: the call
///     was typed Int64, the body returns a Float64). A numeric WIDENING (an
///     integer into a float, a narrower width into a wider one) is NOT refused:
///     base compiled and printed those values, and a numeric parameter is never
///     re-decided by its argument here.
///   * EVERY ARITHMETIC, COMPARISON, MATH AND LOGICAL NODE whose operand is not
///     of its class (IRValidate.numbersOnlyClashes, check 1d's judgment) -- a
///     generic body instantiated at a struct, a tuple or a function value --
///     refused at the operator's span (IRBinOp carries one), else the enclosing
///     declaration's.
///   * KERNEL SLOTS (a fold's, a mask predicate's, a sort key's, a map's
///     per-cell kernel): the checker unifies them with the operand's cells; the
///     judgment re-checks the CLASS of each cell against its parameter.
///
/// A literal argument is not judged for width (a literal adapts to its
/// parameter: IRMono.adaptFloatLiteralsModule narrows it later, and refuses
/// one whose value does not fit, R19 -- as the checker does for a concrete
/// parameter, TypeCheckSupport.literalArgMisfit).
let private refuseArgumentConversions (builder: IRBuilder) (modules: IRModule list) : unit =
    let (funcs, programLets, _, _, resolve, _) = programWriteContext modules
    let structFields =
        modules
        |> List.collect _.Types
        |> List.choose (fun td -> match td with IRTDStruct (n, fs) -> Some (n, fs) | _ -> None)
        |> Map.ofList
    // A named type is a CLASS of its own only when it is a struct or a sum type;
    // an alias is its target; anything else (an index or EnumIdx name) is open.
    let typeDefs = modules |> List.collect _.Types
    // An INTEGER `let static` name (a module binding the static desugar marks
    // IsConst) adapts its width like the literal it folds to (formalism 2.4),
    // at any depth of a tuple argument; a FLOAT static is a constant of its
    // own width and is judged like any value.
    let constIntIds =
        modules
        |> List.collect _.Bindings
        |> List.filter (fun b ->
            b.IsConst && not b.IsMutable
            && (match stripUnits b.Type with
                | IRTScalar (ETInt32 | ETInt64 | ETNat32 | ETNat64) -> true
                | IRTIdxTagged (inner, _) -> (match stripUnits inner with IRTScalar (ETInt32 | ETInt64 | ETNat32 | ETNat64) -> true | _ -> false)
                | _ -> false))
        |> List.map _.Id
        |> Set.ofList
    // THE NARROWING PROOF. An Int64 argument handed to an Int32 parameter is
    // refused unless it is STATICALLY PROVEN to fit Int32 (the user's decision
    // of 2026-11-16): every exemption is a positive proof, anything else is
    // judged. Proven (`fitsInt32`): an integer literal; the variable of a
    // loop whose bounds are integer literals (IRForRange, half-open [lo, hi):
    // a `let rec` step ordinal, which the desugar bounds by the recursion's
    // static extent -- the surface has no other loop); a `let` alias of a
    // proven value (bound once in its body, or a module binding); `x + c`,
    // `x - c`, `c + x`, `c - x` of a proven x and an integer literal c, by
    // exact interval arithmetic. A variable any assignment in the program
    // targets (`v = e`, at any depth: a nested callable may write a captured
    // binding) is never proven. Nothing else: no product, no parameter, no
    // index tag (arithmetic on a tagged position keeps the tag).
    let mutable allBodies : IRExpr list = []
    let assignedIds =
        lazy (
            let s = System.Collections.Generic.HashSet<IRId>()
            let rec rootOf (t: IRExpr) =
                match t with
                | IRVar (id, _) -> s.Add id |> ignore
                | IRIndex (a, _, _) -> rootOf a
                | IRFieldAccess (o, _) -> rootOf o
                // any other target shape: every name in it (over-approximation)
                | other -> iterIRExpr (fun n -> match n with IRVar (id, _) -> s.Add id |> ignore | _ -> ()) other
            for b in allBodies do
                iterIRExpr (fun n -> match n with IRAssign (t, _) -> rootOf t | _ -> ()) b
            s)
    // module bindings (unique ids; a body's own lets are its facts)
    let moduleLets = System.Collections.Generic.Dictionary<IRId, IRExpr>()
    for m in modules do
        for b in m.Bindings do moduleLets[b.Id] <- b.Value
    let ac : ArgConv =
        { Funcs = funcs; ProgramLets = programLets; Resolve = resolve; StructFields = structFields
          Cls = acClassOfTypes typeDefs; IsCompilerName = builder.IsCompilerName; ConstIntIds = constIntIds; ModuleLets = moduleLets; AssignedIds = assignedIds }
    // Constant-scrutinee matches folded first, as the optimizer folds them: an
    // arity-polymorphic instance's arms for OTHER ranks are dead there.
    let fold (e: IRExpr) = IRMono.foldConstMatchesExpr e
    let roots =
        [ for m in modules do
            for b in m.Bindings do
                yield (b.Name, b.Name, "", fold b.Value)
            for f in m.Functions do
                let instance =
                    if f.Name <> f.SourceName && f.Name.Contains "_HM_" && not f.Params.IsEmpty then
                        let ps = f.Params |> List.map (fun p -> $"{p.Name}: {ppIRType p.Type}") |> String.concat ", "
                        $" (in the instance of '{f.SourceName}' at {ps})"
                    else ""
                yield (f.Name, f.SourceName, instance, fold f.Body)
            // executable side-table payloads (a top-level compound / random /
            // sparse constructor's operands: the binding's value is a unit there)
            for root in Optimize.compactionRoots m.Functions m do
                match root with
                | Optimize.CompactionRoot.RootSideOperand (b, _, e) -> yield (b.Name, b.Name, "", fold e)
                | _ -> () ]
    // ...and the expressions the types along every root carry (a range bound,
    // a computed extent), which the expression walk does not enter
    let roots =
        roots @ (roots |> List.collect (fun (d, s, i, body) ->
                    Optimize.embeddedExtentExprs body |> List.map (fun x -> (d, s, i, fold x))))
    allBodies <- roots |> List.map (fun (_, _, _, body) -> body)
    // three sweeps, so the most direct cause is named: every call's arguments,
    // then every kernel slot, then every operand
    for phase in [ 0; 1; 2 ] do
        for (declName, sourceName, instance, body) in roots do
            acCheck ac phase declName sourceName instance body

/// Two shapes the lanes cannot give ONE meaning, refused here so every lane
/// (C++, LLVM, the interpreter -- all lower through this pass) reports the
/// same diagnostic (round 3 wave 4, W4-1; formalism 10.2). COMPLETE rather
/// than clever: every judgment below over-approximates, and an approximation
/// it cannot finish refuses.
///
///   * A WRITE THROUGH A DEFERRED COMPUTATION (BL4005; gap G60). A deferred
///     binder -- a top-level map, its top-level aliases, a deferred tuple, a
///     bare map or non-copy alias bound in any block or callable body -- has
///     no storage of its own: it is evaluated where it is read and fused into
///     the folds over it. The WRITTEN-BINDER set is a program-wide fixpoint by
///     binder IDENTITY: the binders an element write or a whole reassignment
///     lands in (through every `let` view, alias, rebinding and `if` of one,
///     stopping only at a PROVED copy -- an assignable `let a = Z` of a dense
///     array, which every lane deep-copies -- or at fresh storage), the
///     arguments a call passes to a parameter in the set (two hops and more,
///     by iteration), every array argument of a call whose callee cannot be
///     resolved (a callback), and the inputs of a map whose kernel writes a
///     parameter. A deferred binder in the set is refused at its first write
///     site; a provenance walk that runs out of budget refuses too.
///   * AN `if` VALUE OVER COMPUTED ARRAYS the compiled lanes cannot order or
///     own (BL6002; gap G59) -- the shapes IRLift.ifNeedsOrderedArms names
///     (the C++ emitter's own judgment, shared). Inside a function body, a
///     lambda or a loop body: the taken arm's storage has no owner after the
///     branch. Anywhere: an arm that READS a deferred computation other than
///     as a copy member (a positional read, a capture, a member whose own
///     computation reads another deferred binding, a nested condition) would
///     force it only on the taken arm, and no lane's static print list follows
///     the branch.
/// G190 (c), round 4 wave 8 (lead decision, the settled contract): a `mut`
/// ARGUMENT -- an ad.grad / ad.vjp gradient buffer (the synthesized
/// `f__grad` / `f__vjp` takes its buffers as `mut` parameters) and an ordinary
/// `mut` parameter alike -- may NOT share storage with anything the callee
/// READS: another array or aggregate argument, or a module binding the callee
/// reads BY NAME, transitively (its body, the callables it calls and the
/// kernels it applies, a deferred map followed to everything its evaluation
/// reads, function values resolved to their callee). The callee's writes
/// through the parameter would otherwise be visible through its own reads
/// mid-call, and the lanes disagreed on what they saw (c9: a silently wrong
/// gradient in both compiled lanes). Judged by STORAGE PROVENANCE (the shared
/// walk of refuseDeferredWritesAndUnorderedIfs, `storageOf`, with its callee
/// RETURN SUMMARIES: `identity(a)` may return `a`, an allocating helper is
/// fresh) and refused HERE, before the lane split, with the no-alias code
/// BL4005 -- every lane and the interpreter agree. Binders that only CARRY
/// storage (a tuple, a struct) do not make two arrays one. A walk that runs out
/// of budget refuses (fail closed).
/// The declared `mut` parameter positions of a callable (TypeCheck publishes
/// them by binder id); a specialization answers through its ORIGIN
/// (IRModule.DerivedFuncOrigins, never a display name: Codex diff review round
/// 2). A lambda declares none; an ETA WRAPPER of a named function forwards its
/// parameters to that function's positions. Shared by the mut-argument
/// judgment and D9's protected-parameter roots (deep review R12).
let private mutParamPositionsOf
        (origins: Map<IRId, IRId>) (funcs: Map<IRId, IRCallable>)
        (resolve: IRExpr -> IRCallable option) (c0: IRCallable) : int list =
    let rec positionsOf (c: IRCallable) : int list =
        // a LAMBDA declares no mut parameter: a clone of one inherits none
        // (DerivedFuncOrigins files it under its enclosing function, for
        // emission order only: Codex diff review rounds 3 and 5) -- but an
        // ETA WRAPPER of a named function (`<@> bump`) forwards its params
        // to that function, so the function's positions map back onto it
        if c.Name.StartsWith "__lambda" then etaPositions c else
        let rec viaOrigin (seen: Set<IRId>) (id: IRId) =
            match Blade.Types.MutParamTable.positions id with
            | [] ->
                // an ORIGIN only for a true specialization: the same parameter
                // list by name (DerivedFuncOrigins also files a cloned LAMBDA
                // under its enclosing function, for emission order: Codex diff
                // review round 3)
                // (an origin the monomorphizer REMOVED -- an HM-generic
                // original no call names any more -- is taken as is: Codex
                // diff review round 4, functions/693)
                (match Map.tryFind id origins with
                 | Some o when not (seen.Contains o)
                               && (match Map.tryFind o funcs with
                                   | Some oc -> (oc.Params |> List.map _.Name) = (c.Params |> List.map _.Name)
                                   | None -> true) -> viaOrigin (seen.Add id) o
                 | _ -> [])
            | l -> l
        viaOrigin Set.empty c.Id
    // WALKER: spine -- mut positions an eta-wrapper lambda forwards; default [] = "not an eta wrapper", safe because a user lambda declares no mut param and passing its read-only param to one is refused (BL4005)
    and etaPositions (c: IRCallable) : int list =
        let rec peel (e: IRExpr) = match e with IRLet (_, _, b) -> peel b | IRCompute x -> peel x | e -> e
        match peel c.Body with
        | IRApp (f, args, _) ->
            (match resolve f with
             | Some g when g.Id <> c.Id ->
                 let paramIndex (a: IRExpr) =
                     match a with
                     | IRVar (vid, _) -> c.Params |> List.tryFindIndex (fun p -> p.VarId = vid)
                     | IRParam (nm, _, _) -> c.Params |> List.tryFindIndex (fun p -> p.Name = nm)
                     | _ -> None
                 positionsOf g |> List.choose (fun k -> if k < args.Length then paramIndex (args[k]) else None)
             | _ -> [])
        | _ -> []
    positionsOf c0

/// The `mut` parameters of the module's callables, by binder id: arrays a caller
/// lent for writing, which a function hands back as the caller's own (formalism 2.7).
let lentParamIds (m: IRModule) : Set<IRId> =
    let funcs = m.Functions |> List.map (fun f -> f.Id, f) |> Map.ofList
    m.Functions
    |> List.collect (fun f ->
        mutParamPositionsOf m.DerivedFuncOrigins funcs resolveCallable f
        |> List.choose (fun k -> f.Params |> List.tryItem k |> Option.map _.VarId))
    |> Set.ofList

// ---- the mut-argument rule's pieces (refuseAliasedMutArgumentsWith below) ----
/// What the mut-argument rule reads, built once per run of the rule.
type private MutArgRule =
    { Origins: Map<IRId, IRId>
      Funcs: Map<IRId, IRCallable>
      Lets: System.Collections.Generic.Dictionary<IRId, IRExpr>
      Deferred: Set<IRId>
      Resolve: IRExpr -> IRCallable option
      StorageOf: int -> IRCallable option -> IRExpr -> Set<IRId> option
      ExprHoldsStorage: IRExpr -> bool
      ParamCands: IRExpr -> IRCallable list option
      ModuleIds: Set<IRId>
      BindingById: Map<IRId, IRBinding>
      ReadsCache: System.Collections.Generic.Dictionary<IRId, Set<IRId> * bool>
      LocalTypes: System.Collections.Generic.Dictionary<IRId, IRType>
      LocalNames: System.Collections.Generic.Dictionary<IRId, string> }

let private maPositionsOf (ma: MutArgRule) (c: IRCallable) : int list = mutParamPositionsOf ma.Origins ma.Funcs ma.Resolve c
// an expression with the expressions its TYPES carry (range bounds,
// extents: G250 / Codex probe C, `reduce(0..touch(g, alias), (+), 0)`),
// which every read and call scan of this rule walks too
let private maRootsWithExtents (e: IRExpr) (extra: IRExpr list) : IRExpr list =
    let es = e :: extra
    es @ (es |> List.collect Optimize.embeddedExtentExprs)
// the module bindings a callable reads by name, through the callables it
// names (calls, kernels, captures) -- transitively
// (reads, untraced): untraced when a body the callee may run APPLIES a
// function value no resolution reaches -- a closure held by a module let
// (`let kf = factory(g)`), an aggregate element (`fns(0)(x)`) -- whose
// reads are unknown, so the call is refused fail closed (wave-8 fable
// review: the closure route of G190 (c))
let private maCalleeReadsT (ma: MutArgRule) (c: IRCallable) : Set<IRId> * bool =
    match ma.ReadsCache.TryGetValue c.Id with
    | true, s -> s
    | _ ->
        let visited = System.Collections.Generic.HashSet<IRId>()
        let acc = System.Collections.Generic.HashSet<IRId>()
        let untracedRead = ref false
        let isFunctionTyped (e: IRExpr) =
            match e with
            // a struct field's type may not be known yet (typeOf answers
            // unit before the field cache is filled): fail closed (Codex
            // review of the fable fix, finding 2)
            | IRFieldAccess _ -> (try (match stripUnits (typeOf e) with FuncElem _ | IRTUnit -> true | _ -> false) with _ -> true)
            | _ -> try (match stripUnits (typeOf e) with FuncElem _ -> true | _ -> false) with _ -> true
        // an ARGUMENT that may be a function value: function-typed, or a
        // struct field of unknown type
        let maybeFunction (e: IRExpr) =
            match e with
            | IRFieldAccess _ -> (try (match stripUnits (typeOf e) with FuncElem _ | IRTUnit -> true | _ -> false) with _ -> true)
            | _ -> (try (match stripUnits (typeOf e) with FuncElem _ -> true | _ -> false) with _ -> false)
        // a callable the body EXECUTES (a call, a map / fold kernel, a
        // callable handed to a call); merely naming one runs nothing
        // (Codex diff review round 2)
        let rec visit (g: IRCallable) =
            if visited.Add g.Id then
                // the body AND the expressions its types carry (a range
                // bound, a parameter's extent: G250 / Codex probe C)
                let roots = maRootsWithExtents g.Body (g.Params |> List.map (fun p -> IRVar (p.VarId, p.Type)))
                for r in Set.union (roots |> List.map collectVarRefsIR |> Set.unionMany) (g.Captures |> List.map _.Id |> Set.ofList) do
                    if ma.ModuleIds.Contains r then acc.Add r |> ignore
                // a captured LOCAL (G240 (4)) is a read of it by name
                for ci in g.Captures do
                    if not (ma.ModuleIds.Contains ci.Id) && not (ma.Funcs.ContainsKey ci.Id) then
                        acc.Add ci.Id |> ignore
                        ma.LocalTypes[ci.Id] <- ci.Type
                        ma.LocalNames[ci.Id] <- ci.Name
                // EVERY callable reference may execute (a call head, a
                // kernel, a sort key, a callable argument: Codex diff
                // review round 3), except the value of a `let` that only
                // BINDS a callable (`let unused = read_a`: round 2)
                let ownParams = g.Params |> List.map _.Name |> Set.ofList
                let ownParamIds = g.Params |> List.map _.VarId |> Set.ofList
                let rec walk (e: IRExpr) =
                    match e with
                    // (binding a function value, resolved or not, runs nothing)
                    | IRLet (_, (IRVar _ as v), b) when (ma.Resolve v).IsSome || maybeFunction v -> walk b
                    // ... nor does binding or STORING one held in an aggregate:
                    // `let f = ks[0]`, `out(0) = f` (an array of closures written,
                    // functions/858, 549) -- its later application is judged where
                    // it is applied
                    | IRLet (_, ((IRTupleProj (a, _, _) | IRFieldAccess (a, _)) as v), b) when maybeFunction v -> walk a; walk b
                    | IRLet (_, (IRIndex (a, idxs, _) as v), b) when maybeFunction v -> walk a; List.iter walk idxs; walk b
                    | IRAssign (t, v) ->
                        (match t with
                         | IRIndex (a, idxs, _) -> walk a; List.iter walk idxs
                         | IRTupleProj (a, _, _) | IRFieldAccess (a, _) -> walk a
                         | _ -> walk t)
                        (match v with
                         | IRVar _ | IRTupleProj _ | IRFieldAccess _ | IRIndex _ when (ma.Resolve v).IsNone && maybeFunction v ->
                             childrenOf v |> List.iter walk
                         | _ -> walk v)
                    | IRVar (vid, _) ->
                        (match ma.Resolve e with
                         | Some h -> visit h
                         | None ->
                             // G240 (3-kernel), round 4 wave 9: a function
                             // value no resolution reaches standing in a
                             // KERNEL slot -- a sort key, a fold kernel, a
                             // mask predicate, any callable position that is
                             // no call head (`sort(y, kf)`, `reduce(y, kf2, s)`)
                             // -- runs too, with unknown reads (fail closed);
                             // this body's own parameters are judged at
                             // its call sites
                             if not (ownParamIds.Contains vid) && maybeFunction e then
                                 untracedRead.Value <- true)
                    // ... and a function value held in an AGGREGATE or a
                    // FIELD in such a slot (`sort(y, ks[0])`, `holder.cb`,
                    // an array of closures `fns(0)`): untraced too (G250 /
                    // Codex probe B)
                    // (a field of unknown type fails closed, as maybeFunction
                    // does: Codex diff review 5f64f352 finding 5)
                    | IRTupleProj _ | IRFieldAccess _ | IRIndex _ when
                            (ma.Resolve e).IsNone
                            && (match e with
                                | IRFieldAccess _ -> maybeFunction e
                                | _ -> (try (match stripUnits (typeOf e) with FuncElem _ -> true | _ -> false) with _ -> false)) ->
                        untracedRead.Value <- true
                        childrenOf e |> List.iter walk
                    | IRApp (f, args, _) ->
                        // a function value no resolution reaches handed ON
                        // to another call (`apply(kf, 1.0)` inside the
                        // callee: the helper invokes it) is untraced too
                        // (Codex review of the fable fix, finding 1)
                        for a in args do
                            match a with
                            | IRParam _ -> ()
                            | IRVar (vid, _) when ownParamIds.Contains vid -> ()
                            | _ when (ma.Resolve a).IsNone && maybeFunction a -> untracedRead.Value <- true
                            | _ -> ()
                        // an applied head that resolves to no callable and
                        // is a FUNCTION value (not an array read, not one
                        // of this body's own parameters -- their actual
                        // arguments are judged at the call site)
                        (match f with
                         | IRParam (nm, _, _) when ownParams.Contains nm -> ()
                         | IRVar (vid, _) when ownParamIds.Contains vid -> ()
                         | IRParam _ -> ()   // an intrinsic / constructor head
                         | _ when (ma.Resolve f).IsNone && isFunctionTyped f -> untracedRead.Value <- true
                         | _ -> ())
                        childrenOf e |> List.iter walk
                    | _ -> childrenOf e |> List.iter walk
                roots |> List.iter walk
        visit c
        let s = (Set.ofSeq acc, untracedRead.Value)
        ma.ReadsCache[c.Id] <- s
        s
let private maCalleeReads (ma: MutArgRule) (c: IRCallable) : Set<IRId> = fst (maCalleeReadsT ma c)
// the binders whose storage a READ of module binding `id` may touch: its
// own storage, and, for a DEFERRED map, everything its evaluation reads
let rec private maReadStorageFrom (ma: MutArgRule) (visited: System.Collections.Generic.HashSet<IRId>) (owner: IRCallable option) (id: IRId) : Set<IRId> option =
    if not (visited.Add id) then Some Set.empty
    else
        // the binders the EVALUATION of a deferred value `v` reads
        // (module binders and the locals it names), transitively
        let viaEvaluationOf (v0: IRExpr) =
            let v = IRSequence (maRootsWithExtents v0 [])
            let refs = collectVarRefsIR v
            iterIRExpr (fun n ->
                match n with
                | IRVar (rid, rty) when not (ma.ModuleIds.Contains rid) && not (ma.Funcs.ContainsKey rid) && not (ma.LocalTypes.ContainsKey rid) ->
                    ma.LocalTypes[rid] <- rty
                | _ -> ()) v
            let viaCallables =
                refs |> Set.toList |> List.collect (fun r ->
                    match Map.tryFind r ma.Funcs with
                    | Some c -> (c.Captures |> List.map _.Id) @ Set.toList (maCalleeReads ma c)
                    | None -> [])
            // a kernel of the map applying an untraceable function
            // value: unknown reads (fail closed)
            let kernelUntraced =
                refs |> Set.exists (fun r ->
                    match Map.tryFind r ma.Funcs with
                    | Some c -> snd (maCalleeReadsT ma c)
                    | None -> false)
            if kernelUntraced then None else
            Set.union refs (Set.ofList viaCallables)
            |> Set.filter (fun d -> ma.ModuleIds.Contains d || ma.LocalTypes.ContainsKey d)
            |> Set.toList
            |> List.fold (fun acc d ->
                match acc, maReadStorageFrom ma visited owner d with
                | Some a, Some s -> Some (Set.union a s)
                | _ -> None) (Some Set.empty)
        let combine own viaEvaluation =
            match own, viaEvaluation with
            | Some a, Some v -> Some (Set.union a v)
            | _ -> None
        match ma.BindingById.TryFind id with
        | Some b ->
            let own = ma.StorageOf 48 None (IRVar (id, b.Type))
            combine own (if ma.Deferred.Contains id then viaEvaluationOf b.Value else Some Set.empty)
        | None ->
            match ma.LocalTypes.TryGetValue id with
            | true, ty ->
                let own = ma.StorageOf 48 owner (IRVar (id, ty))
                let viaEvaluation =
                    if not (ma.Deferred.Contains id) then Some Set.empty
                    else
                        match ma.Lets.TryGetValue id with
                        | true, v -> viaEvaluationOf v
                        | _ -> Some Set.empty
                combine own viaEvaluation
            | _ -> Some (Set.singleton id)
let private maReadStorage (ma: MutArgRule) (owner: IRCallable option) (id: IRId) = maReadStorageFrom ma (System.Collections.Generic.HashSet<IRId>()) owner id
let private maReaderName (ma: MutArgRule) (id: IRId) =
    match ma.BindingById.TryFind id with
    | Some b -> b.Name
    | None ->
        match ma.LocalNames.TryGetValue id with
        | true, n -> n
        | _ -> "<local>"
// every binder counts, a tuple / struct CARRIER too: an inline array
// member of a tuple has no identity but its carrier's (Codex diff review
// round 2), so two components of one tuple are judged one storage (a
// conservative refusal, recorded)
let private maIsStorageId (_: IRId) = true
let private maNameOfBinder (ma: MutArgRule) (id: IRId) =
    match ma.BindingById.TryFind id with
    | Some b -> $"'{b.Name}'"
    // a member identity of a known tuple carrier (storageAt, G240 (2))
    | None when id < 0 -> "one tuple member"
    | None -> "a local array"
// the first binder `a` and `b` share, the one the refusal names
let private maSharedOf (a: Set<IRId>) (b: Set<IRId>) : IRId option =
    a |> Seq.tryFind (fun x -> b.Contains x)
let private maCalleeName (c: IRCallable) =
    let n = if System.String.IsNullOrEmpty c.SourceName then c.Name else c.SourceName
    if n.EndsWith "__grad" then $"'{n}' (ad.grad({n.Substring(0, n.Length - 6)}))"
    elif n.EndsWith "__vjp" then $"'{n}' (ad.vjp({n.Substring(0, n.Length - 5)}))"
    else $"'{n}'"
let private maRefuse (span: Blade.Ast.Span) (msg: string) =
    raise (Blade.Diagnostics.BladeDiagnosticException
            (Blade.Diagnostics.mkError "BL4005" Blade.Diagnostics.PhConstraints span msg))
let private maUntraced (span: Blade.Ast.Span) (c: IRCallable) (i: int) =
    maRefuse span ($"function {maCalleeName c}: the storage of argument {i + 1}, passed to a mut parameter, or of something the callee reads, could not be traced (more than 48 nested view, alias or call steps): it may share storage with what the callee reads (fail closed). Pass a separate array: bind a copy (`let mut c = <it>`) and pass c.")
let private maRemedy = "Pass a separate array: bind a copy (`let mut c = <it>`) and pass c to one of them."
let private maUntracedRead (span: Blade.Ast.Span) (c: IRCallable) (i: int) =
    maRefuse span ($"function {maCalleeName c}: argument {i + 1} is passed to a mut parameter, but the callee applies a function value whose reads could not be traced (a closure held by a binding, an aggregate element, a callback no resolution reaches): it may read the argument's storage mid-call (fail closed). {maRemedy}")
// a site's roots: its value / body, the expressions the types it names
// carry, and its parameters' types
let private maSiteRoots (owner: IRCallable option) (root: IRExpr) =
    maRootsWithExtents root (match owner with Some f -> f.Params |> List.map (fun p -> IRVar (p.VarId, p.Type)) | None -> [])
// G250 (1)-(3), round 4 wave 9 (Codex design review 5f64f352, option (a)):
// a callable with a mut parameter used as a VALUE erases its write
// permission -- a function type has no `mut`, so `apply(bump, xs)` (with
// `function apply(h: (A, A) -> Float64, b: A) = h(b, b)`) wrote the
// immutable xs through h unjudged, and so did a derivative held in a tuple
// or a field or handed to a wrapper. Such a callable may appear only as a
// DIRECT call head (the judged call), as a `let` alias of one, or as the
// resolved kernel of a map application this rule judges (with the same
// callable in that application's canonical object_for loop); anywhere else
// -- a call argument, a tuple / array / struct member, a returned value, a
// composition stage, an object_for outside a judged application -- is BL4005.
let private maIsMutCallable (ma: MutArgRule) (e: IRExpr) =
    match ma.Resolve e with
    | Some c -> not (List.isEmpty (maPositionsOf ma c))
    | None -> false
// a composition value, through let / binding aliases
// WALKER: spine -- a composition value through let/binding aliases; default None = "not a composition", safe because maScanValueUses refuses a mut-stage composition anywhere but bound or applied (scanV)
let rec private maCompositionOf (ma: MutArgRule) (seen: Set<IRId>) (e: IRExpr) : IRExpr option =
    match e with
    | IRComposeObj _ | IRObjectFor _ -> Some e
    | IRVar (id, _) when not (seen.Contains id) ->
        (match ma.Lets.TryGetValue id with
         | true, v -> maCompositionOf ma (seen.Add id) v
         | _ ->
             match ma.BindingById.TryFind id with
             | Some b -> maCompositionOf ma (seen.Add id) b.Value
             | None -> None)
    | _ -> None
// WALKER: spine -- stage kernels of an object_for composition; default [] for an aliased stage, safe because scanComp -> scanV refuses that stage as a value (scanV via maCompositionOf) before maJudgeCalls relies on it
let rec private maStagesOf (e: IRExpr) : IRExpr list =
    match e with
    | IRComposeObj (l, r) -> maStagesOf l @ maStagesOf r
    | IRObjectFor oi -> [ oi.Kernel ]
    | _ -> []
let private maCompositionHasMutStage (ma: MutArgRule) (e: IRExpr) =
    match maCompositionOf ma Set.empty e with
    | Some c -> maStagesOf c |> List.exists (maIsMutCallable ma)
    | None -> false
// the callable a kernel reference runs, for the bound-loop-object identity
// test only: a wrapper whose body's TAIL (after its let prefix) is a call of
// a resolved function on its own parameters, in order, forwards to that
// function; any other callable is its own target. The application's full
// body is still judged by the read analysis.
let private maForwardTarget (ma: MutArgRule) (k: IRExpr) : IRId option =
    match ma.Resolve k with
    | Some c ->
        let rec peel (x: IRExpr) = match x with IRLet (_, _, b) -> peel b | IRCompute y -> peel y | x -> x
        match peel c.Body with
        | IRApp (f, args, _) when args.Length = c.Params.Length
                                  && List.forall2 (fun (a: IRExpr) (p: IRParam) ->
                                         match a with
                                         | IRVar (vid, _) -> vid = p.VarId
                                         | IRParam (nm, _, _) -> nm = p.Name
                                         | _ -> false) args c.Params ->
            (match ma.Resolve f with
             | Some g -> Some g.Id
             | None -> Some c.Id)
        | _ -> Some c.Id
    | None -> None
// The value uses of a callable with a mut parameter at one site (G250 (1)-(3)).
let private maScanValueUses (ma: MutArgRule) (span: Blade.Ast.Span) (owner: IRCallable option) (root: IRExpr) =
    // G240 (1), round 4 wave 10: a value use inside a call's arguments is
    // spanned at that call (its surface span), else at the declaration
    let vspan = ref span
    let mutValue (e: IRExpr) =
        let c = (ma.Resolve e).Value
        maRefuse vspan.Value ($"function {maCalleeName c} has a mut parameter and is used here as a VALUE (an argument, a tuple / array / struct member, a returned value, a composition stage): a function type carries no `mut`, so a call through it would write its argument unjudged (formalism: a mut argument may not share storage with what the callee reads). Call it directly (`{maCalleeName c}(..)` with its arguments), or bind the array it writes with `let mut` and pass a function without a mut parameter.")
    let rec scanV (e: IRExpr) =
        match e with
        | IRApp (f, args, _) ->
            (match f with
             | IRVar _ when (ma.Resolve f).IsSome -> ()
             | _ -> scanV f)
            let saved = vspan.Value
            (match e with
             | IRAppAt (_, _, _, loc) when not (isNull loc) && loc.Span.StartLine > 0 -> vspan.Value <- loc.Span
             | _ -> ())
            args |> List.iter scanV
            vspan.Value <- saved
        | IRLet (_, (IRVar _ as v), b) when maIsMutCallable ma v -> scanV b
        | IRApplyCombinator info ->
            let kc = ma.Resolve info.Kernel
            let kId = kc |> Option.map _.Id
            // the canonical loop's kernel: the judged kernel itself, or the
            // callable an ETA wrapper kernel calls directly
            let etaTarget =
                kc |> Option.bind (fun c ->
                    let rec peel (x: IRExpr) = match x with IRLet (_, _, b) -> peel b | IRCompute y -> peel y | x -> x
                    match peel c.Body with
                    | IRApp (f, _, _) -> ma.Resolve f |> Option.map _.Id
                    | _ -> None)
            for ch in childrenOf e do
                if obj.ReferenceEquals(ch, info.Kernel) && kId.IsSome then ()
                elif obj.ReferenceEquals(ch, info.Loop) then
                    match info.Loop with
                    | IRObjectFor oi when kId.IsSome
                                          && (let lk = ma.Resolve oi.Kernel |> Option.map _.Id
                                              lk = kId || (lk.IsSome && lk = etaTarget)) ->
                        for ch2 in childrenOf info.Loop do
                            if not (obj.ReferenceEquals(ch2, oi.Kernel)) then scanV ch2
                    // a BOUND loop object applied by name (`K <@> xs` with
                    // `let K = object_for(poke)`): the same judged kernel
                    // (the binding and the application each lift their OWN
                    // eta wrapper of poke: compared by their verified
                    // forwarding targets, Codex diff review 5f64f352 round 6)
                    | IRVar _ when kId.IsSome
                                   && (match maCompositionOf ma Set.empty info.Loop with
                                       | Some (IRObjectFor oi) ->
                                           let lk = ma.Resolve oi.Kernel |> Option.map _.Id
                                           lk = kId || (lk.IsSome && lk = etaTarget)
                                           || (let t = maForwardTarget ma oi.Kernel in t.IsSome && t = maForwardTarget ma info.Kernel)
                                       | _ -> false) -> ()
                    | _ -> scanV ch
                else scanV ch
        // a COMPOSITION's stage kernel (`object_for(poke) >>@ ..`): the
        // stages run where the composition is APPLIED, and that
        // application (IRComposeApply) is judged below with its first
        // stage as the callee (index-types/555); the composition itself
        // may be bound and applied, never passed elsewhere
        // a composition is admitted only BOUND (a binding's or a let's
        // whole value) or APPLIED; built inline anywhere else (a tuple
        // member, an argument) with a mut stage it is a value use
        | IRLet (_, (IRComposeObj _ as v), b) -> scanComp v; scanV b
        // a bound bare LOOP OBJECT (`let K = object_for(poke)`) is a one-stage
        // composition: its application judges its kernel (fable review of
        // wave 9, F5)
        | IRLet (_, (IRObjectFor _ as v), b) -> scanComp v; scanV b
        | IRComposeObj _ when maCompositionHasMutStage ma e ->
            maRefuse span "a composition whose stage has a mut parameter is used here as a VALUE (an argument, a tuple member, a returned value): its writes would run where it is applied, unjudged. Bind it (`let K = ..`) and apply it directly (`K <@> arrays`)."
        | IRComposeApply info ->
            (match info.Composition with
             | IRVar _ -> ()
             | c -> scanComp c)
            info.InputArrays |> List.iter scanV
        | IRVar _ when maIsMutCallable ma e -> mutValue e
        | IRVar _ when maCompositionHasMutStage ma e -> maRefuse span "a composition whose stage has a mut parameter is used here as a VALUE (an argument, a tuple member, a returned value): its writes would run where it is applied, unjudged. Apply it directly (`K <@> arrays`)."
        | _ -> childrenOf e |> List.iter scanV
    and scanComp (e: IRExpr) =
        match e with
        | IRComposeObj (l, r) -> scanComp l; scanComp r
        | IRObjectFor oi when maIsMutCallable ma oi.Kernel -> ()
        | e -> scanV e
    // a module binding whose whole value is such a callable is an alias
    // (a MODULE binding only: a function body returning it is a value use,
    // Codex diff review 5f64f352 finding 1); a binding whose whole value
    // is a composition is the bound composition
    match owner, root with
    | None, IRVar _ when maIsMutCallable ma root || maCompositionHasMutStage ma root -> ()
    | None, (IRComposeObj _ | IRObjectFor _) -> scanComp root
    | _ -> maSiteRoots owner root |> List.iter scanV
// The calls and maps at one site that hand an argument to a mut parameter.
let private maJudgeCalls (ma: MutArgRule) (span: Blade.Ast.Span) (owner: IRCallable option) (root: IRExpr) =
    iterIRExpr (fun n ->
        // a call, or a MAP whose kernel has mut parameters: each kernel
        // parameter receives its operand's storage (Codex diff review
        // round 4: `method_for(zip(b, a)) <@> bump` with b = identity(a))
        let call =
            match n with
            | IRApp (f, args, _) -> Some (f, args)
            // (only when the operands line up one to one with the kernel's
            // parameters: a multi-slot range supplies several -- Codex
            // diff review round 5)
            | IRApplyCombinator info ->
                (match ma.Resolve info.Kernel with
                 | Some k when k.Params.Length = info.Arrays.Length -> Some (info.Kernel, info.Arrays)
                 | Some k when not (List.isEmpty (maPositionsOf ma k)) ->
                     // a multi-slot range beside an operand: the kernel's
                     // parameters do not line up with the operands, so a
                     // mut parameter's storage is not traced here (fail
                     // closed; wave-8 fable review)
                     maRefuse span ($"function {maCalleeName k}: a map applies it with a mut parameter, but its operands do not line up one to one with its parameters (a multi-slot range supplies several), so the storage the mut parameter receives could not be traced (fail closed). Iterate the operand itself (`method_for(A) <@> ..`) or pass a separate array.")
                 | _ -> None)
            // an APPLIED composition (G250): its FIRST stage receives the
            // applied arrays (a later stage reads the fresh intermediate)
            | IRComposeApply info ->
                (match maCompositionOf ma Set.empty info.Composition |> Option.map maStagesOf with
                 | Some (k0 :: _) ->
                     (match ma.Resolve k0 with
                      | Some k when k.Params.Length = info.InputArrays.Length -> Some (k0, info.InputArrays)
                      | Some k when not (List.isEmpty (maPositionsOf ma k)) ->
                          maRefuse span ($"function {maCalleeName k}: a composition applies it with a mut parameter, but the applied arrays do not line up one to one with its parameters, so the storage the mut parameter receives could not be traced (fail closed).")
                      | _ -> None)
                 | _ -> None)
            | _ -> None
        match call with
        | Some (f, args) ->
            (match ma.Resolve f with
             | Some c ->
                 // a callable ARGUMENT runs inside the callee: its reads
                 // are the callee's (Codex diff review round 2). G240 (3),
                 // round 4 wave 10: an argument that is a function-valued
                 // PARAMETER of the enclosing callable forwarded on (`function
                 // outer(cb: .., y: mut A) = helper(cb, y)`) runs the callables
                 // its every direct call site passes there (paramCandidatesFrom,
                 // rebinding-aware; None -- a value-used callable, a partial
                 // application, any other function value -- stays untraced)
                 let argCallables (a: IRExpr) : IRCallable list option =
                     match ma.Resolve a with
                     | Some g -> Some [ g ]
                     | None -> ma.ParamCands a
                 let reads =
                     args |> List.fold (fun acc a ->
                         match argCallables a with
                         | Some gs -> gs |> List.fold (fun s g -> Set.union s (maCalleeReads ma g)) acc
                         | None -> acc) (maCalleeReads ma c)
                 // a callee that applies an untraceable function value, or
                 // a function-valued ARGUMENT no resolution reaches (a
                 // closure): its reads are unknown (fail closed)
                 let readsUntraced =
                     snd (maCalleeReadsT ma c)
                     || (args |> List.exists (fun a ->
                            match argCallables a with
                            | Some gs -> gs |> List.exists (fun g -> snd (maCalleeReadsT ma g))
                            | None ->
                                (try (match stripUnits (typeOf a), a with
                                      | FuncElem _, _ -> true
                                      | IRTUnit, IRFieldAccess _ -> true   // a field of unknown type
                                      | _ -> false) with _ -> false)))
                 // G240 (1), round 4 wave 10: a CALL is spanned at the call
                 // itself -- every lowered call carries its surface span
                 // (Lowering's TExprApp arm: IRAppAt .. SrcLoc.Of texpr.Span,
                 // kept by every clone and specialization); a map / applied
                 // composition, and a synthesized call with no location,
                 // keep the enclosing declaration
                 let callSpan =
                     match n with
                     | IRAppAt (_, _, _, loc) when not (isNull loc) && loc.Span.StartLine > 0 -> loc.Span
                     | _ -> span
                 for i in maPositionsOf ma c do
                     if i < args.Length && ma.ExprHoldsStorage (args[i]) then
                         let aspan = callSpan
                         match ma.StorageOf 48 owner (args[i]) with
                         | None -> maUntraced aspan c i
                         | Some si ->
                             let si = si |> Set.filter maIsStorageId
                             if not si.IsEmpty && readsUntraced then maUntracedRead aspan c i
                             if not si.IsEmpty then
                                 args |> List.iteri (fun j other ->
                                     if j <> i && ma.ExprHoldsStorage other then
                                         match ma.StorageOf 48 owner other with
                                         | None -> maUntraced aspan c j
                                         | Some sj ->
                                             match maSharedOf si (sj |> Set.filter maIsStorageId) with
                                             | Some sh ->
                                                 maRefuse aspan ($"function {maCalleeName c}: argument {i + 1} is passed to a mut parameter, but its storage also reaches the callee through argument {j + 1} (both may share the storage of {maNameOfBinder ma sh}) -- the callee's writes through the parameter would be visible through its own reads mid-call. {maRemedy}")
                                             | None -> ())
                                 for r in reads do
                                     match maReadStorage ma owner r with
                                     | None -> maUntraced aspan c i
                                     | Some rs ->
                                         match maSharedOf si (rs |> Set.filter maIsStorageId) with
                                         | Some sh ->
                                             let rn = maReaderName ma r
                                             let how =
                                                 if r = sh then $"'{rn}', which the callee reads by name"
                                                 elif ma.Deferred.Contains r then $"'{rn}', which the callee reads by name -- a deferred map whose evaluation reads the storage of {maNameOfBinder ma sh}"
                                                 else $"'{rn}', which the callee reads by name and which shares the storage of {maNameOfBinder ma sh}"
                                             maRefuse aspan ($"function {maCalleeName c}: argument {i + 1} is passed to a mut parameter, but its storage also reaches the callee through {how} -- the callee's writes through the parameter would be visible through its own reads mid-call. {maRemedy}")
                                         | None -> ()
             | None -> ())
        | _ -> ()) (IRSequence (maSiteRoots owner root))

let private refuseAliasedMutArgumentsWith
        (origins: Map<IRId, IRId>)
        (allBindings: IRBinding list) (_allFuncs: IRCallable list) (funcs: Map<IRId, IRCallable>)
        (lets: System.Collections.Generic.Dictionary<IRId, IRExpr>) (deferred: Set<IRId>)
        (resolve: IRExpr -> IRCallable option)
        (storageOf: int -> IRCallable option -> IRExpr -> Set<IRId> option)
        (exprHoldsStorage: IRExpr -> bool)
        (paramCands: IRExpr -> IRCallable list option)
        (sites: (Blade.Ast.Span * IRCallable option * IRExpr) list) : unit =
    let moduleIds = allBindings |> List.map _.Id |> Set.ofList
    let bindingById = allBindings |> List.map (fun b -> (b.Id, b)) |> Map.ofList
    // the module bindings a callable reads by name, through the callables it
    // names (calls, kernels, captures) -- transitively
    // (reads, untraced): untraced when a body the callee may run APPLIES a
    // function value no resolution reaches -- a closure held by a module let
    // (`let kf = factory(g)`), an aggregate element (`fns(0)(x)`) -- whose
    // reads are unknown, so the call is refused fail closed (wave-8 fable
    // review: the closure route of G190 (c))
    let readsCache = System.Collections.Generic.Dictionary<IRId, Set<IRId> * bool>()
    // G240 (4), round 4 wave 9: a LOCAL binder a callable the callee runs
    // captures (a view `let row = m(0)` or a deferred map `let d = ..` of a
    // top-level block, captured by a callback lambda) is a by-name read too:
    // its storage is followed like a module binding's (its type from the
    // capture record or the reference)
    let localTypes = System.Collections.Generic.Dictionary<IRId, IRType>()
    let localNames = System.Collections.Generic.Dictionary<IRId, string>()
    let ma : MutArgRule =
        { Origins = origins; Funcs = funcs; Lets = lets; Deferred = deferred; Resolve = resolve
          StorageOf = storageOf; ExprHoldsStorage = exprHoldsStorage; ParamCands = paramCands
          ModuleIds = moduleIds; BindingById = bindingById; ReadsCache = readsCache
          LocalTypes = localTypes; LocalNames = localNames }
    for (span, owner, root) in sites do maScanValueUses ma span owner root
    for (span, owner, root) in sites do maJudgeCalls ma span owner root

// ---------------------------------------------------------------------------
// THE WRITE RULES' PIECES (refuseDeferredWritesAndUnorderedIfs below runs
// them): the deferred-write and captured-let judgments, the mut-argument
// rule, and the rule on `if` values over computed arrays.
// ---------------------------------------------------------------------------

let private writeRulesIsArrayTy (t: IRType) = match stripUnits t with ArrayElem _ -> true | _ -> false
let private writeRulesIsDeferredForm (e: IRExpr) =
    match e with
    | IRApplyCombinator _ | IRComposeApply _ | IRParallel _ | IRFusion _ | IRFunctorMap _
    | IRChoice _ | IRFallback _ | IRComposeObj _ | IRComposeMeth _ | IRBind _ | IRZip _ -> true
    | _ -> false
// A usable name for a refusal: a module binding's own name, else the
// shape of the local binder (its IR let carries no surface name).
let private describeDeferredBinder (bindingById: Map<IRId, IRBinding>) (id: IRId) =
    match bindingById.TryFind id with
    | Some b -> ($"`{b.Name}`", $"bind `{b.Name} |> compute`")
    | None -> ("a deferred map bound by a `let` inside a block or a function body",
               "add `|> compute` at that `let` (`let m = <map> |> compute`)")

// ---- the setup of the write rules ------------------------------------------
let private writeRulesTypeIsArray (e: IRExpr) = try writeRulesIsArrayTy (typeOf e) with _ -> false
// Does an arm compute an array where it stands (computeDeferredArms makes it a call)?
// WALKER: spine -- a block arm's lets and result; default writeRulesIsDeferredForm = "a map or a choice", and any other form is left as written: the lanes render it, or refuse it
let rec private armComputesArray (e: IRExpr) : bool =
    match e with
    // (a `<$>` stage: typeOf answers its cell)
    | _ when (IRLift.arrayStageInPlace e).IsSome -> true
    | IRLet (_, v, b) -> armComputesArray b || armComputesArray v
    | IRCompute _ | IRGuard _ | IRSequence _
    | IRMask _ | IRFiltered _ | IRSort _ | IRUnique _ | IRIntersect _ | IRUnion _ | IRTranspose _ | IRDecompact _ | IRStack _ | IRJoin _
    | IRArrayNegate _ | IRArrayConjugate _ | IRGram _ | IRGramApply _ | IRMatmul _ | IRSolve _ | IRLuSolve _ -> writeRulesTypeIsArray e
    // (a call returns an array it owns; one handed an array computed here has that one to place, G666)
    | IRAppAt (_, args, _, _) -> writeRulesTypeIsArray e && args |> List.exists armComputesArray
    | e -> writeRulesIsDeferredForm e && writeRulesTypeIsArray e
// Is an `if`, a `match` or an arm of one an array? (An arm that is a stage hides it from typeOf.)
// WALKER: spine -- the arms of a choice; default = the value's own type
let rec private armIsArray (e: IRExpr) : bool =
    match e with
    | IRIf (_, t, f) -> armIsArray t || armIsArray f
    | IRMatch (_, cases) -> cases |> List.exists (fun c -> armIsArray c.Body)
    | e -> writeRulesTypeIsArray e || (IRLift.arrayStageInPlace e).IsSome
// `f(x) |> compute` as what a function returns is `f(x)`: a call has made its array when it
// is done, and every lane writes the bare call. The proofs of who owns a returned array read
// a call, not a forced one, so the caller freed nothing: one array a call (gap G1310). Last
// of the passes: no inliner sees the bare call.
// A forced row of an array the body made (`w(49) |> compute`) is the same: the bare row
// leaves as a copy and its array is freed, where the forced one left as a row of the whole.
let private returnBareCalls (f: IRCallable) : IRCallable =
    let lets = System.Collections.Generic.Dictionary<IRId, IRExpr>()
    iterIRExpr (function IRLet (id, v, _) -> lets[id] <- v | _ -> ()) f.Body
    let madeHere (id: IRId) =
        match lets.TryGetValue id with
        | true, v -> not (writeRulesIsDeferredForm (snd (IRLift.peelLetChain v))) && writeRulesTypeIsArray v
        | _ -> false
    // WALKER: spine -- lets, arms and members down to what a body returns; default = "no forced call here", left as written
    let rec tail (e: IRExpr) : IRExpr =
        StackGuard.check "returned value" Blade.Ast.noSpan
        match e with
        | IRCompute inner ->
            (match tail inner with
             | IRAppAt _ as call when writeRulesTypeIsArray call -> call
             | _ -> e)
        | IRLet (id, v, body) -> IRLet (id, v, tail body)
        | IRIf (c, a, b) -> IRIf (c, tail a, tail b)
        | IRMatch (subject, cases) -> IRMatch (subject, cases |> List.map (fun c -> { c with Body = tail c.Body }))
        | IRTuple es -> IRTuple (es |> List.map tail)
        | IRStructLit (name, fields) -> IRStructLit (name, fields |> List.map (fun (field, v) -> (field, tail v)))
        | e -> e
    // WALKER: spine -- the lets ahead of the result; default = "no forced row here", left as written
    let rec row (e: IRExpr) : IRExpr =
        match e with
        | IRLet (id, v, body) -> IRLet (id, v, row body)
        | IRCompute (IRCompute _ as inner) -> (match row inner with IRIndex _ as bare -> bare | _ -> e)
        | IRCompute (IRIndex (IRVar (id, _), _, _) as bare) when madeHere id && writeRulesTypeIsArray bare -> bare
        | e -> e
    { f with Body = row (tail f.Body) }
// ---- the deferred binders -------------------------------------------------
// The module bindings computeDeferredIds classifies (the classification
// every lane's print pass reads), plus every let in a block or callable
// body that is a deferred form, a deferred tuple, or a NON-copy alias of
// one (a block / body alias in MutableArrayLets is an assignable copy).
// Callable bodies' bare maps are stored by S2 (forceBareCombinatorLets),
// so they arrive here as computes and are not deferred.
let private writeRulesDeferredBinders (allBindings: IRBinding list) (allFuncs: IRCallable list) (mutableLets: Set<IRId>) : Set<IRId> =
    let localLets = ResizeArray<IRId * IRExpr>()
    let collect (e: IRExpr) =
        iterIRExpr (fun n -> match n with IRLet (id, v, _) -> localLets.Add((id, v)) | _ -> ()) e
    for b in allBindings do collect b.Value
    for f in allFuncs do collect f.Body
    let mutable acc = IRLift.computeDeferredIds allBindings
    let mutable changed = true
    while changed do
        changed <- false
        for (id, v) in localLets do
            if not (acc.Contains id) then
                let isDef (e: IRExpr) =
                    match e with
                    | IRApplyCombinator _ | IRComposeApply _ | IRParallel _ | IRFusion _ | IRFunctorMap _ -> true
                    | IRVar (s, _) -> acc.Contains s
                    | _ -> false
                // a block-valued initializer is judged by its let chain's
                // RESULT (computeDeferredIds' and the C++ emitter's reading)
                // WALKER: spine -- a block initializer's let-chain result; default v = "the value itself", the classification computeDeferredIds and the C++ emitter use for a let's value
                let rec norm (v: IRExpr) =
                    match v with
                    | IRLet _ -> norm (snd (IRLift.peelLetChain v))
                    | v -> v
                // (tuples only: a block whose result is a bare alias keeps
                // its own reading, a local copy)
                let d =
                    match v, norm v with
                    | IRVar (src, _), _ -> acc.Contains src && not (mutableLets.Contains id)
                    | _, IRTuple es -> not es.IsEmpty && es |> List.forall isDef
                    // a choice of two numbers is a number, evaluated at the let (gap G1074)
                    | IRChoice _, _ when IRLift.isScalarChoice v -> false
                    | v, _ -> writeRulesIsDeferredForm v
                if d then
                    acc <- acc.Add id
                    changed <- true
    acc
// A refusal's span for a callable: its declaration, else the declaration of
// the first binding, then the first other callable, that names it.
//
// Built ONCE per run of the write rules over that run's `users` and
// `allFuncs` (an index, not a scan per callable: the scan was quadratic in the
// callables without a declaration of their own -- lambdas, lifted and cloned
// callables -- about 0.6 s of 09_qg's check, the same on master; not this
// round's). It answers exactly what the scan answered, for ANY callable:
//   * the first binding, in `users` order, whose references contain the id;
//   * else the first callable, in `allFuncs` order, whose body references the
//     id and whose own id is a different one (the scan's `g.Id <> f.Id`);
//   * an id neither index holds is one no binding and no other callable names,
//     where the scan, too, found nothing and answered the (empty) declaration.
// The callable index walks every body once, and only when some callable
// without a declaration is not named by a binding (lazily).
let private writeRulesFuncSpanIndex (users: (IRBinding * Set<IRId>) list) (allFuncs: IRCallable list) : IRCallable -> Blade.Ast.Span =
    let firstUser = System.Collections.Generic.Dictionary<IRId, IRBinding>()
    for (b, refs) in users do
        for id in refs do
            if not (firstUser.ContainsKey id) then firstUser[id] <- b
    let firstNamer =
        lazy (
            let d = System.Collections.Generic.Dictionary<IRId, IRCallable>()
            for g in allFuncs do
                for id in collectVarRefsIR g.Body do
                    if id <> g.Id && not (d.ContainsKey id) then d[id] <- g
            d)
    fun (f: IRCallable) ->
        let s = IR.declSpanOf f.Name
        if s <> Blade.Ast.noSpan then s
        else
            match firstUser.TryGetValue f.Id with
            | true, b -> IR.declSpanOf b.Name
            | _ ->
                match firstNamer.Value.TryGetValue f.Id with
                | true, g -> IR.declSpanOf g.Name
                | _ -> s
// (R12: the expressions types carry are walked too. A store INTO a struct
// field, `b.r = d(0)`, is NOT recorded as a value `b` may hold: tracking
// what a field holds apart from the struct that holds it is the staged
// carrier-provenance class -- see formalism 2.7's "not covered")
let private writeRulesInstalledName (target: IRExpr) =
    match target with
    | IRVar (id, _) -> Some id
    | _ -> None
// Every rebinding of a name (`row = m(1)`) is another value it may hold.
let private writeRulesNoteRebinds (withExtents: IRExpr -> IRExpr list) (rebinds: System.Collections.Generic.Dictionary<IRId, ResizeArray<IRExpr>>) (e: IRExpr) =
    for r in withExtents e do
        iterIRExpr (fun n ->
            match n with
            | IRAssign (target, rhs) ->
                (match writeRulesInstalledName target with
                 | Some id ->
                     (match rebinds.TryGetValue id with
                      | true, l -> l.Add rhs
                      | _ -> rebinds[id] <- ResizeArray [ rhs ])
                 | None -> ())
            | _ -> ()) r
// Every match pattern variable, with the scrutinee and the projection
// path its pattern binds it at (a tuple component's index; any other
// pattern form -- a cons, a variant payload, a struct field -- the whole
// scrutinee, conservatively).
let private writeRulesNotePatBinds (patBinds: System.Collections.Generic.Dictionary<IRId, IRExpr * (int * bool) list>) (e: IRExpr) =
    iterIRExpr (fun n ->
        match n with
        | IRMatch (scrut, cases) ->
            let rec bind (pat: IRPattern) (path: (int * bool) list) =
                match pat with
                | IRPatVar id -> patBinds[id] <- (scrut, path)
                | IRPatTuple ps -> ps |> List.iteri (fun k p -> bind p (path @ [ (k, false) ]))
                | IRPatCons (h, tl) -> bind h []; bind tl []
                | IRPatVariant (_, _, Some p, _) -> bind p []
                | IRPatStruct (_, fs) -> fs |> List.iter (fun (_, p) -> bind p [])
                | _ -> ()
            for c in cases do bind c.Pattern []
        | _ -> ()) e
// The callables the program uses as VALUES (named anywhere but as the head
// of a direct call: an argument, a let, a kernel, a returned closure): the
// only ones a call through a FUNCTION VALUE (a callback parameter, a
// function-typed name) can reach. Read by the capture judgment only.
let private writeRulesValueUsedCallables (withExtents: IRExpr -> IRExpr list) (funcs: Map<IRId, IRCallable>) (allBindings: IRBinding list) (allFuncs: IRCallable list) (sidePayloads: (IRBinding * IRExpr) list) : IRCallable list =
    let all = System.Collections.Generic.Dictionary<IRId, int>()
    let heads = System.Collections.Generic.Dictionary<IRId, int>()
    let bump (d: System.Collections.Generic.Dictionary<IRId, int>) id =
        d[id] <- (match d.TryGetValue id with | true, n -> n + 1 | _ -> 1)
    // (the expressions types carry too: a callable handed on inside a range
    // bound is a value use -- R12's per-site candidates rely on this set)
    let scan (e: IRExpr) =
        for r in withExtents e do
            iterIRExpr (fun n ->
                match n with
                | IRVar (id, _) when Map.containsKey id funcs -> bump all id
                | CallOfNamed (id, _, _, _) when Map.containsKey id funcs -> bump heads id
                | _ -> ()) r
    for b in allBindings do scan b.Value
    for f in allFuncs do scan f.Body
    for (_, e) in sidePayloads do scan e
    allFuncs |> List.filter (fun c ->
        let n = match all.TryGetValue c.Id with | true, n -> n | _ -> 0
        let h = match heads.TryGetValue c.Id with | true, n -> n | _ -> 0
        n > h)
// Every DIRECT call of a callable, with the site's owner (to read an
// IRParam argument): `callable id -> (owner, args)` list.
let private writeRulesNoteCalls (withExtents: IRExpr -> IRExpr list) (funcs: Map<IRId, IRCallable>) (directCalls: System.Collections.Generic.Dictionary<IRId, ResizeArray<IRCallable option * IRExpr list>>) (owner: IRCallable option) (e: IRExpr) =
    for r in withExtents e do
        iterIRExpr (fun n ->
            match n with
            | CallOfNamed (id, _, args, _) when Map.containsKey id funcs ->
                (match directCalls.TryGetValue id with
                 | true, l -> l.Add((owner, args))
                 | _ -> directCalls[id] <- ResizeArray [ (owner, args) ])
            | _ -> ()) r

// ---- the storage walk ------------------------------------------------------
/// The tables and modes the storage walk reads, built once per run of the
/// write rules (refuseDeferredWritesAndUnorderedIfs).
type internal StorageWalk =
    { Lets: System.Collections.Generic.Dictionary<IRId, IRExpr>
      MutableLets: Set<IRId>
      BindingById: Map<IRId, IRBinding>
      Deferred: Set<IRId>
      Rebinds: System.Collections.Generic.Dictionary<IRId, ResizeArray<IRExpr>>
      PatBinds: System.Collections.Generic.Dictionary<IRId, IRExpr * (int * bool) list>
      Resolve: IRExpr -> IRCallable option
      ValueUsedCallables: IRCallable list
      ValueUsedIds: Set<IRId>
      ParamOwners: System.Collections.Generic.Dictionary<IRId, IRCallable * int>
      DirectCalls: System.Collections.Generic.Dictionary<IRId, ResizeArray<IRCallable option * IRExpr list>>
      /// writeRulesExprHoldsStorageF over Lets with fuel 16
      HoldsStorage: IRExpr -> bool
      /// CAPTURE MODE: see swIsProvedCopy
      CaptureMode: bool ref
      /// STRICT MODE: see swStorageAt
      StrictMode: bool ref
      ReturnSummaries: System.Collections.Generic.Dictionary<bool * bool * IRId, (Set<int> * Set<IRId>) option>
      MemberIds: System.Collections.Generic.Dictionary<IRId * int, IRId>
      MemberCarrier: System.Collections.Generic.Dictionary<IRId, IRId> }

// The parameter a call head names, when it is one: an IRParam of the
// owner by name, or a parameter binder by id (the owner's, or one an
// enclosing callable's lambda captured).
let private swParamOfHead (w: StorageWalk) (owner: IRCallable option) (f: IRExpr) : (IRCallable * int) option =
    match f with
    | IRParam (nm, _, _) ->
        owner |> Option.bind (fun c ->
            c.Params |> List.tryFindIndex (fun p -> p.Name = nm) |> Option.map (fun i -> (c, i)))
    | IRVar (vid, _) ->
        (match w.ParamOwners.TryGetValue vid with
         | true, ci -> Some ci
         | _ -> None)
    | _ -> None
// THE CALLABLES A FUNCTION-VALUED PARAMETER MAY HOLD (deep review R12,
// defect 2): the arguments its callable receives at that position at
// every direct call -- a resolved callable, or, when the argument is
// itself a parameter of the caller, that parameter's candidates in turn.
// None (unknown: the caller falls back to every value-used callable) when
// the callable is itself used as a value (its calls are not all visible),
// a call supplies too few arguments (a partial application), or an
// argument is any other function value (a closure binder, an aggregate
// element, a call result).
let rec private swParamCandidatesFrom (w: StorageWalk) (seen: Set<IRId * int>) (c: IRCallable) (k: int) : IRCallable list option =
    if seen.Contains (c.Id, k) then Some []
    elif w.ValueUsedIds.Contains c.Id then None
    else
        let seen = seen.Add (c.Id, k)
        let sites = match w.DirectCalls.TryGetValue c.Id with | true, l -> List.ofSeq l | _ -> []
        sites |> List.fold (fun acc (siteOwner, args) ->
            match acc with
            | None -> None
            | Some cs ->
                if k >= args.Length then None
                else
                    let a = args[k]
                    // a name whose alias chain passes a REBOUND binder
                    // (`let h = fresh; h = ident; f(h)`) may hold any value
                    // it was assigned: unknown (Codex review of R12)
                    // WALKER: spine -- whether a name's alias chain passes a rebound binder; default false for a non-name, safe because w.Resolve follows only the same IRVar chain and swParamOfHead otherwise answers None (unknown)
                    let rec rebound (seen: Set<IRId>) (x: IRExpr) =
                        match x with
                        | IRVar (id, _) when not (seen.Contains id) ->
                            w.Rebinds.ContainsKey id
                            || (match w.Lets.TryGetValue id with
                                | true, v -> rebound (seen.Add id) v
                                | _ -> false)
                        | _ -> false
                    match w.Resolve a with
                    | _ when rebound Set.empty a -> None
                    | Some g -> Some (g :: cs)
                    | None ->
                        match swParamOfHead w siteOwner a with
                        | Some (c2, k2) ->
                            swParamCandidatesFrom w seen c2 k2 |> Option.map (fun more -> more @ cs)
                        | None -> None) (Some [])
// The callables a call through the function-valued head `f` may run: its
// per-site candidates when `f` is a parameter, else every value-used
// callable of the call's arity (the reading before R12).
// (`arity` None: no arity filter, the write fixpoint's reading)
let private swFnValueCandidates (w: StorageWalk) (owner: IRCallable option) (f: IRExpr) (arity: int option) : IRCallable list =
    let fits (c: IRCallable) = match arity with Some n -> c.Params.Length = n | None -> true
    let fallback () = w.ValueUsedCallables |> List.filter fits
    match swParamOfHead w owner f with
    | Some (c, k) ->
        (match swParamCandidatesFrom w Set.empty c k with
         | Some cs -> cs |> List.distinctBy _.Id |> List.filter fits
         | None -> fallback ())
    | None -> fallback ()
// `let a = Z` that every lane deep-copies: an ASSIGNABLE let (a block /
// body MutableArrayLets member, or a non-static module binding) of a
// plain dense, ragged or dependent-index array.
// CAPTURE MODE (deep review D9, the rule on who may write a captured
// plain `let`; set only by `storageOfCapture` below): a rename of a
// COMPACT array (SymIdx / AntisymIdx / Hermitian over plain slots) is a
// copy too -- every lane copies it with its storage class (C++
// genVarAliasBinding's materializeArrayCopyForm, the LLVM lane's
// `copyArr` of any pool rename, the interpreter's deep copy; corpus
// loops/517 `rs`). The deferred-write and mut-argument judgments keep the
// dense-only reading.
let private swIsProvedCopy (w: StorageWalk) (id: IRId) (v: IRExpr) =
    match v with
    | IRVar (_, ty) ->
        let assignable =
            w.MutableLets.Contains id
            || (match w.BindingById.TryFind id with Some b -> b.IsMutable | None -> false)
        assignable
        && (match stripUnits ty with
            | ArrayElem at ->
                at.IndexTypes |> List.forall (fun ix ->
                    ix.IxKind = IxKPlain
                    && (ix.Symmetry = SymNone || (w.CaptureMode.Value && ix.Dependencies.IsEmpty)))
                // a ragged or dependent-index array's rows are copied too
                // (design-finding note 2), its length tables shared
                || isPlainOrRaggedCopyIndexList at.IndexTypes
                // a filtered array's cells are copied too, its key table shared (G507)
                || (match at.IndexTypes with
                    | head :: tail -> head.IxKind = IxKCompound && tail |> List.forall (fun ix -> ix.IxKind = IxKPlain && ix.Symmetry = SymNone)
                    | [] -> false)
            | _ -> false)
    | _ -> false
// The binders an array expression's storage may belong to (None: the
// budget ran out -- the caller refuses). Followed: names (their
// initializer unless it is a proved copy or fresh storage, and every
// rebinding), views (index, curry, slice, field, tuple projection), both
// arms of an `if`, a let chain's value, and the array arguments of a call
// (a callee may return one of them). Anything else is fresh storage.
//
// AGGREGATE CARRIERS (gap G60(a)): a tuple, a struct or a computation
// value may HOLD views (`let pair = (m(0), m(1))`), so a name of such a
// type is followed exactly as an array name is -- its initializer and
// every rebinding, by binder identity -- and a projection follows the
// carrier along its PATH: `pair[0]` reaches the first member of the
// tuple literal that initialized `pair` (through nested tuples, `if`
// values, let chains and aliases of it), never its siblings. A path that
// meets a form it cannot see into (a call's result, a struct) falls back
// to the whole carrier: over-approximate, never under. A tuple wrapper is
// NOT a copy: only a proved copy or fresh storage ends the walk.
let rec private writeRulesHoldsStorage (t: IRType) =
    match t with
    | Tagged inner -> writeRulesHoldsStorage inner
    | IRTTuple ts -> ts |> List.exists writeRulesHoldsStorage
    | IRTNamed _ | IRTComputation _ -> true
    | t -> writeRulesIsArrayTy t
// A VIEW form IR.typeOf leaves untyped (IRTUnit: a curry, a slice, a pack
// projection, ...) holds its base's storage: judged structurally, so a
// carrier holding one (`(g(0), [5.0, 6.0])` projected by a run-time index)
// keeps it (D9 Codex round 3; an untyped view used to read as "no storage").
// A NAME whose IR type is untyped for the same reason (`let v = t[k]`, a
// run-time pack index) holds what its initializer holds.
let rec private writeRulesExprHoldsStorageF (lets: System.Collections.Generic.Dictionary<IRId, IRExpr>) (fuel: int) (e: IRExpr) =
    match e with
    | IRCurry (a, _, _) | IRShift (a, _, _, _)
    | IRReverse (a, _) | IRDiag a | IRPolyIndex (a, _) | IRPolyTail (a, _) | IRTupleDecons a ->
        writeRulesExprHoldsStorageF lets fuel a
    | IRTupleCons (h, tl) -> writeRulesExprHoldsStorageF lets fuel h || writeRulesExprHoldsStorageF lets fuel tl
    | IRVar (id, _) ->
        (try writeRulesHoldsStorage (typeOf e) with _ -> false)
        || (fuel > 0
            && (match lets.TryGetValue id with
                | true, v -> writeRulesExprHoldsStorageF lets (fuel - 1) v
                | _ -> false))
    | _ -> try writeRulesHoldsStorage (typeOf e) with _ -> false
// G240 / G250, round 4 wave 9: the STRICT MODE of the mut-argument judgment
// (only there: the write fixpoint keeps its reading). In strict mode the
// walk follows the storage-holding ELEMENTS of an array literal (a fresh
// container does not stop propagation through what it holds, G250 (4)), and
// a storage-holding call result whose head does not resolve, or whose
// callee's return summary is unknown, is UNKNOWN (None) instead of the
// callee's arguments (a callback returning an existing array: G250 /
// Codex probe E). Return summaries are cached per mode.
// G240 (2), round 4 wave 10 (STRICT MODE only): MEMBER IDENTITIES of a
// KNOWN carrier. A binder initialized by a tuple LITERAL and never rebound
// (let pair = (g, h)) holds its members at distinct identities: pair[k]
// is the member (carrier, k) plus what the literal's k-th member holds, and
// the whole carrier is the carrier plus every member identity -- so two
// DIFFERENT members passed as a read argument and a mut argument are two
// storages (each still reaches its own named array), while the same member
// twice, or a member beside its whole carrier, still share. An OPAQUE
// carrier (a tuple parameter, a call result, a rebound binder) keeps the
// one carrier identity: distinct paths there are no proof (Codex probe A,
// wave 9). The synthetic identities are negative ids no binder has.
let private swMemberIdOf (w: StorageWalk) (carrier: IRId) (k: int) : IRId =
    match w.MemberIds.TryGetValue ((carrier, k)) with
    | true, m -> m
    | _ ->
        let m = -(1000000 + w.MemberIds.Count)
        w.MemberIds[(carrier, k)] <- m
        w.MemberCarrier[m] <- carrier
        m
let private swKnownCarrierMembers (w: StorageWalk) (id: IRId) : IRExpr list option =
    if w.Rebinds.ContainsKey id then None
    else
        match w.Lets.TryGetValue id with
        | true, v ->
            (match snd (IRLift.peelLetChain v) with
             | IRTuple es when not es.IsEmpty -> Some es
             | _ -> None)
        | _ -> None
// Whether `e`, along `path`, is a value still WAITING to be computed: a map, a
// deferred name, or the waiting MEMBER a projection of a tuple names (`t[0]`
// of `let t = (method_for(b) <@> f, b)`), through aliases and both arms of an
// `if`. `|> compute` of one stores fresh cells.
// WALKER: whitelist -- names, projections, tuple literals, `if`s and the deferred forms; default false = "not proved waiting", safe because the storage walk then follows the operand
let rec private swIsWaiting (w: StorageWalk) (fuel: int) (path: (int * bool) list) (e: IRExpr) : bool =
    fuel > 0
    && match e with
       | IRTupleProj (a, k, isFlat) -> swIsWaiting w (fuel - 1) ((k, isFlat) :: path) a
       | IRTuple es ->
           (match path with
            | (k, false) :: rest when k >= 0 && k < es.Length -> swIsWaiting w (fuel - 1) rest (es[k])
            // a flat leaf index, over members that are no tuples themselves
            | (k, true) :: rest when k >= 0 && k < es.Length
                                    && es |> List.forall (fun m -> match (try typeOf m with _ -> IRTUnit) with IRTTuple _ -> false | _ -> true) ->
                swIsWaiting w (fuel - 1) rest (es[k])
            | _ -> not es.IsEmpty && es |> List.forall (swIsWaiting w (fuel - 1) []))
       | IRVar (id, _) when path.IsEmpty && w.Deferred.Contains id -> true
       | IRVar (id, _) when not (w.Rebinds.ContainsKey id) ->
           (match w.Lets.TryGetValue id with
            | true, v -> swIsWaiting w (fuel - 1) path v
            | _ -> false)
       | IRLet _ -> swIsWaiting w (fuel - 1) path (snd (IRLift.peelLetChain e))
       | IRIf (_, a, b) -> swIsWaiting w (fuel - 1) path a && swIsWaiting w (fuel - 1) path b
       | _ -> path.IsEmpty && writeRulesIsDeferredForm e
let rec private swStorageAt (w: StorageWalk) (seen: System.Collections.Generic.HashSet<IRId * (int * bool) list>) (fuel: int) (owner: IRCallable option) (path: (int * bool) list) (e: IRExpr) : Set<IRId> option =
    if fuel <= 0 then None
    else
        let allAt (p: (int * bool) list) (xs: IRExpr list) =
            xs |> List.fold (fun acc x ->
                match acc, swStorageAt w seen (fuel - 1) owner p x with
                | Some a, Some b -> Some (Set.union a b)
                | _ -> None) (Some Set.empty)
        let all = allAt []
        match e with
        // a binder already being followed along this path adds nothing new
        // (the walk is a union): a cyclic rebinding ends here, not at fuel
        | IRVar (id, _) when w.StrictMode.Value
                             && (swKnownCarrierMembers w id).IsSome
                             && seen.Add((id, path)) ->
            let es = (swKnownCarrierMembers w id).Value
            let memberAt (k: int) (rest: (int * bool) list) =
                swStorageAt w seen (fuel - 1) owner rest (es[k]) |> Option.map (Set.add (swMemberIdOf w id k))
            (match path with
             | (k, false) :: rest when k >= 0 && k < es.Length -> memberAt k rest
             // the whole carrier, or a FLAT leaf path (a destructuring
             // let (a, b, tag) = pair names leaves of nested members):
             // the carrier and EVERY member identity, so it overlaps any
             // structural path into the same carrier (Codex 03cfa2dd,
             // finding 2)
             | _ ->
                 es |> List.indexed |> List.fold (fun acc (k, _) ->
                     match acc, memberAt k [] with
                     | Some a, Some b -> Some (Set.union a b)
                     | _ -> None) (Some (Set.singleton id)))            | IRVar (id, _) when (w.HoldsStorage e || w.Deferred.Contains id) && not (seen.Add((id, path))) -> Some (Set.singleton id)
        | IRVar (id, _) when w.HoldsStorage e || w.Deferred.Contains id ->
            let viaInit = swInitStorageAt w seen fuel owner path id
            let viaRebinds =
                match w.Rebinds.TryGetValue id with
                | true, rs ->
                    allAt path (List.ofSeq rs)
                | _ -> Some Set.empty
            (match viaInit, viaRebinds with
             | Some a, Some b -> Some (Set.add id (Set.union a b))
             | _ -> None)
        | IRVar _ -> Some Set.empty
        | IRParam (nm, _, _) ->
            (match owner |> Option.bind (fun c -> c.Params |> List.tryFind (fun p -> p.Name = nm)) with
             | Some p -> Some (Set.singleton p.VarId)
             | None -> Some Set.empty)
        | IRTupleProj (a, k, isFlat) -> swStorageAt w seen (fuel - 1) owner ((k, isFlat) :: path) a
        | IRTuple es ->
            (match path with
             | (k, false) :: rest when k >= 0 && k < es.Length -> swStorageAt w seen (fuel - 1) owner rest (es[k])
             // a FLAT leaf index selects precisely only over leaves that
             // are not themselves tuples; otherwise every member
             | (k, true) :: rest when k >= 0 && k < es.Length
                                     && es |> List.forall (fun m -> match (try typeOf m with _ -> IRTUnit) with IRTTuple _ -> false | _ -> true) ->
                 swStorageAt w seen (fuel - 1) owner rest (es[k])
             // the whole carrier: every member that can hold storage (a
             // scalar member -- `m(0, 1)` -- is a value read, no view)
             | _ -> all (es |> List.filter w.HoldsStorage))
        | IRStructLit (_, fields) -> all (fields |> List.map snd |> List.filter w.HoldsStorage)
        | IRIndex (a, _, _) | IRCurry (a, _, _) | IRFieldAccess (a, _) ->
            swStorageAt w seen (fuel - 1) owner [] a
        | IRIf (_, t, f) -> allAt path [ t; f ]
        | IRLet _ -> swStorageAt w seen (fuel - 1) owner path (snd (IRLift.peelLetChain e))
        // a call returns (a view of) a storage-carrying argument, and an
        // APPLIED storage-carrying value (`row(1)` over a computation-typed
        // `row`) is a read of it
        //
        // A RESOLVED callee is read through its RETURN SUMMARY (G190 (c),
        // Codex design review of C4): exactly the arguments whose
        // parameters the return value may share, plus every binder its
        // body's return names beyond its parameters (a module array it
        // returns -- `function get() -> A = a` --, a capture). A callee
        // whose summary is unknown (in progress through recursion, or
        // untraced) keeps the conservative reading: every argument.
        | IRAppAt (f, args, _, _) ->
            let conservative () = all ((if w.HoldsStorage f then [ f ] else []) @ (args |> List.filter w.HoldsStorage))
            // STRICT MODE (G250 / Codex probe E): a storage-holding result of
            // a call through a FUNCTION VALUE (a closure binder, a callback
            // parameter, an aggregate element) may be any array its closure
            // reaches -- not only its arguments -- and an unknown return
            // summary is unknown: None
            let strictUnknown () = w.StrictMode.Value && w.HoldsStorage e
            // unknown BY DEFAULT (Codex diff review 5f64f352 finding 2: a
            // call-valued head `factory(g)(1.0)`): only an intrinsic /
            // constructor head (an IRParam that is no parameter of the
            // owner) and an APPLIED ARRAY (`row(1)`, a read) keep the
            // argument reading
            let functionValueHead =
                match f with
                | IRParam (nm, _, _) -> (match owner with Some c -> c.Params |> List.exists (fun p -> p.Name = nm) | None -> false)
                | _ -> not (try writeRulesIsArrayTy (typeOf f) with _ -> false)
            (match w.Resolve f with
             | Some c ->
                 (match swCalleeReturnSummary w c with
                  | Some (positions, others) ->
                      let picked =
                          args |> List.indexed
                          |> List.filter (fun (i, a) -> positions.Contains i && w.HoldsStorage a)
                          |> List.map snd
                      all picked |> Option.map (Set.union others)
                  | None -> if strictUnknown () then None else conservative ())
             | None ->
                 if strictUnknown () && functionValueHead then None
                 // CAPTURE MODE (D9): a call through a function-valued NAME
                 // reaches one of the program's value-used callables, so its
                 // result shares what one of THEIR return summaries says (a
                 // read-only callback returning fresh cells shares nothing);
                 // an unknown summary keeps the conservative reading
                 elif w.CaptureMode.Value && functionValueHead && not (w.HoldsStorage f)
                      && (match f with IRVar _ | IRParam _ -> true | _ -> false) then
                     // (per call site since R12: the callables that can
                     // reach a function-valued PARAMETER, fnValueCandidates)
                     let summaries =
                         swFnValueCandidates w owner f (Some args.Length)
                         |> List.map (swCalleeReturnSummary w)
                     if summaries |> List.exists Option.isNone then conservative ()
                     else
                         summaries |> List.fold (fun acc s ->
                             match acc, s with
                             | Some a, Some (positions, others) ->
                                 let picked =
                                     args |> List.indexed
                                     |> List.filter (fun (i, a) -> positions.Contains i && w.HoldsStorage a)
                                     |> List.map snd
                                 all picked |> Option.map (fun ids -> Set.union a (Set.union ids others))
                             | _ -> None) (Some Set.empty)
                 else conservative ())
        | IRTupleCons (h, t) -> all [ h; t ]
        | IRTupleDecons t -> all [ t ]
        // a match VALUE: every case body along the path, as an if's
        // arms (Codex review of W4B-A, finding 2: it used to be "fresh")
        | IRMatch (_, cases) -> allAt path (cases |> List.map _.Body)
        // forms that may hand back (a view of) an operand's storage and
        // have no proved fresh-copy emission in every lane (residual
        // view nodes, pack projections): their operands, conservatively
        | IRReverse (a, _) | IRShift (a, _, _, _) | IRDiag a
        | IRPolyIndex (a, _) | IRPolyTail (a, _) | IRCompoundProject (a, _, _) ->
            swStorageAt w seen (fuel - 1) owner [] a
        // `|> compute` of a DEFERRED computation (a map, a deferred binder)
        // or of any computing form (a guard, a transpose, a sequence, ...)
        // materializes FRESH cells (third Codex look of W4B-A, finding 1:
        // `guard(true, g) |> compute` is its own pool); of a stored VIEW or
        // name it is the identity in the compiled lanes (measured: a write
        // through `mc(0) |> compute` lands in mc in C++ and LLVM), so that
        // operand is followed
        | IRCompute x ->
            let rec strip (e: IRExpr) = match e with IRCompute y -> strip y | e -> e
            (match strip x with
             | c when swIsWaiting w fuel path c -> Some Set.empty
             | (IRVar _ | IRParam _ | IRIndex _ | IRCurry _ | IRTupleProj _ | IRFieldAccess _ | IRPure _) as c ->
                 swStorageAt w seen (fuel - 1) owner path c
             | _ -> Some Set.empty)
        // IDENTITY WRAPPERS (second Codex look, finding 3): `pure(x)` is the
        // identity in every lane; a bare `guard` / `<|>` / `<|:>` / bind
        // VALUE stands for its operand(s) (as a named binding it is a
        // deferred binder anyway) -- followed
        | IRPure a | IRGuard (_, a) | IRBind (a, _) -> swStorageAt w seen (fuel - 1) owner path a
        | IRChoice (l, r) | IRFallback (l, r) -> allAt path [ l; r ]
        // STRICT MODE (G250 (4)): an array literal is a fresh container,
        // but what its ELEMENTS hold (a tuple member `(identity(backing),
        // 0)`, an array row) is followed -- fail closed
        | IRArrayLit (es, _) when w.StrictMode.Value -> all (es |> List.filter w.HoldsStorage)
        // FRESH: a computed value (the result's own new cells) or no
        // storage at all
        | IRLit _ | IRArrayLit _ | IRBinOp _ | IRUnaryOp _ | IRComplex _ | IRFma _ | IRRandAt _
        | IRMethodFor _ | IRObjectFor _ | IRApplyCombinator _ | IRComposeApply _ | IRParallel _
        | IRFusion _ | IRArrayProduct _ | IRComposeObj _ | IRComposeMeth _
        | IRCompose _ | IRFunctorMap _ | IRReynolds _
        // copies into their own pool in the C++ lane and the interpreter
        // (transpose in all three lanes); a sequence / replicate copies in C++
        // (the interpreter's concrete-array sequence SHARES its members' stores:
        // a pre-existing cross-lane divergence, recorded in G60, not refused here)
        | IRTranspose _ | IRDecompact _ | IRGroupBy _ | IRUngroup _ | IRUngroupGrid _ | IRStack _ | IRJoin _ | IRSubset _
        | IRUngroupRows _ | IRSequence _ | IRReplicate _
        | IRMask _ | IRFiltered _ | IRIntersect _ | IRUnion _ | IRUnique _ | IRContains _ | IRDisplayEmit _ | IRDisplayJson _
        | IRDisplayNum _ | IRDisplayStr _ | IRGroupKeys _ | IRGroupBucket _ | IRSegments _ | IRSegmentsGrid _
        | IRGroupSizes _ | IRSort _ | IRReduce _ | IRReduceCompute _ | IRProdSum _ | IRZip _ | IRAlign _
        | IRGram _ | IRGramApply _ | IRMatmul _ | IREigh _ | IRSolve _ | IRLu _ | IRLuSolve _
        | IRArrayNegate _ | IRArrayConjugate _ | IRRange _ | IRVirtualReverse _ | IRHaloUnhash _ | IRArity _
        | IRNth | IRZero _ | IRUnseededSeed _ | IRNonEmptySeed _ | IRUninit _ | IRBeginPoolScope _ | IRReleasePools _ | IRRank _ | IRExtent _
        | IRRaggedLookup _ | IRCompoundMask _ | IRSparseKeys _ | IROrbitClass _ | IROpaqueExtent
        | IRAssignAt _ | IRForRange _ | IRConstraintCheck _ | IRBreakIf _ | IRReplayRow _ ->
            Some Set.empty
        // (EXHAUSTIVE over IRExpr, no wildcard: a form added later is an
        // incomplete-match warning here until it is classified, never
        // silently "fresh")
// What a name's INITIALIZER shares (its rebindings aside): none for a
// proved copy; a match pattern variable's part of its scrutinee.
and private swInitStorageAt (w: StorageWalk) (seen: System.Collections.Generic.HashSet<IRId * (int * bool) list>) (fuel: int) (owner: IRCallable option) (path: (int * bool) list) (id: IRId) : Set<IRId> option =
    match w.Lets.TryGetValue id with
    | true, v when path.IsEmpty && swIsProvedCopy w id v -> Some Set.empty
    | true, v -> swStorageAt w seen (fuel - 1) owner path v
    | _ ->
        // a match PATTERN variable: the part of the scrutinee
        // its pattern binds (finding 2's pattern-bound aliases)
        match w.PatBinds.TryGetValue id with
        | true, (scrut, ppath) -> swStorageAt w seen (fuel - 1) owner (ppath @ path) scrut
        | _ -> Some Set.empty
// The RETURN SUMMARY of a callable: (the argument positions whose storage
// the return value may share, every other binder it may share -- a module
// array, a capture, a callee-local let), from its body's own storage walk;
// None while it is being computed (recursion) or when the walk runs out.
and private swCalleeReturnSummary (w: StorageWalk) (c: IRCallable) : (Set<int> * Set<IRId>) option =
    let key = (w.StrictMode.Value, w.CaptureMode.Value, c.Id)
    match w.ReturnSummaries.TryGetValue key with
    | true, s -> s
    | _ ->
        w.ReturnSummaries[key] <- None
        let s =
            if not (w.HoldsStorage c.Body) then Some (Set.empty, Set.empty)
            else
                match swStorageAt w (System.Collections.Generic.HashSet<IRId * (int * bool) list>()) 48 (Some c) [] c.Body with
                | Some ids ->
                    let paramIds = c.Params |> List.mapi (fun i p -> (p.VarId, i)) |> Map.ofList
                    let positions = ids |> Set.toList |> List.choose (fun id -> Map.tryFind id paramIds) |> Set.ofList
                    // the callee's OWN lets are fresh per call (an alias of
                    // a parameter or of an outer binder was followed to it
                    // already): exported, two calls of one allocating
                    // helper would look like one storage (Codex diff
                    // review round 2)
                    let ownLets = System.Collections.Generic.HashSet<IRId>()
                    iterIRExpr (fun n -> match n with IRLet (id, _, _) -> ownLets.Add id |> ignore | _ -> ()) c.Body
                    // (a member identity of an own carrier is own too: G240 (2),
                    // Codex 03cfa2dd finding 4)
                    let others = ids |> Set.filter (fun id -> not (paramIds.ContainsKey id) && not (ownLets.Contains id) && not (match w.MemberCarrier.TryGetValue id with | true, cid -> ownLets.Contains cid | _ -> false))
                    Some (positions, others)
                | None -> None
        w.ReturnSummaries[key] <- s
        s
let private swStorageOf (w: StorageWalk) (fuel: int) (owner: IRCallable option) (e: IRExpr) =
    swStorageAt w (System.Collections.Generic.HashSet<IRId * (int * bool) list>()) fuel owner [] e
// the STRICT walk of the mut-argument rule (G240 / G250)
let private swStorageOfStrict (w: StorageWalk) (fuel: int) (owner: IRCallable option) (e: IRExpr) =
    let saved = w.StrictMode.Value
    w.StrictMode.Value <- true
    try swStorageOf w fuel owner e
    finally w.StrictMode.Value <- saved
// the CAPTURE walk of the D9 rule (captureMode above)
let private swStorageOfCapture (w: StorageWalk) (fuel: int) (owner: IRCallable option) (e: IRExpr) =
    let saved = w.CaptureMode.Value
    w.CaptureMode.Value <- true
    try swStorageOf w fuel owner e
    finally w.CaptureMode.Value <- saved

// ---- the write judgment ------------------------------------------------------
/// The capture rule's, the reaching definitions' and the write fixpoint's
/// tables, built once per run of the write rules.
type internal WriteJudgment =
    { Walk: StorageWalk
      Funcs: Map<IRId, IRCallable>
      Origins: Map<IRId, IRId>
      WithExtents: IRExpr -> IRExpr list
      LetMutBinders: Set<IRId>
      /// IRBuilder.IsCompilerName
      IsCompilerName: string -> bool
      OwnBinders: System.Collections.Generic.Dictionary<IRId, System.Collections.Generic.HashSet<IRId>>
      MutPositionCache: System.Collections.Generic.Dictionary<IRId, Set<int>>
      RebindOwners: System.Collections.Generic.Dictionary<IRId, System.Collections.Generic.HashSet<IRId>>
      FlowStates: System.Collections.Generic.Dictionary<IRId, System.Collections.Generic.Dictionary<IRExpr, Map<IRId, bool * IRExpr list> option>>
      Written: System.Collections.Generic.HashSet<IRId>
      WriteSite: System.Collections.Generic.Dictionary<IRId, Blade.Ast.Span>
      /// the binders whose WriteSite is a whole rebinding (`v = e` joins the
      /// fixpoint with everything `v` ever names, but stores nothing there): a
      /// store that reaches the binder is the better place to report
      RebindSite: System.Collections.Generic.HashSet<IRId>
      Changed: bool ref
      /// the first protected-parameter refusal, raised at the end of the pass
      PendingParamRefusal: Blade.Diagnostics.Diagnostic option ref
      JudgedWritten: System.Collections.Generic.HashSet<IRId> }

// ---- WHO MAY WRITE A PLAIN `let`, the STORAGE half (deep review D9, the
// user's ruling of 2026-11-14; formalism 2.7) --------------------------------
// A function, lambda or kernel writes a binding it only CAPTURES when that
// binding was declared `let mut`. The type checker refuses the direct store
// (TypeCheckSupport.assignTargetError, rule 4: the target's root IS the
// captured binding). A store that REACHES one -- through a local view
// (`let t = G(0); t(1) = ..`), an alias, a tuple or struct member, a
// rebinding, an `if` value, a callee's `mut` parameter or a callback -- is
// judged here, by the walk that already follows every such path for the
// deferred-write rule below (fail closed: an untraceable target is refused).
// Captured = not a parameter or a `let` of the writing callable itself;
// module-level code (no owner) writes its own bindings freely. A deferred
// binder is left to the deferred-write refusal, a compiler-made (`__`)
// module binding is exempt, and a local `let` is judged only when it holds
// an ARRAY. `let mut` is IRModule.LetMutBinders (IsMutable / MutableArrayLets
// say assignable, which a plain `let` is too).
let private wjOwnedBy (wj: WriteJudgment) (c: IRCallable) (id: IRId) : bool =
    let own =
        match wj.OwnBinders.TryGetValue c.Id with
        | true, s -> s
        | _ ->
            let s = System.Collections.Generic.HashSet<IRId>()
            for p in c.Params do s.Add p.VarId |> ignore
            iterIRExpr (fun n -> match n with IRLet (b, _, _) -> s.Add b |> ignore | _ -> ()) c.Body
            wj.OwnBinders[c.Id] <- s
            s
    own.Contains id
// A NON-`mut` PARAMETER is a protected root too (deep review R12, defect
// 1): `function touch(d: D) = { let mut v = d(0); v(1) = 7 }` writes the
// caller's array exactly as the direct `d(0, 1) = 7` the type checker
// refuses (parameters bind read-only unless declared `mut`). The root is
// judged for its own callable and for every callable that captures it
// (a lambda in its body), by the same walk and the same sharing forms.
// `mut` positions are mutParamPositionsOf's (an eta wrapper of a named
// function forwards that function's).
let private wjMutPositions (wj: WriteJudgment) (c: IRCallable) =
    match wj.MutPositionCache.TryGetValue c.Id with
    | true, s -> s
    | _ ->
        let s = mutParamPositionsOf wj.Origins wj.Funcs wj.Walk.Resolve c |> Set.ofList
        wj.MutPositionCache[c.Id] <- s
        s
let private wjProtectedParam (wj: WriteJudgment) (id: IRId) : (string * string) option =
    match wj.Walk.ParamOwners.TryGetValue id with
    | true, (c, i) when not ((wjMutPositions wj c).Contains i) ->
        let p = c.Params[i]
        let isFunctionTyped = (match stripUnits p.Type with FuncElem _ -> true | _ -> false)
        if isFunctionTyped then None
        elif c.Name.StartsWith "__lambda" then
            Some ($"the lambda or kernel parameter `{p.Name}`, which is read-only (a lambda declares no `mut` parameter)",
                  $"take a copy first (`let mut c = {p.Name}`) and write the copy, or hand the array to a named function whose parameter is `mut`")
        else
            let fname = if System.String.IsNullOrEmpty c.SourceName then c.Name else c.SourceName
            Some ($"the parameter `{p.Name}` of `{fname}`, which is not `mut` (a parameter is read-only unless declared `mut`)",
                  $"declare it `{p.Name}: mut ...` if the caller's array is meant to change, or take a copy first (`let mut c = {p.Name}`) and write the copy")
    | _ -> None
let private wjCapturedPlainLet (wj: WriteJudgment) (owner: IRCallable option) (id: IRId) : string option =
    match owner with
    | None -> None
    | Some c ->
        if wj.Walk.Deferred.Contains id || wjOwnedBy wj c id then None
        else
            match wj.Walk.BindingById.TryFind id with
            | Some b ->
                if wj.LetMutBinders.Contains id || wj.IsCompilerName b.Name || not (writeRulesHoldsStorage b.Type) then None
                else Some $"`{b.Name}`"
            | None ->
                match wj.Walk.Lets.TryGetValue id with
                | true, v when not (wj.LetMutBinders.Contains id) && writeRulesTypeIsArray v ->
                    Some "an array bound by a plain `let` of an enclosing function or block"
                | _ -> None
// ---- WHAT A LOCAL HOLDS AT A WRITE (deep review R12, defect 4) ------------
// A whole `v = e` rebinds the name (formalism 2.7): after it, `v` no longer
// shares what it held before. The shared walk is flow-insensitive (a name
// that EVER held a view is judged as one at every later store), so the
// capture judgment reads, at each write / call / map node of a callable, the
// definitions of the callable's own lets that may REACH it: the initializer
// and the rebindings on some path from the let to the node. Straight-line
// code kills (`let t = G(0); t = [..]; t(0) = 9.0` writes the fresh array);
// the arms of an `if` / `match` join; any other form (a loop body, an
// operand of `&&`, a kernel slot) is ONE region whose rebindings all reach
// every node inside it and everything after it (no kill across it, so a
// repeated body sees its own later rebindings). A let is tracked only when
// no OTHER callable rebinds it (a lambda that rebinds a captured `let mut`
// may run at any of its calls); a node reached twice in the tree (a shared
// subtree) has no state. Only the root name of the target is read this way
// (`t(0)`, `t[1](0)`): every other name it reaches keeps the flow-
// insensitive reading, which is what an alias bound BEFORE the rebinding
// shares (`let w = t; t = [..]; w(0) = ..` still writes G).
let private wjNoteRebindOwner (wj: WriteJudgment) (ownerKey: IRId) (e: IRExpr) =
    for r in wj.WithExtents e do
        iterIRExpr (fun n ->
            match n with
            | IRAssign (target, _) when (writeRulesInstalledName target).IsSome ->
                let id = (writeRulesInstalledName target).Value
                (match wj.RebindOwners.TryGetValue id with
                 | true, s -> s.Add ownerKey |> ignore
                 | _ -> wj.RebindOwners[id] <- System.Collections.Generic.HashSet<IRId> [ ownerKey ])
            | _ -> ()) r
let private wjStatesOf (wj: WriteJudgment) (c: IRCallable) =
    match wj.FlowStates.TryGetValue c.Id with
    | true, d -> d
    | _ ->
        let d = System.Collections.Generic.Dictionary<IRExpr, Map<IRId, bool * IRExpr list> option>(HashIdentity.Reference)
        wj.FlowStates[c.Id] <- d
        // a name (re)bound inside an expression a TYPE carries (a range
        // bound) is never tracked: those expressions are not children of
        // the tree the flow walks, so their order is unknown here
        let extentAssigned = System.Collections.Generic.HashSet<IRId>()
        for r in Optimize.embeddedExtentExprs c.Body @ (c.Params |> List.collect (fun p -> Optimize.embeddedExtentExprs (IRVar (p.VarId, p.Type)))) do
            iterIRExpr (fun n ->
                match n with
                | IRAssign (target, _) -> (match writeRulesInstalledName target with Some id -> extentAssigned.Add id |> ignore | None -> ())
                | _ -> ()) r
        let onlyHere (id: IRId) =
            not (extentAssigned.Contains id)
            && (match wj.RebindOwners.TryGetValue id with
                | true, s -> s.Count = 1 && s.Contains c.Id
                | _ -> false)
        // nothing to kill without a rebinding of a tracked let
        let anyKill =
            let found = ref false
            iterIRExpr (fun n ->
                match n with
                | IRAssign (IRVar (id, _), _) when wjOwnedBy wj c id && onlyHere id -> found.Value <- true
                | _ -> ()) c.Body
            found.Value
        if anyKill then
            // the rebindings of tracked lets anywhere inside a node (memoized)
            let inner = System.Collections.Generic.Dictionary<IRExpr, (IRId * IRExpr) list>(HashIdentity.Reference)
            let rec rebindsIn (e: IRExpr) : (IRId * IRExpr) list =
                match inner.TryGetValue e with
                | true, l -> l
                | _ ->
                    let own =
                        match e with
                        | IRAssign (target, rhs) ->
                            (match writeRulesInstalledName target with
                             | Some id when onlyHere id -> [ (id, rhs) ]
                             | _ -> [])
                        | _ -> []
                    let l = own @ (childrenOf e |> List.collect rebindsIn)
                    inner[e] <- l
                    l
            let addDefs (s: Map<IRId, bool * IRExpr list>) (adds: (IRId * IRExpr) list) =
                adds |> List.fold (fun (acc: Map<IRId, bool * IRExpr list>) (id, rhs) ->
                    match acc.TryFind id with
                    | Some (init, rs) when not (rs |> List.exists (fun r -> obj.ReferenceEquals(r, rhs))) -> acc.Add(id, (init, rhs :: rs))
                    | _ -> acc) s
            let join (a: Map<IRId, bool * IRExpr list>) (b: Map<IRId, bool * IRExpr list>) =
                b |> Map.fold (fun (acc: Map<IRId, bool * IRExpr list>) id (init, rs) ->
                    match acc.TryFind id with
                    | Some (init0, rs0) ->
                        let merged = rs |> List.fold (fun l r -> if l |> List.exists (fun x -> obj.ReferenceEquals(x, r)) then l else r :: l) rs0
                        acc.Add(id, (init0 || init, merged))
                    | None -> acc.Add(id, (init, rs))) a
            let record (n: IRExpr) (s: Map<IRId, bool * IRExpr list>) =
                if d.ContainsKey n then d[n] <- None else d[n] <- Some s
            let rec flow (s: Map<IRId, bool * IRExpr list>) (e: IRExpr) : Map<IRId, bool * IRExpr list> =
                match e with
                | IRLet (id, v, b) ->
                    let s1 = flow s v
                    let s2 = if onlyHere id || not (wj.RebindOwners.ContainsKey id) then s1.Add(id, (true, [])) else s1
                    flow s2 b
                | IRSequence es -> es |> List.fold flow s
                | IRIf (cond, t, f) ->
                    let s1 = flow s cond
                    join (flow s1 t) (flow s1 f)
                | IRMatch (scrut, cases) ->
                    let s1 = flow s scrut
                    // a guard may run and fail before a later case: every
                    // guard's rebindings reach every case
                    let s1 = addDefs s1 (cases |> List.collect (fun cs -> match cs.Guard with Some g -> rebindsIn g | None -> []))
                    (match cases with
                     | [] -> s1
                     | _ ->
                         cases
                         |> List.map (fun cs ->
                             (match cs.Guard with Some g -> flow s1 g |> ignore | None -> ())
                             flow s1 cs.Body)
                         |> List.reduce join)
                | IRAssign (IRVar (id, _), rhs) when s.ContainsKey id && onlyHere id ->
                    let s1 = flow s rhs
                    s1.Add(id, (false, [ rhs ]))
                | _ ->
                    let sIn = addDefs s (rebindsIn e)
                    (match e with
                     | IRAssign _ | IRApp _ | IRApplyCombinator _ -> record e sIn
                     | _ -> ())
                    for ch in childrenOf e do flow sIn ch |> ignore
                    sIn
            flow Map.empty c.Body |> ignore
        d
// The storage the capture judgment reads for a write target (or a call /
// map argument) at `node`: the root name's reaching definitions when the
// flow above has them, else the capture walk.
let private wjJudgedStorage (wj: WriteJudgment) (owner: IRCallable option) (node: IRExpr) (e: IRExpr) : Set<IRId> option =
    let normal () = swStorageOfCapture wj.Walk 48 owner e
    let state =
        match owner with
        | Some c ->
            (match (wjStatesOf wj c).TryGetValue node with
             | true, s -> s
             | _ -> None)
        | None -> None
    match state with
    | None -> normal ()
    | Some s ->
        // WALKER: spine -- root name of a write target for the reaching-definitions refinement; default None = "no root", safe because wjJudgedStorage then uses swStorageOfCapture (the flow-insensitive superset)
        let rec peel (x: IRExpr) (path: (int * bool) list) =
            match x with
            | IRIndex (a, _, _) | IRCurry (a, _, _) | IRFieldAccess (a, _) -> peel a []
            | IRTupleProj (a, k, flat) -> peel a ((k, flat) :: path)
            | IRVar (id, _) when wj.Walk.HoldsStorage x && not (wj.Walk.Deferred.Contains id) -> Some (id, path)
            | _ -> None
        match peel e [] with
        | Some (id, path) when s.ContainsKey id ->
            let (init, rhs) = s[id]
            let saved = wj.Walk.CaptureMode.Value
            wj.Walk.CaptureMode.Value <- true
            try
                let seen = System.Collections.Generic.HashSet<IRId * (int * bool) list>()
                let viaInit = if init then swInitStorageAt wj.Walk seen 48 owner path id else Some Set.empty
                rhs |> List.fold (fun acc r ->
                    match acc, swStorageAt wj.Walk seen 47 owner path r with
                    | Some a, Some b -> Some (Set.union a b)
                    | _ -> None) viaInit
                |> Option.map (Set.add id)
            finally wj.Walk.CaptureMode.Value <- saved
        | _ -> normal ()
// THE JUDGMENT of a store that may reach the binders `judged`: a protected
// parameter or a captured plain `let` among them refuses it (BL4005).
let private wjJudgeWrite (wj: WriteJudgment) (span: Blade.Ast.Span) (owner: IRCallable option) (judged: Set<IRId>) =
    for id in judged do
        if wj.JudgedWritten.Add id then wj.Changed.Value <- true
    for id in judged do
        (match wjProtectedParam wj id with
         | Some (what, remedy) when wj.PendingParamRefusal.Value.IsNone ->
             wj.PendingParamRefusal.Value <-
                 Some (Blade.Diagnostics.mkError "BL4005" Blade.Diagnostics.PhConstraints span
                         ($"a write through a view, an alias or a `mut` argument reaches {what}: it would change the array the caller passed (formalism 2.7). To write it, {remedy}."))
         | _ -> ())
        match wjCapturedPlainLet wj owner id with
        | Some what ->
            raise (Blade.Diagnostics.BladeDiagnosticException
                    (Blade.Diagnostics.mkError "BL4005" Blade.Diagnostics.PhConstraints span
                        ($"a write reaches {what} through a view, an alias or a `mut` argument, from a function, lambda or kernel that only captures it: a captured binding may be written only when it was declared `let mut` (formalism 2.7). Declare it `let mut`, or take a copy first (`let mut c = <it>`) and write the copy.")))
        | None -> ()
// The variable whose OWN value a field write changes: `w` of `w.x = v`,
// `w.p.x = v`, `t[0].x = v`. A struct is a value, so `let mut w = z` copied it
// and the write reaches no other name (gap G766). A subscript on the path
// leaves the value for an array's cells: no such root.
// WALKER: spine -- the fields and tuple members of a write target; default None = "through an array, or no variable", safe because the caller then judges every storage the target may reach
let rec private wjValueRoot (target: IRExpr) : IRId option =
    match target with
    | IRFieldAccess (b, _) | IRTupleProj (b, _, _) ->
        (match b with
         | IRVar (id, _) -> Some id
         | _ -> wjValueRoot b)
    | _ -> None
// `judgeCapture` is false for a whole `v = e` (any `v`: the callable's
// own local or a captured `let mut`). That REBINDS the name (the old
// array keeps its cells: measured in every lane), so it writes no storage
// `v` reached -- the type checker judges the name itself (rule 4); it
// still joins the deferred-write fixpoint as before. The capture judgment
// reads the CAPTURE walk (compact renames are copies, `storageOfCapture`);
// the fixpoint keeps the shared walk. Both are flow-insensitive -- a name
// that EVER holds a view of a captured plain `let` is judged as one at
// every later store through it.
// THE JUDGED WRITES (R12): the binders a JUDGED store may reach (the
// capture walk's reading). `written` is the deferred-write fixpoint's
// superset -- it also takes every array handed to a call the capture
// judgment proved writes nothing (an intrinsic, a kernel or callback that
// writes no parameter) and every whole rebinding -- so a callee's
// parameter in `written` alone does not make the caller's argument a
// write; one in `judgedWritten` does.
let private wjMarkWith (wj: WriteJudgment) (judgeCapture: bool) (span: Blade.Ast.Span) (owner: IRCallable option) (node: IRExpr) (e: IRExpr) =
    match swStorageOf wj.Walk 48 owner e with
    | Some ids ->
        if judgeCapture then
            wjJudgeWrite wj span owner (wjJudgedStorage wj owner node e |> Option.defaultValue ids)
        let isRebind = match node with IRAssign (IRVar _, _) -> true | _ -> false
        for id in ids do
            if wj.Written.Add id then
                wj.WriteSite[id] <- span
                if isRebind then wj.RebindSite.Add id |> ignore
                wj.Changed.Value <- true
            elif not isRebind && wj.RebindSite.Remove id then
                wj.WriteSite[id] <- span
    | None ->
        raise (Blade.Diagnostics.BladeDiagnosticException
                (Blade.Diagnostics.mkError "BL4005" Blade.Diagnostics.PhConstraints span
                    "a write whose target's storage could not be traced (through a storage-carrying form the provenance walk does not know, or more than 48 nested view, alias, projection or rebinding steps; a cycle of rebindings is followed once, not counted): it may write a deferred computation, which has no storage of its own (formalism 10.2). Bind the array the write is meant for with `|> compute` and write that name directly."))
let private wjMark (wj: WriteJudgment) (span: Blade.Ast.Span) (owner: IRCallable option) (node: IRExpr) (e: IRExpr) = wjMarkWith wj true span owner node e
// A map / composition applying kernel `k` to `arrays`: an operand is a
// judged write only when ITS parameter was (R12, Codex review: `method_for(a,
// b) <@> poke` with `poke(a: mut R, b: R)` writes a, not b); a multi-slot
// operand list that does not line up with the parameters judges every
// operand. The deferred-write fixpoint keeps its reading (every operand
// when any parameter is in `written`).
let private wjMarkKernelOperands (wj: WriteJudgment) (span: Blade.Ast.Span) (owner: IRCallable option) (n: IRExpr) (k: IRCallable) (arrays: IRExpr list) =
    let anyWritten = k.Params |> List.exists (fun p -> wj.Written.Contains p.VarId)
    if k.Params.Length = arrays.Length then
        List.zip k.Params arrays |> List.iter (fun (p, a) ->
            if wj.JudgedWritten.Contains p.VarId then wjMark wj span owner n a
            elif anyWritten then wjMarkWith wj false span owner n a)
    elif k.Params |> List.exists (fun p -> wj.JudgedWritten.Contains p.VarId) then
        arrays |> List.iter (wjMark wj span owner n)
    elif anyWritten then
        arrays |> List.iter (wjMarkWith wj false span owner n)
// a composition value through let / binding aliases, and its stage kernels
// WALKER: spine -- a composition through let aliases; default None = "not a composition", safe because a mut-stage composition elsewhere is refused (scanV) and borrowWalk falls back to borrowKernelsOf
let rec private wjCompositionOfLocal (wj: WriteJudgment) (seen: Set<IRId>) (e: IRExpr) : IRExpr option =
    match e with
    | IRComposeObj _ | IRObjectFor _ -> Some e
    | IRVar (id, _) when not (seen.Contains id) ->
        (match wj.Walk.Lets.TryGetValue id with
         | true, v -> wjCompositionOfLocal wj (seen.Add id) v
         | _ -> None)
    | _ -> None
// WALKER: spine -- stage kernels of an object_for composition; default [] for an aliased stage, safe because the mut-argument rule refuses composing a bound mut loop object (scanComp -> scanV)
let rec private writeRulesStagesOfLocal (e: IRExpr) : IRExpr list =
    match e with
    | IRComposeObj (l, r) -> writeRulesStagesOfLocal l @ writeRulesStagesOfLocal r
    | IRObjectFor oi -> [ oi.Kernel ]
    | _ -> []
let private writeRulesParamNamesOf (owner: IRCallable option) =
    match owner with
    | Some c -> c.Params |> List.map _.Name |> Set.ofList
    | None -> Set.empty
// Where a write is written (G305): an assignment's or a call's own span, the
// declaration's for a store the compiler made and for a kernel's operands (a
// traversal carries no location).
let private writeNodeSpan (declSpan: Blade.Ast.Span) (n: IRExpr) : Blade.Ast.Span =
    match n with
    | IRAssignAt (_, _, loc) | IRAppAt (_, _, _, loc) when loc.Span.StartLine > 0 -> loc.Span
    | _ -> declSpan
// THE WRITE FIXPOINT: every site, until no judged or written binder is added.
let internal wjRunFixpoint (wj: WriteJudgment) (sites: (Blade.Ast.Span * IRCallable option * IRExpr) list) =
    while wj.Changed.Value do
        wj.Changed.Value <- false
        // (the expressions types carry too: a store inside a range bound is a
        // store -- R12, Codex review)
        for (declSpan, owner, root) in sites do
            let ownParams = writeRulesParamNamesOf owner
            iterIRExpr (fun n ->
                let span = writeNodeSpan declSpan n
                match n with
                | IRAssign (target, _) ->
                    let wholeRebind = match target with IRVar _ -> true | _ -> false
                    match wjValueRoot target with
                    | Some root ->
                        wjJudgeWrite wj span owner (Set.singleton root)
                        wjMarkWith wj false span owner n target
                    | None -> wjMarkWith wj (not wholeRebind) span owner n target

                | IRApp (f, args, _) ->
                    (match wj.Walk.Resolve f with
                     | Some c ->
                         List.zip (List.truncate args.Length c.Params) (List.truncate c.Params.Length args)
                         |> List.iter (fun (p, a) ->
                             if wj.JudgedWritten.Contains p.VarId then wjMark wj span owner n a
                             elif wj.Written.Contains p.VarId then wjMarkWith wj false span owner n a)
                     | None ->
                         // a FUNCTION VALUE (a callback parameter, a function-
                         // typed name): its effects are unknown, so every array
                         // it receives may be written. An intrinsic or a
                         // constructor (an IRParam head that is no parameter of
                         // this callable) writes nothing.
                         let unknownCallee =
                             match f with
                             | IRVar _ -> true
                             | IRParam (nm, _, _) -> ownParams.Contains nm
                             | _ -> true
                         match f with
                         // An `object_for(k)` head runs k over the arrays' cells, as a map does: what
                         // `a * b` over the arrays of a generic body is, and `exp <@> e`. It writes what
                         // k writes, and nothing for an intrinsic. (Read as an unknown callee it counted
                         // as a write to a and b, and a map waiting over their caller's array was refused,
                         // BL4005, though nothing writes: G1246.)
                         | IRObjectFor { Kernel = IRParam (nm, _, _) } when not (ownParams.Contains nm) -> ()
                         | IRObjectFor info when (wj.Walk.Resolve info.Kernel).IsSome ->
                             wjMarkKernelOperands wj span owner n (wj.Walk.Resolve info.Kernel).Value args
                         | _ ->
                         if unknownCallee then
                             // D9's capture judgment only: every argument still joins
                             // the deferred-write fixpoint.
                             let judgeArgs =
                                 match f with
                                 | IRObjectFor _ -> true
                                 // a call through a function value writes what one
                                 // of the program's value-used callables writes:
                                 // judged only when one of them writes a parameter
                                 // (per call site since R12: fnValueCandidates)
                                 | _ ->
                                     swFnValueCandidates wj.Walk owner f None |> List.exists (fun c ->
                                         c.Params |> List.exists (fun p -> wj.JudgedWritten.Contains p.VarId))
                             // (a tuple / struct carrying arrays too: finding 2)
                             args |> List.iter (fun a -> if wj.Walk.HoldsStorage a then wjMarkWith wj judgeArgs span owner n a))
                | IRApplyCombinator info ->
                    (match wj.Walk.Resolve info.Kernel with
                     | Some k -> wjMarkKernelOperands wj span owner n k info.Arrays
                     | _ -> ())
                // an APPLIED composition: its FIRST stage receives the applied
                // arrays (R12, Codex review: `p <@> v` with `p = object_for(poke)
                // >>@ ..` writes v through poke's `mut` parameter)
                | IRComposeApply info ->
                    (match wjCompositionOfLocal wj Set.empty info.Composition |> Option.map writeRulesStagesOfLocal with
                     | Some (k0 :: _) ->
                         (match wj.Walk.Resolve k0 with
                          | Some k -> wjMarkKernelOperands wj span owner n k info.InputArrays
                          | None -> ())
                     | _ -> ())
                | _ -> ()) (IRSequence (wj.WithExtents root))
// A write that reaches a deferred binder (after the fixpoint).
let private wjRefuseDeferredWrites (wj: WriteJudgment) =
    for id in wj.Written do
        if wj.Walk.Deferred.Contains id then
            let (what, remedy) = describeDeferredBinder wj.Walk.BindingById id
            raise (Blade.Diagnostics.BladeDiagnosticException
                    (Blade.Diagnostics.mkError "BL4005" Blade.Diagnostics.PhConstraints (wj.WriteSite[id])
                        ($"a write through {what}, a deferred computation: a map is evaluated where it is read and fused into the folds over it (formalism 10.2), so it has no storage of its own to write -- the write would leave its folds, its prints and its aliases disagreeing. Materialize it first: {remedy} (for a writable copy, `let mut c = <it> |> compute`) and write that.")))

// ---- THE BORROW (the user's decision of 2026-11-23; formalism 10.2;
// proof link deferred-borrow, whose model `blade test proof-bridge` compares
// with the walk: what it calls is `internal`, not `private`) ------------------
// Binding an UNCOMPUTED array value (a map, a co-iteration, a guard / choice,
// a bound application, a deferred tuple of them, their aliases, a value built
// over another uncomputed value) over storage `x` makes `x` read-only until
// the LAST USE of that value: a write to `x` while some use may still follow
// is refused (BL4005, at the write), in every lane, because the three
// readings of a deferred value -- evaluated at its binding, at each use, once
// at its first use -- then disagree. `|> compute` detaches (fresh storage).
//
// THE JUDGMENT, three tables and one walk:
//   READS(b)    the binders b's evaluation may read: every name its value
//               names (scalars too: a whole rebinding changes what a by-name
//               reading reads), the storage roots of every storage-holding
//               name (the storage walk swStorageOf: views, aliases, carriers,
//               rebindings), closed over the callables, the uncomputed values
//               and the transparent lets (function / loop values, views) it
//               names -- a kernel's captures and its callees' module reads.
//   MENTIONS(n) the borrowers a USE of name n may read: n itself when it is a
//               borrower, closed over the same edges (a callable's body, an
//               uncomputed value's operands, a view or function value's base;
//               never through a computed value, a copy, a fold result or a
//               value tuple's array member, which detach).
//   EXTW(c)     the binders a CALL of callable c may write beyond its own
//               locals and parameters: its assignments (a whole `v = e` writes
//               `v`), its callees' EXTW, the arguments its callees' written
//               (`mut`) parameters receive, every array a function value it
//               calls receives plus what that value's candidates write.
//   THE WALK    each scope in evaluation order (module statements in module
//               order, then their blocks; each callable body on its own, every
//               outer borrower live), carrying which live borrowers a write has
//               dirtied: a WRITE dirties every live borrower whose READS meet
//               the written binders; a BIND starts a borrower clean; a USE of a
//               dirty borrower is a hit at the write. `if` / `match` arms join
//               (either arm counts); a loop body runs twice (a use earlier in
//               the body follows a write later in it); a call is the use of
//               what its callee MENTIONS, then the write of its EXTW; a
//               traversal that runs a kernel per cell (a map evaluated, a fold,
//               a join, a sort / mask kernel, an applied loop object, a call
//               handed a callback) is two cells: operands, kernel use, kernel
//               write, then the operands and the kernel again. Printing is no
//               use. A form whose evaluation the walk does not model fails
//               closed: its children are walked in order and a callable it
//               names is run per cell.
let internal borrowUnknownRoot : IRId = System.Int32.MinValue + 7
let rec private borrowHoldsArray (t: IRType) =
    match t with
    | Tagged inner -> borrowHoldsArray inner
    | IRTTuple ts -> ts |> List.exists borrowHoldsArray
    | IRTComputation inner -> borrowHoldsArray inner
    | t -> writeRulesIsArrayTy t
let private borrowIsFnType (t: IRType) = match stripUnits t with FuncElem _ -> true | _ -> false

/// A write as the walk meets it: an assignment or a call at its own span; the
/// cells of a traversal at the declaration running it (`Span`), whose store is
/// looked for in the kernel only when the write is refused (`Store`, G305: given
/// the binders written, the span of the assignment or call that writes them).
[<ReferenceEquality>]
type internal BorrowSite =
    { Span: Blade.Ast.Span
      Store: Set<IRId> -> Blade.Ast.Span option }

type internal BorrowHit =
    { Borrower: IRId
      // the site's own span: what identifies the write among the hits
      WriteSpan: Blade.Ast.Span
      Site: BorrowSite
      Written: Set<IRId>
      WriteKind: string
      UseSpan: Blade.Ast.Span
      // the PRINTING value whose print-use reaches the borrower, when the use
      // is the end of the program and the borrower does not print itself
      // (loops/579: `g`, read by the kernel of `h`, which prints)
      Printer: IRId option
      // the values an unnamed operand names (borrowInlineCheck), itself or as spliced copies
      OperandNames: Set<IRId> }

/// The walk's state: the borrowers bound so far (every one, inside a callable
/// body) and the dirty ones, with the write that dirtied each.
type internal BorrowState =
    { AllLive: bool
      Live: Set<IRId>
      Dirty: Map<IRId, BorrowSite * Set<IRId> * string> }

type internal BorrowCtx =
    { Wj: WriteJudgment
      Borrowers: Set<IRId>
      Deferred: Set<IRId>
      Funcs: Map<IRId, IRCallable>
      Reads: System.Collections.Generic.Dictionary<IRId, Set<IRId>>
      ReadersOf: System.Collections.Generic.Dictionary<IRId, ResizeArray<IRId>>
      ReadsAnything: System.Collections.Generic.HashSet<IRId>
      Mentions: System.Collections.Generic.Dictionary<IRId, Set<IRId>>
      ExtWrites: System.Collections.Generic.Dictionary<IRId, Set<IRId>>
      StorageCache: System.Collections.Generic.Dictionary<IRId * IRId, Set<IRId>>
      Hits: ResizeArray<BorrowHit>
      HitKeys: System.Collections.Generic.HashSet<IRId * Blade.Ast.Span>
      /// READS of an inline expression (an uncomputed operand that is no name)
      ReadsOfExpr: (IRCallable option -> IRExpr -> Set<IRId>) ref
      /// the splice provenance lowering recorded (SpliceTable), and the
      /// monomorphized clones' origins (a clone's kernel reads its origin's entry)
      Splices: SpliceTable
      Origins: Map<IRId, IRId> }

// The storage a write target / argument may belong to (the shared walk;
// unknown -> the unknown root, which every borrower reads).
let private borrowStorageOf (ctx: BorrowCtx) (owner: IRCallable option) (e: IRExpr) : Set<IRId> =
    let compute () =
        match swStorageOf ctx.Wj.Walk 48 owner e with
        | Some s -> s
        | None -> Set.singleton borrowUnknownRoot
    match e with
    | IRVar (id, _) ->
        let key = ((match owner with Some c -> c.Id | None -> System.Int32.MinValue), id)
        (match ctx.StorageCache.TryGetValue key with
         | true, s -> s
         | _ ->
             let s = compute ()
             ctx.StorageCache[key] <- s
             s)
    | _ -> compute ()

// R8 (lead ruling): an EXTENT or RANK read that evaluates nothing is no use --
// a rank, a static extent (read from the type), and at module level a run-time
// extent the cell-for-cell rewrite reads from a stored operand
// (resolveDeferredExtentsModule, the G234 rule). Any other extent read of a
// deferred map forces it and is a use.
let private borrowExtentFree (deferred: Set<IRId>) (lets: System.Collections.Generic.Dictionary<IRId, IRExpr>) (owner: IRCallable option) (e: IRExpr) : bool =
    match e with
    | IRRank (IRVar (id, _)) -> deferred.Contains id
    | IRExtent ((IRVar (id, _) as a), dim) when deferred.Contains id ->
        deferredExtentStaticAt a dim
        || (owner.IsNone && (try (deferredExtentSourceOf lets deferred a).IsSome with _ -> false))
    | _ -> false
// Every node of a root and of the expressions its types carry, top-down,
// skipping the extent reads that evaluate nothing (R8).
// (`withExt` false: the root alone, not the expressions its types carry)
let private borrowVisitWith (withExt: bool) (wj: WriteJudgment) (deferred: Set<IRId>) (owner: IRCallable option) (e: IRExpr) (f: IRExpr -> unit) =
    for r in (if withExt then wj.WithExtents e else [ e ]) do
        visitTopDown (fun n ->
            if borrowExtentFree deferred wj.Walk.Lets owner n then false
            else
                f n
                true) r
let private borrowVisit (wj: WriteJudgment) (deferred: Set<IRId>) (owner: IRCallable option) (e: IRExpr) (f: IRExpr -> unit) =
    borrowVisitWith true wj deferred owner e f
let private borrowRefsWith (wj: WriteJudgment) (deferred: Set<IRId>) (owner: IRCallable option) (e: IRExpr) : Set<IRId> =
    let acc = System.Collections.Generic.HashSet<IRId>()
    borrowVisit wj deferred owner e (fun n -> match n with IRVar (id, _) -> acc.Add id |> ignore | _ -> ())
    Set.ofSeq acc

// The binders a deferred APPLY is a spliced copy of (SpliceTable): its kernel
// callable (or the origin it was monomorphized from) has an entry whose operand
// binders are this apply's.
let private borrowSplicedFrom (ctx: BorrowCtx) (e: IRExpr) : IRId list =
    match e with
    | IRApplyCombinator ({ Kernel = IRVar (kid, _) } as info) when ctx.Splices.Copies.Count > 0 ->
        let rec entriesOf (seen: Set<IRId>) (k: IRId) =
            match ctx.Splices.Copies.TryGetValue k with
            | true, l -> List.ofSeq l
            | _ ->
                match ctx.Origins.TryFind k with
                | Some o when not (seen.Contains o) -> entriesOf (seen.Add o) o
                | _ -> []
        // (the operands' binders only when the kernel has an entry at all)
        match entriesOf (Set.singleton kid) kid with
        | [] -> []
        | entries ->
            let refs = info.Arrays |> List.fold (fun acc a -> Set.union acc (collectVarRefsIR a)) Set.empty |> Set.toList
            entries |> List.filter (fun (r, _) -> r = refs) |> List.map snd |> List.distinct
    | _ -> []
// THE TRANSPARENT POSITIONS of a let's value (MENTIONS' edges for a binder that
// is not itself uncomputed): what a later use of the binder may still read.
let rec private borrowValueSuccs (w: StorageWalk) (refs: IRExpr -> IRId list) (selfId: IRId option) (e: IRExpr) : IRId list =
    let allRefs (x: IRExpr) = refs x
    let isArr (x: IRExpr) = try writeRulesIsArrayTy (typeOf x) with _ -> false
    let inner (x: IRExpr) = borrowValueSuccs w refs None x
    match e with
    | IRVar (src, _) ->
        (match selfId with
         | Some id when swIsProvedCopy w id e -> []
         | _ -> [ src ])
    | IRCompute _ | IRArrayLit _ -> []
    | IRLet _ -> inner (snd (IRLift.peelLetChain e))
    | IRIf (_, t, f) -> inner t @ inner f
    | IRMatch (_, cases) -> cases |> List.collect (fun c -> inner c.Body)
    // a value tuple / struct evaluates its array members as copies at its
    // construction (formalism 10.2): only its function / loop members carry
    | IRTuple es -> es |> List.filter (fun m -> not (isArr m)) |> List.collect inner
    | IRStructLit (_, fs) -> fs |> List.map snd |> List.filter (fun m -> not (isArr m)) |> List.collect inner
    | IRTupleCons (h, t) -> [ h; t ] |> List.filter (fun m -> not (isArr m)) |> List.collect inner
    | IRIndex (a, _, _) -> if isArr e then inner a else []
    | IRCurry (a, _, _) | IRShift (a, _, _, _) | IRReverse (a, _)
    | IRDiag a | IRPolyIndex (a, _) | IRPolyTail (a, _) | IRTupleDecons a | IRPure a | IRTupleProj (a, _, _)
    | IRFieldAccess (a, _) | IRCompoundProject (a, _, _) ->
        inner a
    | IRMethodFor _ | IRObjectFor _ | IRComposeObj _ | IRComposeMeth _ | IRCompose _ | IRReynolds _
    | IRApplyCombinator _ | IRComposeApply _ | IRParallel _ | IRFusion _ | IRFunctorMap _ | IRChoice _
    | IRFallback _ | IRBind _ | IRZip _ | IRGuard _ | IRSequence _ | IRAlign _ | IRArrayProduct _ | IRReplicate _ ->
        allRefs e
    // a call returning a function value or a loop object (a closure factory)
    | IRAppAt (_, _, rt, _) when borrowIsFnType rt || (match stripUnits rt with IRTLoop _ -> true | _ -> false) -> allRefs e
    // DETACHED (no wildcard: a form added later is an incomplete-match warning
    // until it is classified): a computed value -- a scalar, a call result (the
    // callee forces its return, S4), a fold, an eager array operation's fresh
    // cells (the storage walk's FRESH list) -- or no value at all
    | IRAppAt _ | IRLit _ | IRParam _ | IRBinOp _ | IRUnaryOp _ | IRComplex _ | IRFma _ | IRRandAt _ | IRExtent _
    | IRRank _ | IRContains _ | IRProdSum _ | IRReduce _ | IRReduceCompute _ | IRMask _ | IRFiltered _ | IRIntersect _ | IRUnion _
    | IRUnique _ | IRSort _ | IRStack _ | IRJoin _ | IRSubset _ | IRTranspose _ | IRDecompact _ | IRGram _ | IRGramApply _
    | IRMatmul _ | IREigh _ | IRSolve _ | IRLu _ | IRLuSolve _ | IRArrayNegate _ | IRArrayConjugate _ | IRGroupBy _
    | IRGroupKeys _ | IRGroupBucket _ | IRGroupSizes _ | IRUngroup _ | IRUngroupGrid _ | IRUngroupRows _
    | IRDisplayEmit _ | IRDisplayJson _ | IRDisplayNum _ | IRDisplayStr _ | IRSegments _ | IRSegmentsGrid _
    | IRVirtualReverse _ | IRHaloUnhash _ | IRArity _ | IRNth | IRZero _ | IRUnseededSeed _ | IRNonEmptySeed _ | IRUninit _
    | IRBeginPoolScope _ | IRReleasePools _ | IRSparseKeys _ | IROrbitClass _ | IROpaqueExtent | IRRaggedLookup _
    | IRCompoundMask _ | IRConstraintCheck _ | IRBreakIf _ | IRReplayRow _ | IRAssignAt _ | IRForRange _ | IRRange _ -> []

let private borrowMentionsOf (ctx: BorrowCtx) (id: IRId) : Set<IRId> =
    match ctx.Mentions.TryGetValue id with
    | true, s -> s
    | _ -> Set.empty
// The borrowers a re-read of these expressions may read: their names' MENTIONS
// and every spliced copy of a named uncomputed value inside them.
let private borrowRefMentions (ctx: BorrowCtx) (owner: IRCallable option) (xs: IRExpr list) : Set<IRId> =
    xs |> List.fold (fun acc x ->
        let viaNames = borrowRefsWith ctx.Wj ctx.Deferred owner x |> Set.fold (fun a id -> Set.union a (borrowMentionsOf ctx id)) acc
        if ctx.Splices.Copies.Count = 0 then viaNames
        else
            let extra = ref viaNames
            visitTopDown (fun n ->
                for b in borrowSplicedFrom ctx n do extra.Value <- Set.union extra.Value (borrowMentionsOf ctx b)
                true) x
            extra.Value) Set.empty
let private borrowExtWritesOf (ctx: BorrowCtx) (c: IRCallable) : Set<IRId> =
    match ctx.ExtWrites.TryGetValue c.Id with
    | true, s -> s
    | _ -> Set.empty

// The callables a child of a RUNNING node runs (a kernel): a callable name,
// a function value (its candidates), or a loop object / composition naming
// callables.
let private borrowKernelsOf (ctx: BorrowCtx) (owner: IRCallable option) (e: IRExpr) : IRCallable list =
    let w = ctx.Wj.Walk
    let ownParams = writeRulesParamNamesOf owner
    match e with
    | IRVar (id, _) when ctx.Funcs.ContainsKey id -> [ ctx.Funcs[id] ]
    | IRVar (_, ty) ->
        (match w.Resolve e with
         | Some c -> [ c ]
         | None -> if borrowIsFnType ty then swFnValueCandidates w owner e None else [])
    | IRParam (nm, _, ty) when ownParams.Contains nm && borrowIsFnType ty -> swFnValueCandidates w owner e None
    | IRObjectFor _ | IRComposeObj _ | IRCompose _ | IRComposeMeth _ | IRReynolds _ | IRMethodFor _ ->
        collectVarRefsIR e |> Set.toList |> List.choose (fun id -> Map.tryFind id ctx.Funcs)
    | _ -> []

// What a kernel's written (`mut`) parameters write among the operands it is
// applied to (the fixpoint's reading: every operand when they do not line up).
let private borrowKernelOperandWrites (ctx: BorrowCtx) (owner: IRCallable option) (k: IRCallable) (arrays: IRExpr list) : Set<IRId> =
    if not (k.Params |> List.exists (fun p -> ctx.Wj.Written.Contains p.VarId)) then Set.empty
    elif k.Params.Length = arrays.Length then
        List.zip k.Params arrays
        |> List.filter (fun (p, a) -> ctx.Wj.Written.Contains p.VarId && ctx.Wj.Walk.HoldsStorage a)
        |> List.fold (fun acc (_, a) -> Set.union acc (borrowStorageOf ctx owner a)) Set.empty
    else
        arrays |> List.filter ctx.Wj.Walk.HoldsStorage
        |> List.fold (fun acc a -> Set.union acc (borrowStorageOf ctx owner a)) Set.empty

// A CALL's effects: (what it may read -- MENTIONS --, what it may write,
// whether it runs a callable more than once: an applied loop object, a
// callback argument).
let private borrowCallEffects (ctx: BorrowCtx) (owner: IRCallable option) (f: IRExpr) (args: IRExpr list) : Set<IRId> * Set<IRId> * bool =
    let w = ctx.Wj.Walk
    let ownParams = writeRulesParamNamesOf owner
    let ofCallables (cs: IRCallable list) =
        cs |> List.fold (fun (u, wr) c -> (Set.union u (borrowMentionsOf ctx c.Id), Set.union wr (borrowExtWritesOf ctx c))) (Set.empty, Set.empty)
    let argStorage (xs: IRExpr list) =
        xs |> List.filter w.HoldsStorage |> List.fold (fun acc a -> Set.union acc (borrowStorageOf ctx owner a)) Set.empty
    let (u0, w0, rep0) =
        match f with
        | IRObjectFor oi ->
            let ks = borrowKernelsOf ctx owner oi.Kernel
            let (u, wr) = ofCallables ks
            let opw = ks |> List.fold (fun acc k -> Set.union acc (borrowKernelOperandWrites ctx owner k args)) Set.empty
            (u, Set.union wr opw, true)
        | _ ->
            match w.Resolve f with
            | Some c ->
                let paramWrites =
                    List.zip (List.truncate args.Length c.Params) (List.truncate c.Params.Length args)
                    |> List.filter (fun (p, a) -> ctx.Wj.Written.Contains p.VarId && w.HoldsStorage a)
                    |> List.fold (fun acc (_, a) -> Set.union acc (borrowStorageOf ctx owner a)) Set.empty
                (borrowMentionsOf ctx c.Id, Set.union (borrowExtWritesOf ctx c) paramWrites, false)
            | None ->
                let unknownCallee =
                    match f with
                    | IRVar _ -> true
                    | IRParam (nm, _, _) -> ownParams.Contains nm
                    | _ -> true
                if not unknownCallee then (Set.empty, Set.empty, false)
                else
                    // a FUNCTION VALUE: every array it receives may be written,
                    // and it reads / writes what one of its candidates does
                    let (u, wr) = ofCallables (swFnValueCandidates w owner f None)
                    (Set.union u (borrowRefMentions ctx owner [ f ]), Set.union wr (argStorage args), false)
    // callback arguments: run by the callee, any number of times
    let cbs = args |> List.collect (borrowKernelsOf ctx owner)
    if cbs.IsEmpty then (u0, w0, rep0)
    else
        let (u, wr) = ofCallables cbs
        (Set.union u0 u, Set.union w0 wr, true)

let private borrowUseBy (printer: IRId option) (ctx: BorrowCtx) (s: BorrowState) (ms: Set<IRId>) (useSpan: Blade.Ast.Span) =
    if not s.Dirty.IsEmpty then
        for b in ms do
            match s.Dirty.TryFind b with
            | Some (site, ids, kind) ->
                if ctx.HitKeys.Add((b, site.Span)) then
                    ctx.Hits.Add { Borrower = b; WriteSpan = site.Span; Site = site; Written = ids; WriteKind = kind; UseSpan = useSpan; Printer = printer; OperandNames = Set.empty }
            | None -> ()
let internal borrowUse (ctx: BorrowCtx) (s: BorrowState) (ms: Set<IRId>) (useSpan: Blade.Ast.Span) = borrowUseBy None ctx s ms useSpan
let internal borrowWrite (ctx: BorrowCtx) (s: BorrowState) (ids: Set<IRId>) (site: BorrowSite) (kind: string) : BorrowState =
    if ids.IsEmpty then s
    else
        let affected =
            if ids.Contains borrowUnknownRoot then ctx.Borrowers
            else
                let acc = System.Collections.Generic.HashSet<IRId>(ctx.ReadsAnything)
                for id in ids do
                    match ctx.ReadersOf.TryGetValue id with
                    | true, l -> for b in l do acc.Add b |> ignore
                    | _ -> ()
                Set.ofSeq acc
        affected |> Set.fold (fun (st: BorrowState) b ->
            if (st.AllLive || st.Live.Contains b) && not (st.Dirty.ContainsKey b) then
                let reads = match ctx.Reads.TryGetValue b with | true, r -> r | _ -> Set.empty
                { st with Dirty = st.Dirty.Add(b, (site, Set.intersect ids reads, kind)) }
            else st) s
let internal borrowBind (s: BorrowState) (b: IRId) =
    { s with Live = s.Live.Add b; Dirty = s.Dirty.Remove b }
let internal borrowJoin (a: BorrowState) (b: BorrowState) =
    { AllLive = a.AllLive || b.AllLive
      Live = Set.union a.Live b.Live
      Dirty = b.Dirty |> Map.fold (fun (acc: Map<_, _>) k v -> if acc.ContainsKey k then acc else acc.Add(k, v)) a.Dirty }
// Two cells of a traversal: kernel use, kernel write, operands again, kernel
// again (the operands' first read is the caller's walk).
// (`opUses` is computed only when something is dirty: a use with nothing dirty
// finds nothing)
let private borrowCells (ctx: BorrowCtx) (site: BorrowSite) (s: BorrowState) (uses: Set<IRId>) (writes: Set<IRId>) (opUses: unit -> Set<IRId>) (kind: string) =
    let span = site.Span
    borrowUse ctx s uses span
    let s1 = borrowWrite ctx s writes site kind
    if not s1.Dirty.IsEmpty then borrowUse ctx s1 (opUses ()) span
    borrowUse ctx s1 uses span
    borrowWrite ctx s1 writes site kind
// R4's single-traversal case for an UNNAMED uncomputed operand (an inline map,
// a join tree): it is read per cell, so a kernel write to what it reads is a
// write under a used borrower (R9: a traversal directly over STORED cells its
// kernel writes is in-place code, no borrow).
let private borrowInlineOperandRoot : IRId = System.Int32.MinValue + 8
// the "use" a printing value has at the end of the program (R5)
let private borrowPrintSpan : Blade.Ast.Span = { Blade.Ast.noSpan with StartLine = -1 }
let private borrowInlineCheck (ctx: BorrowCtx) (owner: IRCallable option) (site: BorrowSite) (operands: IRExpr list) (writes: Set<IRId>) =
    let names (op: IRExpr) =
        let acc = System.Collections.Generic.HashSet<IRId>(collectVarRefsIR op)
        iterIRExpr (fun n -> for b in borrowSplicedFrom ctx n do acc.Add b |> ignore) op
        Set.ofSeq acc
    if not writes.IsEmpty then
        for op in operands do
            if writeRulesIsDeferredForm op then
                let reads = ctx.ReadsOfExpr.Value owner op
                let hit =
                    writes.Contains borrowUnknownRoot || reads.Contains borrowUnknownRoot
                    || not (Set.intersect reads writes).IsEmpty
                if hit && ctx.HitKeys.Add((borrowInlineOperandRoot, site.Span)) then
                    ctx.Hits.Add { Borrower = borrowInlineOperandRoot; WriteSpan = site.Span; Site = site; Written = Set.intersect reads writes; WriteKind = "traversal"; UseSpan = site.Span; Printer = None; OperandNames = names op }

// Every binder an expression's evaluation may write (unordered): its
// assignments (a whole `v = e` writes `v`), its calls' writes, and what every
// callable it names may write when run (fail closed).
let private borrowWritesIn (ctx: BorrowCtx) (owner: IRCallable option) (e: IRExpr) : Set<IRId> =
    let acc = ref Set.empty
    let add (s: Set<IRId>) = acc.Value <- Set.union acc.Value s
    iterIRExpr (fun n ->
        match n with
        | IRAssign (IRVar (id, _), _) -> add (Set.singleton id)
        | IRAssign (t, _) -> add (borrowStorageOf ctx owner t)
        | IRAppAt (f, args, _, _) -> let (_, wr, _) = borrowCallEffects ctx owner f args in add wr
        | IRApplyCombinator info ->
            for k in borrowKernelsOf ctx owner info.Kernel do add (borrowKernelOperandWrites ctx owner k info.Arrays)
        | IRVar (id, _) when ctx.Funcs.ContainsKey id -> add (borrowExtWritesOf ctx (ctx.Funcs[id]))
        | _ -> ()) e
    acc.Value

let private borrowSiteAt (span: Blade.Ast.Span) : BorrowSite = { Span = span; Store = fun _ -> None }
// THE STORE of a refused traversal write (BorrowSite.Store): the first
// assignment or call in `e` that writes one of `ids`, a callable it runs
// followed into its body (a kernel's written `mut` parameter there stands for
// the operand it is applied to). Read only for a refusal, never for a verdict.
let rec private borrowStoreIn (ctx: BorrowCtx) (seen: Set<IRId>) (owner: IRCallable option) (ids: Set<IRId>) (e: IRExpr) : Blade.Ast.Span option =
    let meets (s: Set<IRId>) =
        not s.IsEmpty && (s.Contains borrowUnknownRoot || ids.Contains borrowUnknownRoot || not (Set.intersect s ids).IsEmpty)
    let mutable found = None
    let stop (loc: SrcLoc) = if found.IsNone && loc.Span.StartLine > 0 then found <- Some loc.Span
    visitTopDown (fun n ->
        if found.IsSome then false
        else
            match n with
            | IRAssignAt (t, _, loc) ->
                if meets (match t with IRVar (id, _) -> Set.singleton id | _ -> borrowStorageOf ctx owner t) then stop loc
            | IRAppAt (f, args, _, loc) ->
                let (_, writes, _) = borrowCallEffects ctx owner f args
                if meets writes then stop loc
            | IRApplyCombinator info ->
                found <- borrowKernelStore ctx seen owner (borrowKernelsOf ctx owner info.Kernel) info.Arrays ids
            | IRVar (id, _) when ctx.Funcs.ContainsKey id && not (seen.Contains id) && meets (borrowExtWritesOf ctx (ctx.Funcs[id])) ->
                let k = ctx.Funcs[id]
                found <- borrowStoreIn ctx (seen.Add id) (Some k) ids k.Body
            | _ -> ()
            found.IsNone) e
    found
and private borrowKernelStore (ctx: BorrowCtx) (seen: Set<IRId>) (owner: IRCallable option) (kernels: IRCallable list) (arrays: IRExpr list) (ids: Set<IRId>) : Blade.Ast.Span option =
    kernels |> List.tryPick (fun k ->
        if seen.Contains k.Id then None
        else
            let handed =
                List.zip (List.truncate arrays.Length k.Params) (List.truncate k.Params.Length arrays)
                |> List.filter (fun (p, a) ->
                    ctx.Wj.Written.Contains p.VarId
                    && (k.Params.Length <> arrays.Length || not (Set.intersect (borrowStorageOf ctx owner a) ids).IsEmpty))
                |> List.map (fun (p, _) -> p.VarId)
            borrowStoreIn ctx (seen.Add k.Id) (Some k) (Set.union ids (Set.ofList handed)) k.Body)
// The site of a traversal's cells: the declaration running it, the store in
// one of its kernels or (a fold) its seed.
let private borrowTraversalSite (ctx: BorrowCtx) (owner: IRCallable option) (span: Blade.Ast.Span) (kernels: IRCallable list) (arrays: IRExpr list) (seeds: IRExpr list) : BorrowSite =
    { Span = span
      Store = fun ids ->
        match borrowKernelStore ctx Set.empty owner kernels arrays ids with
        | Some s -> Some s
        | None -> seeds |> List.tryPick (borrowStoreIn ctx Set.empty owner ids) }

// THE WALK of one scope, in evaluation order (formalism 10.2).
let rec private borrowWalk (ctx: BorrowCtx) (owner: IRCallable option) (span: Blade.Ast.Span) (s: BorrowState) (e: IRExpr) : BorrowState =
    let walk = borrowWalk ctx owner span
    let walkAll (st: BorrowState) (xs: IRExpr list) = xs |> List.fold walk st
    // a spliced copy of a named uncomputed value is a use of that name (looked
    // up only when something is dirty: a use with nothing dirty finds nothing)
    if not s.Dirty.IsEmpty then
        for b in borrowSplicedFrom ctx e do borrowUse ctx s (borrowMentionsOf ctx b) span
    match e with
    // R8: an extent / rank read that evaluates nothing
    | IRExtent _ | IRRank _ when borrowExtentFree ctx.Deferred ctx.Wj.Walk.Lets owner e -> s
    | IRVar (id, ty) ->
        if ctx.Funcs.ContainsKey id || borrowIsFnType ty then s
        else
            borrowUse ctx s (borrowMentionsOf ctx id) span
            s
    | IRLet (id, v, b) ->
        let s1 = if ctx.Deferred.Contains id then borrowWalkDeferredValue ctx owner span s v else walk s v
        let s2 = if ctx.Borrowers.Contains id then borrowBind s1 id else s1
        walk s2 b
    | IRAssignAt (t, v, _) ->
        let s1 = walk s v
        let s2 = borrowWalkTarget ctx owner span s1 t
        let (ids, kind) =
            match t with
            | IRVar (id, _) -> (Set.singleton id, "rebind")
            | _ -> (borrowStorageOf ctx owner t, "write")
        borrowWrite ctx s2 ids (borrowSiteAt (writeNodeSpan span e)) kind
    | IRIf (c, t, f) ->
        let s1 = walk s c
        borrowJoin (walk s1 t) (walk s1 f)
    | IRMatch (sc, cases) ->
        let s1 = walk s sc
        let (sAcc, outs) =
            cases |> List.fold (fun (acc: BorrowState, outs) cs ->
                let sg = match cs.Guard with Some g -> walk acc g | None -> acc
                (borrowJoin acc sg, walk sg cs.Body :: outs)) (s1, [])
        (match outs with
         | [] -> sAcc
         | o :: rest -> rest |> List.fold borrowJoin o)
    // an anonymous range evaluates its bounds (the expressions its type carries)
    | IRRange (_, off) -> walkAll s (Optimize.embeddedExtentExprs e @ Option.toList off)
    // a fold: its operand, its seed, then the cells (formalism 10.2: a seed runs
    // before the cells are folded)
    | IRReduce (a, k, init) -> borrowWalkFold ctx owner span s a k (Option.toList init)
    | IRReduceCompute (a, k, init) -> borrowWalkFold ctx owner span s a k [ init ]
    | IRForRange (_, lo, hi, body) ->
        let s1 = walkAll s [ lo; hi ]
        let s2 = walk s1 body
        let sameDirty = s2.Dirty.Count = s1.Dirty.Count && (s2.Dirty |> Map.forall (fun k _ -> s1.Dirty.ContainsKey k))
        let s3 = if sameDirty then s2 else walk s2 body
        borrowJoin s1 (borrowJoin s2 s3)
    | IRAppAt (f, args, _, loc) ->
        let callSite = borrowSiteAt (if loc.Span.StartLine > 0 then loc.Span else span)
        let s1 = match f with IRVar _ | IRParam _ | IRObjectFor _ -> s | _ -> walk s f
        let s2 = walkAll s1 args
        let (uses, writes, repeat) = borrowCallEffects ctx owner f args
        if repeat then borrowCells ctx callSite s2 uses writes (fun () -> borrowRefMentions ctx owner args) "call"
        else
            borrowUse ctx s2 uses span
            borrowWrite ctx s2 writes callSite "call"
    // loop objects and function values held, not run
    | IRMethodFor _ | IRObjectFor _ | IRComposeObj _ | IRComposeMeth _ | IRCompose _ | IRReynolds _ -> s
    | IRApplyCombinator info ->
        let operands =
            (match info.Loop with
             | IRMethodFor mi -> mi.Arrays
             | IRObjectFor _ -> []
             | l -> [ l ]) @ info.Arrays
        let kernels =
            borrowKernelsOf ctx owner info.Kernel
            @ (match info.Loop with IRObjectFor oi -> borrowKernelsOf ctx owner oi.Kernel | _ -> [])
        let s1 = walkAll s operands
        let uses = kernels |> List.fold (fun a k -> Set.union a (borrowMentionsOf ctx k.Id)) Set.empty
        let writes =
            kernels |> List.fold (fun a k ->
                Set.union a (Set.union (borrowExtWritesOf ctx k) (borrowKernelOperandWrites ctx owner k info.Arrays))) Set.empty
        let site = borrowTraversalSite ctx owner span kernels info.Arrays []
        borrowInlineCheck ctx owner site operands writes
        borrowCells ctx site s1 uses writes (fun () -> borrowRefMentions ctx owner operands) "kernel"
    | IRComposeApply info ->
        let kernels =
            match wjCompositionOfLocal ctx.Wj Set.empty info.Composition with
            | Some comp -> collectVarRefsIR comp |> Set.toList |> List.choose (fun id -> Map.tryFind id ctx.Funcs)
            | None -> borrowKernelsOf ctx owner info.Composition
        let s1 = walkAll s info.InputArrays
        let uses =
            kernels |> List.fold (fun a k -> Set.union a (borrowMentionsOf ctx k.Id)) (borrowRefMentions ctx owner [ info.Composition ])
        let writes =
            kernels |> List.fold (fun a k -> Set.union a (borrowExtWritesOf ctx k)) Set.empty
            |> Set.union (match kernels with k0 :: _ -> borrowKernelOperandWrites ctx owner k0 info.InputArrays | [] -> Set.empty)
        let site = borrowTraversalSite ctx owner span kernels info.InputArrays []
        borrowInlineCheck ctx owner site info.InputArrays writes
        borrowCells ctx site s1 uses writes (fun () -> borrowRefMentions ctx owner info.InputArrays) "kernel"
    // structural: members evaluated left to right, callables only held
    | IRTuple _ | IRStructLit _ | IRArrayLit _ | IRTupleCons _ | IRSequence _ -> walkAll s (childrenOf e)
    // EVERY OTHER FORM (no wildcard: a form added later is an incomplete-match
    // warning here until it is classified): its children left to right, and a
    // callable child is a kernel it runs per cell (fail closed). Leaves, scalar
    // operations, views, eager array operations, wrappers evaluated in place,
    // effects and markers all read this way.
    | IRLit _ | IRParam _ | IRExtent _ | IRRank _ | IRIndex _ | IRCurry _ | IRContains _
    | IRBinOp _ | IRUnaryOp _ | IRComplex _ | IRFma _ | IRRandAt _ | IRTupleProj _ | IRFieldAccess _
    | IRTupleDecons _ | IRPure _ | IRPolyIndex _ | IRPolyTail _ | IRProdSum _ | IRCompute _ | IRGuard _
    | IRChoice _ | IRBind _ | IRParallel _ | IRFusion _ | IRFallback _ | IRArrayProduct _ | IRFunctorMap _
    | IRReplicate _ | IRZip _ | IRAlign _ | IRMask _ | IRFiltered _ | IRIntersect _ | IRUnion _ | IRUnique _ | IRSort _
    | IRStack _ | IRJoin _ | IRSubset _ | IRTranspose _ | IRDecompact _ | IRGram _ | IRGramApply _ | IRMatmul _ | IREigh _
    | IRSolve _ | IRLu _ | IRLuSolve _ | IRArrayNegate _ | IRArrayConjugate _ | IRReverse _ | IRShift _
    | IRDiag _ | IRGroupBy _ | IRGroupKeys _ | IRGroupBucket _ | IRGroupSizes _ | IRUngroup _ | IRUngroupGrid _
    | IRUngroupRows _ | IRDisplayEmit _ | IRDisplayJson _ | IRDisplayNum _ | IRDisplayStr _ | IRSegments _
    | IRSegmentsGrid _ | IRVirtualReverse _ | IRHaloUnhash _ | IRArity _ | IRNth | IRZero _ | IRUnseededSeed _ | IRNonEmptySeed _
    | IRUninit _ | IRBeginPoolScope _ | IRReleasePools _ | IRSparseKeys _ | IROrbitClass _ | IROpaqueExtent
    | IRRaggedLookup _ | IRCompoundMask _ | IRCompoundProject _ | IRConstraintCheck _ | IRBreakIf _
    | IRReplayRow _ ->
        let kids = childrenOf e
        let kernels = kids |> List.collect (borrowKernelsOf ctx owner)
        if kernels.IsEmpty then walkAll s kids
        else
            let others = kids |> List.filter (fun k -> (borrowKernelsOf ctx owner k).IsEmpty)
            let s1 = walkAll s others
            let uses = kernels |> List.fold (fun a k -> Set.union a (borrowMentionsOf ctx k.Id)) Set.empty
            let writes = kernels |> List.fold (fun a k -> Set.union a (borrowExtWritesOf ctx k)) Set.empty
            let site = borrowTraversalSite ctx owner span kernels [] []
            borrowInlineCheck ctx owner site others writes
            borrowCells ctx site s1 uses writes (fun () -> borrowRefMentions ctx owner others) "kernel"
// A fold: the operand read, the seed, then two cells (a kernel naming no
// callable -- an operator section -- still re-reads the operand per cell).
and private borrowWalkFold (ctx: BorrowCtx) (owner: IRCallable option) (span: Blade.Ast.Span) (s: BorrowState) (a: IRExpr) (k: IRExpr) (seeds: IRExpr list) : BorrowState =
    let s1 = borrowWalk ctx owner span s a
    let s2 = seeds |> List.fold (borrowWalk ctx owner span) s1
    let kernels = borrowKernelsOf ctx owner k
    let uses = kernels |> List.fold (fun acc c -> Set.union acc (borrowMentionsOf ctx c.Id)) Set.empty
    let writes = kernels |> List.fold (fun acc c -> Set.union acc (borrowExtWritesOf ctx c)) Set.empty
    // the seed runs before the cells: what it writes, an inline operand read
    // per cell afterwards reads written (R4: "a kernel, seed or leg")
    let seedWrites = seeds |> List.fold (fun acc x -> Set.union acc (borrowWritesIn ctx owner x)) Set.empty
    let site = borrowTraversalSite ctx owner span kernels [] seeds
    // (the start of a plain range is evaluated once, ahead of the seed, and no cell reads it:
    // formalism 10.2, gap G209 and decision G601)
    let cells =
        a |> rewriteTopDown (fun n ->
            match n with
            | IRRange (ixs, Some _) when ixs |> List.forall (fun ix -> ix.IxKind = IxKPlain) -> ValueSome (IRRange (ixs, None))
            | _ -> ValueNone)
    borrowInlineCheck ctx owner site [ cells ] (Set.union writes seedWrites)
    borrowCells ctx site s2 uses writes (fun () -> borrowRefMentions ctx owner [ cells ]) "kernel"
// An assignment target: its subscripts are evaluated, its base is the write.
and private borrowWalkTarget (ctx: BorrowCtx) (owner: IRCallable option) (span: Blade.Ast.Span) (s: BorrowState) (t: IRExpr) : BorrowState =
    let walk = borrowWalk ctx owner span
    match t with
    | IRIndex (a, idxs, _) -> idxs |> List.fold walk (borrowWalkTarget ctx owner span s a)
    | IRCurry (a, i, _) -> walk (borrowWalkTarget ctx owner span s a) i
    | IRFieldAccess (a, _) | IRTupleProj (a, _, _) -> borrowWalkTarget ctx owner span s a
    | IRVar _ | IRParam _ -> s
    | other -> walk s other
// An uncomputed value at its binding evaluates nothing -- except the lets of
// a block-valued initializer, which run there (genLetChainBinding).
// WALKER: evaluator -- an uncomputed value runs only its block-initializer lets at binding; default s = "evaluates nothing here", safe because writing maps were forced at their let (G45 forceEffectfulModuleLets, S2) and reads are charged at uses
and private borrowWalkDeferredValue (ctx: BorrowCtx) (owner: IRCallable option) (span: Blade.Ast.Span) (s: BorrowState) (v: IRExpr) : BorrowState =
    match v with
    | IRLet (id, x, b) ->
        let s1 = if ctx.Deferred.Contains id then borrowWalkDeferredValue ctx owner span s x else borrowWalk ctx owner span s x
        let s2 = if ctx.Borrowers.Contains id then borrowBind s1 id else s1
        borrowWalkDeferredValue ctx owner span s2 b
    | _ -> s

// THE UNPROVED-DETACHED SITES (review F1). The storage walk (swStorageAt's
// `IRCompute x` arm) and MENTIONS' edges (borrowValueSuccs' `IRCompute _`)
// answer "fresh storage, nothing reachable" for EVERY `<operand> |> compute`
// whose operand is not a name or a view they follow. That is proved only when
// the operand allocates its result (OptimizePrivateMemo.isProvedFreshOperandIn:
// a computed map or apply, an array literal, an allocating operation, a call
// of a callable proved fresh-returning -- the planner's own classification,
// one definition); a deferred module map named whole is evaluated into new
// storage too, and a guard / choice / fallback over such operands. Every other
// operand -- an `if` / `match` value, a block, a wrapper over an operand not
// proved fresh, a call not proved fresh, an unknown form -- may
// hand out EXISTING storage at run time (compute of anything but a bare name
// does not copy: the G364 family), so a write the judgment accepts may reach a
// map's inputs through it. The judgment's verdicts stay as they are (no new
// refusal this round); the sites are PUBLISHED with its facts, whether or not
// it ran, and the private memo's storage gate declines on them. Each site is
// named with the span of the declaration (binding or callable) holding it.
// (Its walk is the generic iterIRExpr over every binding value and body; the
// extents a type carries are scalar expressions, never an array compute.)
let private borrowUnprovedDetachedSites (deferred: Set<IRId>) (modules: IRModule list) (allFuncs: IRCallable list) (bodySpans: (IRCallable * Blade.Ast.Span) list) : (string * Blade.Ast.Span) list =
    let rec strip (e: IRExpr) = match e with IRCompute y -> strip y | e -> e
    let describe (x: IRExpr) =
        match x with
        | IRIf _ -> "(if ..) |> compute"
        | IRMatch _ -> "(match ..) |> compute"
        | IRLet _ -> "{ .. } |> compute"
        | IRChoice _ -> "(.. <|> ..) |> compute"
        | IRFallback _ -> "(.. <|:> ..) |> compute"
        | IRGuard _ -> "guard(..) |> compute"
        | IRBind _ -> "(.. >>= ..) |> compute"
        | IRSequence _ -> "(..; ..) |> compute"
        | IRApp _ | IRAppAt _ -> "a call's result |> compute"
        | _ -> "(..) |> compute"
    // candidates: the operands the walk's default answers for, not already
    // fresh by the shared base classification with no callable proved
    let candidates = ResizeArray<IRExpr * Blade.Ast.Span>()
    let scan (span: Blade.Ast.Span) (root: IRExpr) =
        iterIRExpr (fun n ->
            match n with
            | IRCompute x ->
                (match strip x with
                 | IRVar (id, _) when deferred.Contains id -> ()
                 | IRVar _ | IRParam _ | IRIndex _ | IRCurry _ | IRTupleProj _ | IRFieldAccess _ | IRPure _ -> ()
                 | s when IR.isFreshPoolFormWith (fun _ -> false) s -> ()
                 | s -> candidates.Add((s, span)))
            | _ -> ()) root
    for m in modules do
        for b in m.Bindings do
            let span = IR.declSpanOf b.Name
            scan span b.Value
    let spanOf = bodySpans |> List.map (fun (c, s) -> (c.Id, s)) |> Map.ofList
    for c in allFuncs do
        let span = Map.tryFind c.Id spanOf |> Option.defaultValue Blade.Ast.noSpan
        scan span c.Body
    if candidates.Count = 0 then []
    else
        // the full proof (the least fixpoint over callables) only when some
        // candidate needs it
        let proved = OptimizePrivateMemo.isProvedFreshOperandIn modules allFuncs
        // WIDENED (the lead's cost rule; tuples/068): an identity wrapper -- a
        // guard, a bind, `pure` -- and a choice / fallback hand out one of their
        // operands, so they allocate when every such operand does (a deferred
        // map named whole is evaluated into new storage: `guard(true, gg) |>
        // compute` is fresh, `guard(c, xs) |> compute` may be xs itself)
        // WALKER: whitelist -- the value-carrying operands of the identity wrappers and of a choice / fallback; default false = "not proved fresh", safe because the site is then published and the memo's storage gate declines
        let rec freshish (x: IRExpr) =
            proved x
            || (match x with
                | IRGuard (_, a) | IRBind (a, _) | IRPure a -> freshish a
                | IRChoice (l, r) | IRFallback (l, r) -> freshish l && freshish r
                | _ -> false)
        candidates |> Seq.filter (fun (s, _) -> not (freshish s)) |> Seq.map (fun (s, span) -> (describe s, span)) |> List.ofSeq

// THE TABLES and the walks (the census, item 1: the hits, nothing refused).
// (`printing` is computed only when there is something to judge; `bodySpans`
// is every callable of `allFuncs`, in order, with the span its refusal reports
// -- the write rules' sites already hold it)
// (judgeBorrows below is the entry: it decides first whether there is anything
// to judge, so a program that writes nothing never runs -- nor compiles -- this)
let internal judgeBorrowsTables (part: string -> unit) (splices: SpliceTable) (printing: unit -> Set<IRId>) (wj: WriteJudgment) (modules: IRModule list) (allFuncs: IRCallable list) (bodySpans: (IRCallable * Blade.Ast.Span) list) (deferred: Set<IRId>) : BorrowHit list =
    let w = wj.Walk
    let funcs = wj.Funcs
    let typeOfBinder (id: IRId) =
        match w.BindingById.TryFind id with
        | Some b -> Some b.Type
        | None ->
            match w.Lets.TryGetValue id with
            | true, v -> (try Some (typeOf v) with _ -> None)
            | _ -> None
    let borrowers = deferred |> Set.filter (fun id -> match typeOfBinder id with Some t -> borrowHoldsArray t | None -> false)
    part "setup: borrowers"
    // the callable whose body binds a local let
    let letOwner = System.Collections.Generic.Dictionary<IRId, IRCallable>()
    for f in allFuncs do
        for r in wj.WithExtents f.Body do
            iterIRExpr (fun n -> match n with IRLet (id, _, _) -> letOwner[id] <- f | _ -> ()) r
    part "setup: let owners"
    let ownerOf (id: IRId) = match letOwner.TryGetValue id with | true, f -> Some f | _ -> None
    let refsOf (owner: IRCallable option) (e: IRExpr) = borrowRefsWith wj deferred owner e
    let ctx : BorrowCtx =
        { Wj = wj; Borrowers = borrowers; Deferred = deferred; Funcs = funcs
          Reads = System.Collections.Generic.Dictionary<IRId, Set<IRId>>()
          ReadersOf = System.Collections.Generic.Dictionary<IRId, ResizeArray<IRId>>()
          ReadsAnything = System.Collections.Generic.HashSet<IRId>()
          Mentions = System.Collections.Generic.Dictionary<IRId, Set<IRId>>()
          ExtWrites = System.Collections.Generic.Dictionary<IRId, Set<IRId>>()
          StorageCache = System.Collections.Generic.Dictionary<IRId * IRId, Set<IRId>>()
          Hits = ResizeArray<BorrowHit>()
          HitKeys = System.Collections.Generic.HashSet<IRId * Blade.Ast.Span>()
          ReadsOfExpr = ref (fun _ _ -> Set.empty)
          Splices = splices
          Origins = wj.Origins }
    // ---- MENTIONS: the transparent edges, reversed, from every borrower ----
    // A spliced copy of a named map inside a value or a body is a reference to
    // that name (SpliceTable): an edge like the name itself. One visit gathers
    // both, the names a root reads and the binders of the copies in it.
    let hasSplices = splices.Copies.Count > 0
    let refsAndSplices (owner: IRCallable option) (e: IRExpr) =
        let refs = System.Collections.Generic.HashSet<IRId>()
        let spliced = System.Collections.Generic.HashSet<IRId>()
        borrowVisit wj deferred owner e (fun n ->
            match n with IRVar (id, _) -> refs.Add id |> ignore | _ -> ()
            if hasSplices then for b in borrowSplicedFrom ctx n do spliced.Add b |> ignore)
        (Set.ofSeq refs, spliced)
    let tSucc = System.Collections.Generic.Dictionary<IRId, Set<IRId>>()
    let splicedInLets = ResizeArray<IRId * System.Collections.Generic.HashSet<IRId>>()
    for KeyValue (id, v) in w.Lets do
        let owner = ownerOf id
        tSucc[id] <-
            if deferred.Contains id then
                let (refs, spliced) = refsAndSplices owner v
                if spliced.Count > 0 then splicedInLets.Add((id, spliced))
                refs
            else borrowValueSuccs w (fun x -> refsOf owner x |> Set.toList) (Some id) v |> Set.ofList
    part "setup: mentions: lets"
    for f in allFuncs do
        let (refs, spliced) = refsAndSplices (Some f) f.Body
        let s = Set.union refs (f.Captures |> List.map _.Id |> Set.ofList)
        tSucc[f.Id] <- if spliced.Count > 0 then Set.union s (Set.ofSeq spliced) else s
    // (the lets' copies after the bodies, as a separate pass over the lets
    // added them)
    for (id, spliced) in splicedInLets do tSucc[id] <- Set.union (tSucc[id]) (Set.ofSeq spliced)
    part "setup: mentions: bodies and splices"
    let rev = System.Collections.Generic.Dictionary<IRId, ResizeArray<IRId>>()
    for KeyValue (n, ss) in tSucc do
        for m in ss do
            match rev.TryGetValue m with
            | true, l -> l.Add n
            | _ -> rev[m] <- ResizeArray [ n ]
    let mentionAcc = System.Collections.Generic.Dictionary<IRId, System.Collections.Generic.HashSet<IRId>>()
    for b in borrowers do
        let seen = System.Collections.Generic.HashSet<IRId>([ b ])
        let queue = System.Collections.Generic.Queue<IRId>([ b ])
        while queue.Count > 0 do
            let n = queue.Dequeue()
            (match mentionAcc.TryGetValue n with
             | true, s -> s.Add b |> ignore
             | _ -> mentionAcc[n] <- System.Collections.Generic.HashSet<IRId>([ b ]))
            match rev.TryGetValue n with
            | true, ps -> for p in ps do if seen.Add p then queue.Enqueue p
            | _ -> ()
    for KeyValue (n, s) in mentionAcc do ctx.Mentions[n] <- Set.ofSeq s
    part "setup: mentions: closure"
    // ---- READS: direct reads and storage roots, closed over the same edges ----
    let isNode (id: IRId) = funcs.ContainsKey id || w.Lets.ContainsKey id
    let isTransparent (id: IRId) =
        funcs.ContainsKey id || deferred.Contains id
        || (match tSucc.TryGetValue id with | true, s -> not s.IsEmpty | _ -> false)
    let directOfExpr (withExt: bool) (self: IRId option) (owner: IRCallable option) (e: IRExpr) =
        let refs =
            let r = System.Collections.Generic.HashSet<IRId>()
            borrowVisitWith withExt wj deferred owner e (fun n -> match n with IRVar (id, _) -> r.Add id |> ignore | _ -> ())
            Set.ofSeq r
        let acc = System.Collections.Generic.HashSet<IRId>(refs)
        borrowVisitWith withExt wj deferred owner e (fun n ->
            match n with
            | IRVar (rid, _) when not (funcs.ContainsKey rid) && w.HoldsStorage n ->
                for x in borrowStorageOf ctx owner n do acc.Add x |> ignore
            | IRParam _ when w.HoldsStorage n ->
                for x in borrowStorageOf ctx owner n do acc.Add x |> ignore
            | _ -> ())
        let succ = refs |> Set.toList |> List.filter (fun r -> Some r <> self && isNode r && isTransparent r)
        (Set.ofSeq acc, succ)
    let directCache = System.Collections.Generic.Dictionary<IRId, Set<IRId> * IRId list>()
    let direct (id: IRId) =
        match directCache.TryGetValue id with
        | true, r -> r
        | _ ->
            let res =
                match Map.tryFind id funcs with
                | Some f -> directOfExpr true (Some id) (Some f) f.Body
                | None -> directOfExpr true (Some id) (ownerOf id) (w.Lets[id])
            directCache[id] <- res
            res
    // the closure from a start (its direct reads, its successors)
    let closeReads (d0: Set<IRId>) (succ0: IRId list) =
        let seen = System.Collections.Generic.HashSet<IRId>(succ0)
        let stack = System.Collections.Generic.Stack<IRId>(succ0)
        let acc = System.Collections.Generic.HashSet<IRId>(d0)
        while stack.Count > 0 do
            let n = stack.Pop()
            let (d, succ) = direct n
            for x in d do acc.Add x |> ignore
            for m in succ do if seen.Add m then stack.Push m
        Set.ofSeq acc
    // an INLINE operand's per-cell reads: the extents its types carry (a range
    // bound) are evaluated once, where the operand is, not per cell
    ctx.ReadsOfExpr.Value <- (fun owner e -> let (d, succ) = directOfExpr false None owner e in closeReads d succ)
    for b in borrowers do
        let (d0, succ0) = direct b
        let reads = closeReads d0 succ0
        ctx.Reads[b] <- reads
        if reads.Contains borrowUnknownRoot then ctx.ReadsAnything.Add b |> ignore
        for x in reads do
            match ctx.ReadersOf.TryGetValue x with
            | true, l -> l.Add b
            | _ -> ctx.ReadersOf[x] <- ResizeArray [ b ]
    part "setup: reads"
    // ---- EXTW: what a call of each callable may write, a fixpoint ----
    let directWrites = System.Collections.Generic.Dictionary<IRId, Set<IRId> * IRCallable list>()
    for c in allFuncs do
        let acc = System.Collections.Generic.HashSet<IRId>()
        let callees = ResizeArray<IRCallable>()
        let owner = Some c
        let ownParams = writeRulesParamNamesOf owner
        let addStorage (a: IRExpr) = for x in borrowStorageOf ctx owner a do acc.Add x |> ignore
        for r in wj.WithExtents c.Body do
            iterIRExpr (fun n ->
                match n with
                | IRAssign (IRVar (id, _), _) -> acc.Add id |> ignore
                | IRAssign (t, _) -> addStorage t
                | IRAppAt (IRObjectFor oi, args, _, _) ->
                    for k in borrowKernelsOf ctx owner oi.Kernel do
                        callees.Add k
                        for x in borrowKernelOperandWrites ctx owner k args do acc.Add x |> ignore
                | IRAppAt (f, args, _, _) ->
                    (match w.Resolve f with
                     | Some g ->
                         callees.Add g
                         List.zip (List.truncate args.Length g.Params) (List.truncate g.Params.Length args)
                         |> List.iter (fun (p, a) -> if wj.Written.Contains p.VarId && w.HoldsStorage a then addStorage a)
                     | None ->
                         let unknownCallee =
                             match f with
                             | IRVar _ -> true
                             | IRParam (nm, _, _) -> ownParams.Contains nm
                             | _ -> true
                         if unknownCallee then
                             callees.AddRange(swFnValueCandidates w owner f None)
                             for a in args do if w.HoldsStorage a then addStorage a)
                | IRApplyCombinator info ->
                    for k in borrowKernelsOf ctx owner info.Kernel do
                        for x in borrowKernelOperandWrites ctx owner k info.Arrays do acc.Add x |> ignore
                | IRVar (id, _) when funcs.ContainsKey id -> callees.Add (funcs[id])
                | _ -> ()) r
        directWrites[c.Id] <- (Set.ofSeq acc, List.ofSeq callees |> List.distinctBy _.Id)
    part "setup: callable writes: direct"
    let mutable changed = true
    while changed do
        changed <- false
        for c in allFuncs do
            let (d, callees) = directWrites[c.Id]
            let all = callees |> List.fold (fun a g -> Set.union a (borrowExtWritesOf ctx g)) d
            let ext = all |> Set.filter (fun id -> id = borrowUnknownRoot || not (wjOwnedBy wj c id))
            if ext <> borrowExtWritesOf ctx c then
                ctx.ExtWrites[c.Id] <- ext
                changed <- true
    part "setup: callable writes: fixpoint"
    // ---- THE WALKS: module statements in module order, then every body ----
    let mutable st : BorrowState = { AllLive = false; Live = Set.empty; Dirty = Map.empty }
    for m in modules do
        // a compiler-made binding (a destructuring's hidden tuple) records no
        // span: it takes the span of the next binding that does (the
        // destructured names, which the same declaration records)
        let spans = m.Bindings |> List.map (fun b -> IR.declSpanOf b.Name) |> Array.ofList
        for i in spans.Length - 2 .. -1 .. 0 do
            if spans[i].StartLine = 0 then spans[i] <- spans[i + 1]
        for (i, b) in List.indexed m.Bindings do
            let span = spans[i]
            st <-
                if deferred.Contains b.Id then borrowWalkDeferredValue ctx None span st b.Value
                else borrowWalk ctx None span st b.Value
            if borrowers.Contains b.Id then st <- borrowBind st b.Id
    // R5 (the owner, 2026-11-23): PRINTING IS A USE. A top-level uncomputed value
    // that prints (borrowPrintingClasses: the print rule's module-level forcing
    // uses, closed over alias classes) is used at the END of the program.
    part "walk: module"
    // (a printing value's own use first -- "it prints" --, then what each one
    // reads -- "`p`, which reads it, prints" --: the hit table keeps the first
    // reason a borrower meets for one write)
    let printers = printing () |> Set.filter borrowers.Contains
    part "printing classes"
    borrowUse ctx st printers borrowPrintSpan
    for p in printers do
        borrowUseBy (Some p) ctx st (Set.remove p (borrowMentionsOf ctx p)) borrowPrintSpan
    for (f, fspan) in bodySpans do
        borrowWalk ctx (Some f) fspan { AllLive = true; Live = Set.empty; Dirty = Map.empty } f.Body |> ignore
    // (the result is a local, not a call in tail position: a method with loops
    // and an explicit tail call is compiled fully optimized at its first call,
    // the most expensive JIT there is, for code that runs once)
    // the judgment's own tables, for the private memo's condition 5 (lead ruling L19)
    part "walk: bodies"
    let unproved = borrowUnprovedDetachedSites deferred modules allFuncs bodySpans
    part "census: unproved detached"
    Blade.OptimizePlans.publishBorrowFacts
        { Judged = true; Borrowers = borrowers; Callables = allFuncs |> List.map _.Id |> Set.ofList
          Mentions = ctx.Mentions |> Seq.map (fun kv -> (kv.Key, kv.Value)) |> Map.ofSeq
          UnprovedDetached = unproved }
    let hits = List.ofSeq ctx.Hits
    part "facts published"
    hits
let private judgeBorrows (part: string -> unit) (splices: SpliceTable) (printing: unit -> Set<IRId>) (wj: WriteJudgment) (modules: IRModule list) (allFuncs: IRCallable list) (bodySpans: (IRCallable * Blade.Ast.Span) list) (deferred: Set<IRId>) : BorrowHit list =
    // nothing written and nothing rebound: nothing to judge (a scalar rebinding
    // writes no storage, so only the rebinding table sees it)
    if wj.Written.Count = 0 && wj.Walk.Rebinds.Count = 0 then
        part "nothing written"
        Blade.OptimizePlans.publishBorrowFacts
            { Judged = false; Borrowers = Set.empty; Callables = Set.empty; Mentions = Map.empty
              // (the same census: a program the judgment did not run on hides no site)
              UnprovedDetached = borrowUnprovedDetachedSites deferred modules allFuncs bodySpans }
        []
    else judgeBorrowsTables part splices printing wj modules allFuncs bodySpans deferred

// THE REFUSAL (lead ruling R1): BL4005 at the write, naming the written
// storage, the borrower and its later use, with both remedies.
let private borrowRefusal (wj: WriteJudgment) (bindingById: Map<IRId, IRBinding>) (h: BorrowHit) : Blade.Diagnostics.Diagnostic =
    let named =
        h.Written |> Set.toList |> List.choose (fun id ->
            match bindingById.TryFind id with
            | Some b when not (b.Name.StartsWith "__") -> Some $"`{b.Name}`"
            | Some _ -> None
            | None ->
                match wj.Walk.ParamOwners.TryGetValue id with
                | true, (c, i) -> Some $"the parameter `{c.Params[i].Name}`"
                | _ -> None)
    let storage =
        if not named.IsEmpty then String.concat ", " named
        elif h.Written.Contains borrowUnknownRoot then "storage whose provenance could not be traced (fail closed)"
        else "an array"
    let at =
        if h.UseSpan.StartLine = -1 then
            match h.Printer |> Option.bind bindingById.TryFind with
            | Some p -> $" (`{p.Name}`, which reads it, prints at the end of the program)"
            | None -> " (it prints at the end of the program)"
        elif h.UseSpan.StartLine > 0 then $" (at {h.UseSpan.StartLine}:{h.UseSpan.StartCol})" else ""
    let msg =
        if h.Borrower = borrowInlineOperandRoot then
            $"a write to {storage} during a traversal whose uncomputed operand reads it: the operand is read cell by cell while the kernel or the seed writes it, so its cells would depend on where each cell is evaluated (the borrow, formalism 10.2). Compute the operand before the traversal (`let c = <operand> |> compute`, a snapshot: a full copy) and traverse `c`, or move the write out of the kernel."
        else
            let (what, snapshot) =
                match bindingById.TryFind h.Borrower with
                | Some b -> ($"`{b.Name}`", $"`let c = {b.Name} |> compute`")
                | None -> ("an uncomputed value bound by a `let` inside a block or a function body", "`let c = <it> |> compute` at its `let`")
            $"a write to {storage} while {what}, an uncomputed value bound over it before the write, is still used after it{at}: binding an uncomputed array value makes the storage it reads read-only until its last use, so that it reads the same at its binding and at each use (the borrow, formalism 10.2). Either re-apply the loop object after the write instead of binding the value once (`let f = object_for(k)`, then `f <@> x` at each use: no extra memory, it reads the current cells), or take a snapshot before the write ({snapshot}: a full copy)."
    // a traversal's write is reported at its store (G305), the declaration that
    // runs the traversal a note; nothing written by name: any store counts
    let store = h.Site.Store (if h.Written.IsEmpty then Set.singleton borrowUnknownRoot else h.Written)
    let d =
        match store with
        | Some at when at <> h.WriteSpan ->
            Blade.Diagnostics.mkError "BL4005" Blade.Diagnostics.PhConstraints at msg
            |> Blade.Diagnostics.withNoteAt h.WriteSpan "the traversal that runs this write is in this declaration"
        | _ -> Blade.Diagnostics.mkError "BL4005" Blade.Diagnostics.PhConstraints h.WriteSpan msg
    // (a session places the write in a cell: the one that RUNS it, so a kernel
    // function of an earlier cell keeps the traversal's place)
    let sessionWrite = match store with Some at when Blade.Ast.spanContains h.WriteSpan at -> at | _ -> h.WriteSpan
    // THE PARTS AS DATA, for a NAMED top-level borrower (the only one a REPL
    // session can place in another cell; ReplSession rewords the refusal in
    // session terms from them, borrowSessionMessage below): role "borrower"
    // (its name, its `let`), "write" (the storage as the message names it, the
    // write) and "use" (the borrower, its later use; noSpan when the use is
    // the print at the end of the program). Never rendered.
    match bindingById.TryFind h.Borrower with
    | Some b when h.Borrower <> borrowInlineOperandRoot ->
        let useSpan = if h.UseSpan.StartLine > 0 then h.UseSpan else Blade.Ast.noSpan
        { d with
            Related =
                [ ({ Role = "borrower"; Subject = b.Name; Span = IR.declSpanOf b.Name } : Blade.Diagnostics.Related)
                  ({ Role = "write"; Subject = storage; Span = sessionWrite } : Blade.Diagnostics.Related)
                  ({ Role = "use"; Subject = b.Name; Span = useSpan } : Blade.Diagnostics.Related) ] }
    | _ -> d

/// Where each part of a refused write lies, in a REPL session's own terms
/// (ReplSession supplies them; each phrase is complete, e.g. "in this cell",
/// "in cell 2 (line 1)", "in an earlier input (`let g = ...`)").
type BorrowSessionPlaces =
    { /// where the write is
      Write: string
      /// where the borrower is bound
      Binding: string
      /// why it is still used after the write: "this cell reads it", ...
      Use: string
      /// where to compute it, and what to run again: "in this cell" /
      /// "in cell 2; run that cell again, then this one"
      ComputeIn: string }

/// THE REFUSAL IN A SESSION (D14, the owner's decision of 2026-11-30): a REPL or
/// notebook session judges its cells as one program, exactly the file's rule,
/// and this is the same refusal worded for a write, a borrower and a use that
/// lie in different cells. An uncomputed value is a deferred computation, not
/// stored numbers, so the remedies are the ones that hold in a session: compute
/// it where it is bound (re-running that cell rebinds it in place), or re-apply
/// the loop object. A snapshot taken after the fact (`let c = g |> compute`)
/// does not release the borrow while `g` itself is still used, so it is not
/// offered here. The file form (borrowRefusal) is unchanged.
let borrowSessionMessage (storage: string) (borrower: string) (p: BorrowSessionPlaces) : string =
    $"a write to {storage} {p.Write} while `{borrower}`, bound uncomputed {p.Binding}, is still used after it ({p.Use}): an uncomputed value is a deferred computation, not stored numbers -- `{borrower}` reads {storage} again wherever it is used, so the storage it reads is read-only until its last use (the borrow, formalism 10.2). Either compute it where it is bound (`let {borrower} = ... |> compute` {p.ComputeIn}), or re-apply the loop object after the write instead of binding the value once (`let f = object_for(k)`, then `f <@> x` at each use: it reads the current cells)."

// ---- if values over computed arrays -----------------------------------------
/// What the rule on `if` values reads, built once per run of the write rules.
type internal IfRuleCtx =
    { Funcs: Map<IRId, IRCallable>
      Lets: System.Collections.Generic.Dictionary<IRId, IRExpr>
      Deferred: Set<IRId>
      View: IRLift.DeferredView
      BindingById: Map<IRId, IRBinding>
      AliasClasses: Map<IRId, IRId list> }
let rec private ifRuleStripCompute (e: IRExpr) = match e with IRCompute x -> ifRuleStripCompute x | e -> e
// The deferred binders a piece of an arm READS: its references plus the
// captures of every callable it names (a kernel's capture is a force).
let private ifRuleReadsOf (ctx: IfRuleCtx) (n: IRExpr) : IRId list =
    let refs = collectVarRefsIR n
    let all =
        refs |> Set.fold (fun acc id ->
            match Map.tryFind id ctx.Funcs with
            | Some c -> c.Captures |> List.fold (fun a ci -> Set.add ci.Id a) acc
            | None -> acc) refs
    Set.intersect all ctx.Deferred |> Set.toList
// To the alias chain's end, no depth cutoff (gap G59); the visited set
// only guards it (an initializer names only earlier binders).
let rec private ifRuleComputationOf (ctx: IfRuleCtx) (seen: Set<IRId>) (id: IRId) =
    match ctx.Lets.TryGetValue id with
    | true, IRVar (src, _) when not (seen.Contains src) && ctx.Deferred.Contains src -> ifRuleComputationOf ctx (seen.Add id) src
    | true, v -> Some v
    | _ -> None
// The first deferred binder an arm would force, if any. A copy member
// (`m`, `m |> compute`, an inline map under compute) is admitted when its
// own computation reads no deferred binding.
let private ifRuleBadRead (ctx: IfRuleCtx) (e0: IRExpr) : IRId option =
    // WALKER: whitelist -- the first deferred binder an if arm forces; default = ifRuleReadsOf over the whole subtree (collectVarRefsIR + captures), the broadest answer, so the if rule refuses (BL6002)
    let rec badRead (e: IRExpr) : IRId option =
        match e with
        | IRIf (c, t, f) ->
            (match ifRuleReadsOf ctx c with
             | id :: _ -> Some id
             | [] -> badRead t |> Option.orElse (badRead f))
        | IRTuple es -> es |> List.tryPick badRead
        | m when (IRLift.deferredTupleMembersOf ctx.View m).IsSome -> (IRLift.deferredTupleMembersOf ctx.View m).Value |> List.tryPick badRead
        | e ->
            match ifRuleStripCompute e with
            | IRVar (id, ty) when ctx.Deferred.Contains id && writeRulesIsArrayTy ty ->
                (match ifRuleComputationOf ctx Set.empty id with
                 | Some v -> ifRuleReadsOf ctx v |> List.tryHead
                 | None -> None)
            | c when writeRulesIsDeferredForm c -> ifRuleReadsOf ctx c |> List.tryHead
            | other -> ifRuleReadsOf ctx other |> List.tryHead
    badRead e0
// The deferred binders a piece of an ARM forces when it is evaluated (gap
// G77): a positional / extent / membership / slice read, a whole-array call
// argument, a prodsum operand, an assignment's right-hand side, a fold over
// a deferred value-keyed wrapper (no fold form reads it cell by cell), a
// capture of a callable the arm names that is NOT read privately (the capture
// clause below), and a block-local ALIAS of a
// deferred binder (`let b = g`: a forcing use, formalism 10.2; decision-6
// round, S2's G77 block-alias entry). A fold or a map OVER a deferred map
// fuses and forces nothing, so it is not here.
// Whether a callable's deferred capture is read privately (see the capture
// clause of ifRuleForcingReads): a module binding, or a block-local
// uncomputed value whose value reads only module bindings and callables
// (whose own captures are such, transitively).
let private ifRuleCaptureReadPrivately (ctx: IfRuleCtx) (id: IRId) : bool =
    if ctx.BindingById.ContainsKey id then true
    else
        match ctx.Lets.TryGetValue id with
        | true, v ->
            let seen = System.Collections.Generic.HashSet<IRId>()
            let rec outerOnly (r: IRId) =
                if ctx.BindingById.ContainsKey r then true
                else
                    match Map.tryFind r ctx.Funcs with
                    | Some c -> not (seen.Add r) || c.Captures |> List.forall (fun cap -> outerOnly cap.Id)
                    | None -> false
            collectVarRefsIR v |> Set.forall outerOnly
        | _ -> false
let private ifRuleForcingReads (ctx: IfRuleCtx) (n: IRExpr) : IRId list =
    let out = ResizeArray<IRId>()
    let note (b: IRExpr) =
        match ifRuleStripCompute b with
        | IRVar (id, _) when ctx.Deferred.Contains id -> out.Add id
        | _ -> ()
    let isWrapper (b: IRExpr) =
        match ifRuleStripCompute b with
        | IRVar (id, _) when ctx.Deferred.Contains id ->
            (match ifRuleComputationOf ctx Set.empty id with
             | Some (IRChoice _ | IRFallback _) -> true
             | _ -> false)
        | _ -> false
    iterIRExpr (fun x ->
        match x with
        | IRIndex (a, _, _) | IRCurry (a, _, _)
        | IRExtent (a, _) | IRContains (a, _) -> note a
        | IRApp (_, args, _) -> args |> List.iter note
        | IRProdSum es -> es |> List.iter note
        | IRAssign (_, v) -> note v
        | IRLet (_, IRVar (id, _), _) when ctx.Deferred.Contains id -> out.Add id
        | IRReduce (a, _, _) when isWrapper a -> note a
        | _ -> ()) n
    // A callable the arm names (a kernel, a called closure) reads its deferred
    // captures PRIVATELY, where a call or a cell executes the read (formalism
    // 10.2, "A callable body reads privately"; ledger G382): that forces
    // nothing at the statement and cannot fail on a run that never executes
    // it, so it is no force of the arm -- for a module map, and for a map local
    // to a top-level block whose value reads only module bindings and
    // callables (the shape every lane serves privately). Any other block map a
    // callable captures is still forced where the closure is formed in the
    // C++ lane (a ledger row), so it stays a force here, fail closed.
    let refs = collectVarRefsIR n
    for id in refs do
        match Map.tryFind id ctx.Funcs with
        | Some c -> for ci in c.Captures do if ctx.Deferred.Contains ci.Id && not (ifRuleCaptureReadPrivately ctx ci.Id) then out.Add ci.Id
        | None -> ()
    out |> Seq.distinct |> List.ofSeq
// A let chain's lets and its final value, in order.
// WALKER: spine -- peels one IRLet chain; default ([], e) = "the chain's final value", which every caller judges as an ordinary expression
let rec private ifRulePeelLets (e: IRExpr) : (IRId * IRExpr) list * IRExpr =
    match e with
    | IRLet (id, v, b) ->
        let (rest, fin) = ifRulePeelLets b
        ((id, v) :: rest, fin)
    | e -> ([], e)
// A let chain the LOWERING made for ONE expression, not a block of
// statements: a checked index cast `(e : I)` (`let v = e; let _ =
// check(..); v`), or a recursive array's elaboration (`let buf = ..; ..;
// buf`: the chain's value is its FIRST let, the buffer, and one of its lets
// is the sweep, an IRForRange -- `let rec` is one statement; a fold
// elaborated into loops ends in its accumulator, not its first let, and is
// not one). Every other let chain counts as a user BLOCK, whose lets are
// statements (R1 (d)).
let private ifRuleIsCheckedCast (lets: (IRId * IRExpr) list) (fin: IRExpr) =
    match lets, fin with
    | (v, _) :: (_ :: _ as checks), IRVar (r, _) when r = v ->
        checks |> List.forall (fun (_, c) -> match c with IRConstraintCheck _ -> true | _ -> false)
    | _ -> false
let private ifRuleIsRecSweepChain (lets: (IRId * IRExpr) list) (fin: IRExpr) =
    match lets, fin with
    | (buf, _) :: _, IRVar (r, _) when r = buf ->
        lets |> List.exists (fun (_, v) -> match v with IRForRange _ -> true | _ -> false)
    | _ -> false
// The recursive arrays' SWEEPS of one root (by reference): the loops whose
// body is a let-rec step (the only loops the audit judges as steps).
// (WHOLE chains only: a suffix of a fold's chain, `let acc = s; ..; acc`,
// would look like one)
let private ifRuleRecSweeps (root: IRExpr) : System.Collections.Generic.HashSet<IRExpr> =
    let acc = System.Collections.Generic.HashSet<IRExpr>(HashIdentity.Reference)
    let rec visit (e: IRExpr) =
        match e with
        | IRLet _ ->
            let (lets, fin) = ifRulePeelLets e
            let isRec = ifRuleIsRecSweepChain lets fin
            for (_, v) in lets do
                match v with
                | IRForRange _ when isRec -> acc.Add v |> ignore
                | _ -> ()
                visit v
            visit fin
        | e -> childrenOf e |> List.iter visit
    visit root
    acc
// A user BLOCK: a let chain that is neither a checked cast nor a let rec's
// elaboration (above). Its lets, and its tail, are statements (R1 (d)).
let private ifRuleIsUserBlock (lets: (IRId * IRExpr) list) (fin: IRExpr) =
    not (ifRuleIsCheckedCast lets fin) && not (ifRuleIsRecSweepChain lets fin)
// A scalar value (its type peeled of unit and index-tag wrappers).
let private ifRuleIsScalar (e: IRExpr) =
    try (IRTotality.scalarElem (typeOf e)).IsSome
    with ex when not (Blade.Failure.mustSurface ex) -> false
// "cannot fail" is IRTotality's closed whitelist, nothing local.
let private ifRuleCannotFail (ctx: IfRuleCtx) (e: IRExpr) : bool =
    let resolve (f: IRExpr) = match f with IRVar (id, _) -> Map.tryFind id ctx.Funcs | _ -> None
    IRTotality.walk resolve ctx.View.ValueOf ctx.Deferred.Contains Map.empty Map.empty Set.empty Set.empty Set.empty e
    |> Result.isOk
// A recursive array's sweep `for v in lo..hi` (hi exclusive) RUNS ITS STEP
// AT LEAST ONCE exactly when both bounds are literal integer arithmetic and
// lo < hi -- a let rec over a static extent n >= 2 with the one base row
// `zero :: s` (sweep 1..n). Any other sweep (a dynamic bound: the `while`
// form's freeze epilogue) may run zero times.
let private ifRuleSweepRuns (lo: IRExpr) (hi: IRExpr) =
    match IRTotality.evalInt lo, IRTotality.evalInt hi with
    | Some l, Some h -> l < h
    | _ -> false
// A sweep body (one step) split at its FIRST `while` guard's break: the
// parts its first iteration evaluates unconditionally -- the lets up to the
// break, and the guard's own condition -- and the parts evaluated only
// while the guard holds (everything after the break). A body without a
// break is all first part.
let private ifRuleSplitStep (body: IRExpr) : IRExpr list * IRExpr list =
    let hasBreak (x: IRExpr) = existsIRExpr (fun n -> match n with IRBreakIf _ -> true | _ -> false) x
    let (lets, fin) = ifRulePeelLets body
    let rec go (acc: IRExpr list) (rest: (IRId * IRExpr) list) =
        match rest with
        | (_, IRBreakIf c) :: tail -> (List.rev (c :: acc), (tail |> List.map snd) @ [ fin ])
        | (_, v) :: tail when hasBreak v -> (List.rev acc, v :: (tail |> List.map snd) @ [ fin ])
        | (_, v) :: tail -> go (v :: acc) tail
        | [] -> if hasBreak fin then (List.rev acc, [ fin ]) else (List.rev (fin :: acc), [])
    go [] lets
// The deferred binders a statement FORCES at a position its evaluation
// always reaches (unless an earlier failure stops it): a read of the binder
// itself (`g(k)`, a curry, a slice, a subset, a membership test), the binder
// as a whole-array call argument, a prodsum operand; and only in an operand
// that runs unconditionally -- the LEFT side of `&&` / `||`, an `if`'s
// condition, a `match`'s scrutinee, a scalar guard's condition, a scalar
// choice's left operand, a lowering-made let chain's lets and result (a
// checked cast, a let rec; a user block's lets are regions of their own and
// count only for domination), a fold's seed, a
// sweep's bounds and, when the sweep runs its step at least once
// (ifRuleSweepRuns), its first step up to its `while` guard's break
// (ifRuleSplitStep). What BOTH arms of an `if` force, and what EVERY case of
// a `match` forces, counts too -- but for `unconditional`, ONLY when the
// condition (the scrutinee and every case guard) CANNOT FAIL (IRTotality):
// when it fails no arm is reached, and a force moved ahead of it would report
// a failure no evaluation reaches (R3; S2's b15 / b16). NOT a force: a
// `|> compute` COPY, a fold or a map over it (fused: it evaluates the
// computation but neither stores nor prints it), an extent, anything under a
// deferred computation, a kernel (a lifted callable: its capture is read where
// its body reads it) or a computation wrapper. Forcing one member of a module
// ALIAS CLASS forces the class (formalism 10.2).
//   unconditional = false: DOMINATION (seventh Codex look of W4B-A) -- what a
//     COMPLETED earlier statement forced (its condition did not fail, or the
//     program would not have reached the later one);
//   unconditional = true: U(S) (decision 6, S2 thread 1) -- what the
//     statement itself forces on every run that completes it.
let private ifRuleForcesOf (ctx: IfRuleCtx) (unconditional: bool) (e0: IRExpr) : Set<IRId> =
    let deferred = ctx.Deferred
    let headCounts (c: IRExpr) = not unconditional || ifRuleCannotFail ctx c
    let rec forces (e: IRExpr) : Set<IRId> =
        let note (b: IRExpr) =
            match b with
            | IRVar (id, _) when deferred.Contains id -> Set.singleton id
            | _ -> Set.empty
        let here =
            match e with
            | IRIndex (a, _, _) | IRCurry (a, _, _) | IRContains (a, _) -> note a
            | IRApp (_, args, _) -> args |> List.map note |> Set.unionMany
            | IRProdSum es -> es |> List.map note |> Set.unionMany
            | _ -> Set.empty
        let inter (xs: Set<IRId> list) = match xs with [] -> Set.empty | x :: rest -> List.fold Set.intersect x rest
        let kids =
            match e with
            | IRBinOp (_, (IRAnd | IROr), l, _, _) -> forces l
            | IRIf (c, t, f) -> Set.union (forces c) (if headCounts c then Set.intersect (forces t) (forces f) else Set.empty)
            | IRMatch (s, cases) ->
                let armsCount = headCounts s && cases |> List.forall (fun cs -> cs.Guard |> Option.forall headCounts)
                Set.union (forces s) (if armsCount then cases |> List.map (fun c -> forces c.Body) |> inter else Set.empty)
            // a chain, judged at its head: a user block's lets are statements of
            // their own (R1 (d)) that the LLVM lane still forces at the
            // enclosing region's start (ifRuleCheck), so for U(S) it forces
            // nothing; for domination, everything its lets and tail force
            | IRLet _ ->
                let (lets, fin) = ifRulePeelLets e
                if unconditional && ifRuleIsUserBlock lets fin then Set.empty
                else (lets |> List.map (snd >> forces) |> Set.unionMany) |> Set.union (forces fin)
            | IRForRange (_, lo, hi, body) ->
                let bounds = Set.union (forces lo) (forces hi)
                if ifRuleSweepRuns lo hi then Set.union bounds (fst (ifRuleSplitStep body) |> List.map forces |> Set.unionMany)
                else bounds
            | IRGuard (c, _) when ifRuleIsScalar e -> forces c
            | IRChoice (l, _) when ifRuleIsScalar e -> forces l
            | IRReduce (_, _, seed) -> seed |> Option.map forces |> Option.defaultValue Set.empty
            | IRReduceCompute (_, _, seed) -> forces seed
            | IRExtent _ -> Set.empty
            | IRGuard _ | IRSequence _ | IRReplicate _ | IRChoice _ | IRFallback _ -> Set.empty
            | e when writeRulesIsDeferredForm e -> Set.empty
            | e -> childrenOf e |> List.map forces |> Set.unionMany
        Set.union here kids
    forces e0
    |> Set.fold (fun acc id ->
        match ctx.AliasClasses.TryFind id with
        | Some cls -> cls |> List.fold (fun a m -> Set.add m a) acc
        | None -> Set.add id acc) Set.empty
let private ifRuleDominatingForces (ctx: IfRuleCtx) (e: IRExpr) : Set<IRId> = ifRuleForcesOf ctx false e
let private ifRuleUnconditionalForces (ctx: IfRuleCtx) (e: IRExpr) : Set<IRId> = ifRuleForcesOf ctx true e
// THE ADMISSION (decision 6; S2 thread 1, lead ruling L2): a forcing read of
// b in a CONDITIONAL position of top-level statement S is admitted iff b is
// in `forced` (what the statements and conditions before it definitely
// forced) or in U(S). Why it holds: on a run that completes S the reference
// reading forces b at its unconditional position, so b prints in every lane
// (R1 (a)); a lane that forces b at S's start instead reports, when S fails,
// a failure an admissible evaluation of S reaches (b's evaluation depends on
// nothing S computes; a write to its inputs inside S is the borrow rule's
// BL4005), and which failure S reports is not contract (R2). S is the
// REGION the walk gives (ifRuleCheck): a let of a block, or its tail, is a
// region of its own, so a read in one let is never admitted on a LATER let's
// force (both compiled lanes force a block's reads at the let that first
// reads them: a later let's failure would otherwise come first).
let private ifRuleAdmitted (ctx: IfRuleCtx) (stmt: IRExpr) (forced: Set<IRId>) : Set<IRId> =
    Set.union forced (ifRuleUnconditionalForces ctx stmt)
// The refusals at one node of the region walk below (`frame`, `stmt` and
// `forced` as there; `topLevel`: the root is module code, not a callable
// body): a deferred computation forced in a CONDITIONAL position of top-level
// code -- an `if` arm, a `match` case or guard, the right operand of a scalar
// `&&` / `||`, a scalar guard's body, a scalar choice's right operand, a
// recursive array's step that may not run (after a `while` guard's break, or
// in a sweep that may take no step) -- that the admission does not cover.
// The interpreter evaluates such a position only when it is taken; the C++
// and LLVM lanes force (and print) the map at the statement, so they printed
// it, or failed with it, where the interpreter did not (gap G77: R1 (a) and R3
// of decision 6). No lane has a print rule that follows the branch, so the
// shape is refused, every lane alike (lead ruling L2). A function / lambda /
// kernel body is NOT audited here (ninth Codex look): there the entry force
// state is not decidable, so only the structural audit applies (and
// splitDeferredBodyReadsModule places a function body's reads).
let private ifRuleJudge (ctx: IfRuleCtx) (span: Blade.Ast.Span) (topLevel: bool) (recSweeps: System.Collections.Generic.HashSet<IRExpr>) (frame: bool) (stmt: IRExpr) (forced: Set<IRId>) (e: IRExpr) =
    let reads = ifRuleForcingReads ctx
    let judge (pending: IRId list) (message: string -> string) =
        match pending |> List.filter (fun id -> not (forced.Contains id)) with
        | [] -> ()
        | unforced ->
            let admitted = ifRuleAdmitted ctx stmt forced
            match unforced |> List.tryFind (fun id -> not (admitted.Contains id)) with
            | Some id ->
                let (what, _) = describeDeferredBinder ctx.BindingById id
                refuseLowering span (message what)
            | None -> ()
    let how = "(by position, as a call argument, through a capture, through a block alias, ...)"
    let remedy (before: string) (where: string) =
        $"Force it before the {before} (`let v = <it> |> compute`, or read it in a statement of its own) and read `v` in the {where}."
    let armForces (what: string) =
        $"an `if` value whose arm forces the deferred computation {what} {how}: only the TAKEN arm is evaluated, and no lane's print list follows the branch (formalism 10.2). " + remedy "`if`" "arm"
    match e with
    | IRIf (_, t, f) when topLevel && not (IRLift.ifNeedsOrderedArms ctx.View e) -> judge (reads t @ reads f) armForces
    | IRIf (_, t, f) when IRLift.ifNeedsOrderedArms ctx.View e ->
        // (an arm that is one computed ARRAY becomes a call: computeDeferredArms)
        let isArray = armIsArray e
        if frame && isArray && not topLevel then ()
        elif frame && not isArray then
            refuseLowering span
                "an `if` value that selects between tuples of computed arrays (a member that is a `|> compute`, an array `guard` or `<|>`, or a deferred map) inside a function body, a lambda or a loop body: the compiled lanes have no owner for the taken arm's storage after the branch. Compute each array before the `if` (`let a = m |> compute`) and select between the names, or bind the `if` at the top level."
        else
            match ifRuleBadRead ctx t |> Option.orElse (ifRuleBadRead ctx f) with
            | Some id ->
                let (what, _) = describeDeferredBinder ctx.BindingById id
                refuseLowering span
                    ($"an `if` value whose arm reads the deferred computation {what} (by position, through a capture, or inside a computed member): it would be evaluated only on the TAKEN arm, and no lane's static print list follows the branch. Force it before the `if` (`let v = <it> |> compute`) and read `v` in the arm.")
            | None -> ()
    | IRMatch (_, cases) when topLevel ->
        judge (cases |> List.collect (fun cs -> (cs.Guard |> Option.map reads |> Option.defaultValue []) @ reads cs.Body)) (fun what ->
            $"a `match` value whose case forces the deferred computation {what} {how}: only the MATCHED case, and the guards tried before it, are evaluated, and no lane's print list follows the branch (formalism 10.2). " + remedy "`match`" "case")
        // (a case that computes an array reads its operands as an `if` arm does)
        if armIsArray e then
            judge (cases |> List.choose (fun cs -> if armComputesArray cs.Body then ifRuleBadRead ctx cs.Body else None)) (fun what ->
                $"a `match` case that computes an array from the deferred computation {what}: it would be evaluated only in the MATCHED case, and no lane's print list follows the branch (formalism 10.2). " + remedy "`match`" "case")
    | IRBinOp (_, (IRAnd | IROr as op), _, r, _) when topLevel && ifRuleIsScalar e ->
        let spelled = if op = IRAnd then "&&" else "||"
        judge (reads r) (fun what ->
            $"the right operand of `{spelled}` forces the deferred computation {what} {how}: it is evaluated only when the left operand does not decide the result, and no lane's print list follows that choice (formalism 10.2). " + remedy "statement" "operand")
    | IRGuard (_, body) when topLevel && ifRuleIsScalar e ->
        judge (reads body) (fun what ->
            $"a scalar `guard` whose body forces the deferred computation {what} {how}: the body is evaluated only when the condition holds, and no lane's print list follows that choice (formalism 10.2). " + remedy "statement" "body")
    | IRChoice (_, r) when topLevel && ifRuleIsScalar e ->
        judge (reads r) (fun what ->
            $"the right operand of a scalar `<|>` forces the deferred computation {what} {how}: it is evaluated only when the left operand does not supply the value, and no lane's print list follows that choice (formalism 10.2). " + remedy "statement" "operand")
    | IRForRange (_, lo, hi, body) when topLevel && recSweeps.Contains e ->
        let conditional = if ifRuleSweepRuns lo hi then snd (ifRuleSplitStep body) else [ body ]
        judge (conditional |> List.collect reads) (fun what ->
            $"a recursive array's step forces the deferred computation {what} {how} where the step may not run -- after its `while` guard (the rest of the step runs only while the guard holds), or in a recursion that may take no step -- and no lane's print list follows that (formalism 10.2). " + remedy "`let rec`" "step")
    | _ -> ()
// The region walk of one root (a binding's value, a callable's body), carrying
// what the statements before each node definitely forced.
let private ifRuleCheck (ctx: IfRuleCtx) (span: Blade.Ast.Span) (inFrame: bool) (initialForced: Set<IRId>) (root: IRExpr) =
    // `stmt`: the whole value of the statement `e` sits in (a binding's
    // value, a let's value, a let chain's result, a loop bound / body).
    let recSweeps = ifRuleRecSweeps root
    let rec walk (frame: bool) (stmt: IRExpr) (forced: Set<IRId>) (e: IRExpr) =
        ifRuleJudge ctx span (not inFrame) recSweeps frame stmt forced e
        match e with
        | IRForRange (_, lo, hi, body) ->
            walk frame lo forced lo
            walk frame hi forced hi
            // the body's region is the sweep (U of the sweep: its bounds and its
            // first step up to a `while` break); the body's let chain is the
            // elaboration's own, never a user block
            walk true e (Set.union forced (Set.union (ifRuleDominatingForces ctx lo) (ifRuleDominatingForces ctx hi))) body
        // a binding's tuple value the C++ emitter evaluates MEMBER BY
        // MEMBER (genMemberOrderedTupleBinding; IRLift.tupleNeedsMemberOrderOf,
        // the emitter's own judgment): each leaf is its own region, left to
        // right (fifth Codex look of W4B-A, finding 1). A tuple the emitter
        // renders whole keeps the enclosing region.
        | IRTuple _ when obj.ReferenceEquals (e, stmt) && not inFrame
                         && not (IRLift.isWhollyDeferredTupleOf ctx.View (match e with IRTuple es -> es | _ -> []))
                         // the emitter's two halves: the STRUCTURAL one (an explicit
                         // compute / bare deferred / deferred-tuple member) over the
                         // program's deferred view -- a binder the emitter already
                         // forced makes it skip the ordered path, but then that member
                         // is a copy of stored cells, which cannot fail, so the first
                         // failure is the same either way (sixth Codex look, finding
                         // 1) -- and the may-fail COUNT with NO binder deferred: the
                         // emitter's count can only be higher, so a tuple ordered here
                         // by the count is ordered there
                         && (IRLift.memberNeedsOrderOf ctx.View e
                             || (IRLift.tupleLeavesOf e
                                 |> List.filter (IRLift.memberMayFailOf { ctx.View with IsDeferred = (fun _ -> false); ValueOf = (fun _ -> None) })
                                 |> List.length) >= 2) ->
            // the leaves run left to right (C++ threads its context leaf to leaf):
            // each leaf is checked with what the EARLIER leaves definitely forced
            (IRLift.tupleLeavesOf e |> List.fold (fun acc leaf ->
                walk frame leaf acc leaf
                Set.union acc (ifRuleDominatingForces ctx leaf)) forced) |> ignore
        | IRLet (_, v, b) when inFrame ->
            // a FUNCTION / lambda body is emitted statement by statement
            // (genFuncBody): each let's value is its own region, and the
            // return's forcing code follows the preceding statements
            walk frame v forced v
            walk frame b (Set.union forced (ifRuleDominatingForces ctx v)) b
        // A LET CHAIN of top-level code, judged at its head. The lets of a
        // block are statements (decision 6, R1 (d)), and both compiled lanes
        // now force a ROOT chain's deferred reads at the let that first reads
        // them, the tail's at the tail (CodeGenBinding.genLetChainBinding,
        // EmitLlvm.blockLetStatement; lanes c / v). So each let's value of
        // the ROOT chain is a REGION of its own, and so is its tail: an arm
        // read is admitted only on a force of its own let (U of that let) or
        // of an earlier let or statement (`forced`), never on a LATER let's
        // (lane c's probes cond1 / cond2). A TUPLE tail is its own region
        // too, whole or leaf by leaf as the arm above says: the C++ lane
        // forces its reads at the tuple's own binding after the lets (the
        // LLVM lane where the members take them, no earlier), the stricter of
        // the two. Any other chain stays in the region it sits in: a checked
        // cast or a let rec below the root is one expression, and a user
        // block NESTED in an expression or in a root let is still forced at
        // that region's start by the LLVM lane (`let s = k + { let m =
        // <fails>; let a = g(1); .. }` fails with g there; the C++ lane forces
        // such a block per let since lane c's wave 2, the interpreter at each
        // read: a residual of the block hoist in one lane, the stricter
        // followed here), so its lets count for nothing in that region's U
        // (ifRuleForcesOf) and an arm read inside it is admitted only on an
        // earlier statement's force.
        | IRLet _ ->
            let (lets, fin) = ifRulePeelLets e
            let ownRegions = obj.ReferenceEquals (e, root)
            // A CHECK the compiler put before a read is no statement of the program: it is part
            // of the read it guards, the first let or tail after it. (`Z(1, 2)` of a map with
            // rows of their own lengths: `let i = 1; let j = 2; check(0 <= i && .. && j <
            // extents(Z(i))); Z(i, j)`. The length is a read of Z on the right of an `&&`, and
            // the read after it forces Z on every run.)
            // Not an IR walker: it steps along the list of lets, past the checks, to what they guard.
            let rec guardedBy (rest: (IRId * IRExpr) list) =
                match rest with
                | (_, IRConstraintCheck (_, "BL8006", _, _)) :: rest -> guardedBy rest
                | (_, v) :: _ -> v
                | [] -> fin
            let regions =
                lets |> List.mapi (fun k (_, v) ->
                    match v with
                    | IRConstraintCheck (_, "BL8006", _, _) ->
                        let read = guardedBy (List.skip (k + 1) lets)
                        if ownRegions then read else IRTuple [ stmt; read ]
                    | _ -> if ownRegions then v else stmt)
            let forcedFin =
                List.zip lets regions |> List.fold (fun acc ((_, v), region) ->
                    walk frame region acc v
                    Set.union acc (ifRuleDominatingForces ctx v)) forced
            walk frame (if ownRegions then fin else stmt) forcedFin fin
        // the condition / scrutinee / loop bounds run BEFORE the arms / cases /
        // body in every lane: their definite forces are carried in (never one
        // arm into another, never one iteration into the next)
        | IRIf (c, t, f) ->
            walk frame stmt forced c
            let fc = Set.union forced (ifRuleDominatingForces ctx c)
            walk frame stmt fc t
            walk frame stmt fc f
        | IRMatch (s, cases) ->
            walk frame stmt forced s
            let fs = Set.union forced (ifRuleDominatingForces ctx s)
            for cs in cases do
                cs.Guard |> Option.iter (walk frame stmt fs)
                walk frame stmt fs cs.Body
        | _ -> childrenOf e |> List.iter (walk frame stmt forced)
    // The shared predicate refuses a cyclic deferred-tuple provenance
    // unspanned (IRLift.deferredTupleMembersOf); locate it at the binding.
    try walk inFrame root initialForced root
    with Blade.Diagnostics.BladeDiagnosticException d when d.Code = "BL6002" && d.Span = Blade.Ast.noSpan ->
        refuseLowering span d.Message

// top-level statements DOMINATE the ones after them, module by module
// in binding order: what an earlier statement definitely forced is stored
// when a later `if`'s arm reads it (seventh Codex look, the one finding)
// REGION BOUNDARIES of the force state (eighth Codex look of W4B-A):
//   top-level statements -- accumulate, module by module in binding order;
//   block lets and function-body lets -- accumulate (walk's IRLet arms);
//     each let of a top-level binding's root block, and its tail, is also
//     a REGION of its own: U is taken per let (a nested user block counts
//     for nothing in its region's U);
//   a block's final tuple -- inherits the block's lets, its own region (walk);
//   member-ordered tuple leaves -- accumulate left to right (walk);
//   if / match arms -- inherit PLUS the condition's / scrutinee's definite
//     forces; add nothing for later code unless every branch forces;
//   a FUNCTION, lambda or kernel body -- NOT AUDITED by the ordinary-arm
//     refusal (only the structural one): a sound entry state needs every
//     invocation / consumption site (captures, recursion, deferred kernels),
//     recorded OPEN in G77;
//   a loop body (a top-level recursive array's step) -- AUDITED like an arm
//     (decision-6 round): inherits plus the bounds' forces, accumulates its
//     own lets within one iteration, adds nothing across iterations;
//   a kernel -- like a function body (not audited).
let private refuseUnorderedIfValues (ctx: IfRuleCtx) (modules: IRModule list) (allFuncs: IRCallable list) (funcSpan: IRCallable -> Blade.Ast.Span) =
    for m in modules do
        let mutable moduleForced = Set.empty
        for b in m.Bindings do
            ifRuleCheck ctx (IR.declSpanOf b.Name) false moduleForced b.Value
            moduleForced <- Set.union moduleForced (ifRuleDominatingForces ctx b.Value)
    for f in allFuncs do ifRuleCheck ctx (funcSpan f) true Set.empty f.Body
// R5's PRINT PREDICATE. Formalism 10.2's print rule: a class prints iff a
// FORCING USE at module level (a top-level statement or block) reaches a
// member. No lane states it statically: each
// decides it from its own force points while it emits or runs
// (CodeGen.genPrintStatements over forcedDeferredIdsCell, the interpreter's
// ForcedDeferred, EmitLlvm.emitPrints over its Forced set, each closed over
// IRLift.deferredAliasClasses). So the judgment states it FAIL CLOSED: every
// module-level reference to a deferred binder that is EVALUATED is a forcing
// use -- a positional read, a capture, an eager operation's operand, a call
// argument, an operand of a computed map (loops/599), a block alias (577), a
// bare expression -- EXCEPT the positions 10.2 names as forcing nothing:
//   * an extent / rank read that evaluates nothing (R8, G218);
//   * a `g |> compute` copy (loops/581) and a member of a value tuple, which
//     evaluates a copy (G58-G62) -- g itself is not forced, but the named
//     uncomputed values g's producer reads are (the closure below);
//   * the operand of a FUSED fold (it stores nothing; its names are private);
//   * a reference inside an uncomputed binding's own value (it is evaluated
//     where that binding is used, whose MENTIONS carry g);
//   * a fold over g (the checker splices g's producer, so g is not named).
// A CALLABLE BODY READS PRIVATELY (formalism 10.2; decision 6, lead rulings
// L18, L22): what a lambda, a block-local function or a named function -- in a
// call or in a kernel slot -- reads is evaluated where a call or a traversal's
// cell EXECUTES the use, and never makes the map print. So a callable's reads
// are no print use here: they are USES at every place the callable may run,
// which the walk already counts (a call is the use of its callee's MENTIONS, a
// traversal the use of its kernels', a function value or a callback through
// its candidates, fail closed), so a map only callables read is used up to its
// last executed use, not to the end of the program. Closed over the alias
// classes. It never reads --print / BLADE_PRINT (a run-time selection).
let internal borrowPrintingClasses (ctx: IfRuleCtx) (allBindings: IRBinding list) : Set<IRId> =
    let forced = System.Collections.Generic.HashSet<IRId>()
    // MATERIALIZED without being stored under its own name: a `g |> compute`
    // copy and a value-tuple member evaluate g's producer, and every lane forces
    // the NAMED uncomputed values that producer reads under their own names
    // (operands, legs, captures, a choice's sides, a guard's body, nested to any
    // depth): see the closure below
    let materialized = System.Collections.Generic.HashSet<IRId>()
    let rec visit (n: IRExpr) =
        match n with
        | IRCompute (IRVar (id, _)) when ctx.Deferred.Contains id -> materialized.Add id |> ignore
        | _ when borrowExtentFree ctx.Deferred ctx.Lets None n -> ()
        | IRTuple es ->
            for m in es do
                match m with
                | IRVar (id, _) when ctx.Deferred.Contains id -> materialized.Add id |> ignore
                | _ -> visit m
        | IRVar (id, _) -> if ctx.Deferred.Contains id then forced.Add id |> ignore
        // a block-local uncomputed let: its value runs where it is used
        | IRLet (id, _, body) when ctx.Deferred.Contains id -> visit body
        // a FUSED fold (the checker spliced the named producer): its operand
        // tree is walked cell by cell and stores nothing -- the names it reads
        // are private operands, not forced under their own names; its kernel
        // and seed are ordinary module code
        | IRReduceCompute (a, k, i) ->
            visitFused a
            visit k
            visit i
        | _ -> childrenOf n |> List.iter visit
    and visitFused (n: IRExpr) =
        match n with
        | IRVar _ -> ()
        | _ -> childrenOf n |> List.iter visitFused
    for b in allBindings do
        if not (ctx.Deferred.Contains b.Id) then visit b.Value
    // THE CLOSURE: a forced or materialized value evaluates its producer, which
    // forces every named uncomputed value it reads under its own name, and so on
    // (fail closed: every name its value reads)
    // (pushed directly: the same stack as a lazy `Seq.append` of the two,
    // without the generic sequence machinery's first-call cost)
    let work = System.Collections.Generic.Stack<IRId>(forced)
    for m in materialized do work.Push m
    let expanded = System.Collections.Generic.HashSet<IRId>()
    while work.Count > 0 do
        let d = work.Pop()
        if expanded.Add d then
            match ctx.Lets.TryGetValue d with
            | true, v ->
                for r in collectVarRefsIR v do
                    if ctx.Deferred.Contains r then
                        forced.Add r |> ignore
                        work.Push r
            | _ -> ()
    // (the result is a local, not a call in tail position: see judgeBorrowsTables)
    let mutable classes = Set.empty
    for id in forced do
        classes <-
            match ctx.AliasClasses.TryFind id with
            | Some cls -> cls |> List.fold (fun a m -> Set.add m a) classes
            | None -> Set.add id classes
    classes
/// The tables the write rules read, built once per program state: the write judgment with its storage walk, not yet
/// run (wjRunFixpoint), and what the rules around it share.
type internal WriteRulesSetup =
    { Judgment: WriteJudgment
      Funcs: Map<IRId, IRCallable>
      Lets: System.Collections.Generic.Dictionary<IRId, IRExpr>
      Deferred: Set<IRId>
      View: IRLift.DeferredView
      Resolve: IRExpr -> IRCallable option
      AllBindings: IRBinding list
      AllFuncs: IRCallable list
      BindingById: Map<IRId, IRBinding>
      Origins: Map<IRId, IRId>
      FuncSpan: IRCallable -> Blade.Ast.Span
      SidePayloads: (IRBinding * IRExpr) list
      Sites: (Blade.Ast.Span * IRCallable option * IRExpr) list }
let internal writeRulesSetup (builder: IRBuilder) (part: string -> unit) (modules: IRModule list) : WriteRulesSetup =
    let (funcs, lets, mutableLets, _chaseAlias, resolve, _facts) = programWriteContext modules
    let allBindings = modules |> List.collect _.Bindings
    // a root with the expressions its types carry, computed once per root (R12's
    // three scans share it)
    let extentRootsCache = System.Collections.Generic.Dictionary<IRExpr, IRExpr list>(HashIdentity.Reference)
    let withExtents (e: IRExpr) =
        match extentRootsCache.TryGetValue e with
        | true, l -> l
        | _ ->
            let l = e :: Optimize.embeddedExtentExprs e
            extentRootsCache[e] <- l
            l
    let allFuncs = modules |> List.collect _.Functions
    let bindingById = allBindings |> List.map (fun b -> (b.Id, b)) |> Map.ofList
    // ---- the deferred binders -------------------------------------------------
    let deferred = writeRulesDeferredBinders allBindings allFuncs mutableLets
    let dv : IRLift.DeferredView =
        { IsDeferred = deferred.Contains
          ValueOf = (fun id -> if deferred.Contains id then (match lets.TryGetValue id with | true, v -> Some v | _ -> None) else None)
          TypeOfExpr = (fun e -> try typeOf e with _ -> IRTUnit) }
    let users = allBindings |> List.map (fun b -> (b, collectVarRefsIR b.Value))
    let funcSpan = writeRulesFuncSpanIndex users allFuncs
    // ---- the written binders ----------------------------------------------------
    // Every rebinding of a name (`row = m(1)`) is another value it may hold.
    let rebinds = System.Collections.Generic.Dictionary<IRId, ResizeArray<IRExpr>>()
    let noteRebinds (e: IRExpr) = writeRulesNoteRebinds withExtents rebinds e
    for b in allBindings do noteRebinds b.Value
    for f in allFuncs do noteRebinds f.Body
    // the side tables' payloads too (G190 (c): their calls are judged; Codex
    // diff review round 4)
    let sidePayloads =
        modules |> List.collect (fun m ->
            Optimize.compactionRoots m.Functions m
            |> List.choose (function
                | Optimize.CompactionRoot.RootSideOperand (b, _, e) -> Some (b, e)
                | _ -> None))
    for (_, e) in sidePayloads do noteRebinds e
    // Every match pattern variable, with the scrutinee and the projection
    // path its pattern binds it at (a tuple component's index; any other
    // pattern form -- a cons, a variant payload, a struct field -- the whole
    // scrutinee, conservatively).
    let patBinds = System.Collections.Generic.Dictionary<IRId, IRExpr * (int * bool) list>()
    let notePatBinds (e: IRExpr) = writeRulesNotePatBinds patBinds e
    for b in allBindings do notePatBinds b.Value
    for f in allFuncs do notePatBinds f.Body
    for (_, e) in sidePayloads do notePatBinds e
    part "setup: context"
    let valueUsedCallables = writeRulesValueUsedCallables withExtents funcs allBindings allFuncs sidePayloads
    let valueUsedIds = valueUsedCallables |> List.map _.Id |> Set.ofList
    let origins = modules |> List.fold (fun acc m -> Map.fold (fun a k v -> Map.add k v a) acc m.DerivedFuncOrigins) Map.empty
    // Every parameter binder, with its callable and position (deep review
    // R12: a non-`mut` parameter is a protected root of the D9 judgment, and
    // a function-valued parameter's candidates are its callable's arguments).
    let paramOwners = System.Collections.Generic.Dictionary<IRId, IRCallable * int>()
    for f in allFuncs do
        f.Params |> List.iteri (fun i p -> paramOwners[p.VarId] <- (f, i))
    // Every DIRECT call of a callable, with the site's owner (to read an
    // IRParam argument): `callable id -> (owner, args)` list.
    let directCalls = System.Collections.Generic.Dictionary<IRId, ResizeArray<IRCallable option * IRExpr list>>()
    let noteCalls (owner: IRCallable option) (e: IRExpr) = writeRulesNoteCalls withExtents funcs directCalls owner e
    for b in allBindings do noteCalls None b.Value
    for f in allFuncs do noteCalls (Some f) f.Body
    for (_, e) in sidePayloads do noteCalls None e
    part "setup: value uses and calls"
    // the storage walk (swStorageAt and the functions around it)
    let st : StorageWalk =
        { Lets = lets; MutableLets = mutableLets; BindingById = bindingById; Deferred = deferred
          Rebinds = rebinds; PatBinds = patBinds; Resolve = resolve
          ValueUsedCallables = valueUsedCallables; ValueUsedIds = valueUsedIds
          ParamOwners = paramOwners; DirectCalls = directCalls
          HoldsStorage = (fun e -> writeRulesExprHoldsStorageF lets 16 e)
          CaptureMode = ref false
          StrictMode = ref false
          ReturnSummaries = System.Collections.Generic.Dictionary<bool * bool * IRId, (Set<int> * Set<IRId>) option>()
          MemberIds = System.Collections.Generic.Dictionary<IRId * int, IRId>()
          MemberCarrier = System.Collections.Generic.Dictionary<IRId, IRId>() }
    // the capture rule, the reaching definitions and the write fixpoint (wj* above)
    let letMutBinders = modules |> List.fold (fun acc m -> Set.union acc m.LetMutBinders) Set.empty
    let wj : WriteJudgment =
        { Walk = st; Funcs = funcs; Origins = origins; WithExtents = withExtents
          LetMutBinders = letMutBinders
          IsCompilerName = builder.IsCompilerName
          OwnBinders = System.Collections.Generic.Dictionary<IRId, System.Collections.Generic.HashSet<IRId>>()
          MutPositionCache = System.Collections.Generic.Dictionary<IRId, Set<int>>()
          RebindOwners = System.Collections.Generic.Dictionary<IRId, System.Collections.Generic.HashSet<IRId>>()
          FlowStates = System.Collections.Generic.Dictionary<IRId, System.Collections.Generic.Dictionary<IRExpr, Map<IRId, bool * IRExpr list> option>>()
          Written = System.Collections.Generic.HashSet<IRId>()
          WriteSite = System.Collections.Generic.Dictionary<IRId, Blade.Ast.Span>()
          RebindSite = System.Collections.Generic.HashSet<IRId>()
          Changed = ref true
          PendingParamRefusal = ref None
          JudgedWritten = System.Collections.Generic.HashSet<IRId>() }
    // (module-level code and side payloads under a key no callable has)
    let moduleKey : IRId = System.Int32.MinValue
    for b in allBindings do wjNoteRebindOwner wj moduleKey b.Value
    for f in allFuncs do wjNoteRebindOwner wj f.Id f.Body
    part "setup: walk"
    for (_, e) in sidePayloads do wjNoteRebindOwner wj moduleKey e
    part "setup: rebind owners"
    // Every site, with its owner (the callable whose parameters an IRParam
    // names) and the span a refusal reports.
    let sites =
        [ for b in allBindings -> (IR.declSpanOf b.Name, None, b.Value)
          for f in allFuncs -> (funcSpan f, Some f, f.Body) ]
    part "setup: sites and spans"
    { Judgment = wj; Funcs = funcs; Lets = lets; Deferred = deferred; View = dv; Resolve = resolve
      AllBindings = allBindings; AllFuncs = allFuncs; BindingById = bindingById; Origins = origins
      FuncSpan = funcSpan; SidePayloads = sidePayloads; Sites = sites }

// ---------------------------------------------------------------------------
// A FUNCTION HANDS BACK A COPY (ledger G364 and G398; the owner's ruling of
// 2026-12-16, formalism 2.7).
//
// An array a callable returns may be storage somebody else names: a module
// array (`function whole() = arr`), a parameter (`function pass(x) = x`), a view
// of either. Bound to a name it shared that storage in every lane, so a write
// through the result reached the original and a later write to the original
// reached the result, where the same binding of the array's own name is a copy.
// THE RULE: what a callable returns is the caller's own storage, unless it was
// handed in for writing (a `mut` parameter). A value that SELECTS stored arrays
// (an `if`, a `match`, a block) is likewise its own once bound or assigned, and
// so is a whole assignment `w = arr`.
//
// THE REWRITE, one IR pass before the lanes split and before every judgment, so
// the write rules and all three lanes read one program. A value `E` that may be
// existing storage becomes a name followed by the copy every lane makes of a
// name bound by an assignable `let`:
//
//     let w = E        =>   let s = E; let w = s
//     w = E            =>   let s = E; let c = s; w = c
//     let t = f(..)    =>   let s = f(..); let t = (copy of s[0], s[1])
//                           (a tuple or struct, member by member)
//     h(E), E + g()    =>   h({ let s = E; let c = s; c }), ...
//
// ONLY WHERE IT CAN BE OBSERVED. Two names of one storage differ from two copies
// only if a CELL of it is written while the value can still be read. So a site is
// rewritten only when a write that can run AFTER it may reach the new name or
// some storage `E` may be (`sharesWith`):
//
//   a `let` of a body or block      the rest of its scope; anywhere, when the value
//                                   ESCAPES it (a closure that is kept captures it,
//                                   a field, a cell or an outer name takes it, or a
//                                   callee keeps it: `escaping`)
//   a module binding                every later module-level statement
//   a whole assignment              anywhere in the body that owns the target; of
//                                   a captured or module target, anywhere
//   an operand read in place        its sibling operands, and the callable or
//                                   kernel that reads it; anywhere, when that
//                                   callable keeps it
//   a field or a cell assigned      anywhere
//
// Two arrays of ONE returned tuple or struct that may be one storage are told
// apart by a write to either, so such a result is rebuilt when it is written.
//
// A write is found by EFFECT: the stores of the code itself, and what every
// callable it names may store (a fixpoint over calls; a `mut` position maps to
// the argument; a function value is every callable that may reach it). A
// parameter stands for what its callers pass. A write whose target cannot be
// traced reaches anything that is not a local of the body. So a getter called in
// a loop copies nothing because of a write made before the loop.
//
// A REPL or notebook session is OPEN-ENDED at module level: the write may come in
// a cell not written yet, and the value is kept, so a module binding copies.
//
// NOT A COPY, by design: a partial index `G(0)`, a field and a projection bound
// directly are VIEWS (formalism 2.7), and `let w = bump(arr)` shares `arr` when
// `bump`'s parameter is `mut`; `|> compute` on any of them asks for a copy and
// gets one. NOT REACHED: an array held by a sum value's payload or by the
// structs of an array (no form rebuilds them).
// ---------------------------------------------------------------------------

/// Cells a piece of code may write: the binders whose storage they belong to, and whether some target could not be
/// traced.
type private CellWrites =
    { Cells: Set<IRId>
      Untraced: bool }
let private noWrites = { Cells = Set.empty; Untraced = false }
let private joinWrites (a: CellWrites) (b: CellWrites) =
    { Cells = Set.union a.Cells b.Cells; Untraced = a.Untraced || b.Untraced }

/// What one piece of code does to cells, apart from its callees.
type private DirectWrites =
    { Own: CellWrites
      /// (callee or kernel, the arguments or operands it receives here)
      Calls: (IRCallable * IRExpr list) list
      /// callables named where they are not called (a callback, a fold kernel): they may run, on operands not seen here
      Named: IRCallable list
      /// those of `Named` that may run AFTER this code (a returned or stored closure, a callback): every one but the
      /// kernel of a fold, a filter or a sort, which runs where it stands
      Kept: IRCallable list }

let private directCellWrites (wj: WriteJudgment) (owner: IRCallable option) (root: IRExpr) : DirectWrites =
    let w = wj.Walk
    let mutable own = noWrites
    let calls = ResizeArray<IRCallable * IRExpr list>()
    let named = ResizeArray<IRCallable>()
    let kept = ResizeArray<IRCallable>()
    let storesTo (e: IRExpr) =
        own <-
            (match swStorageOfStrict w 48 owner e with
             | Some ids -> { own with Cells = Set.union own.Cells ids }
             | None -> { own with Untraced = true })
    let ownParams = writeRulesParamNamesOf owner
    let heads = System.Collections.Generic.HashSet<IRExpr>(HashIdentity.Reference)
    let runHere = System.Collections.Generic.HashSet<IRExpr>(HashIdentity.Reference)
    // a loop object or a pipeline bound to a name: its stages run where the name is used
    let pipelines = System.Collections.Generic.HashSet<IRId>()
    let kernel (k: IRExpr) (operands: IRExpr list) =
        match w.Resolve (fst (peelReynolds k)) with
        | Some c ->
            heads.Add k |> ignore
            calls.Add((c, operands))
        | None -> ()
    // WALKER: channel -- every node through visitTopDown; default () = "no store, call or callable here", and the walk goes on below it
    let rec visit (root: IRExpr) =
      for r in wj.WithExtents root do
        visitTopDown (fun n ->
            (match n with
             | IRReduce (_, k, _) | IRReduceCompute (_, k, _) | IRMask (_, k) | IRSort (_, k) ->
                 (match k with
                  | IRTuple ks -> for k in ks do runHere.Add k |> ignore
                  | _ -> runHere.Add k |> ignore)
             | _ -> ())
            (match n with
             | IRAssign (IRVar _, _) -> ()
             | IRAssign (target, _) -> storesTo target
             | IRApp (IRObjectFor oi, args, _) -> kernel oi.Kernel args
             | IRApplyCombinator info -> kernel info.Kernel info.Arrays
             | IRApp (f, args, _) ->
                 (match w.Resolve f with
                  | Some c ->
                      heads.Add f |> ignore
                      calls.Add((c, args))
                  | None ->
                      // an intrinsic or constructor head (an IRParam that is no parameter of the owner) and an applied
                      // array write nothing; a function VALUE is any callable that can reach it
                      let functionValue =
                          match f with
                          | IRParam (nm, _, _) -> ownParams.Contains nm
                          | _ -> not (writeRulesTypeIsArray f)
                      if functionValue then for c in swFnValueCandidates w owner f None do calls.Add((c, args)))
             | IRVar (id, _) when wj.Funcs.ContainsKey id ->
                 if not (heads.Contains n) then
                     named.Add wj.Funcs[id]
                     if not (runHere.Contains n) then kept.Add wj.Funcs[id]
             | IRVar (id, _) ->
                 (match w.Lets.TryGetValue id with
                  | true, v ->
                      (match v with
                       | IRMethodFor _ | IRObjectFor _ | IRComposeObj _ | IRComposeMeth _ | IRCompose _ when pipelines.Add id -> visit v
                       | _ -> ())
                  | _ -> ())
             | _ -> ())
            true) r
    visit root
    let distinct (cs: ResizeArray<IRCallable>) = cs |> Seq.distinctBy _.Id |> List.ofSeq
    { Own = own; Calls = List.ofSeq calls; Named = distinct named; Kept = distinct kept }

/// The effect of a call: the cells OUTSIDE the callable it may write, and the parameters it writes.
type private CallableWrites = { Outside: CellWrites; Params: Set<int> }

/// The cells a piece of code may write when it runs, its calls included.
let private cellWritesOf (wj: WriteJudgment) (table: System.Collections.Generic.Dictionary<IRId, CallableWrites>) (owner: IRCallable option) (d: DirectWrites) : CellWrites =
    let ofCallee (c: IRCallable) = match table.TryGetValue c.Id with | true, e -> e | _ -> { Outside = noWrites; Params = Set.empty }
    let viaCalls =
        d.Calls |> List.fold (fun acc (c, args) ->
            let e = ofCallee c
            let acc = joinWrites acc e.Outside
            if e.Params.IsEmpty then acc
            else
                // an operand list that does not line up with the parameters: every operand
                let written = if args.Length = c.Params.Length then args |> List.indexed |> List.filter (fst >> e.Params.Contains) |> List.map snd else args
                written |> List.filter wj.Walk.HoldsStorage |> List.fold (fun acc a ->
                    match swStorageOfStrict wj.Walk 48 owner a with
                    | Some ids -> { acc with Cells = Set.union acc.Cells ids }
                    | None -> { acc with Untraced = true }) acc) d.Own
    d.Named |> List.fold (fun acc c ->
        let e = ofCallee c
        let acc = joinWrites acc e.Outside
        if e.Params.IsEmpty then acc else { acc with Untraced = true }) viaCalls

/// The effect of a call of every callable: the least fixpoint over calls.
let private callableWriteTable (wj: WriteJudgment) (allFuncs: IRCallable list) : System.Collections.Generic.Dictionary<IRId, CallableWrites> =
    let table = System.Collections.Generic.Dictionary<IRId, CallableWrites>()
    let direct = allFuncs |> List.map (fun c -> (c, directCellWrites wj (Some c) c.Body))
    let ownedBy (c: IRCallable) (id: IRId) =
        wjOwnedBy wj c (match wj.Walk.MemberCarrier.TryGetValue id with | true, carrier -> carrier | _ -> id)
    let mutable changed = true
    while changed do
        changed <- false
        for (c, d) in direct do
            let all = cellWritesOf wj table (Some c) d
            let paramAt = c.Params |> List.mapi (fun i p -> (p.VarId, i)) |> Map.ofList
            let now =
                { Outside = { all with Cells = all.Cells |> Set.filter (ownedBy c >> not) }
                  Params = all.Cells |> Set.toList |> List.choose (fun id -> Map.tryFind id paramAt) |> Set.ofList }
            match table.TryGetValue c.Id with
            | true, before when before = now -> ()
            | _ ->
                table[c.Id] <- now
                changed <- true
    table

/// How a callable hands back an array its caller lent it for writing, over the values it may return
/// (detachReturnedStorage's `handBack`): as itself, or as a value the caller owns with no copy made yet.
type private HandBack = { Plain: bool; Asked: bool }
let private neverHandedBack : HandBack = { Plain = false; Asked = false }
let private joinHandBack (a: HandBack) (b: HandBack) : HandBack = { Plain = a.Plain || b.Plain; Asked = a.Asked || b.Asked }

let private detachReturnedStorage (openEnded: bool) (builder: IRBuilder) (modules: IRModule list) : IRModule list =
    // `t.v` is typed through the program's struct declarations, which no earlier
    // step has registered (IRLift does it per module, later)
    let structs = modules |> List.collect (fun m -> m.Types |> List.filter (function IRTDStruct _ -> true | _ -> false))
    if not structs.IsEmpty then IR.setStructFieldsCache structs
    let structFields =
        structs |> List.choose (function IRTDStruct (n, fs) -> Some (n, fs) | _ -> None) |> Map.ofList
    let isArr (e: IRExpr) = writeRulesTypeIsArray e
    let rec bare (e: IRExpr) = match e with IRCompute x -> bare x | e -> e
    let asksForCopy (e: IRExpr) = match e with IRCompute _ -> true | _ -> false
    // A tuple or struct (nested) with an array somewhere in it.
    let rec carrierType (t: IRType) =
        match stripUnits t with
        | IRTTuple ts -> ts |> List.exists (fun t -> writeRulesIsArrayTy t || carrierType t)
        | IRTNamed n -> (match Map.tryFind n structFields with Some fs -> fs |> List.exists (fun (_, t) -> writeRulesIsArrayTy t || carrierType t) | None -> false)
        | _ -> false
    let isCarrier (e: IRExpr) = try carrierType (typeOf e) with ex when not (Blade.Failure.mustSurface ex) -> false
    // A view (a partial index, a field, a projection) of a call's result.
    // WALKER: spine -- the base of a view; default false = "not a view of a call", safe because a view of a name is a view by design
    let rec viewOfCall (e: IRExpr) =
        match e with
        | IRIndex (a, _, _) | IRFieldAccess (a, _) | IRTupleProj (a, _, _) -> (match bare a with IRApp _ -> true | a -> viewOfCall a)
        | _ -> false
    // The values that may hand out existing storage, by form. A name and a view of
    // one are not here: the lanes copy the one and share the other by design.
    let mayHandOut (e: IRExpr) =
        match bare e with
        | IRApp _ as v -> isArr v
        | IRIf _ | IRMatch _ as v -> isArr v
        | IRIndex _ | IRFieldAccess _ | IRTupleProj _ as v -> (asksForCopy e || viewOfCall v) && isArr v
        | IRLet _ as l ->
            isArr l
            && (match bare (snd (IRLift.peelLetChain l)) with
                | IRVar _ | IRApp _ | IRIf _ | IRMatch _ | IRIndex _ | IRFieldAccess _ | IRTupleProj _ -> true
                | _ -> false)
        | _ -> false
    let carrierCall (e: IRExpr) = match bare e with IRApp _ as v -> isCarrier v | _ -> false
    let handsOut (e: IRExpr) = mayHandOut e || carrierCall e
    let mayHandOutAssigned (target: IRExpr) (e: IRExpr) =
        match target, bare e with
        | IRVar (tid, _), IRVar (id, _) -> tid <> id && isArr (bare e)
        | IRVar _, _ -> handsOut e
        | _ -> false
    // `x |> compute` of a stored array's name is the copy `let w = x` makes.
    let computedName (v: IRExpr) =
        match v with
        | IRCompute x -> (match bare x with IRVar (id, _) as n when isArr n -> Some (id, n) | _ -> None)
        | _ -> None
    // A tuple or struct built here (through an `if`, a `match`, a block) with a
    // call's result somewhere in it: that member is detached in its place.
    // WALKER: spine -- the members of a carrier literal, through selects and blocks; default false = "no such member", safe because a name or a view in a literal shares by design and a carrier CALL is handsOut's
    let rec memberHandsOut (e: IRExpr) =
        match bare e with
        | IRTuple es -> es |> List.exists (fun x -> handsOut x || memberHandsOut x)
        | IRStructLit (_, fs) -> fs |> List.exists (fun (_, x) -> handsOut x || memberHandsOut x)
        | IRIf (_, a, b) when isCarrier e -> [ a; b ] |> List.exists (fun x -> carrierCall x || memberHandsOut x)
        | IRMatch (_, cases) when isCarrier e -> cases |> List.exists (fun c -> carrierCall c.Body || memberHandsOut c.Body)
        | IRLet _ as l when isCarrier e -> let tail = snd (IRLift.peelLetChain l) in carrierCall tail || memberHandsOut tail
        | _ -> false
    let isSite (n: IRExpr) =
        match n with
        | IRLet (_, v, _) -> handsOut v || (computedName v).IsSome || memberHandsOut v
        | IRAssign (IRVar _ as t, v) -> mayHandOutAssigned t v || memberHandsOut v
        | IRAssign (_, v) -> handsOut v || memberHandsOut v
        // the forms that pass a value on, and leaves
        | IRIf _ | IRMatch _ | IRCompute _ | IRPure _ | IRForRange _ | IRLit _ | IRVar _ | IRParam _ | IRRange _ | IRExtent _ | IRRank _ -> false
        // an operand read in place
        | _ -> childrenOf n |> List.exists handsOut
    let anySite (root: IRExpr) = existsIRExpr isSite root
    let bindingSite (v: IRExpr) = handsOut v || (computedName v).IsSome || memberHandsOut v
    let writesCells =
        let cellWrite (n: IRExpr) = match n with IRAssign (IRVar _, _) -> false | IRAssign _ -> true | _ -> false
        modules |> List.exists (fun m ->
            m.Bindings |> List.exists (fun b -> existsIRExpr cellWrite b.Value)
            || m.Functions |> List.exists (fun f -> existsIRExpr cellWrite f.Body))
    let anywhere =
        modules |> List.exists (fun m ->
            m.Bindings |> List.exists (fun b -> bindingSite b.Value || anySite b.Value)
            || m.Functions |> List.exists (fun f -> anySite f.Body))
    if not (anywhere && (openEnded || writesCells)) then modules
    else
    let setup = writeRulesSetup builder ignore modules
    let wj = setup.Judgment
    let table = lazy (callableWriteTable wj setup.AllFuncs)
    let writesOf (owner: IRCallable option) (e: IRExpr) = cellWritesOf wj (table.Force ()) owner (directCellWrites wj owner e)
    // A parameter stands for what every visible call passes, transitively; of a
    // callable used as a value, for anything.
    let expandedOf = System.Collections.Generic.Dictionary<IRId, CellWrites>()
    let expandOne (start: IRId) : CellWrites =
        let seen = System.Collections.Generic.HashSet<IRId>()
        let stack = System.Collections.Generic.Stack<IRId>([ start ])
        let mutable untraced = false
        while stack.Count > 0 do
            let id = stack.Pop()
            if seen.Add id then
                match wj.Walk.ParamOwners.TryGetValue id with
                | true, (c, i) ->
                    if wj.Walk.ValueUsedIds.Contains c.Id then untraced <- true
                    else
                        match wj.Walk.DirectCalls.TryGetValue c.Id with
                        | true, sites ->
                            for (site, args) in sites do
                                if i >= args.Length then untraced <- true
                                elif wj.Walk.HoldsStorage (args[i]) then
                                    match swStorageOfStrict wj.Walk 48 site (args[i]) with
                                    | Some ids -> for x in ids do stack.Push x
                                    | None -> untraced <- true
                        | _ -> ()
                | _ -> ()
        { Cells = Set.ofSeq seen; Untraced = untraced }
    let expand (w: CellWrites) : CellWrites =
        w.Cells |> Set.fold (fun acc id ->
            let one =
                match expandedOf.TryGetValue id with
                | true, e -> e
                | _ ->
                    let e = expandOne id
                    expandedOf[id] <- e
                    e
            joinWrites acc one) { noWrites with Untraced = w.Untraced }
    let carrierOr (id: IRId) = match wj.Walk.MemberCarrier.TryGetValue id with | true, c -> c | _ -> id
    // A `let` of the callable itself (of a module-level block, without an owner):
    // storage that cannot be traced is never one of those.
    let localTo (owner: IRCallable option) (id: IRId) =
        let id = carrierOr id
        not (wj.Walk.ParamOwners.ContainsKey id)
        && (match owner with
            | Some c -> wjOwnedBy wj c id
            | None -> not (wj.Walk.BindingById.ContainsKey id))
    // May one of these writes reach the value?
    let sharesWith (owner: IRCallable option) (held: CellWrites) (name: IRId option) (written: CellWrites) =
        if written.Cells.IsEmpty && not written.Untraced then false
        else
            let outer (ids: Set<IRId>) = ids |> Set.exists (localTo owner >> not)
            let h, w = expand held, expand written
            let reached = match name with Some n -> h.Cells.Add n | None -> h.Cells
            not (Set.isEmpty (Set.intersect reached w.Cells))
            || (h.Untraced && (w.Untraced || outer w.Cells))
            || (w.Untraced && outer h.Cells)
    let boundInside (e: IRExpr) =
        let own = System.Collections.Generic.HashSet<IRId>()
        iterIRExpr (fun n -> match n with IRLet (id, _, _) -> own.Add id |> ignore | _ -> ()) e
        own
    // The storage a value may be, less what it binds itself; None: its own.
    let heldBy (owner: IRCallable option) (e: IRExpr) : CellWrites option =
        // `t[0] |> compute` of a member still waiting builds its own cells. A copy made
        // of it here read the member by a name, a waiting map again.
        if asksForCopy e && swIsWaiting wj.Walk 48 [] (bare e) then None else
        match swStorageOfStrict wj.Walk 48 owner (bare e) with
        | None -> Some { noWrites with Untraced = true }
        | Some ids ->
            let own = boundInside e
            let held = ids |> Set.filter (fun id -> not (own.Contains (carrierOr id)))
            if held.IsEmpty then None else Some { noWrites with Cells = held }
    // the names this pass bound to a copy, or proved to be one
    let copies = System.Collections.Generic.HashSet<IRId>()
    // HOW A CALLABLE HANDS BACK AN ARRAY ITS CALLER LENT IT (gap G758): `Plain`, the
    // parameter itself, so the result IS the caller's array; or `Asked`, a value that
    // is the caller's own (formalism 2.7) with no copy made for it yet: `x |> compute`,
    // `x(1) |> compute`, the result of a callee that asks, or that was not lent the
    // array for writing, a name bound to an `if` or `match`. New storage is neither, and so is a name already bound to a
    // copy (`let c = x |> compute`, `let c = x`).
    let handBack (c: IRCallable) (e: IRExpr) : HandBack =
        // WALKER: spine -- the values a body may return (lets, selects, computes, names bound here, calls); default = one value, judged by the storage it may be
        let rec go (calls: Set<IRId>) (names: Set<IRId>) (c: IRCallable) (asked: bool) (e: IRExpr) : HandBack =
            StackGuard.check "returned storage" Blade.Ast.noSpan
            let mut = wjMutPositions wj c
            let lentHere = c.Params |> List.indexed |> List.filter (fst >> mut.Contains) |> List.map (fun (_, p) -> p.VarId) |> Set.ofList
            let value (asked: bool) =
                match swStorageOf wj.Walk 48 (Some c) e with
                | None -> { Plain = true; Asked = false }
                | Some ids ->
                    let existing = ids |> Set.filter (fun id -> wj.Walk.ParamOwners.ContainsKey id || not (wjOwnedBy wj c id))
                    if existing.IsEmpty then neverHandedBack
                    elif not asked && Set.isSubset existing lentHere then { Plain = true; Asked = false }
                    else { Plain = false; Asked = true }
            let all (es: IRExpr list) = es |> List.fold (fun acc x -> joinHandBack acc (go calls names c asked x)) neverHandedBack
            match e with
            | IRVar (id, _) when copies.Contains id -> neverHandedBack   // (a copy this pass made)
            | IRCompute x -> go calls names c true x
            | IRLet _ -> go calls names c asked (snd (IRLift.peelLetChain e))
            | IRIf (_, a, b) -> all [ a; b ]
            | IRMatch (_, cases) -> all (cases |> List.map _.Body)
            | IRVar (id, _) when not asked && not (names.Contains id) && not (wj.Walk.ParamOwners.ContainsKey id)
                                 && wjOwnedBy wj c id && wj.Walk.Lets.ContainsKey id ->
                let held = wj.Walk.Lets[id] :: (match wj.Walk.Rebinds.TryGetValue id with | true, vs -> List.ofSeq vs | _ -> [])
                held |> List.fold (fun acc v ->
                    let copied =
                        swIsProvedCopy wj.Walk id v
                        || (match computedName v with Some (src, _) -> not (setup.Deferred.Contains src) | None -> false)
                    // a bound `if` / `match` value is this callable's own (formalism 2.7):
                    // its caller owns what it returns, as after a `|> compute`
                    let select = match snd (IRLift.peelLetChain v) with IRIf _ | IRMatch _ -> true | _ -> false
                    if copied then acc else joinHandBack acc (go calls (names.Add id) c select v)) neverHandedBack
            | IRApp (f, args, _) ->
                (match wj.Walk.Resolve f with
                 | Some g when not (calls.Contains g.Id) && args.Length = g.Params.Length ->
                    let given = go (calls.Add g.Id) Set.empty g false g.Body
                    let lentOn =
                        if not given.Plain then neverHandedBack
                        else
                            let lent = wjMutPositions wj g
                            all (args |> List.indexed |> List.filter (fun (i, a) -> lent.Contains i && wj.Walk.HoldsStorage a) |> List.map snd)
                    if given.Asked then joinHandBack lentOn (value true) else lentOn
                 | _ -> value asked)
            | _ -> value asked
        go (Set.singleton c.Id) Set.empty c false e
    // May copyAskedArms start the array it fills for the arms that make or copy one, in every program: lengths that are
    // literals, or a parameter of the result's lengths (fillAskedArms' `start`)?
    let startsArray (c: IRCallable) (ty: IRType) =
        let extents (t: IRType) = match stripUnits t with ArrayElem at -> Some (at.IndexTypes |> List.map (fun ix -> (ix.Rank, ix.Extent))) | _ -> None
        (match stripUnits ty with
         | ArrayElem at -> at.IndexTypes |> List.forall (fun ix -> (match ix.Extent with IRLit (IRLitInt _) -> true | _ -> false) && ix.IxKind = IxKPlain && ix.Symmetry = SymNone && ix.Rank = 1)
         | _ -> false)
        || c.Params |> List.exists (fun p -> writeRulesTypeIsArray (IRVar (p.VarId, p.Type)) && extents p.Type = extents ty)
    // Does the callable itself copy whatever else a returned value may be, where an arm of it hands a `mut` parameter
    // back (`if k == 0 then x else w`, w a parameter that is not `mut` or an array of the module; gap G1170)? `whole`:
    // the value returned, not a member of a literal, which copyAskedMembers settles in its place.
    let settlesArms (c: IRCallable) (whole: bool) (e: IRExpr) =
        // storage of this callable's own, or of its `mut` parameters
        let within (c: IRCallable) (e: IRExpr) =
            let mut = wjMutPositions wj c
            match swStorageOf wj.Walk 48 (Some c) e with
            | Some ids ->
                ids |> Set.forall (fun id ->
                    match wj.Walk.ParamOwners.TryGetValue id with
                    | true, (owner, i) -> owner.Id = c.Id && mut.Contains i
                    | _ -> wjOwnedBy wj c id)
            | None -> false
        // WALKER: spine -- a returned select and block down to its values; default = one value, which an arm shares or copies unless it may be both
        let rec leaves (seen: Set<IRId>) (c: IRCallable) (e: IRExpr) =
            StackGuard.check "returned storage" Blade.Ast.noSpan
            match snd (IRLift.peelLetChain e) with
            | IRIf (_, a, b) -> leaves seen c a && leaves seen c b
            | IRMatch (_, cases) -> cases |> List.forall (fun k -> leaves seen c k.Body)
            | IRApp _ as call -> not (handBack c call).Plain || within c call || forwards seen c call
            // (a name for a call's array that may be either)
            | value -> let hands = handBack c value in not (hands.Plain && hands.Asked) || within c value
        // a call of a callable that settles its own, over arrays lent in turn
        // WALKER: whitelist -- a call; default false = "not settled", safe because the caller then copies the whole result
        and forwards (seen: Set<IRId>) (c: IRCallable) (call: IRExpr) =
            match call with
            | IRApp (f, args, _) ->
                (match wj.Walk.Resolve f with
                 | Some g when not (seen.Contains g.Id) && args.Length = g.Params.Length ->
                     let lentOn = wjMutPositions wj g
                     (args |> List.indexed |> List.forall (fun (i, a) -> not (lentOn.Contains i) || not (wj.Walk.HoldsStorage a) || within c a))
                     && settled (seen.Add g.Id) g true g.Body
                 | _ -> false)
            | _ -> false
        // WALKER: whitelist -- a returned select, or a call handed on; default false, as above
        and settled (seen: Set<IRId>) (c: IRCallable) (whole: bool) (e: IRExpr) =
            match snd (IRLift.peelLetChain e) with
            | IRIf _ | IRMatch _ -> (not whole || startsArray c (typeOf e)) && leaves seen c e
            | IRApp _ as call -> within c call || forwards seen c call
            | _ -> false
        settled (Set.singleton c.Id) c whole e
    // Is every storage the callable may return here one its caller lent it for
    // writing, handed back as itself, or a copy the callable makes? `part` picks one
    // member of a returned tuple or struct literal.
    let lent (part: (IRExpr -> IRExpr option) option) (e: IRExpr) =
        let lentOnly (c: IRCallable) (e: IRExpr) =
            match swStorageOf wj.Walk 48 (Some c) e with
            | Some ids ->
                let mut = wjMutPositions wj c
                let mine = c.Params |> List.indexed |> List.filter (fst >> mut.Contains) |> List.map (fun (_, p) -> p.VarId) |> Set.ofList
                let outside = ids |> Set.filter (fun id -> wj.Walk.ParamOwners.ContainsKey id || not (wjOwnedBy wj c id))
                let back = lazy (handBack c e)
                not outside.IsEmpty
                && (if Set.isSubset outside mine then back.Force().Plain || not (back.Force().Asked)
                    else back.Force().Plain && settlesArms c part.IsNone e)
            | None -> false
        match bare e with
        | IRApp (f, _, _) ->
            (match wj.Walk.Resolve f, part with
             | Some c, None -> lentOnly c c.Body
             | Some c, Some pick -> (match pick (snd (IRLift.peelLetChain c.Body)) with Some member' -> lentOnly c member' | None -> false)
             | None, _ -> false)
        | _ -> false
    // minted names that are assigned (fillAskedArms), recorded as `let mut`s
    let letMuts = System.Collections.Generic.HashSet<IRId>()
    // the names bound to a carrier a rebuilt copy reads (undoneArm)
    let carrierNames = System.Collections.Generic.HashSet<IRId>()
    // `let s = e; let c = s; finish c`
    let copyOf (e: IRExpr) (finish: IRExpr -> IRExpr) =
        let v = bare e
        let ty = typeOf v
        let copy = builder.FreshId()
        copies.Add copy |> ignore
        match v with
        | IRVar _ -> IRLet (copy, v, finish (IRVar (copy, ty)))
        | _ ->
            let shared = builder.FreshId()
            IRLet (shared, v, IRLet (copy, IRVar (shared, ty), finish (IRVar (copy, ty))))
    // One member of a returned tuple or struct literal, or of the literal each arm of a returned select makes:
    // the same select over that member.
    // WALKER: spine -- a returned select or block, down to the literals; default = the literal's member by `step`, None for a value of another form
    let rec memberOf (step: IRExpr -> IRExpr option) (e: IRExpr) : IRExpr option =
        StackGuard.check "returned storage" Blade.Ast.noSpan
        match bare e with
        | IRIf (cond, a, b) -> Option.map2 (fun a b -> IRIf (cond, a, b)) (memberOf step a) (memberOf step b)
        | IRMatch (scrut, cases) ->
            let bodies = cases |> List.map (fun k -> memberOf step k.Body)
            if bodies |> List.forall Option.isSome
            then Some (IRMatch (scrut, List.map2 (fun (k: IRMatchCase) (b: IRExpr option) -> { k with Body = b.Value }) cases bodies))
            else None
        | IRLet (id, v, rest) -> memberOf step rest |> Option.map (fun rest -> IRLet (id, v, rest))
        | e -> step e
    let tupleMember (k: int) = memberOf (function IRTuple es when k < es.Length -> Some (es[k]) | _ -> None)
    let structMember (f: string) = memberOf (function IRStructLit (_, fs) -> fs |> List.tryFind (fst >> (=) f) |> Option.map snd | _ -> None)
    // The carrier `v` (already a name) rebuilt over copies of its arrays. `pick`
    // finds the member of the returned literal this one is, when the call shows it.
    let rec rebuild (call: IRExpr) (pick: IRExpr -> IRExpr option) (ty: IRType) (v: IRExpr) : IRExpr =
        match stripUnits ty with
        | t when writeRulesIsArrayTy t -> if not (asksForCopy call) && lent (Some pick) call then v else copyOf v id
        | IRTTuple ts ->
            let at k (e: IRExpr) = pick e |> Option.bind (tupleMember k)
            IRTuple (ts |> List.mapi (fun k t -> rebuild call (at k) t (IRTupleProj (v, k, false))))
        | IRTNamed n when carrierType ty ->
            let at f (e: IRExpr) = pick e |> Option.bind (structMember f)
            IRStructLit (n, structFields[n] |> List.map (fun (f, t) -> (f, rebuild call (at f) t (IRFieldAccess (v, f)))))
        | _ -> v
    let carrierCopy (e: IRExpr) (finish: IRExpr -> IRExpr) =
        let shared, ty = builder.FreshId(), typeOf (bare e)
        carrierNames.Add shared |> ignore
        IRLet (shared, bare e, finish (rebuild e Some ty (IRVar (shared, ty))))
    // May two arrays of the tuple or struct this call returns be one storage? Judged on the members of the literal the
    // callee returns; of any other form, yes. (A `mut` parameter handed back twice is the caller's one array.)
    let membersMayAlias (e: IRExpr) =
        // WALKER: spine -- the members of a returned tuple or struct literal; default [] = a member with no array (a scalar)
        let rec arrays (c: IRCallable) (e: IRExpr) : Set<IRId> option list =
            match bare e with
            | IRTuple es -> es |> List.collect (arrays c)
            | IRStructLit (_, fs) -> fs |> List.collect (snd >> arrays c)
            | v when isArr v || isCarrier v -> [ swStorageOfStrict wj.Walk 48 (Some c) v ]
            | _ -> []
        let rec leaves (t: IRType) =
            match stripUnits t with
            | t when writeRulesIsArrayTy t -> 1
            | IRTTuple ts -> ts |> List.sumBy leaves
            | IRTNamed n when carrierType t -> structFields[n] |> List.sumBy (snd >> leaves)
            | _ -> 0
        match bare e with
        | IRApp (f, _, _) as v when leaves (typeOf v) >= 2 ->
            (match wj.Walk.Resolve f with
             | None -> true
             | Some c ->
                 match bare (snd (IRLift.peelLetChain c.Body)) with
                 | IRTuple _ | IRStructLit _ as tail ->
                     let ms = arrays c tail
                     ms |> List.exists Option.isNone
                     || (let ids = ms |> List.map Option.get in (ids |> List.sumBy Set.count) > (Set.unionMany ids).Count)
                 | _ -> true)
        | _ -> false
    // Must this value be detached, given what may be written while it is read?
    let detaches (owner: IRCallable option) (name: IRId option) (written: Lazy<CellWrites>) (e: IRExpr) =
        (asksForCopy e || carrierCall e || not (lent None e))
        && ((match heldBy owner e with
             | None -> false
             | Some held -> sharesWith owner held name (written.Force ()))
            || (carrierCall e && membersMayAlias e
                && (match name with
                    | Some n -> let w = expand (written.Force ()) in w.Untraced || w.Cells.Contains n
                    | None -> false)))
    let everywhere =
        lazy (
            let code = setup.Sites |> List.map (fun (_, o, e) -> (o, e))
            let payloads = setup.SidePayloads |> List.map (fun (_, e) -> (None, e))
            code @ payloads |> List.fold (fun acc (o, e) -> joinWrites acc (writesOf o e)) noWrites)
    // What may be written while a value kept past its statement is read: in a
    // session, anything.
    let anything = lazy { noWrites with Untraced = true }
    let ever = if openEnded then lazy (joinWrites (everywhere.Force ()) (anything.Force ())) else everywhere
    // THE ESCAPING BINDERS: a `let` or parameter whose storage may be read after
    // its scope ends. Captured by a callable that is kept, stored through an
    // assignment to anything but a local's whole name, or handed to a parameter
    // that escapes. (A RETURNED value is the caller's to judge: its storage is in
    // the return summary.)
    let escaping =
        lazy (
            let out = System.Collections.Generic.HashSet<IRId>()
            let storageOf owner (e: IRExpr) =
                match swStorageOfStrict wj.Walk 48 owner e with
                | Some ids -> Set.map carrierOr ids
                | None -> collectVarRefsIR e
            let facts =
                setup.Sites |> List.map (fun (_, owner, root) ->
                    let d = directCellWrites wj owner root
                    let stored = ResizeArray<IRId>()
                    visitTopDown (fun n ->
                        (match n with
                         | IRAssign (IRVar (id, _), _) when localTo owner id -> ()
                         | IRAssign (_, v) when wj.Walk.HoldsStorage v -> stored.AddRange (storageOf owner v)
                         | _ -> ())
                        true) root
                    (owner, d, stored))
            let captured = System.Collections.Generic.HashSet<IRId>()
            let rec capture (c: IRCallable) =
                if captured.Add c.Id then
                    for cap in c.Captures do
                        out.Add cap.Id |> ignore
                        match wj.Funcs.TryFind cap.Id with
                        | Some g -> capture g
                        | None -> ()
            for (_, d, stored) in facts do
                for id in stored do out.Add id |> ignore
                for c in d.Kept do capture c
            let mutable changed = true
            while changed do
                changed <- false
                for (owner, d, _) in facts do
                    for (c, args) in d.Calls do
                        if args.Length = c.Params.Length then
                            for (p, a) in List.zip c.Params args do
                                if out.Contains p.VarId && wj.Walk.HoldsStorage a then
                                    for id in storageOf owner a do
                                        if out.Add id then changed <- true
            out)
    // The members of a carrier literal that hand out storage (memberHandsOut's
    // walk), given what may be written while the carrier is read.
    // WALKER: spine -- memberHandsOut's own walk; default = "as written", safe because only a value memberHandsOut admits reaches it
    let rec detachMembers (owner: IRCallable option) (written: Lazy<CellWrites>) (e: IRExpr) : IRExpr =
        let one (x: IRExpr) =
            if handsOut x then
                if not (detaches owner None written x) then x
                elif carrierCall x then carrierCopy x id
                else copyOf x id
            elif memberHandsOut x then detachMembers owner written x
            else x
        match bare e with
        | IRTuple es -> IRTuple (es |> List.map one)
        | IRStructLit (n, fs) -> IRStructLit (n, fs |> List.map (fun (f, x) -> (f, one x)))
        | IRIf (c, a, b) -> IRIf (c, one a, one b)
        | IRMatch (s, cases) -> IRMatch (s, cases |> List.map (fun c -> { c with Body = one c.Body }))
        | IRLet (id, v, b) -> IRLet (id, v, (match b with IRLet _ -> detachMembers owner written b | _ -> one b))
        | _ -> e
    // A member of a returned tuple or struct literal that hands a `mut` parameter back in one of its arms, `((if k == 0
    // then x else snap(x)), { x(1) = 5; .. })` (gap G829): that arm is the caller's array (formalism 2.7), whatever a
    // later member writes. An arm that asks for a copy gets it from copyAskedMembers, where it stands, and any other
    // one here, if a later member may write it. None: no arm hands a parameter back.
    let sharedMember (c: IRCallable) (written: Lazy<CellWrites>) (e: IRExpr) : IRExpr option =
        let plain (leaf: IRExpr) = (handBack c leaf).Plain && (swStorageOf wj.Walk 48 (Some c) leaf).IsSome
        let mutable shares = false
        // WALKER: spine -- the values of a select and a block; default = one value, judged by how it hands its array back
        let rec arm (e: IRExpr) : IRExpr =
            StackGuard.check "returned storage" Blade.Ast.noSpan
            match e with
            | IRIf (cond, a, b) -> let a' = arm a in IRIf (cond, a', arm b)
            | IRMatch (scrut, cases) -> IRMatch (scrut, cases |> List.map (fun k -> { k with Body = arm k.Body }))
            | IRLet (id, v, rest) -> IRLet (id, v, arm rest)
            | _ when plain e -> shares <- true; e
            | _ when (handBack c e).Asked -> e
            | _ ->
                match heldBy (Some c) e with
                | Some held when sharesWith (Some c) held None (written.Force ()) -> copyOf e id
                | _ -> e
        if (wjMutPositions wj c).IsEmpty || not (isArr e) || not (handBack c e).Plain then None
        else
            let e' = arm e
            if shares then Some e' else None
    // An operand that hands out storage, when a sibling operand or the node's own
    // callee or kernel may write it. `returned`: n is a tuple or struct literal its owner returns.
    let detachOperands (returned: bool) (keptBy: IRExpr -> IRExpr -> bool) (owner: IRCallable option) (n: IRExpr) =
        match n with
        | ExprShape (kids, rebuildNode) ->
            let detachOperand (i: int) (kid: IRExpr) =
                if not (handsOut kid) then kid
                else
                    let others =
                        lazy (
                            let node = directCellWrites wj owner n
                            let within = kids |> List.map (directCellWrites wj owner)
                            let siblings =
                                within |> List.indexed |> List.filter (fst >> (<>) i)
                                |> List.fold (fun acc (_, d) -> joinWrites acc (cellWritesOf wj (table.Force ()) owner d)) noWrites
                            // what the node itself runs: its calls that belong to no operand
                            let own =
                                node.Calls |> List.filter (fun (_, args) ->
                                    not (within |> List.exists (fun d -> d.Calls |> List.exists (fun (_, a) -> obj.ReferenceEquals (a, args)))))
                            joinWrites siblings (cellWritesOf wj (table.Force ()) owner { Own = noWrites; Calls = own; Named = node.Named; Kept = [] }))
                    let others = if keptBy n kid then ever else others
                    if not (detaches owner None others kid) then kid
                    elif carrierCall kid then carrierCopy kid id
                    else
                        match (if returned then owner |> Option.bind (fun c -> sharedMember c others kid) else None) with
                        | Some shared -> shared
                        | None -> copyOf kid id
            let kids' = kids |> List.mapi detachOperand
            if List.forall2 (fun (a: IRExpr) b -> obj.ReferenceEquals (a, b)) kids kids' then n else rebuildNode kids'
    // The parameter an operand of a call is handed to escapes the call.
    let keptByCallee (n: IRExpr) (kid: IRExpr) =
        match n with
        | IRApp (f, args, _) ->
            let callees = match wj.Walk.Resolve f with Some c -> [ c ] | None -> if writeRulesTypeIsArray f then [] else swFnValueCandidates wj.Walk None f None
            callees |> List.exists (fun c ->
                args.Length <> c.Params.Length
                || List.zip c.Params args |> List.exists (fun (p, a) -> obj.ReferenceEquals (a, kid) && escaping.Force().Contains p.VarId))
        | _ -> false
    let rewrite (owner: IRCallable option) (root: IRExpr) =
        if not (anySite root) then root
        else
        let wholeBody = lazy (writesOf owner root)
        let compared = lazy (comparedCalls root)
        let sameName (a: IRExpr) (b: IRExpr) = match a, b with IRVar (x, _), IRVar (y, _) -> x = y | _ -> false
        // (`assign`: the assignment the copy replaces, for its location)
        let assignCopy (assign: IRExpr) (target: IRExpr) (v: IRExpr) =
            if isCarrier v then carrierCopy v (fun copy -> withAssignParts assign (target, copy)) else copyOf v (fun copy -> withAssignParts assign (target, copy))
        // An arm this pass made a copy in, and the assignment it was before (its value under the arm's own lets),
        // with the assignment node itself, which carries the location.
        // WALKER: spine -- an arm's let chain to its assignment; default None = "not one assignment", safe because the arms then stay as they are
        let rec undoneArm (e: IRExpr) : (IRExpr * IRExpr * IRExpr) option =
            match e with
            | IRAssign (IRVar _ as t, v) -> Some (e, t, v)
            | IRLet (c, (IRVar _ as source), (IRAssign (IRVar _ as t, IRVar (c2, _)) as a)) when c = c2 && copies.Contains c -> Some (a, t, source)
            | IRLet (s, v, IRLet (c, IRVar (s2, _), (IRAssign (IRVar _ as t, IRVar (c2, _)) as a))) when s = s2 && c = c2 && copies.Contains c -> Some (a, t, v)
            | IRLet (s, v, (IRAssign (IRVar _ as t, _) as a)) when carrierNames.Contains s -> Some (a, t, v)
            | IRLet (id, v, body) -> undoneArm body |> Option.map (fun (a, t, x) -> (a, t, IRLet (id, v, x)))
            | _ -> None
        // WALKER: spine -- the same chain; default false = "no copy was made here"
        let rec detachedArm (e: IRExpr) =
            match e with
            | IRLet (c, _, body) -> copies.Contains c || carrierNames.Contains c || detachedArm body
            | _ -> false
        let node (returned: bool) (n: IRExpr) =
            match n with
            | IRLet (id, v, body) ->
                (match computedName v with
                 | Some (src, name) when not (setup.Deferred.Contains src) ->
                     copies.Add id |> ignore
                     IRLet (id, name, body)
                 | _ ->
                 let rest = if escaping.Force().Contains id then ever else lazy (writesOf owner body)
                 if memberHandsOut v then
                     let v' = detachMembers owner rest v
                     IRLet (id, v', body)
                 elif not (handsOut v && detaches owner (Some id) rest v) then n
                 elif carrierCall v then carrierCopy v (fun copy -> IRLet (id, copy, body))
                 else
                     let shared = builder.FreshId()
                     copies.Add id |> ignore
                     IRLet (shared, bare v, IRLet (id, IRVar (shared, typeOf (bare v)), body)))
            // TWO ARMS THAT ASSIGN ONE NAME are one assignment of the selected value: a copy made inside an arm would turn
            // the arm into a block no lane renders as a statement.
            | IRIf (c, a, b) when detachedArm a || detachedArm b ->
                (match undoneArm a, undoneArm b with
                 | Some (a1, t1, x), Some (_, t2, y) when sameName t1 t2 -> assignCopy a1 t1 (IRIf (c, x, y))
                 | _ -> n)
            | IRMatch (s, cases) when cases |> List.exists (fun c -> detachedArm c.Body) ->
                let arms = cases |> List.map (fun c -> undoneArm c.Body)
                (match arms with
                 | Some (a1, t, _) :: _ when arms |> List.forall (function Some (_, t2, _) -> sameName t t2 | None -> false) ->
                     assignCopy a1 t (IRMatch (s, List.zip cases arms |> List.map (fun (c, a) -> let (_, _, x) = a.Value in { c with Body = x })))
                 | _ -> n)
            // a whole row's store copies the cells itself (rowStoreOf)
            | IRAssign (target, _) when (match rowStoreOf target with Some (_, at, _) -> Blade.Optimize.holdsNoStorage at.ElemType | None -> false) -> n
            // a field or a cell takes the value for as long as its array lives
            | IRAssign (target, v) when (match target with IRVar _ -> false | _ -> true) && (handsOut v || memberHandsOut v) ->
                if memberHandsOut v then withAssignParts n (target, detachMembers owner ever v)
                elif not (detaches owner None ever v) then n
                elif carrierCall v then carrierCopy v (fun copy -> withAssignParts n (target, copy))
                else copyOf v (fun copy -> withAssignParts n (target, copy))
            | IRAssign (IRVar (id, _) as target, v) when memberHandsOut v ->
                let written = if localTo owner id && not (escaping.Force().Contains id) then wholeBody else ever
                withAssignParts n (target, detachMembers owner written v)
            | IRAssign (IRVar (id, _) as target, v) when mayHandOutAssigned target v ->
                let written = if localTo owner id && not (escaping.Force().Contains id) then wholeBody else ever
                // (a call compared on its way here is judged as the call in place is)
                let made = match v with IRVar (c, _) when compared.Force().ContainsKey c -> not (let call = compared.Force()[c] in handsOut call && detaches owner (Some id) written call) | _ -> false
                if made then n else
                let sharing =
                    match bare v with
                    | IRVar (src, _) when setup.Deferred.Contains src -> false
                    | _ -> detaches owner (Some id) written v
                if not sharing then n
                elif carrierCall v then carrierCopy v (fun copy -> withAssignParts n (target, copy))
                else copyOf v (fun copy -> withAssignParts n (target, copy))
            | IRAssign _ -> n
            | _ when isSite n -> detachOperands returned keptByCallee owner n
            | _ -> n
        // The value a callable returns, down to the tuple or struct literal it makes: the same rewrite, which there
        // knows that the caller gets the members.
        // WALKER: spine -- the returned blocks, selects and literals; default = an operand like any other (mapIRExpr)
        let rec result (e: IRExpr) : IRExpr =
            StackGuard.check "returned storage" Blade.Ast.noSpan
            let inside = mapIRExpr (node false)
            match e with
            | IRLet (id, v, body) -> let v' = inside v in node false (IRLet (id, v', result body))
            | IRIf (c, a, b) when isCarrier e ->
                let c' = inside c
                let a' = result a
                node false (IRIf (c', a', result b))
            | IRMatch (s, cases) when isCarrier e ->
                let s' = inside s
                node false (IRMatch (s', cases |> List.map (fun k -> { k with Guard = Option.map inside k.Guard; Body = result k.Body })))
            | IRTuple es when isCarrier e -> node true (IRTuple (es |> List.map result))
            | IRStructLit (name, fs) when isCarrier e -> node true (IRStructLit (name, fs |> List.map (fun (f, x) -> (f, result x))))
            | _ -> inside e
        if owner.IsSome then result root else mapIRExpr (node false) root
    let quietIR (e: IRExpr) = not (existsIRExpr (fun n -> match n with IRApp _ | IRAssign _ | IRLet _ -> true | _ -> false) e)
    // a name in scope ahead of the select (a pattern variable of an arm is not)
    let inScopeAhead (c: IRCallable) (lets: (IRId * IRType * IRExpr) list) (id: IRId) =
        not (setup.Deferred.Contains id)
        && (c.Params |> List.exists (fun p -> p.VarId = id) || lets |> List.exists (fun (l, _, _) -> l = id))
    // WALKER: spine -- the values of the select, to the first bracket literal (IRLift.selectIntoBuffer's own walk); default false = "no literal here"
    let rec makesLiteral (e: IRExpr) =
        match e with
        | IRArrayLit _ -> true
        | IRIf (_, a, b) -> makesLiteral a || makesLiteral b
        | IRMatch (_, cases) -> cases |> List.exists (fun k -> makesLiteral k.Body)
        | IRLet (_, _, e) | IRCompute e -> makesLiteral e
        | _ -> false
    // `if k > 0 then x else snap(x)` (gap G795), with every arm run once and where it stands:
    //     let own = ..     (storage for what the other arms make: `start`)
    //     let arm = 0
    //     if k > 0 then arm = 1 else own = <a copy of snap(x)>
    //     if arm == 1 then x else own
    // An arm that shares the lent array only notes its number, and its value stands after the select, with
    // nothing in between; an integer it reads that its arm binds (`let j = k + 1 in m(j)`) is kept in a name
    // beside `arm`. A value that reads something else its arm binds (the row a call gave back, a member of a
    // tuple) is itself kept, as the array it is: `held = r`, a name for the same cells. None: no arm shares, or
    // no array of the result's shape is in scope to start `own` from. Gives the bindings and the value after them.
    // `members`: the literal the select is a member of, whose later members may run between those two.
    let fillAskedArms (c: IRCallable) (lets: (IRId * IRType * IRExpr) list) (members: IRExpr option) (tail: IRExpr) : ((IRId * IRType * IRExpr) list * IRExpr) option =
        let ahead = inScopeAhead c lets
        let shared = ResizeArray<IRExpr>()
        let own, which = builder.FreshId(), builder.FreshId()
        let int64Ty = IRTScalar ETInt64
        // the result's extents, when they are all literals: `own` can start as an unfilled pool
        let plainExtents =
            match stripUnits (typeOf tail) with
            | ArrayElem at ->
                at.IndexTypes |> List.map (fun ix ->
                    match ix.Extent with
                    | IRLit (IRLitInt n) when ix.IxKind = IxKPlain && ix.Symmetry = SymNone && ix.Rank = 1 -> Some n
                    | _ -> None)
            | _ -> [ None ]
        // a literal of scalar cells is written into that pool cell by cell, so that it needs no second one
        // WALKER: whitelist -- the bracket nest of a literal of the result's shape; default None = "assigned whole", safe because `own` then takes the literal's array
        let rec cellsOf (at: IRExpr list) (rest: int64 option list) (e: IRExpr) : (IRExpr list * IRExpr) list option =
            match e, rest with
            | IRArrayLit (es, _), Some n :: below when int64 es.Length = n ->
                let cells = es |> List.mapi (fun i x -> cellsOf (at @ [ IRLit (IRLitInt (int64 i)) ]) below x)
                if cells |> List.forall Option.isSome then Some (cells |> List.collect Option.get) else None
            | cell, [] when not (isArr cell) -> Some [ (at, cell) ]
            | _ -> None
        let assignOwn (v: IRExpr) =
            match cellsOf [] plainExtents (match v with IRCompute lit -> lit | _ -> v) with
            | Some cells when not cells.IsEmpty && List.forall Option.isSome plainExtents ->
                let rec inOrder (stmts: IRExpr[]) =
                    if stmts.Length = 1 then stmts[0]
                    else
                        let (first, second) = Array.splitAt (stmts.Length / 2) stmts
                        IRLet (builder.FreshId(), inOrder first, inOrder second)
                let whole = IRVar (own, typeOf tail)
                inOrder [| for (at, cell) in cells -> IRAssign (IRIndex (whole, at, None), cell) |]
            | _ -> IRAssign (IRVar (own, typeOf v), v)
        let extents (t: IRType) = match stripUnits t with ArrayElem at -> Some (at.IndexTypes |> List.map (fun ix -> (ix.Rank, ix.Extent))) | _ -> None
        let wholeParam (accept: IRId -> bool) (t: IRType) : IRExpr option =
            c.Params |> List.tryFind (fun p -> accept p.VarId && extents p.Type = extents t) |> Option.map (fun p -> IRVar (p.VarId, p.Type))
        // arrays a sharing arm reaches only by a name of its own: the names that hold them past the select
        let held = ResizeArray<IRId * IRType>()
        // integers an arm binds and its shared value reads: the names they are kept in past the select
        let kept = ResizeArray<IRId * IRType>()
        let assigned =
            lazy (
                let ids = System.Collections.Generic.HashSet<IRId>()
                iterIRExpr (fun n -> match n with IRAssign (IRVar (id, _), _) -> ids.Add id |> ignore | _ -> ()) (Option.defaultValue tail members)
                ids)
        // may the value be read after the later members ran?
        let keeps (e: IRExpr) =
            members.IsNone || (quietIR e && not (existsIRExpr (fun n -> match n with IRVar (id, _) -> assigned.Force().Contains id | _ -> false) e))
        let rec isInteger (t: IRType) =
            match t with
            | IRTScalar (ETInt64 | ETInt32 | ETNat32 | ETNat64) | IRTNat _ -> true
            | Tagged inner -> isInteger inner
            | _ -> false
        let share (inArm: Set<IRId>) (value: IRExpr) =
            let read = System.Collections.Generic.Dictionary<IRId, IRType>()
            iterIRExpr (fun n -> match n with IRVar (id, t) when inArm.Contains id -> read[id] <- t | _ -> ()) value
            let renamed =
                [ for kv in read ->
                    let name = builder.FreshId()
                    kept.Add ((name, kv.Value))
                    (kv.Key, name, kv.Value) ]
            let value = value |> mapIRExpr (fun n ->
                match n with
                | IRVar (id, t) -> (match renamed |> List.tryFind (fun (a, _, _) -> a = id) with Some (_, name, _) -> IRVar (name, t) | None -> n)
                | _ -> n)
            let k =
                match shared |> Seq.tryFindIndex ((=) value) with
                | Some k -> k
                | None -> shared.Add value; shared.Count - 1
            let note = IRAssign (IRVar (which, int64Ty), IRLit (IRLitInt (int64 (k + 1))))
            List.foldBack (fun (id, name, t) rest -> IRLet (builder.FreshId(), IRAssign (IRVar (name, t), IRVar (id, t)), rest)) renamed note
        // A view the arm names (`let r = m(1 - j) in r`), read by its own subscripts: arithmetic on names nothing
        // assigns, which gives the same row a second time. Their bounds checks ran where the arm bound the view.
        // WALKER: whitelist -- a subscript that may be read again; default None = the view is not re-read, the leaf stays as written
        let rec again (e: IRExpr) : IRExpr option =
            match e with
            | IRLit _ -> Some e
            | IRVar (s, t) when isInteger t && not (assigned.Force().Contains s) -> Some e
            | IRLet (_, IRConstraintCheck _, at) -> again at
            // an index cast (`m((j : R))`) names its value for the check
            | IRLet (id, v, at) ->
                (match again v, again at with
                 | Some v, Some at -> Some (at |> mapIRExpr (fun n -> match n with IRVar (r, _) when r = id -> v | _ -> n))
                 | _ -> None)
            | IRBinOp (mode, op, a, b, at) ->
                (match again a, again b with
                 | Some a, Some b -> Some (IRBinOp (mode, op, a, b, at))
                 | _ -> None)
            | _ -> None
        // WALKER: whitelist -- an arm's name for a view, and the view; default = the value as written, judged by `readsOnlyIntegers`
        let rec viewOf (lets: Map<IRId, IRExpr>) (e: IRExpr) =
            match e with
            | IRVar (id, _) when lets.ContainsKey id && not (assigned.Force().Contains id) ->
                (match lets[id] with
                 | IRVar _ as name -> viewOf lets name
                 | IRIndex (IRVar (a, _) as from, at, tag) as view when isArr view && not (assigned.Force().Contains a) ->
                     let at' = at |> List.choose again
                     if at'.Length = at.Length then IRIndex (from, at', tag) else e
                 | _ -> e)
            | _ -> e
        let readsOnlyIntegers (inArm: Set<IRId>) (e: IRExpr) =
            not (existsIRExpr (fun n -> match n with IRVar (id, t) -> inArm.Contains id && not (isInteger t) | _ -> false) e)
        // `inArm`: the names the arm binds on the way to the value, `lets` those a `let` binds
        // the values of nested selects and blocks, each replaced by a statement; any other form is one value, judged by how it hands its array back
        // WALKER: spine -- the value positions of a select and a block; any other form is one value, judged whole by how it hands its array back
        let rec statement (lets: Map<IRId, IRExpr>) (inArm: Set<IRId>) (e: IRExpr) : IRExpr =
            StackGuard.check "returned storage" Blade.Ast.noSpan
            match e with
            | IRIf (cond, a, b) -> let a' = statement lets inArm a in IRIf (cond, a', statement lets inArm b)
            | IRMatch (scrut, cases) ->
                IRMatch (scrut, cases |> List.map (fun k -> { k with Body = statement lets (Set.union inArm (patternBoundIds k.Pattern)) k.Body }))
            | IRLet (id, v, body) -> IRLet (id, v, statement (lets.Add (id, v)) (inArm.Add id) body)
            | leaf ->
                let hands = handBack c leaf
                if hands.Plain then
                    let value = viewOf lets leaf
                    if keeps value && readsOnlyIntegers inArm value then share inArm value
                    else
                        // a name the arm binds to one whole parameter
                        let whole = swStorageOf wj.Walk 48 (Some c) leaf |> Option.map (Set.filter wj.Walk.ParamOwners.ContainsKey)
                        match leaf, whole |> Option.filter (fun ids -> ids.Count = 1) |> Option.bind (fun ids -> wholeParam ids.Contains (typeOf leaf)) with
                        | IRVar _, Some name when not hands.Asked -> share Set.empty name
                        | _ ->
                            let name = builder.FreshId()
                            held.Add ((name, typeOf leaf))
                            IRLet (builder.FreshId(), IRAssign (IRVar (name, typeOf leaf), leaf), share Set.empty (IRVar (name, typeOf leaf)))
                elif hands.Asked then copyOf leaf assignOwn
                else assignOwn leaf
        let filled = statement Map.empty Set.empty tail
        // storage of the result's shape: an unfilled pool when its extents are literals, else a copy of a
        // parameter, or of the first row of one a sharing arm takes a row of
        let start =
            (if List.forall Option.isSome plainExtents then Some (IRUninit (typeOf tail)) else None)
            |> Option.orElseWith (fun () -> wholeParam (fun _ -> true) (typeOf tail))
            |> Option.orElseWith (fun () ->
                shared |> Seq.tryPick (function
                    | IRIndex (IRVar (id, _) as a, at, tag) when ahead id -> Some (IRIndex (a, at |> List.map (fun _ -> IRLit (IRLitInt 0L)), tag))
                    | _ -> None))
        if shared.Count = 0 || start.IsNone then None
        else
            copies.Add own |> ignore
            letMuts.Add own |> ignore
            letMuts.Add which |> ignore
            let keptLets =
                [ for (name, t) in kept ->
                    letMuts.Add name |> ignore
                    (name, t, IRLit (IRLitInt 0L)) ]
            let heldLets =
                [ for (name, t) in held ->
                    letMuts.Add name |> ignore
                    (name, t, IRVar (own, typeOf tail)) ]
            let ty = typeOf tail
            let source =
                match start.Value with
                | (IRVar _ | IRUninit _) as from -> [ (own, ty, from) ]
                | view -> let v = builder.FreshId() in [ (v, ty, view); (own, ty, IRVar (v, ty)) ]
            let isArm (k: int) = IRBinOp (IRElementwise, IREq, IRVar (which, int64Ty), IRLit (IRLitInt (int64 k)), SrcLoc.Nowhere)
            let value =
                shared |> Seq.indexed |> Seq.fold (fun rest (k, leaf) -> IRIf (isArm (k + 1), leaf, rest)) (IRVar (own, ty))
            Some (source @ (which, int64Ty, IRLit (IRLitInt 0L)) :: keptLets @ heldLets @ [ (builder.FreshId(), IRTUnit, filled) ], value)
    // no array of the result's shape to fill for the literal, and the lift would copy the sharing arm's cells into the literal's buffer
    let refuseLiteralArm (c: IRCallable) =
        refuseLowering (IR.declSpanOf c.SourceName)
            ($"'{c.SourceName}' hands back a `mut` parameter's array in one arm and an array literal in another, and no array of the result's shape is in scope to hold the literal: its length is known only when the program runs. A copy would not be the caller's array (formalism 2.7). "
             + "Bind the literal to a name before the `if` or `match`.")
    // A CALLABLE THAT SHARES IN ONE ARM AND COPIES IN ANOTHER, `if k > 0 then x else x |> compute`
    // (gap G758): its caller cannot tell which it got, so the copy is made here, ahead of the select and
    // after its condition, and the arm names it. Only an arm that is a computed name, or a view of one at
    // literal positions, with nothing between it and the select that calls, writes or binds: reading it
    // early cannot fail and reads the same cells. An arm of another form (`snap(x)`, `x(k) |> compute`, a
    // block) runs where it stands and fills an array of the callable's own: `fillAskedArms`. So does every arm
    // beside an array LITERAL (gap G871): the lift stores such a select into one buffer, the lent array's cells too.
    // A MEMBER of a returned tuple or struct literal that is such a select, `((if k > 0 then x else snap(x)), k)`,
    // is judged on its own, and its copy is made inside the arm that asks for it, as the block
    // `{ let s = snap(x); let c = s; c }` makes one. Beside an array literal (gap G829) the member goes through
    // `fillAskedArms` too: its statements stand ahead of the tuple, so what the members written before it run is
    // named ahead of them, in written order. Gives the bindings and the literal after them.
    // `whole`: the returned value, a select where `members` is the literal one of its arms makes. A member that hands
    // the parameter back in one of them is shared for the caller, so where another arm asks for a copy it is made there.
    let copyAskedMembers (c: IRCallable) (lets: (IRId * IRType * IRExpr) list) (whole: IRExpr) (members: IRExpr) : (IRId * IRType * IRExpr) list * IRExpr =
        // WALKER: spine -- nested selects and blocks down to the values a member may be; default = the value as written, safe because only one `handBack` calls asked for is copied
        let rec arm (e: IRExpr) : IRExpr =
            StackGuard.check "returned storage" Blade.Ast.noSpan
            match e with
            | IRIf (cond, a, b) -> let a' = arm a in IRIf (cond, a', arm b)
            | IRMatch (scrut, cases) -> IRMatch (scrut, cases |> List.map (fun k -> { k with Body = arm k.Body }))
            | IRLet (id, v, rest) -> IRLet (id, v, arm rest)
            | _ ->
                let given = if isArr e then handBack c e else neverHandedBack
                if given.Asked && not given.Plain then copyOf e id else e
        let assigned =
            lazy (
                let ids = System.Collections.Generic.HashSet<IRId>()
                iterIRExpr (fun n -> match n with IRAssign (IRVar (id, _), _) -> ids.Add id |> ignore | _ -> ()) members
                ids)
        // Is a member's value the same after the statements of a later member?
        // WALKER: whitelist -- literals, names nothing assigns, and arrays named or viewed; default false = "named ahead", safe because a name only fixes when the value is read
        let rec settled (e: IRExpr) =
            match e with
            | IRLit _ -> true
            | IRVar (id, _) -> (isArr e || inScopeAhead c lets id) && not (assigned.Force().Contains id)
            | IRIndex (a, at, _) -> isArr e && settled a && at |> List.forall settled
            | _ -> false
        // WALKER: spine -- the members of the literal, through nested ones; default = the value named by a `let`, or as written where it is settled
        let rec named (e: IRExpr) =
            StackGuard.check "returned storage" Blade.Ast.noSpan
            match e with
            | IRTuple es -> let parts = es |> List.map named in List.collect fst parts, IRTuple (List.map snd parts)
            | IRStructLit (n, fs) ->
                let parts = fs |> List.map (snd >> named)
                List.collect fst parts, IRStructLit (n, List.map2 (fun (f, _) (_, v) -> (f, v)) fs parts)
            | _ when settled e -> [], e
            | _ -> let id, ty = builder.FreshId(), typeOf e in [ (id, ty, e) ], IRVar (id, ty)
        // the members in written order: one with statements has every member before it named
        let inOrder (parts: ((IRId * IRType * IRExpr) list * IRExpr) list) =
            match parts |> List.tryFindIndexBack (fun (stmts, _) -> not stmts.IsEmpty) with
            | None -> [], List.map snd parts
            | Some last ->
                let parts =
                    parts |> List.mapi (fun i (stmts, v) ->
                        if i >= last || not stmts.IsEmpty then stmts, v else named v)
                List.collect fst parts, List.map snd parts
        // WALKER: spine -- the members of the literal, through nested ones; default = the member as written, safe because only a select that both shares and copies, or shares beside an array literal, is rewritten
        let rec returned (across: IRExpr option) (e: IRExpr) : (IRId * IRType * IRExpr) list * IRExpr =
            StackGuard.check "returned storage" Blade.Ast.noSpan
            match e with
            | IRTuple es -> let (stmts, vs) = inOrder (es |> List.mapi (fun k e -> returned (Option.bind (tupleMember k) across) e)) in stmts, IRTuple vs
            | IRStructLit (n, fs) ->
                let (stmts, vs) = inOrder (fs |> List.map (fun (f, e) -> returned (Option.bind (structMember f) across) e))
                stmts, IRStructLit (n, List.map2 (fun (f, _) v -> (f, v)) fs vs)
            | _ when not (isArr e) -> [], e
            | _ ->
                let back = handBack c e
                let shared = back.Plain || (across |> Option.exists (fun m -> (handBack c m).Plain))
                match IRLift.peelLetChain e with
                | (own, (IRIf _ | IRMatch _ as select)) when back.Plain && makesLiteral select ->
                    (match fillAskedArms c (lets @ own) (Some members) select with
                     | Some (stmts, value) -> own @ stmts, value
                     | None -> refuseLiteralArm c)
                | _ when shared && back.Asked -> [], arm e
                | _ -> [], e
        returned (Some whole) members
    let copyAskedArms (c: IRCallable) (body: IRExpr) : IRExpr =
        let (lets, tail) = IRLift.peelLetChain body
        match tail with
        | IRTuple _ | IRStructLit _ when not (wjMutPositions wj c).IsEmpty ->
            let (stmts, tail') = copyAskedMembers c lets tail tail
            if stmts.IsEmpty && tail' = tail then body else IRLift.wrapLets (lets @ stmts) tail'
        // `if first then ([3, 3], k) else (x, k)`: the tuple or struct each arm makes
        | IRIf _ | IRMatch _ when not (isArr tail) && memberHandsOut tail && not (wjMutPositions wj c).IsEmpty ->
            // WALKER: spine -- the arms of a returned select, down to the literal each makes; default = the arm as written, safe because only such a literal has members to judge
            let rec arms (outer: (IRId * IRType * IRExpr) list) (e: IRExpr) : IRExpr =
                StackGuard.check "returned storage" Blade.Ast.noSpan
                let (own, value) = IRLift.peelLetChain e
                match value with
                | IRIf (cond, a, b) -> let a' = arms (outer @ own) a in IRLift.wrapLets own (IRIf (cond, a', arms (outer @ own) b))
                | IRMatch (scrut, cases) -> IRLift.wrapLets own (IRMatch (scrut, cases |> List.map (fun k -> { k with Body = arms (outer @ own) k.Body })))
                | IRTuple _ | IRStructLit _ ->
                    let (stmts, value') = copyAskedMembers c (outer @ own) tail value
                    if stmts.IsEmpty && value' = value then e else IRLift.wrapLets (own @ stmts) value'
                | _ -> e
            let tail' = arms lets tail
            if tail' = tail then body else IRLift.wrapLets lets tail'
        | _ ->
        let select = match tail with IRIf _ | IRMatch _ -> isArr tail | _ -> false
        if not select || (wjMutPositions wj c).IsEmpty then body
        else
        let back = handBack c c.Body
        let literal = makesLiteral tail
        if not (back.Plain && (back.Asked || literal)) then body
        else
        let bound = ResizeArray<IRId * IRType * IRExpr>()
        let ahead = inScopeAhead c lets
        let copied (arm: IRExpr) =
            match arm, bare arm with
            | IRCompute _, (IRVar (id, _) as name) when isArr name && ahead id -> Some name
            | IRCompute _, (IRIndex (IRVar (id, _), at, _) as view)
                when isArr view && ahead id && at |> List.forall (function IRLit (IRLitInt _) -> true | _ -> false) -> Some view
            | _ -> None
        // WALKER: spine -- nested selects down to their arms; default = the arm as written, safe because only a copy named by `copied` replaces one
        let rec arm (e: IRExpr) : IRExpr =
            match copied e with
            | Some source ->
                let ty = typeOf source
                // (a `let` of a view is a view: the copy is of its name)
                let name =
                    match source with
                    | IRVar _ -> source
                    | _ ->
                        let shared = builder.FreshId()
                        bound.Add ((shared, ty, source))
                        IRVar (shared, ty)
                let copy = builder.FreshId()
                copies.Add copy |> ignore
                bound.Add ((copy, ty, name))
                IRVar (copy, ty)
            | None ->
                match e with
                | IRIf (cond, a, b) when quietIR cond -> let a' = arm a in IRIf (cond, a', arm b)
                | IRMatch (scrut, cases) when quietIR scrut && cases |> List.forall (fun k -> k.Guard |> Option.forall quietIR) ->
                    IRMatch (scrut, cases |> List.map (fun k -> { k with Body = arm k.Body }))
                | _ -> e
        // does the copy ahead of the select reach every arm that needs one?
        // WALKER: spine -- `arm`'s own walk; default = an arm that hands back no value the caller owns, or is a call that settled it for itself (a select it does not enter: only the first)
        let rec served (outer: bool) (e: IRExpr) : bool =
            (copied e).IsSome
            || (match e with
                | IRIf (cond, a, b) when outer || quietIR cond -> served false a && served false b
                | IRMatch (scrut, cases) when (outer || quietIR scrut) && cases |> List.forall (fun k -> k.Guard |> Option.forall quietIR) ->
                    cases |> List.forall (fun k -> served false k.Body)
                | IRIf _ | IRMatch _ -> not (handBack c e).Asked
                | _ -> let hands = handBack c e in hands.Plain || not hands.Asked)
        let filled = if not literal && served true tail then None else fillAskedArms c lets None tail
        match filled with
        | Some (stmts, value) -> IRLift.wrapLets (lets @ stmts) value
        | None ->
        if literal then refuseLiteralArm c
        else
        // the outer condition runs first, whatever it does
        let first (cond: IRExpr) =
            if quietIR cond then [], cond
            else let id, ty = builder.FreshId(), typeOf cond in [ (id, ty, cond) ], IRVar (id, ty)
        let (before, tail') =
            match tail with
            | IRIf (cond, a, b) -> let (l, cond') = first cond in (l, (let a' = arm a in IRIf (cond', a', arm b)))
            | IRMatch (scrut, cases) when cases |> List.forall (fun k -> k.Guard |> Option.forall quietIR) ->
                let (l, scrut') = first scrut
                (l, IRMatch (scrut', cases |> List.map (fun k -> { k with Body = arm k.Body })))
            | _ -> ([], tail)
        if bound.Count = 0 then body else IRLift.wrapLets (lets @ before @ List.ofSeq bound) tail'
    // Every later module-level statement, for each module binding in run order.
    let later =
        lazy (
            let bindings = modules |> List.collect _.Bindings |> Array.ofList
            let payloads = setup.SidePayloads |> List.groupBy (fun (b, _) -> b.Id) |> Map.ofList
            let after = System.Collections.Generic.Dictionary<IRId, CellWrites>()
            let mutable acc = noWrites
            for i in bindings.Length - 1 .. -1 .. 0 do
                after[bindings[i].Id] <- acc
                acc <- joinWrites acc (writesOf None bindings[i].Value)
                for (_, e) in Map.tryFind bindings[i].Id payloads |> Option.defaultValue [] do acc <- joinWrites acc (writesOf None e)
            after)
    modules |> List.map (fun m ->
        copies.Clear()
        letMuts.Clear()
        // (the emission order follows ids, through this table: a minted binding stands at its origin's place)
        let origins = System.Collections.Generic.Dictionary<IRId, IRId>()
        let bindings =
            m.Bindings |> List.collect (fun b ->
                match computedName b.Value with
                | Some (src, name) when not (setup.Deferred.Contains src) -> [ { b with Value = name; IsMutable = true } ]
                | _ ->
                let value = rewrite None b.Value
                let written = if openEnded then anything elif escaping.Force().Contains b.Id then everywhere else lazy ((later.Force ())[b.Id])
                let value = if memberHandsOut b.Value then detachMembers None written value else value
                let sharing =
                    handsOut b.Value && not (setup.Deferred.Contains b.Id)
                    && detaches None (Some b.Id) written b.Value
                if not sharing then [ (if obj.ReferenceEquals (value, b.Value) then b else { b with Value = value }) ]
                else
                    // (a destructuring's hidden tuple is named by its pattern)
                    let word = b.Name |> String.map (fun c -> if System.Char.IsLetterOrDigit c then c else '_')
                    let shared = { b with Id = builder.FreshId(); Name = $"__shared_{word}"; Value = bare value; IsMutable = false }
                    origins[shared.Id] <- b.Id
                    if carrierCall b.Value then [ shared; { b with Value = rebuild b.Value Some b.Type (IRVar (shared.Id, b.Type)) } ]
                    else [ shared; { b with Value = IRVar (shared.Id, b.Type); IsMutable = true } ])
        let functions =
            m.Functions |> List.map (fun f ->
                let body = rewrite (Some f) f.Body |> copyAskedArms f
                if obj.ReferenceEquals (body, f.Body) then f else { f with Body = body })
        { m with
            Bindings = bindings; Functions = functions
            DerivedFuncOrigins = origins |> Seq.fold (fun acc kv -> Map.add kv.Key kv.Value acc) m.DerivedFuncOrigins
            MutableArrayLets = Seq.fold (fun s id -> Set.add id s) m.MutableArrayLets copies
            LetMutBinders = Seq.fold (fun s id -> Set.add id s) m.LetMutBinders letMuts })

/// A LOCAL ARRAY KEEPS STORAGE OF ITS OWN ACROSS A WHOLE ASSIGNMENT (gaps G78, G92). `let mut w = a` copies a; `w = a`
/// with no write that could tell was left sharing a's pool, so w no longer owned what it held and neither the pool it
/// dropped nor any later one could be freed (1.6 GB over 20,000 calls of 10,001 cells). Such an assignment takes a copy:
/// in straight-line code, and anywhere when w is also assigned an array made for it (`w = fresh(w); ..; w = a` in a
/// recursion step). A loop that only switches between existing arrays keeps the cheap form: it drops no pool per pass.
/// Function bodies only, plain dense arrays of scalars; every lane reads the copy through MutableArrayLets.
let private ownReboundLocals (builder: IRBuilder) (modules: IRModule list) : IRModule list =
    let plain (e: IRExpr) =
        match typeOf e with
        | ArrayElem at ->
            not at.IsVirtual && Blade.Optimize.holdsNoStorage at.ElemType
            && at.IndexTypes |> List.forall (fun ix -> ix.IxKind = IxKPlain && ix.Rank = 1 && ix.Symmetry = SymNone && ix.Dependencies.IsEmpty)
        | _ -> false
    let deferred = lazy (IRLift.computeDeferredIds (modules |> List.collect _.Bindings))
    modules |> List.map (fun m ->
        let moduleIds = m.Bindings |> List.map _.Id |> Set.ofList
        let locals = System.Collections.Generic.HashSet<IRId>()
        let given = System.Collections.Generic.HashSet<IRId>(m.Functions |> List.collect (fun f -> f.Params |> List.map _.VarId))
        let assigned = ResizeArray<IRId * IRExpr>()
        // (a call compared on its way to the assignment is made for it, as the call in place is)
        let compared = System.Collections.Generic.HashSet<IRId>()
        for f in m.Functions do
            iterIRExpr (fun n ->
                match n with
                | IRLet (id, _, _) -> locals.Add id |> ignore
                | IRAssign (IRVar (t, _), v) -> assigned.Add((t, v))
                | _ -> ()) f.Body
            compared.UnionWith (comparedCalls f.Body).Keys
        let target (t: IRId) = locals.Contains t && m.MutableArrayLets.Contains t
        // an array that exists without the assignment: a parameter, a stored module array, another assignable local,
        // or a choice of those
        // WALKER: whitelist -- the arrays an assigned value names; default false = "an array made for the assignment", safe because the assignment then keeps the form it had
        let rec existing (t: IRId) (v: IRExpr) =
            match v with
            | IRVar (s, _) when s <> t && plain v && not (compared.Contains s) ->
                given.Contains s || target s || (moduleIds.Contains s && not (deferred.Force().Contains s))
            | IRIf (_, a, b) -> existing t a && existing t b
            | _ -> false
        let made = assigned |> Seq.filter (fun (t, v) -> target t && not v.IsIRVar && not v.IsIRIf && not v.IsIRMatch) |> Seq.map fst |> Set.ofSeq
        // the assignments outside every loop, in the very body that binds the target (a kernel's body runs once a cell)
        let straight = System.Collections.Generic.HashSet<struct (IRId * IRId)>()
        let nameOf (v: IRExpr) = match v with IRVar (s, _) -> s | _ -> -1
        for f in m.Functions do
            let own = System.Collections.Generic.HashSet<IRId>()
            iterIRExpr (fun n -> match n with IRLet (id, _, _) -> own.Add id |> ignore | _ -> ()) f.Body
            let rec walk (e: IRExpr) =
                match e with
                | IRForRange _ -> ()
                | IRAssign (IRVar (t, _), v) when own.Contains t -> straight.Add(struct (t, nameOf v)) |> ignore
                | _ -> for k in childrenOf e do walk k
            walk f.Body
        let wanted (t: IRId) (v: IRExpr) =
            target t && (made.Contains t || straight.Contains(struct (t, nameOf v))) && existing t v
        if not (assigned |> Seq.exists (fun (t, v) -> wanted t v)) then m
        else
            let copies = System.Collections.Generic.HashSet<IRId>()
            let functions =
                m.Functions |> List.map (fun f ->
                    let body =
                        f.Body |> mapIRExpr (fun n ->
                            match n with
                            | IRAssign (IRVar (t, _) as target, v) when wanted t v ->
                                let copy, ty = builder.FreshId(), typeOf v
                                copies.Add copy |> ignore
                                let assign = withAssignParts n (target, IRVar (copy, ty))
                                if v.IsIRVar then IRLet (copy, v, assign)
                                else
                                    let chosen = builder.FreshId()
                                    IRLet (chosen, v, IRLet (copy, IRVar (chosen, ty), assign))
                            | _ -> n)
                    { f with Body = body })
            { m with Functions = functions; MutableArrayLets = Seq.fold (fun s id -> Set.add id s) m.MutableArrayLets copies })

/// THE MAPS A JOIN ALONE READS, WHERE THEIR WAITING WOULD SHOW (gap G1449). A map bound inside a
/// callable body is evaluated at its binding, and at module level one that writes is too (formalism
/// 10.2); a map only the operand slots of reduction joins read waits for the join instead
/// (`joinDeferrableIds`), which fuses it. That is a way to evaluate it, and no rule of the language:
/// where a write between the binding and the last cell of the join reaches what the map reads, the
/// two evaluations differ, so the map keeps its own, as it does when anything else reads it.
/// `hits` are the borrow's. Answers the modules with the maps they are about stored at their lets, or
/// the hits that are about no such map, which are refused. A pure map of module level waits by the
/// rule of the language and is not one of them.
let private storeJoinOperandsWrittenWhileWaiting (modules: IRModule list) (hits: BorrowHit list) : Result<IRModule list, BorrowHit list> =
    let isMap v = match v with IRApplyCombinator _ | IRComposeApply _ -> true | _ -> false
    let waiting = System.Collections.Generic.HashSet<IRId>()
    let lets (admits: IRExpr -> bool) (root: IRExpr) =
        iterIRExpr (fun n -> match n with IRLet (id, v, _) when isMap v && admits v -> waiting.Add id |> ignore | _ -> ()) root
    let allFuncs = modules |> List.collect _.Functions
    for m in modules do
        for f in m.Functions do lets (fun _ -> true) f.Body
        let writes = lazy (Optimize.scheduleMayWriteIn allFuncs m)
        for b in m.Bindings do
            if isMap b.Value then (if writes.Value b.Value then waiting.Add b.Id |> ignore)
            else lets (fun v -> writes.Value v) b.Value
    let about = hits |> List.map (fun h -> (h, Set.add h.Borrower h.OperandNames |> Set.filter waiting.Contains))
    match about |> List.filter (snd >> Set.isEmpty) |> List.map fst with
    | _ :: _ as refused -> Error refused
    | [] ->
        let stored = about |> List.map snd |> Set.unionMany
        let store (root: IRExpr) =
            root |> mapIRExpr (fun n -> match n with IRLet (id, v, b) when stored.Contains id && isMap v -> IRLet (id, IRCompute v, b) | n -> n)
        modules
        |> List.map (fun m ->
            { m with
                Functions = m.Functions |> List.map (fun f -> { f with Body = store f.Body })
                Bindings = m.Bindings |> List.map (fun b -> { b with Value = (if stored.Contains b.Id && isMap b.Value then IRCompute b.Value else store b.Value) }) })
        |> Ok

/// The write rules over the program. Answers the program: a map a join alone reads may have been
/// stored at its let (storeJoinOperandsWrittenWhileWaiting), and is judged again as stored.
let rec private refuseDeferredWritesAndUnorderedIfs (builder: IRBuilder) (splices: SpliceTable) (modules: IRModule list) : IRModule list =
    // (BLADE_PHASE_TIMING: the pass's parts, printed at its end)
    let swParts = System.Diagnostics.Stopwatch.StartNew()
    let parts = ResizeArray<string * int64>()
    let part (name: string) = parts.Add((name, swParts.ElapsedMilliseconds)); swParts.Restart()
    let setup = writeRulesSetup builder part modules
    let { Judgment = wj; Funcs = funcs; Lets = lets; Deferred = deferred; View = dv; Resolve = resolve
          AllBindings = allBindings; AllFuncs = allFuncs; BindingById = bindingById; Origins = origins
          FuncSpan = funcSpan; SidePayloads = sidePayloads; Sites = sites } = setup
    let st = wj.Walk
    wjRunFixpoint wj sites
    wjRefuseDeferredWrites wj
    // the side tables' payloads are call sites too (a random fill's
    // parameter, a compound / sparse operand: Codex diff review round 2)
    let sideSites = sidePayloads |> List.map (fun (b, e) -> (IR.declSpanOf b.Name, None, e))
    part "write fixpoint"
    let paramCands (a: IRExpr) : IRCallable list option =
        match a with
        | IRVar _ | IRParam _ when (try (match stripUnits (typeOf a) with FuncElem _ -> true | _ -> false) with _ -> false) ->
            (match swParamOfHead st None a with
             | Some (c, k) -> swParamCandidatesFrom st Set.empty c k
             | None -> None)
        | _ -> None
    refuseAliasedMutArgumentsWith origins allBindings allFuncs funcs lets deferred resolve (swStorageOfStrict st) st.HoldsStorage paramCands (sites @ sideSites)
    part "mut arguments"
    // ---- if values over computed arrays -----------------------------------------
    // (the rule: ifRule* and refuseUnorderedIfValues above)
    let aliasClasses = IRLift.deferredAliasClasses allBindings (IRLift.computeDeferredIds allBindings)
    let ifCtx : IfRuleCtx =
        { Funcs = funcs; Lets = lets; Deferred = deferred; View = dv; BindingById = bindingById; AliasClasses = aliasClasses }
    refuseUnorderedIfValues ifCtx modules allFuncs funcSpan
    part "if values"
    if Blade.Toolchain.envFlag Blade.Knobs.phaseTiming false then
        eprintfn "[phase] write rules: %s" (parts |> Seq.map (fun (n, ms) -> sprintf "%s %d ms" n ms) |> String.concat ", ")
    // R12's protected-parameter refusal comes LAST, so a program every other
    // rule of this pass already refuses keeps that rule's diagnostic
    match wj.PendingParamRefusal.Value with
    | Some d -> raise (Blade.Diagnostics.BladeDiagnosticException d)
    | None -> ()
    // THE BORROW (2026-11-23): last, so a program another rule of this pass
    // refuses keeps that rule's diagnostic; the first hit in evaluation order
    // (BLADE_PHASE_TIMING: the borrow's own parts, a line of their own)
    let swBorrow = System.Diagnostics.Stopwatch.StartNew()
    let borrowParts = ResizeArray<string * int64>()
    let borrowPart (name: string) = borrowParts.Add((name, swBorrow.ElapsedMilliseconds)); swBorrow.Restart()
    let printing () = borrowPrintingClasses ifCtx allBindings
    let bodySpans = sites |> List.choose (fun (sp, o, _) -> o |> Option.map (fun f -> (f, sp)))
    // (and the JIT time the judgment's first run pays, the most of its cost on
    // a small program: every thread's, so a background re-JIT counts too)
    let jit0 = System.Runtime.JitInfo.GetCompilationTime(false)
    let jitN0 = System.Runtime.JitInfo.GetCompiledMethodCount(false)
    let borrowHits = judgeBorrows borrowPart splices printing wj modules allFuncs bodySpans deferred
    if Blade.Toolchain.envFlag Blade.Knobs.phaseTiming false then
        let jit = System.Runtime.JitInfo.GetCompilationTime(false) - jit0
        let jitN = System.Runtime.JitInfo.GetCompiledMethodCount(false) - jitN0
        eprintfn "[phase] borrow: %s (of which JIT %d ms, %d methods)" (borrowParts |> Seq.map (fun (n, ms) -> sprintf "%s %d ms" n ms) |> String.concat ", ") (int jit.TotalMilliseconds) jitN
    if borrowHits.IsEmpty then modules
    else
    match storeJoinOperandsWrittenWhileWaiting modules borrowHits with
    | Ok stored -> refuseDeferredWritesAndUnorderedIfs builder splices stored
    | Error hits ->
        let h = List.head hits
        // a NAMED borrower's hit at the same write reads better than the
        // inline-operand one (a spliced copy is both)
        let h = hits |> List.tryFind (fun x -> x.WriteSpan = h.WriteSpan && x.Borrower <> borrowInlineOperandRoot) |> Option.defaultValue h
        raise (Blade.Diagnostics.BladeDiagnosticException (borrowRefusal wj bindingById h))

// ---------------------------------------------------------------------------
// AN ARRAY COMPUTED BY A WHOLE `if` OR `match` ARM (gap G1058).
//
// `if n > 2 then g else x`, `g` a deferred map nothing has forced yet: the taken
// arm evaluates g's computation, privately, as `g |> compute` does (formalism
// 10.2: a copy; g itself is not forced and does not print), and the untaken arm
// evaluates nothing. The interpreter and the LLVM lane read the arm so; the C++
// lane rendered `c ? g : x` over a name it never declared (BL9002). The arm
// becomes a call of the array helper the off-spine placement below mints,
// `__bfa<id>_g() = g |> compute`: an ordinary function body, which evaluates g
// inside its own branch in every lane, in top-level code and in a body alike.
//   * A name an EARLIER statement (or this one, on every run) has forced is
//     left as written: every lane holds its cells there.
//   * An uncomputed value bound by a let of a top-level block, or written in
//     the arm of a top-level `if`, takes the `|> compute` it could have been
//     written with.
//   * Every other arm that computes an array where it stands -- a `match` case,
//     or an arm inside a function body, a kernel or a loop step -- becomes a
//     call too: `__bfa<id>_arm(locals..) = <the arm>`. A branch cannot own the
//     storage its arm makes; a function's result has an owner in every lane.
//     The parameters are the arm's free locals UNDER THEIR OWN IDS, so the
//     lengths its types name and the kernels it applies, which capture by id,
//     read them unchanged. An arm that rebinds one of them is refused.
//     At top level the arm of an `if` that is not the value of a statement, but an
//     operand in one (`reduce(if c then a * 2.0 else b, (+))`), is such a call too.
//   * A SCALAR arm that folds an uncomputed array (`if c then reduce(xs + 1.0,
//     (+)) else 2.0`, G1110), or another operand evaluated only sometimes (the
//     right of `&&`, a guard's body), is such a call too: the C++ lane folds in a
//     statement of its own, and a branch inside an expression has none. In a body
//     only below a statement's root: at the root the arm is made of statements.
// ---------------------------------------------------------------------------
let private computeDeferredArms (builder: IRBuilder) (modules: IRModule list) : IRModule list =
    let bindings = modules |> List.collect _.Bindings
    let moduleDeferred = IRLift.computeDeferredIds bindings
    let isArray = armIsArray
    // The result of a block arm (the caller leaves what it does not know as written).
    let rec tailOf (e: IRExpr) = match e with IRLet (_, _, b) -> tailOf b | e -> e
    let armsOf (e: IRExpr) =
        match e with
        | IRIf (_, t, f) when isArray e -> [ t; f ]
        | IRMatch (_, cases) when isArray e -> cases |> List.map _.Body
        | _ -> []
    let isUncomputed (locals: IRId -> bool) (e: IRExpr) =
        match e with
        | IRVar (id, _) -> moduleDeferred.Contains id || locals id
        | e -> writeRulesIsDeferredForm e
    // The operands of a scalar node that are evaluated only sometimes.
    let sometimes (e: IRExpr) =
        match e with
        | IRIf (_, t, f) -> [ t; f ]
        | IRMatch (_, cases) -> cases |> List.collect (fun c -> Option.toList c.Guard @ [ c.Body ])
        | IRBinOp (_, (IRAnd | IROr), _, r, _) | IRGuard (_, r) | IRChoice (_, r) -> [ r ]
        | _ -> []
    let foldsInPlace (e: IRExpr) =
        ifRuleIsScalar e
        && existsIRExpr (function IRReduceCompute _ -> true | IRReduce (x, _, _) | IRLet (_, x, _) -> armComputesArray x | _ -> false) e
    let holdsOne (locals: IRId -> bool) (root: IRExpr) =
        root |> existsIRExpr (fun n ->
            armsOf n |> List.exists (fun a -> armComputesArray a || isUncomputed locals (tailOf a))
            || sometimes n |> List.exists foldsInPlace)
    let anyLocal (_: IRId) = true
    if not (modules |> List.exists (fun m ->
                m.Bindings |> List.exists (fun b -> holdsOne anyLocal b.Value)
                || m.Functions |> List.exists (fun f -> holdsOne (fun _ -> false) f.Body))) then modules
    else
    let allFuncs = modules |> List.collect _.Functions
    let (funcs, lets, mutableLets, _, _, _) = programWriteContext modules
    // The uncomputed maps an arm binds and never reads: they evaluate nothing (formalism 10.2). (A writing map was
    // computed at its let, `forceEffectfulModuleLets`, and stays.)
    let isWaitingMap v = match v with IRApplyCombinator _ | IRComposeApply _ -> true | v -> isArrayWrapperValue v
    let rec dropUnreadMapLets (e: IRExpr) =
        let named = System.Collections.Generic.HashSet<IRId>(collectVarRefsIR e)
        for x in Optimize.embeddedExtentExprs e do named.UnionWith (collectVarRefsIR x)
        for id in List.ofSeq named do
            match Map.tryFind id funcs with
            | Some c -> for cap in c.Captures do named.Add cap.Id |> ignore
            | None -> ()
        let unread n = match n with IRLet (id, v, _) -> isWaitingMap v && not (named.Contains id) | _ -> false
        if not (existsIRExpr unread e) then e
        else e |> mapIRExpr (fun n -> match n with IRLet (_, _, body) when unread n -> body | n -> n) |> dropUnreadMapLets
    let deferred = writeRulesDeferredBinders bindings allFuncs mutableLets
    let bindingById = bindings |> List.map (fun b -> (b.Id, b)) |> Map.ofList
    let ctx : IfRuleCtx =
        { Funcs = funcs; Lets = lets; Deferred = deferred; BindingById = bindingById
          View =
            { IsDeferred = deferred.Contains
              ValueOf = (fun id -> if deferred.Contains id then (match lets.TryGetValue id with | true, v -> Some v | _ -> None) else None)
              TypeOfExpr = (fun e -> try typeOf e with _ -> IRTUnit) }
          // (no alias classes: a force of g does not declare its alias g2's name)
          AliasClasses = Map.empty }
    // what the statements before each module binding forced, by binding id (the
    // emission order: a function stands at its declaration's id, or its origin's)
    let forcedBy = bindings |> List.map (fun b -> (b.Id, if moduleDeferred.Contains b.Id then Set.empty else ifRuleDominatingForces ctx b.Value))
    let forcedBefore (key: IRId) =
        forcedBy |> List.fold (fun acc (id, ds) -> if id < key then Set.union acc ds else acc) Set.empty
    // Is the guarded value a computation (a guard of a stored array is a copy, or zeros, of its cells)?
    // WALKER: spine -- through nested guards; default isUncomputed = the value's own judgment
    let rec guardsAMap (e: IRExpr) =
        match e with
        | IRGuard (_, body) -> guardsAMap body
        | e -> isUncomputed deferred.Contains e
    let mintedIds = System.Collections.Generic.HashSet<IRId>()
    let armCalls = System.Collections.Generic.HashSet<IRId>()
    // the locals that own a copy (MutableArrayLets, as ownReboundLocals')
    let copies = System.Collections.Generic.HashSet<IRId>()
    let plainStored (ty: IRType) =
        match stripUnits ty with
        | ArrayElem at ->
            not at.IsVirtual && Optimize.holdsNoStorage at.ElemType
            && at.IndexTypes |> List.forall (fun ix -> ix.IxKind = IxKPlain && ix.Rank = 1 && ix.Symmetry = SymNone && ix.Dependencies.IsEmpty)
        | _ -> false
    // The free locals of an arm, each with its type, and whether the arm assigns one of them: what the arm, the
    // lengths its types name, the kernels it applies and the waiting maps it reads (their values) refer to that is
    // no module binding, no function and not bound in the arm itself.
    let armLocals (forced: Set<IRId>) (e: IRExpr) : (IRId * IRType) list * bool =
        let bound = System.Collections.Generic.HashSet<IRId>()
        let types = System.Collections.Generic.Dictionary<IRId, IRType>()
        let assigned = System.Collections.Generic.HashSet<IRId>()
        let order = ResizeArray<IRId>()
        let seen = System.Collections.Generic.HashSet<IRId>()
        let rec bindPattern (p: IRPattern) =
            match p with
            | IRPatVar id -> bound.Add id |> ignore
            | IRPatTuple ps -> List.iter bindPattern ps
            | IRPatCons (h, t) -> bindPattern h; bindPattern t
            | IRPatVariant (_, _, inner, _) -> Option.iter bindPattern inner
            | IRPatStruct (_, fs) -> for (_, p) in fs do bindPattern p
            | IRPatWild | IRPatLit _ -> ()
        let rec note (id: IRId) (ty: IRType) =
            if seen.Add id then
                match Map.tryFind id funcs with
                | Some f ->
                    for cap in f.Captures do note cap.Id cap.Type
                    iterIRExpr (fun n -> match n with IRAssign (IRVar (t, _), _) -> assigned.Add t |> ignore | _ -> ()) f.Body
                | None when mintedIds.Contains id || bindingById.ContainsKey id -> ()
                | None ->
                    types[id] <- ty
                    if deferred.Contains id && not (forced.Contains id) then
                        match lets.TryGetValue id with
                        | true, v -> read v
                        | _ -> ()
                    // (after what its value reads)
                    order.Add id
        and read (root: IRExpr) =
            StackGuard.check "a computed arm" Blade.Ast.noSpan
            for r in root :: Optimize.embeddedExtentExprs root do
                iterIRExpr (fun n ->
                    match n with
                    | IRLet (id, _, _) | IRForRange (id, _, _, _) -> bound.Add id |> ignore
                    | IRMatch (_, cases) -> for cs in cases do bindPattern cs.Pattern
                    | IRAssign (IRVar (t, _), _) -> assigned.Add t |> ignore
                    | _ -> ()) r
            for r in root :: Optimize.embeddedExtentExprs root do
                iterIRExpr (fun n -> match n with IRVar (id, ty) -> note id ty | _ -> ()) r
        read e
        let free = order |> Seq.filter (bound.Contains >> not) |> Seq.map (fun id -> (id, types[id])) |> List.ofSeq
        (free, free |> List.exists (fst >> assigned.Contains))
    modules |> List.map (fun modul ->
        let minted = ResizeArray<IRCallable>()
        let mutable origins = modul.DerivedFuncOrigins
        // `owner`: the binding or the function the arm stands in
        let rewrite (owner: Choice<IRBinding, IRCallable>) (forcedAtStart: Set<IRId>) (root: IRExpr) : IRExpr =
            let helpers = System.Collections.Generic.Dictionary<IRId, IRCallable>()
            let helperCall (d: IRId) : IRExpr =
                let h =
                    match helpers.TryGetValue d with
                    | true, h -> h
                    | _ ->
                        let b = bindingById[d]
                        let hid = builder.FreshId()
                        let c =
                            mkCallable builder { defaultLambdaOptions with NameOverride = Some $"__bfa{hid}_{b.Name}"; IdOverride = Some hid }
                                [] (IRCompute (IRVar (d, b.Type))) b.Type [] false [] [] false false 256 false
                        let (source, located) =
                            match owner with
                            // (no origin entry: a binding's helper is emitted just
                            // before the first statement that names it)
                            | Choice1Of2 o -> (o.Name, Optimize.HoistDeclSource.LocatedAsBinding o.Id)
                            | Choice2Of2 f ->
                                origins <- Map.add hid f.Id origins
                                (f.SourceName, Optimize.HoistDeclSource.LocatedAsCallable f.Id)
                        let c = { c with SourceName = source; HoistFrame = Some false }
                        helpers[d] <- c
                        minted.Add c
                        Optimize.HoistDeclTable.record hid located
                        c
                IRApp (IRVar (h.Id, mkFuncArrow [] h.RetType), [], h.RetType)
            let topLevel = owner.IsChoice1Of2
            let ownerName = match owner with Choice1Of2 b -> b.Name | Choice2Of2 f -> f.SourceName
            // Mints the function `__bfa<hid>_<role>`, located at the owner.
            let file (hid: IRId) (role: string) (ps: IRParam list) (body: IRExpr) (ty: IRType) =
                let c =
                    mkCallable builder { defaultLambdaOptions with NameOverride = Some $"__bfa{hid}_{role}"; IdOverride = Some hid }
                        ps body ty [] false [] [] false false 256 false
                let located =
                    match owner with
                    | Choice1Of2 o -> Optimize.HoistDeclSource.LocatedAsBinding o.Id
                    | Choice2Of2 f ->
                        origins <- Map.add hid f.Id origins
                        Optimize.HoistDeclSource.LocatedAsCallable f.Id
                minted.Add { c with SourceName = ownerName; HoistFrame = Some false }
                mintedIds.Add hid |> ignore
                Optimize.HoistDeclTable.record hid located
            // The arm `e` as a call of a function of its free locals (the comment above).
            let callOf (forced: Set<IRId>) (free: (IRId * IRType) list) (e: IRExpr) : IRExpr =
                // (a waiting map of a top-level block is computed inside the function)
                let (waiting, given) = free |> List.partition (fun (id, _) -> deferred.Contains id && not (forced.Contains id))
                let computed (v: IRExpr) = if isArray v && writeRulesIsDeferredForm v then IRCompute v else v
                let value = match e with IRLet _ | IRCompute _ -> e | e when isArray e -> IRCompute e | e -> e
                // (the arm is a function's body now: a map one of its lets binds is evaluated there,
                // `forceCallableBody`, or left out where nothing reads it. An arm of a body went through that already;
                // one of top-level code holds the maps of its blocks, and those the lift named, uncomputed.)
                let value = value |> dropUnreadMapLets |> forceCallableBody (fun _ -> false)
                let body = List.foldBack (fun (id, _) b -> IRLet (id, computed lets[id], b)) waiting value
                let ps = given |> List.mapi (fun k (id, ty) -> { Name = $"__bfa_l{k}"; Type = ty; Index = k; VarId = id; Stated = [] })
                let hid = builder.FreshId()
                let ty = match IRLift.arrayStageInPlace e with Some (_, ty) -> ty | None -> typeOf e
                file hid "arm" ps body ty
                armCalls.Add hid |> ignore
                IRApp (IRVar (hid, mkFuncArrow (ps |> List.map _.Type) ty), given |> List.map IRVar, ty)
            let isGrouped (_, ty: IRType) =
                match stripUnits ty with
                | ArrayElem at -> Blade.TypeLower.isGroupedRaggedShape at.IndexTypes
                | _ -> false
            let armCall (forced: Set<IRId>) (e: IRExpr) : IRExpr =
                let refuse (what: string) (remedy: string) =
                    refuseLowering (IR.declSpanOf ownerName)
                        $"an `if` arm or a `match` case that computes an array {what}: the compiled lanes compute such an arm in a function of its own. {remedy}"
                let (free, rebinds) = armLocals forced e
                if rebinds then
                    refuse "and assigns a variable of the enclosing scope" "Compute the array before the branch (`let v = <it> |> compute`), or assign after it."
                if List.exists isGrouped free then
                    refuse "from a `group_by` result" "Compute the array before the branch (`let v = <it> |> compute`) and use `v` in the arm."
                callOf forced free e
            // A scalar operand evaluated only sometimes that folds an uncomputed array; what cannot be a function
            // of its own is left as written, and the C++ lane refuses it.
            let foldCall (forced: Set<IRId>) (e: IRExpr) : IRExpr =
                if not (foldsInPlace e) then e
                else
                    let (free, rebinds) = armLocals forced e
                    if rebinds || List.exists isGrouped free then e else callOf forced free e
            // An `if` with an arm that became a call owns the array it yields on that arm only, and is freed when
            // every arm's is its own (CodeGenExprSupport.freshCallChoice). So an arm that names a stored plain array
            // beside one is a call too, of a function that copies it. Any other choice stays as it is.
            // WALKER: spine -- the arms of an `if`; default false = "no call this pass made", safe because the choice then stays as it is
            let rec made (e: IRExpr) =
                match e with
                | IRApp (IRVar (id, _), _, _) -> armCalls.Contains id
                | IRIf (_, t, f) -> made t || made f
                | _ -> false
            // WALKER: spine -- the same arms; default e = "left as written"
            let rec owned (e: IRExpr) =
                match e with
                | IRIf (c, t, f) -> IRIf (c, owned t, owned f)
                | IRVar (id, ty) when plainStored ty && not (deferred.Contains id) ->
                    let hid, cid = builder.FreshId(), builder.FreshId()
                    let ps = if bindingById.ContainsKey id then [] else [ { Name = "__bfa_l0"; Type = ty; Index = 0; VarId = id; Stated = [] } ]
                    file hid "copy" ps (IRLet (cid, e, IRVar (cid, ty))) ty
                    copies.Add cid |> ignore
                    IRApp (IRVar (hid, mkFuncArrow (ps |> List.map _.Type) ty), (if ps.IsEmpty then [] else [ e ]), ty)
                | e -> e
            let ownArms (choice: IRExpr) = if made choice then owned choice else choice
            // `called`: the arm stands where no lane computes it in place
            // WALKER: spine -- a block arm to its result; default e = "not an uncomputed array this pass knows", left as written: the lanes then refuse what they cannot emit
            let rec arm (called: bool) (forced: Set<IRId>) (e: IRExpr) : IRExpr =
                match e with
                | IRVar (id, _) when moduleDeferred.Contains id && bindingById.ContainsKey id ->
                    if forced.Contains id || not (isArray e) then e else helperCall id
                | IRVar (id, _) when topLevel && deferred.Contains id && not (forced.Contains id) && isArray e ->
                    if called then armCall forced e else IRCompute e
                | e when called && armComputesArray e -> armCall forced e
                | IRLet (id, v, b) -> IRLet (id, v, arm called (Set.union forced (ifRuleDominatingForces ctx v)) b)
                | e when topLevel && not called && isArray e && (writeRulesIsDeferredForm e || (e.IsIRGuard && guardsAMap e)) -> IRCompute e
                | e -> e
            // `forced`: what the statements before this one forced, and what this
            // one forces on every run; `root`: the node is a whole statement of a body
            // (below a statement an array `if` is an operand, and no lane computes its arm there: `called`)
            let rec walk (called: bool) (root: bool) (forced: Set<IRId>) (e: IRExpr) : IRExpr =
                let inner = walk true false forced
                let scalarArm (x: IRExpr) = if root then walk called true forced x else foldCall forced (inner x)
                match e with
                | IRIf (c, t, f) when isArray e ->
                    ownArms (IRIf (inner c, arm called forced (walk called root forced t), arm called forced (walk called root forced f)))
                | IRMatch (s, cases) when isArray e ->
                    IRMatch (inner s,
                             cases |> List.map (fun cs ->
                                { cs with
                                    Guard = cs.Guard |> Option.map (inner >> foldCall forced)
                                    Body = arm true forced (walk true root forced cs.Body) }))
                | IRIf (c, t, f) -> IRIf (inner c, scalarArm t, scalarArm f)
                | IRMatch (s, cases) ->
                    IRMatch (inner s, cases |> List.map (fun cs -> { cs with Guard = cs.Guard |> Option.map scalarArm; Body = scalarArm cs.Body }))
                | IRGuard (c, x) when ifRuleIsScalar e -> IRGuard (inner c, scalarArm x)
                | IRChoice (l, r) when ifRuleIsScalar e -> IRChoice (inner l, scalarArm r)
                | IRBinOp (_, (IRAnd | IROr), _, _, _) ->
                    (match e with
                     | ExprShape ([ l; r ], rebuild) -> rebuild [ inner l; scalarArm r ]
                     | _ -> e)
                | IRLet (id, v, b) ->
                    let forced = Set.union forced (ifRuleDominatingForces ctx v)
                    IRLet (id, walk called (not topLevel) forced v, walk called root forced b)
                | IRAssign (t, v) -> withAssignParts e (inner t, walk called (not topLevel) forced v)
                | IRForRange (v, lo, hi, body) -> IRForRange (v, inner lo, inner hi, walk true (not topLevel) forced body)
                | IRReduce (x, k, seed) ->
                    // (a choice that owns its array is bound first: a name's array is freed, one folded in place is not)
                    (match inner x with
                     | choice when choice.IsIRIf && made choice ->
                        let id, ty = builder.FreshId(), typeOf choice
                        IRLet (id, choice, IRReduce (IRVar (id, ty), inner k, Option.map inner seed))
                     | x -> IRReduce (x, inner k, Option.map inner seed))
                | ExprShape ([], _) -> e
                | ExprShape (children, rebuild) -> rebuild (children |> List.map inner)
            // (a root chain's lets are statements of their own)
            let start = match root with IRLet _ -> forcedAtStart | _ -> Set.union forcedAtStart (ifRuleDominatingForces ctx root)
            walk (not topLevel) (not topLevel) start root
        let bindings' =
            modul.Bindings |> List.map (fun b ->
                if holdsOne anyLocal b.Value then { b with Value = rewrite (Choice1Of2 b) (forcedBefore b.Id) b.Value } else b)
        let ofBindings = List.ofSeq minted
        minted.Clear()
        let originOf (id: IRId) =
            let rec follow (cur: IRId) (fuel: int) =
                match Map.tryFind cur modul.DerivedFuncOrigins with
                | Some o when o <> cur && fuel > 0 -> follow o (fuel - 1)
                | _ -> cur
            follow id (Map.count modul.DerivedFuncOrigins + 1)
        let functions' =
            modul.Functions |> List.collect (fun f ->
                if not (holdsOne (fun _ -> false) f.Body) then [ f ]
                else
                    let body = rewrite (Choice2Of2 f) (forcedBefore (originOf f.Id)) f.Body
                    let hs = List.ofSeq minted
                    minted.Clear()
                    if hs.IsEmpty then [ f ]
                    else
                        // a map the body no longer names, itself or through a
                        // callable it names, leaves its captures (as below, L22)
                        let refs = System.Collections.Generic.HashSet<IRId>(collectVarRefsIR body)
                        for x in Optimize.embeddedExtentExprs body do refs.UnionWith(collectVarRefsIR x)
                        for r in List.ofSeq refs do
                            match Map.tryFind r funcs with
                            | Some g when r <> f.Id -> for cap in g.Captures do refs.Add cap.Id |> ignore
                            | _ -> ()
                        let caps = f.Captures |> List.filter (fun cap -> not (moduleDeferred.Contains cap.Id) || refs.Contains cap.Id)
                        hs @ [ { f with Body = body; Captures = caps } ])
        { modul with
            Bindings = bindings'; Functions = ofBindings @ functions'; DerivedFuncOrigins = origins
            MutableArrayLets = copies |> Seq.fold (fun s id -> Set.add id s) modul.MutableArrayLets })

// ---------------------------------------------------------------------------
// G239: A FORCE AT EACH READ POSITION INSIDE A FUNCTION BODY (round 4 wave 10,
// lane C, C1; Codex design review edb50dd4 rounds 1-2, BUILD WITH CHANGES).
//
// Formalism 10.2 / the confirmed G239 contract: inside a callable body every
// ordinary forcing use of a deferred MODULE map -- a positional read `d(i)` --
// evaluates the map AT ITS POSITION, in evaluation order; an untaken read (an
// `if` / `match` arm, the right operand of `&&` / `||`) evaluates nothing; a
// read in a loop step evaluates it per iteration, so the evaluation COUNT is
// observable when the body writes the map's input between two reads. That is
// what the interpreter does (each read forces privately: Loops.force under
// FunctionCallDepth > 0). Both compiled lanes force once per body STATEMENT,
// before it (CodeGen.genFuncBodyScoped's statement pre-pass; the LLVM lane's
// statement hoist).
//
// THE REWRITE (one IR pass before the lane split, so every lane runs one
// tree): in a statement whose order the pre-pass cannot reproduce, each read
// becomes a CALL of a one-statement helper function `__bfr<id>_<map>(i..) =
// map(i..)` -- an ordinary named function body, whose own statement pre-pass
// forces the map privately per call in every lane (holder ownership is the
// existing function-body machinery) -- and the statement's evaluated-once
// SPINE is put in A-normal form, in the interpreter's evaluation order
// (Interp/Core.fs evalExpr: binop left then right, call head then arguments,
// index base then indices, let value then body, condition first): every event
// on the spine (a call -- the helper calls included --, an operation that may
// fail, a checked subscript, an assignment) is bound to a fresh body let, and
// every scalar read of a binding a later event may write (a module value, or a
// local the statement itself assigns) is snapshotted before it. An arm, a
// right operand or a loop step is a nested region normalized the same way
// inside it (an arm that needs ordering becomes a block of lets), so a C++
// ternary / `&&` / `||` / loop evaluates a call only where the interpreter
// reads. The interpreter result is unchanged BY CONSTRUCTION: the pass
// rewrites a statement only when every condition below holds and otherwise
// leaves it byte-identical (fail closed in the do-not-touch sense; the
// residuals are recorded under G239):
//   * every index of every read is INERT (IRLift.memberMayFailOf clears it, it
//     names no deferred binder): the interpreter forces the map BEFORE it
//     evaluates the index, a helper call after; a force writes nothing (a
//     writing named map is stored at its definition, G45), so the order of an
//     inert index is unobservable;
//   * the deferred map appears in no other position (no whole-array use, no
//     operand, no alias, no deferred-tuple member) and NO callable the
//     statement references captures a deferred module binder (its capture is
//     forced by the statement pre-pass, which may sit outside the branch that
//     runs it -- Codex round 2, finding 1);
//   * the spine holds no non-scalar event and no traversal before a later
//     bound event (a fold / map / array call is never moved, so no planner
//     side table keyed by its binding is invalidated; an opaque node may stay
//     in place only as the LAST event of its region -- round 2, finding 2).
// A statement whose reads are all of ONE map, all on the spine, and which has
// no other event is left to the pre-pass: one force before it equals the
// interpreter's force-read-force-read (nothing can write or fail between).
//
// THE HELPER: one per (caller, map, index types); a named function (not
// `__lambda`), capture-free (the interpreter's private-force rule), its
// SourceName the caller's, HoistFrame = Some false (no shadow frame in any
// lane, so panic traces read `at <caller>` as before), located at the caller's
// declaration (HoistDeclTable -> Lowering.copyHoistDeclSpans), filed in
// DerivedFuncOrigins under its CALLER and placed just before it, so the C++
// lane emits it at the caller's program point (the same deferred context: a
// map an earlier top-level statement stored is read stored by both).
// ---------------------------------------------------------------------------

exception private BodyReadsCannotSplit

// One forcing use of a deferred binder in a function-body statement (the
// off-spine placement of splitDeferredBodyReadsModule): its off-spine position
// (None on the spine), the binder, how it is used, whether the interpreter
// forces it there too (Direct; not a capture) and whether it sits in a block
// nested in the statement.
type private BodyForcedUse =
    { At: (string * string) option
      Binder: IRId
      How: string
      Direct: bool
      Nested: bool }

let rec private bodyReadsScalarType (t: IRType) =
    match t with
    | IRTScalar _ -> true
    | Tagged inner -> bodyReadsScalarType inner
    | _ -> false

let private bodyReadsUnitType (t: IRType) =
    match t with
    | IRTUnit -> true
    | _ -> false

let splitDeferredBodyReadsModule (builder: IRBuilder) (allModules: IRModule list) (modul: IRModule) : IRModule =
    let allFuncs = allModules |> List.collect _.Functions
    let deferredIds = IRLift.computeDeferredIds modul.Bindings
    let rec stripC (e: IRExpr) = match e with IRCompute x -> stripC x | e -> e
    let maps =
        modul.Bindings
        |> List.filter (fun b ->
            deferredIds.Contains b.Id
            && (match stripUnits b.Type with ArrayElem _ -> true | _ -> false)
            && (match stripC b.Value with IRApplyCombinator _ | IRComposeApply _ -> true | _ -> false))
        |> List.map (fun b -> (b.Id, b))
        |> Map.ofList
    // (decision-6 round, lane f, ruling L11) the deferred binders and maps of
    // EVERY module: a function body may read a map another module binds (S2's
    // mf1). The rewrite above (`maps`, `deferredIds`) keeps its own module's;
    // the OFF-SPINE placement below (placeStmt) reads these.
    let allDeferredIds : Set<IRId> =
        allModules |> List.fold (fun acc m ->
            Set.union acc (if obj.ReferenceEquals (m, modul) then deferredIds else IRLift.computeDeferredIds m.Bindings)) Set.empty
    let allBindingsById = allModules |> List.collect _.Bindings |> List.map (fun b -> (b.Id, b)) |> Map.ofList
    let allMaps =
        allModules |> List.collect _.Bindings
        |> List.filter (fun b ->
            allDeferredIds.Contains b.Id
            && (match stripUnits b.Type with ArrayElem _ -> true | _ -> false)
            && (match stripC b.Value with IRApplyCombinator _ | IRComposeApply _ -> true | _ -> false))
        |> List.map (fun b -> (b.Id, b))
        |> Map.ofList
    // (a module with no module map may still bind a map in a top-level block
    // that a callable captures: blockMaps below)
    let capturesBlockMap () =
        let captured = allFuncs |> List.collect (fun f -> f.Captures |> List.map _.Id) |> Set.ofList
        not captured.IsEmpty
        && modul.Bindings |> List.exists (fun b ->
            existsIRExpr (fun n ->
                match n with
                | IRLet (id, (IRApplyCombinator _ | IRComposeApply _), _) -> captured.Contains id
                | _ -> false) b.Value)
    if allMaps.IsEmpty && not (capturesBlockMap ()) then modul else
    let bindingValues = modul.Bindings |> List.map (fun b -> (b.Id, b.Value)) |> Map.ofList
    let dv : IRLift.DeferredView =
        { IsDeferred = deferredIds.Contains
          ValueOf = fun id -> Map.tryFind id bindingValues
          TypeOfExpr = typeOf }
    let inert (e: IRExpr) = not (IRLift.memberMayFailOf dv e)
    let callables = System.Collections.Generic.Dictionary<IRId, IRCallable>()
    for f in allFuncs do callables[f.Id] <- f
    for f in modul.Functions do callables[f.Id] <- f
    // A callable whose captures reach a deferred module binder, directly or
    // through a captured callable.
    let capMemo = System.Collections.Generic.Dictionary<IRId, bool>()
    let rec capturesDeferred (seen: Set<IRId>) (id: IRId) : bool =
        match capMemo.TryGetValue id with
        | true, v -> v
        | _ ->
            match callables.TryGetValue id with
            | true, c when not (seen.Contains id) ->
                let v =
                    c.Captures |> List.exists (fun cap ->
                        deferredIds.Contains cap.Id || capturesDeferred (seen.Add id) cap.Id)
                capMemo[id] <- v
                v
            | _ -> false
    // A KEYED subscript (the tuple key of a sparse-shaped map: a constrained
    // static struct domain `range<Band>`, a `SparseIdx<keys>` key list) reaches
    // a read helper COMPONENT BY COMPONENT -- one scalar parameter per key
    // component, the helper's body rebuilding the key, `__bfr_gd(k0, k1) =
    // gd((k0, k1))`: the form every lane already emits for a function body
    // that builds its key, where a tuple-typed helper parameter is a shape no
    // lane indexes a sparse map by. A spelled tuple passes its components as
    // written (each evaluated once, at the call); a tuple-typed variable or
    // parameter passes its projections (pure). Any other tuple-typed key (a
    // call result, an `if` value ...) has no component to pass without
    // binding it first, so that read is NOT rewritten: it stays a direct read
    // of the map, as a named function's body reads it (placed nowhere; off
    // the spine a map that may fail is then refused BL6002, as before).
    // A component that is itself a tuple is not split either (same answer).
    let keySlots (idx: IRExpr) : (IRExpr * IRType) list option =
        let scalar (t: IRType) = (match stripUnits t with IRTTuple _ -> false | _ -> true)
        match stripUnits (typeOf idx) with
        | IRTTuple ts when ts |> List.forall scalar ->
            (match idx with
             | IRTuple es when es.Length = ts.Length -> Some (List.map2 (fun e t -> (e, t)) es ts)
             | IRVar _ | IRParam _ -> Some (ts |> List.mapi (fun i t -> (IRTupleProj (idx, i, false), t)))
             | _ -> None)
        | IRTTuple _ -> None
        | t -> Some [ (idx, t) ]
    let keysRewritable (idxs: IRExpr list) = idxs |> List.forall (fun i -> (keySlots i).IsSome)
    let isRead (e: IRExpr) =
        match e with
        | IndexOfNamed (d, _, (_ :: _ as idxs), _) when maps.ContainsKey d -> bodyReadsScalarType (typeOf e) && keysRewritable idxs
        | _ -> false
    let rec hasRead (e: IRExpr) = isRead e || (childrenOf e |> List.exists hasRead)
    let staticExtent (ty: IRType) (dim: int) =
        match stripUnits ty with
        | ArrayElem at when dim >= 0 && dim < at.IndexTypes.Length ->
            (match at.IndexTypes[dim].Extent with IRLit (IRLitInt _) -> true | _ -> false)
        | _ -> false
    // Every read's indices are inert, and no deferred binder or deferred-
    // capturing callable is named anywhere else in the statement.
    let rec admissible (e: IRExpr) : bool =
        match e with
        | IRIndex (IRVar _, idxs, _) when isRead e ->
            idxs |> List.forall (fun i -> inert i && not (hasRead i) && admissible i)
        // an extent read of a deferred map is inert only when the extent is a
        // static literal of its type (G218); a RUN-TIME extent forces the map
        // (G234) at its position, which a rewrite would move: declined (Codex
        // diff review 03cfa2dd, finding 1)
        | IRExtent (IRVar (id, ty), dim) when deferredIds.Contains id -> staticExtent ty dim
        | IRVar (id, _) -> not (deferredIds.Contains id) && not (capturesDeferred Set.empty id)
        | _ -> childrenOf e |> List.forall admissible
    // A read in a CONDITIONAL or REPEATED position: an if / match arm or guard,
    // the right operand of && / ||, a loop body or a while guard.
    let rec readOffSpine (e: IRExpr) : bool =
        match e with
        | IRIf (c, t, f) -> readOffSpine c || hasRead t || hasRead f
        | IRMatch (s, cases) ->
            readOffSpine s
            || cases |> List.exists (fun c -> hasRead c.Body || (c.Guard |> Option.exists hasRead))
        | IRBinOp (_, (IRAnd | IROr), l, r, _) -> readOffSpine l || hasRead r
        | IRForRange (_, lo, hi, body) -> readOffSpine lo || readOffSpine hi || hasRead body
        | IRBreakIf c -> hasRead c
        | _ -> childrenOf e |> List.exists readOffSpine
    let readMaps (e: IRExpr) =
        let acc = System.Collections.Generic.HashSet<IRId>()
        iterIRExpr (fun n -> match n with IndexOfNamed (d, _, _, _) when isRead n -> acc.Add d |> ignore | _ -> ()) e
        acc.Count
    // The statement with each read replaced by a plain value of its type: does
    // anything else in it act (fail, call, write)?
    let otherwiseInert (e: IRExpr) =
        let dummy = builder.FreshId()
        inert (mapIRExpr (fun n -> if isRead n then IRVar (dummy, typeOf n) else n) e)
    let wrapLets (pre: (IRId * IRExpr) list) (body: IRExpr) =
        List.foldBack (fun (id, v) acc -> IRLet (id, v, acc)) pre body
    let minted = ResizeArray<IRCallable * IRId * IRId>()   // helper, map, caller
    // G255: a module map no module-level code names is evaluated only inside
    // function bodies, privately (formalism 10.2): a function-body COPY of it
    // (d |> compute) or a MASK over it evaluates its own map form there --
    // the C++ lane named the module binder, which nothing declared (BL9002).
    // Only a let-free map form is inlined (ids stay unique).
    // (Codex design review 03cfa2dd, finding 1) every id MODULE-LEVEL code may
    // force in module mode: what the program's binding values, side payloads
    // and type-carried extents name, and -- through every callable they
    // reference other than as the head of a direct call of a capture-free
    // named function (whose body runs privately, under a call) -- that
    // callable's captures and body, transitively (a kernel runs inline in the
    // interpreter, at module depth: Codex finding 3)
    let isPlainNamedFn (c: IRCallable) = c.Captures.IsEmpty && not (c.Name.StartsWith "__lambda")
    let funcById = System.Collections.Generic.Dictionary<IRId, IRCallable>()
    for f in allFuncs do funcById[f.Id] <- f
    let moduleNamed =
        let acc = System.Collections.Generic.HashSet<IRId>()
        let walked = System.Collections.Generic.HashSet<IRId>()
        let rec walk (e: IRExpr) =
            match e with
            | IRApp ((IRVar (fid, _)), args, _) when (match funcById.TryGetValue fid with | true, c -> isPlainNamedFn c | _ -> false) ->
                acc.Add fid |> ignore
                List.iter walk args
            | IRVar (id, _) ->
                acc.Add id |> ignore
                match funcById.TryGetValue id with
                | true, c when walked.Add id ->
                    for cap in c.Captures do acc.Add cap.Id |> ignore
                    walk c.Body
                | _ -> ()
            | IRApp ((IRVar _ as head), args, _) ->
                walk head
                List.iter walk args
            | _ -> childrenOf e |> List.iter walk
        for m in allModules do
            // binding values and side payloads (no function body)
            for r in moduleExecutablePayloads { m with Functions = [] } do
                walk r
                for x in Optimize.embeddedExtentExprs r do walk x
        acc
    // a capture-free named function every reference to which, anywhere in the
    // program, is the head of a direct call: its body runs only under a call
    // (the interpreter's private-force depth), never inline as a kernel
    let nonCallRefs =
        let acc = System.Collections.Generic.HashSet<IRId>()
        let rec walk (e: IRExpr) =
            match e with
            | IRApp ((IRVar _), args, _) -> List.iter walk args
            | IRVar (id, _) -> acc.Add id |> ignore
            | _ -> childrenOf e |> List.iter walk
        for m in allModules do
            for r in moduleExecutablePayloads m do
                walk r
                for x in Optimize.embeddedExtentExprs r do walk x
        for f in allFuncs do
            for cap in f.Captures do acc.Add cap.Id |> ignore
        acc
    let directCallOnly (f: IRCallable) = isPlainNamedFn f && not (nonCallRefs.Contains f.Id)
    let inlineValue (d: IRId) : IRExpr option =
        match Map.tryFind d maps with
        | Some b when not (moduleNamed.Contains d) ->
            let v = stripC b.Value
            let hasLet = ref false
            iterIRExpr (fun n -> match n with IRLet _ -> hasLet.Value <- true | _ -> ()) v
            if hasLet.Value then None else Some v
        | _ -> None
    let hasInlineUse (body: IRExpr) =
        let found = ref false
        iterIRExpr (fun n ->
            match n with
            | IRCompute (IRVar (d, _)) | IRMask (IRVar (d, _), _) when (inlineValue d).IsSome -> found.Value <- true
            | _ -> ()) body
        found.Value
    // ---- OFF-SPINE PLACEMENT (decision-6 round, lane f, lead ruling L11) ----
    // A deferred module map a function-body statement uses OFF its spine --
    // in an `if` arm, a `match` case or guard, the right operand of `&&` /
    // `||`, a scalar guard's body or a scalar choice's right operand, a loop
    // step that may not run -- is evaluated by the interpreter only when that
    // branch runs. Where the rewrite above declines (or never looked: a map of
    // another module, a function aliased by a module binding), the compiled
    // lanes' statement pre-pass forces it when the STATEMENT starts, and a
    // failure of the map was reported on a run whose branch is not taken
    // (decision 6, R3). This pass runs on what the rewrite left, statement by
    // statement, and touches a statement only when it holds such a use of a
    // map that MAY FAIL (a total map forced early is unobservable: a
    // function-body force is private, nothing prints):
    //   * a scalar read `d(i..)` (whatever its indices) becomes a call of the
    //     rewrite's read helper IN PLACE, inside its branch;
    //   * a whole-array call argument `h(.., d, ..)` becomes a call of an
    //     array helper `__bfa<id>_<map>() = d |> compute`, a plain function
    //     body READING THE BINDER (lead ruling L22 (2): the private force of a
    //     function body, which the memo counts; the by-value return's copy per
    //     call is accepted for v1), for a map of any module;
    //   * a run-time extent of `d` (the bounds check of a read holds one)
    //     becomes a call of an extent helper `__bfe<id>_<map>() = extents(d)`;
    //   * the statement's spine is left as written (the pre-pass still serves
    //     its reads: which failure of one statement fires is not contract, R2).
    // Whatever such use is left (a kernel or closure capturing the map, a
    // partial or alias read ...)
    // is REFUSED, BL6002, fail closed (L11): no lane may force it outside its
    // branch. Totality is the shared analysis (IRTotality.auditApply over the
    // map's kernel, the C++ lane's deferredBinderIsTotal reading).
    let resolveCallableRef (e: IRExpr) : IRCallable option =
        match e with
        | IRVar (id, _) -> (match callables.TryGetValue id with | true, c -> Some c | _ -> None)
        | _ -> None
    // ---- MAPS LOCAL TO A TOP-LEVEL BLOCK (lead ruling L22) ----
    // A `let gb = <map>` of a top-level block, left uncomputed and captured by
    // a callable, whose value reads only module bindings and callables (the
    // shape the C++ lane serves as a capture marker): a callable body reads it
    // privately, as it reads a module map. No helper can read a block binder
    // by name, so its array helper INLINES the value (`__bfa<id>_gb() = <gb's
    // map form> |> compute`), evaluated privately at each call (the private
    // memo, v1, serves module maps only). A block map whose value reads a let
    // of its block (or anything but module bindings and callables) is not one
    // of these and is left as written.
    let blockMaps : Map<IRId, string * IRExpr> =
        let names = System.Collections.Generic.Dictionary<IRId, string>()
        for f in allFuncs do
            for cap in f.Captures do names[cap.Id] <- cap.Name
        let acc = ResizeArray<IRId * (string * IRExpr)>()
        for b in modul.Bindings do
            iterIRExpr (fun n ->
                match n with
                | IRLet (id, (IRApplyCombinator _ | IRComposeApply _ as v), _) when names.ContainsKey id ->
                    let refs = System.Collections.Generic.HashSet<IRId>(collectVarRefsIR v)
                    for x in Optimize.embeddedExtentExprs v do refs.UnionWith(collectVarRefsIR x)
                    // (a kernel callable it names, and what that captures, read
                    // only module bindings and callables too)
                    let seen = System.Collections.Generic.HashSet<IRId>()
                    let rec outerOnly (r: IRId) =
                        if allBindingsById.ContainsKey r then true
                        else
                            match callables.TryGetValue r with
                            | true, c -> not (seen.Add r) || c.Captures |> List.forall (fun cap -> outerOnly cap.Id)
                            | _ -> false
                    let readsOnlyOuter = refs |> Seq.forall outerOnly
                    let letFree = not (existsIRExpr (fun x -> match x with IRLet _ -> true | _ -> false) v)
                    let isArray = (match stripUnits (typeOf v) with ArrayElem _ -> true | _ -> false)
                    if readsOnlyOuter && letFree && isArray then acc.Add((id, (names[id], v)))
                | _ -> ()) b.Value
        Map.ofSeq acc
    let deferredValueOf (id: IRId) =
        if allDeferredIds.Contains id then allBindingsById.TryFind id |> Option.map _.Value
        else Map.tryFind id blockMaps |> Option.map snd
    // the deferred binders a callable's captures reach, through captured callables
    let rec capturedDeferredOf (seen: Set<IRId>) (id: IRId) : IRId list =
        match callables.TryGetValue id with
        | true, c when not (seen.Contains id) ->
            c.Captures |> List.collect (fun cap ->
                (if allDeferredIds.Contains cap.Id then [ cap.Id ] else []) @ capturedDeferredOf (seen.Add id) cap.Id)
        | _ -> []
    let totalMemo = System.Collections.Generic.Dictionary<IRId, bool>()
    // A non-deferred array the computation reads -- an operand, a range bound,
    // sparse keys or a compound mask, a kernel capture through the callables
    // it captures -- is evaluated at its own statement and its cells exist
    // there, so reading them cannot fail: unless it MAY BE STREAMED
    // (OptimizeStorage.mayBeStreamed: a `|> z.stream` / `|> nc.stream` read, a
    // `Chunked<.., store>` axis over one, or a binding naming one through
    // aliases, arms, members and fields), whose store is read while the map is
    // traversed, where a missing chunk with a null fill or a missing value
    // fails. Such a map may fail, and its use is placed in its branch instead
    // of being left to the statement pre-pass, which would force it where no
    // use runs (decision 6, R3). `provedStored` (storedArrayProof) is the
    // cheap first answer. The private memo keeps storedArrayProof alone: it
    // evaluates a fill eagerly at the binding (OptimizePrivateMemo.binderTotal).
    let storedProofs = System.Collections.Generic.Dictionary<string, IRBinding -> Result<string * IRBinding list, string>>()
    let bindingOwner = System.Collections.Generic.Dictionary<IRId, IRModule * IRBinding>()
    for m in allModules do
        for b in m.Bindings do
            if not (bindingOwner.ContainsKey b.Id) then bindingOwner[b.Id] <- (m, b)
    let provedStored (aid: IRId) : bool =
        match bindingOwner.TryGetValue aid with
        | true, (m, b) ->
            let proof =
                match storedProofs.TryGetValue m.Name with
                | true, pf -> pf
                | _ ->
                    let pf = Blade.OptimizeStorage.storedArrayProof m
                    storedProofs[m.Name] <- pf
                    pf
            Result.isOk (proof b)
        | _ -> false
    let mayStream = Blade.OptimizeStorage.mayBeStreamed allModules
    let unstreamed (aid: IRId) : bool = provedStored aid || not (mayStream aid)
    // a bound or offset of a range: every top-level binding it names is not
    // possibly streamed (a scalar is evaluated at its own statement)
    let boundOk (e: IRExpr) =
        (e :: Optimize.embeddedExtentExprs e)
        |> List.forall (fun x -> collectVarRefsIR x |> Set.forall (fun r -> not (bindingOwner.ContainsKey r) || unstreamed r))
    let rangeOk (ixs: IRIndexTypeG<IRExpr> list) (offset: IRExpr option) =
        (match offset with Some o -> boundOk o | None -> true)
        && ixs |> List.forall (fun ix ->
            match ix.Extent with
            | IRSparseKeys (SkRuntime (IRVar (kid, _), _)) -> not (allDeferredIds.Contains kid) && unstreamed kid
            | IRCompoundMask (IRVar (mid, _), _) -> not (allDeferredIds.Contains mid) && unstreamed mid
            | e -> boundOk e)
    // arrays walked together: their lengths are compared when the walk starts (BL8011)
    let lengthsAgree = Blade.OptimizeStorage.coIterationAgrees allModules (fun _ -> false)
    // WALKER: whitelist -- a deferred binder's computation proved unable to fail (aliases to a total one, or a map whose kernel IRTotality.auditApply admits over operands that are total deferred binders, parameters, plain ranges or arrays not possibly streamed (OptimizeStorage.mayBeStreamed, storedArrayProof first), every array the kernel captures total or not possibly streamed); default false = "may fail", safe because placeStmt then places or refuses the use instead of leaving it to the statement pre-pass
    let rec binderTotal (seen: Set<IRId>) (id: IRId) : bool =
        match totalMemo.TryGetValue id with
        | true, v -> v
        | _ when seen.Contains id -> false
        | _ ->
            let seen = seen.Add id
            let v =
                match deferredValueOf id |> Option.map stripC with
                | Some (IRVar (src, _)) -> allDeferredIds.Contains src && binderTotal seen src
                | Some (IRApplyCombinator info) ->
                    let inputOk (a: IRExpr) =
                        match a with
                        | IRVar (aid, _) when allDeferredIds.Contains aid -> binderTotal seen aid
                        // an array not possibly streamed (a name bound to a plain
                        // range included: it has no cells to read), or a
                        // parameter (a materialized argument)
                        | IRVar (aid, _) -> unstreamed aid
                        | IRParam _ -> true
                        | IRRange (ixs, offset) -> rangeOk ixs offset
                        | _ -> false
                    // every array the kernel captures, through the callables it
                    // captures: a total deferred binder, or not possibly
                    // streamed (a scalar capture is evaluated at its own binding)
                    let rec captureOk (inCallables: Set<IRId>) (c: CaptureInfo) =
                        if allDeferredIds.Contains c.Id then binderTotal seen c.Id
                        else
                            match callables.TryGetValue c.Id with
                            | true, callee -> inCallables.Contains c.Id || callee.Captures |> List.forall (captureOk (inCallables.Add c.Id))
                            | _ -> Optimize.holdsNoStorage c.Type || unstreamed c.Id
                    IRTotality.auditApply resolveCallableRef deferredValueOf allDeferredIds.Contains info = Ok ()
                    && lengthsAgree info
                    && List.forall inputOk info.Arrays
                    && (match info.Kernel with
                        | IRVar (kid, _) ->
                            (match callables.TryGetValue kid with
                             | true, k -> k.Captures |> List.forall (captureOk (Set.singleton kid))
                             | _ -> capturedDeferredOf Set.empty kid |> List.forall (binderTotal seen))
                        | _ -> false)
                | _ -> false
            totalMemo[id] <- v
            v
    let mayFail (id: IRId) = (allDeferredIds.Contains id || blockMaps.ContainsKey id) && not (binderTotal Set.empty id)
    // The MAP a deferred module binder is, through module aliases (`let gx =
    // g0`: an alias of a deferred map is the same deferred value, formalism
    // 10.2, G60): the map itself, or the root its alias chain names. A read
    // helper reads the ROOT by name, so an alias's private read is the map's
    // (one memo slot for the alias class) and a named body places an alias's
    // read as a lambda body does (lead ruling L22).
    // WALKER: spine -- a module alias chain (a binding whose whole value is a deferred binder); default None = "no map root", safe because the use is then not placed and is refused BL6002 off the spine as before
    let rec mapRootOf (fuel: int) (d: IRId) : IRId option =
        if allMaps.ContainsKey d then Some d
        elif fuel <= 0 || not (allDeferredIds.Contains d) then None
        else
            match allBindingsById.TryFind d |> Option.map (fun b -> stripC b.Value) with
            | Some (IRVar (src, _)) -> mapRootOf (fuel - 1) src
            | _ -> None
    let mapRoot (d: IRId) = mapRootOf 64 d
    // a deferred WRAPPER (a choice / fallback / guard, through aliases): a
    // fold over it is a forcing use (the pre-pass's G48 rule)
    // WALKER: whitelist -- a deferred binder that is, through aliases, a choice / fallback / guard; default false = "not a wrapper", safe because a fold over a deferred MAP fuses and forces nothing at the statement (the pre-pass's own reading, CodeGenFusion.isDeferredWrapperOperand)
    let rec isWrapperBinder (seen: Set<IRId>) (id: IRId) =
        not (seen.Contains id)
        && (match deferredValueOf id with
            | Some (IRVar (src, _)) -> isWrapperBinder (seen.Add id) src
            | Some (IRChoice _ | IRFallback _ | IRGuard _) -> true
            | _ -> false)
    // The off-spine positions: (subject, where) of the innermost conditional
    // construct, None on the statement's spine.
    let ifArm = Some ("an `if` arm", "arm")
    let matchCase = Some ("a `match` case", "case")
    let rightOf (op: IRBinOp) = Some ((if op = IRAnd then "the right operand of `&&`" else "the right operand of `||`"), "operand")
    let guardBody = Some ("a scalar `guard` body", "body")
    let choiceRight = Some ("the right operand of a scalar `<|>`", "operand")
    let loopStep = Some ("a loop step that may not run", "step")
    // ---- callables reached through a name (decision-6 wave 3, rule (c)) ----
    // A binding whose whole value names a callable -- a module `let f6 =
    // lambda ..` (a call `f6(1)` names the BINDING), an alias of one, a block or
    // body `let h = lambda ..` -- is that callable: the root it resolves to.
    let callableAliasOf =
        let acc = System.Collections.Generic.Dictionary<IRId, IRId>()
        let note (k: IRId) (x: IRId) = if not (acc.ContainsKey k) then acc[k] <- x
        for m in allModules do
            for b in m.Bindings do
                match b.Value with
                | IRVar (x, _) when callables.ContainsKey x || acc.ContainsKey x -> note b.Id x
                | _ -> ()
            for r in moduleExecutablePayloads m do
                iterIRExpr (fun n ->
                    match n with
                    | IRLet (k, IRVar (x, _), _) when callables.ContainsKey x -> note k x
                    | _ -> ()) r
        acc
    let rec callableRootOf (seen: Set<IRId>) (id: IRId) : IRId option =
        if callables.ContainsKey id then Some id
        elif seen.Contains id then None
        else
            match callableAliasOf.TryGetValue id with
            | true, x -> callableRootOf (seen.Add id) x
            | _ -> None
    // The FORCED uses of a may-fail deferred binder in one statement, on and
    // off its spine, as the function-body statement pre-pass of the compiled
    // lanes reads them (CodeGen moduleDeferredReadParts: a subscript, `contains`
    // or run-time extent base, a call argument, an assigned value, a prodsum
    // operand, a fold over a wrapper, the captures of every callable named).
    // Each use also says whether it is DIRECT (a read, an argument, an operand
    // or an assigned value: the interpreter forces the map there too) or a
    // CAPTURE (the compiled pre-pass forces a named callable's captures when
    // the statement starts; the interpreter only when the callable is applied
    // -- a callback the callee never applies forces nothing there, a shape
    // open under G329), and whether it sits inside a block NESTED in the
    // statement (whose lets are statements of their own, R1 (d)).
    let forcedUsesOf (root: IRExpr) : BodyForcedUse list =
        let out = ResizeArray<BodyForcedUse>()
        let noteAtIn (nested: bool) (p: (string * string) option) (e: IRExpr) =
            let noteVar (how: string) (x: IRExpr) =
                match x with
                | IRVar (id, _) when mayFail id -> out.Add({ At = p; Binder = id; How = how; Direct = true; Nested = nested })
                | _ -> ()
            match e with
            | IRIndex (a, _, _) | IRContains (a, _) -> noteVar "by position" a
            | IRExtent (IRVar (_, ty) as a, dim) when not (staticExtent ty dim) -> noteVar "through a run-time extent" a
            | IRApp (_, args, _) -> args |> List.iter (noteVar "as a whole-array call argument")
            | IRAssign (_, v) -> noteVar "as an assigned value" v
            | IRProdSum es -> es |> List.iter (noteVar "as a prodsum operand")
            | IRReduce ((IRVar (id, _) as a), _, _) when isWrapperBinder Set.empty id -> noteVar "as a fold operand" a
            // (a callable named directly or through the binding that holds it:
            // `let f6 = lambda ..`, then `f6(1)` names the binding)
            | IRVar (id0, _) when (callableRootOf Set.empty id0).IsSome ->
                let id = (callableRootOf Set.empty id0).Value
                for d in capturedDeferredOf Set.empty id |> List.distinct do
                    if mayFail d then
                        out.Add({ At = p; Binder = d; How = "through a capture (a kernel or a closure it applies)"; Direct = false; Nested = nested })
            | _ -> ()
        let rec walkIn (nested: bool) (pos: (string * string) option) (e: IRExpr) =
            let walk = walkIn nested
            let noteAt = noteAtIn nested
            noteAt pos e
            match e with
            // a block nested in the statement: its lets are statements
            | IRLet (_, v, b) -> walkIn true pos v; walkIn true pos b
            | IRIf (c, t, f) -> walk pos c; walk ifArm t; walk ifArm f
            | IRMatch (s, cases) ->
                walk pos s
                for cs in cases do
                    cs.Guard |> Option.iter (walk matchCase)
                    walk matchCase cs.Body
            | IRBinOp (_, (IRAnd | IROr as op), l, r, _) -> walk pos l; walk (rightOf op) r
            | IRGuard (c, b) when ifRuleIsScalar e -> walk pos c; walk guardBody b
            | IRChoice (l, r) when ifRuleIsScalar e -> walk pos l; walk choiceRight r
            | IRForRange (_, lo, hi, body) ->
                walk pos lo
                walk pos hi
                (match pos with
                 | Some _ -> walk pos body
                 | None when ifRuleSweepRuns lo hi ->
                     let (first, rest) = ifRuleSplitStep body
                     first |> List.iter (walk None)
                     rest |> List.iter (walk loopStep)
                 | None -> walk loopStep body)
            // an unapplied loop object evaluates nothing; an applied object_for
            // runs its kernel; an applied composition every stage kernel (the
            // pre-pass's reading: every callable it names, conservatively)
            | IRObjectFor _ | IRMethodFor _ | IRCompose _ | IRComposeObj _ | IRComposeMeth _ -> ()
            | IRApplyCombinator info ->
                (match info.Loop with IRObjectFor oi -> noteAt pos oi.Kernel | _ -> ())
                childrenOf e |> List.iter (walk pos)
            | IRComposeApply _ -> iterIRExpr (noteAt pos) e
            | _ -> childrenOf e |> List.iter (walk pos)
        walkIn false None root
        List.ofSeq out
    // The hazards of ONE statement (a let value of the body's chain, or its
    // tail; rewriteBody's unit). Not hazards:
    //   * a binder in `stored` (storedFor below): module code has already
    //     forced it at every call, so a force of it cannot fail;
    //   * a binder the SAME statement forces DIRECTLY on its spine, outside
    //     any block nested in it: forced on every run that completes the
    //     statement, its evaluation depending on nothing the statement
    //     computes, so forcing it when the statement starts is an admissible
    //     evaluation (R2, the top-level rule's U(S)). A capture on the spine
    //     does not count (the interpreter forces it only when the callable is
    //     applied, open under G329), nor a read in a nested block's lets (R1 (d)).
    let hazardsOf (stored: Set<IRId>) (root: IRExpr) : ((string * string) * IRId * string) list =
        let uses = forcedUsesOf root
        let onSpine = uses |> List.choose (fun u -> if u.At.IsNone && u.Direct && not u.Nested then Some u.Binder else None) |> Set.ofList
        uses |> List.choose (fun u ->
            match u.At with
            | Some at when not (onSpine.Contains u.Binder) && not (stored.Contains u.Binder) -> Some (at, u.Binder, u.How)
            | _ -> None)
    // The statements of a callable body: its let chain's values and its tail
    // (rewriteBody's split).
    // WALKER: spine -- a callable body's let chain; default [e] = "the tail statement", the same split rewriteBody makes
    let rec bodyStatements (e: IRExpr) : IRExpr list =
        match e with
        | IRLet (_, v, rest) -> v :: bodyStatements rest
        | e -> [ e ]
    // A map a module-level statement forces DIRECTLY on its SPINE (a read, a
    // whole-array argument, a prodsum operand, an assigned value, a run-time
    // extent, a fold over a wrapper -- never a capture: when a top-level
    // lambda's capture is evaluated is G329, lead ruling L6) is stored from
    // that statement on, in every lane: the interpreter memoizes the module
    // force; the compiled lanes read it stored in a function emitted after it,
    // and a function emitted before it re-forces it privately, which cannot
    // fail once the store succeeded (a printing map's inputs cannot be written
    // after its binding: the borrow). So a function-body force of such a map
    // at a point every call reaches after the store cannot fail (S2 thread 2:
    // "a use whose map is provably stored" is not refused).
    let moduleSpineForces =
        allModules |> List.collect (fun m ->
            // (a deferred binding's own value is not evaluated there)
            m.Bindings |> List.filter (fun b -> not (allDeferredIds.Contains b.Id)) |> List.map (fun b ->
                (b.Id, forcedUsesOf b.Value |> List.choose (fun u -> if u.At.IsNone && u.Direct then Some u.Binder else None) |> Set.ofList)))
    let forcedBeforeStatement (bid: IRId) =
        moduleSpineForces |> List.fold (fun acc (sid, ds) -> if sid < bid then Set.union acc ds else acc) Set.empty
    // (1) stored before the function's DECLARATION: it is emitted at its
    // declaration's point (its id, or its ORIGIN's for a derived copy:
    // CodeGen.emissionOrderedItems) and can be called only after it
    let storedBefore (f: IRCallable) : Set<IRId> =
        let rec origin (id: IRId) (fuel: int) =
            match Map.tryFind id modul.DerivedFuncOrigins with
            | Some o when o <> id && fuel > 0 -> origin o (fuel - 1)
            | _ -> id
        let key = origin f.Id (Map.count modul.DerivedFuncOrigins + 1)
        forcedBeforeStatement key
    // (2) stored before EVERY CALL of a direct-call-only function: each call
    // site is a statement of this module after a statement that forced the
    // map, or sits in a function of this module that satisfies (1) or (2)
    // itself. Fail closed: a recursion cycle, a call from another module, a
    // call in a side payload or a type's extent, a function never called.
    // (module index, Some binding | None, Some caller | None)
    let funcModuleIdx = System.Collections.Generic.Dictionary<IRId, int>()
    let callSites = System.Collections.Generic.Dictionary<IRId, ResizeArray<int * IRId option * IRId option>>()
    do
        let note (fid: IRId) (site: int * IRId option * IRId option) =
            match callSites.TryGetValue fid with
            | true, l -> l.Add site
            | _ -> callSites[fid] <- ResizeArray [ site ]
        let scan (site: int * IRId option * IRId option) (root: IRExpr) =
            iterIRExpr (fun n ->
                match n with
                | IRApp ((IRVar (fid, _)), _, _) when funcById.ContainsKey fid -> note fid site
                | _ -> ()) root
            for x in Optimize.embeddedExtentExprs root do
                iterIRExpr (fun n ->
                    match n with
                    | IRApp ((IRVar (fid, _)), _, _) when funcById.ContainsKey fid -> note fid (-1, None, None)
                    | _ -> ()) x
        allModules |> List.iteri (fun i m ->
            for g in m.Functions do
                funcModuleIdx[g.Id] <- i
                scan (i, None, Some g.Id) g.Body
            for b in m.Bindings do scan (i, Some b.Id, None) b.Value
            for r in moduleExecutablePayloads { m with Functions = []; Bindings = [] } do scan (-1, None, None) r)
    let modulIdx = allModules |> List.tryFindIndex (fun m -> obj.ReferenceEquals (m, modul)) |> Option.defaultValue -2
    let atCallsMemo = System.Collections.Generic.Dictionary<IRId, Set<IRId>>()
    let rec storedAtCalls (visiting: Set<IRId>) (fid: IRId) : Set<IRId> =
        match atCallsMemo.TryGetValue fid with
        | true, s -> s
        | _ ->
            let s =
                match funcById.TryGetValue fid, callSites.TryGetValue fid with
                | (true, c), (true, sites) when not (visiting.Contains fid) && directCallOnly c && sites.Count > 0
                                                && (match funcModuleIdx.TryGetValue fid with | true, i -> i = modulIdx | _ -> false) ->
                    sites
                    |> Seq.map (fun (mi, bid, caller) ->
                        if mi <> modulIdx then Set.empty
                        else
                            match bid, caller with
                            | Some b, _ -> forcedBeforeStatement b
                            | None, Some g ->
                                (match funcById.TryGetValue g with
                                 | true, gc when isPlainNamedFn gc -> Set.union (storedBefore gc) (storedAtCalls (visiting.Add fid) g)
                                 | _ -> Set.empty)
                            | _ -> Set.empty)
                    |> Seq.reduce Set.intersect
                | _ -> Set.empty
            // (a result cut by a cycle is smaller, never wrong: only the
            // outermost query is kept)
            if visiting.IsEmpty then atCallsMemo[fid] <- s
            s
    let storedFor (f: IRCallable) : Set<IRId> = Set.union (storedBefore f) (storedAtCalls Set.empty f.Id)
    // the module bindings that only RENAME a plain named function (`let kk =
    // k`: inlineModuleFunctionAliases rewrote every read of kk to k), and the
    // functions every reference to which, anywhere in the program outside such
    // a binding, is the head of a direct call: a value use that is no kernel
    // use (S2's c13). Its body runs only under a call, as a direct-call-only
    // function's does.
    let aliasOnlyFns : Set<IRId> =
        let isAliasBinding (b: IRBinding) =
            match b.Value with
            | IRVar (fid, _) -> (match funcById.TryGetValue fid with | true, c -> isPlainNamedFn c | _ -> false)
            | _ -> false
        let aliasBs = allModules |> List.collect _.Bindings |> List.filter isAliasBinding
        if aliasBs.IsEmpty then Set.empty else
        let aliasIds = aliasBs |> List.map _.Id |> Set.ofList
        let nonCall = System.Collections.Generic.HashSet<IRId>()
        let named = System.Collections.Generic.HashSet<IRId>()
        let rec walk (e: IRExpr) =
            match e with
            | IRApp ((IRVar (id, _)), args, _) ->
                named.Add id |> ignore
                List.iter walk args
            | IRVar (id, _) ->
                nonCall.Add id |> ignore
                named.Add id |> ignore
            | _ -> childrenOf e |> List.iter walk
        for m in allModules do
            for r in moduleExecutablePayloads { m with Bindings = m.Bindings |> List.filter (fun b -> not (aliasIds.Contains b.Id)) } do
                walk r
                for x in Optimize.embeddedExtentExprs r do walk x
        for f in allFuncs do
            for cap in f.Captures do nonCall.Add cap.Id |> ignore
        let aliasesOf = aliasBs |> List.groupBy (fun b -> match b.Value with IRVar (fid, _) -> fid | _ -> -1)
        aliasesOf
        |> List.filter (fun (fid, bs) -> not (nonCall.Contains fid) && bs |> List.forall (fun b -> not (named.Contains b.Id)))
        |> List.map fst
        |> Set.ofList
    // the span of a function's declaration (its module's key, as
    // lowerTypedProgram recorded it)
    let funcDeclSpan (f: IRCallable) =
        let idx = allModules |> List.tryFindIndex (fun m -> obj.ReferenceEquals (m, modul)) |> Option.defaultValue (allModules.Length - 1)
        let isMain = Blade.Types.TypeOrigins.isMainModule idx allModules.Length
        let key (n: string) = if isMain then n else $"{moduleCppPrefix (moduleQualifier idx modul.Name)}__{n}"
        let s = IR.declSpanOf (key f.SourceName)
        if s <> Blade.Ast.noSpan then s
        else
        let s = IR.declSpanOf (key f.Name)
        // an anonymous lambda (`lambda in <scope>`): its scope's declaration
        if s <> Blade.Ast.noSpan || not (f.SourceName.StartsWith "lambda in ") then s
        else IR.declSpanOf (key (f.SourceName.Substring "lambda in ".Length))
    // closure: a lambda the body CALLS (G241, processed by the closure arm
    // below): every read is rewritten, the pre-pass keep rule does not apply
    // (its body reads the CAPTURED binder, never a private force)
    let processFunc (closure: bool) (f: IRCallable) : IRCallable =
        let flagged =
            f.HoistFrame.IsSome
            || f.IsStatic || f.IsCudaKernel || f.IsMpiParallel || f.IsArityPoly || f.IsOmpParallel
        // the rewrite (unchanged): a direct-call-only function or a called closure
        let rewrite =
            not flagged && (closure || directCallOnly f)
            && (hasRead f.Body || (not closure && hasInlineUse f.Body))
        // the off-spine placement (placeStmt): a function whose body runs only
        // under a call, holding an off-spine use of a map that may fail
        let stored = if closure then Set.empty else storedFor f
        // (and, rule (c), every rewritten closure: a lambda body is a function body)
        let place =
            not flagged && (closure || directCallOnly f || aliasOnlyFns.Contains f.Id)
            && bodyStatements f.Body |> List.exists (fun s -> not (hazardsOf stored s).IsEmpty)
        // (rule (c)) a closure's read of ANY module's map that the rewrite
        // declined (an index that may fail, ...) still becomes a read helper in
        // place, at its own position: the closure must keep no capture of a map
        // it reads (the interpreter forces at each read; which failure of one
        // statement fires is not contract, R2)
        let anyMapRead (e: IRExpr) =
            match e with
            | IndexOfNamed (d, _, (_ :: _ as idxs), _) -> (mapRoot d).IsSome && bodyReadsScalarType (typeOf e) && keysRewritable idxs
            | _ -> false
        let closureReads = closure && not flagged && existsIRExpr anyMapRead f.Body
        // a fold over a captured top-level-block map (blockMaps): the C++
        // lane serves the capture as a marker, which a fold over the bare name
        // never declares, so it folds the array helper's private value
        // instead, on the spine and off it
        let blockFold (e: IRExpr) =
            match e with
            | IRReduce (IRVar (d, _), _, _) -> blockMaps.ContainsKey d
            | _ -> false
        let blockFolds = closure && not flagged && existsIRExpr blockFold f.Body
        if not rewrite && not place && not closureReads && not blockFolds then f
        else
        let helperFor = System.Collections.Generic.Dictionary<IRId * IRType list, IRCallable>(HashIdentity.Structural)
        let helperCall (read: IRExpr) : IRExpr =
            match read with
            | IndexOfNamed (d0, dty, idxs, ident) when keysRewritable idxs ->
                // (an alias reads its root map: mapRoot)
                let d = mapRoot d0 |> Option.defaultValue d0
                let idxTys = idxs |> List.map typeOf
                // one parameter per scalar subscript, one per component of a
                // keyed (tuple) subscript: keySlots
                let slots = idxs |> List.map (fun i -> (keySlots i).Value)
                let h =
                    match helperFor.TryGetValue ((d, idxTys)) with
                    | true, h -> h
                    | _ ->
                        let ps = slots |> List.concat |> List.mapi (fun k (_, t) -> { Name = $"__bfr_i{k}"; Type = t; Index = k; VarId = builder.FreshId(); Stated = [] })
                        let pv (k: int) = IRVar (ps[k].VarId, ps[k].Type)
                        // the helper rebuilds each subscript from its parameters
                        let keys =
                            List.map2 (fun (i: IRExpr) (s: (IRExpr * IRType) list) -> (i, s)) idxs slots
                            |> List.mapFold (fun next (i, s) ->
                                match stripUnits (typeOf i) with
                                | IRTTuple _ -> (IRTuple (List.init s.Length (fun c -> pv (next + c))), next + s.Length)
                                | _ -> (pv next, next + 1)) 0
                            |> fst
                        // (a map local to a top-level block has no binder a
                        // helper can name: its value is inlined, evaluated
                        // into a local and the cell read from it, as its array
                        // helper inlines it -- blockMaps)
                        let (name, body) =
                            match Map.tryFind d blockMaps with
                            | Some (n, v) ->
                                let vty = typeOf v
                                let t = builder.FreshId()
                                (n, IRLet (t, IRCompute v, IRIndex (IRVar (t, vty), keys, ident)))
                            | None -> (allMaps[d].Name, IRIndex (IRVar (d, dty), keys, ident))
                        let hid = builder.FreshId()
                        let c =
                            mkCallable builder { defaultLambdaOptions with NameOverride = Some $"__bfr{hid}_{name}"; IdOverride = Some hid }
                                ps body (typeOf read) [] false [] [] false false 256 false
                        let c = { c with SourceName = f.SourceName; HoistFrame = Some false }
                        helperFor[(d, idxTys)] <- c
                        minted.Add((c, d, f.Id))
                        Optimize.HoistDeclTable.record hid (Optimize.HoistDeclSource.LocatedAsCallable f.Id)
                        c
                IRApp (IRVar (h.Id, mkFuncArrow (h.Params |> List.map _.Type) h.RetType), slots |> List.concat |> List.map fst, h.RetType)
            | _ -> read
        // the body's own binders (parameters, lets, loop variables): a later
        // event of the statement cannot write one the statement does not assign
        let locals = System.Collections.Generic.HashSet<IRId>()
        for p in f.Params do locals.Add p.VarId |> ignore
        iterIRExpr (fun n ->
            match n with
            | IRLet (id, _, _) | IRForRange (id, _, _, _) -> locals.Add id |> ignore
            | _ -> ()) f.Body
        // ONE statement (a let value, an assignment, a loop, a return):
        // (lets bound before it, the residual statement)
        let rec normStmt (v: IRExpr) : (IRId * IRExpr) list * IRExpr =
            let assigned = System.Collections.Generic.HashSet<IRId>()
            iterIRExpr (fun n ->
                match n with
                | IRAssign (t, _) ->
                    // WALKER: spine -- the binder an assignment target writes; default () = "no binder root", safe because snapVar only snapshots SCALAR locals, which are assigned only whole (the IRVar arm)
                    let rec root (x: IRExpr) =
                        match x with
                        | IRVar (id, _) -> assigned.Add id |> ignore
                        | IRIndex (a, _, _) | IRTupleProj (a, _, _) | IRFieldAccess (a, _) -> root a
                        | _ -> ()
                    root t
                | _ -> ()) v
            let binds = ResizeArray<IRId * IRExpr>()
            let pending = ResizeArray<IRId * IRExpr>()
            let mutable opaqueSeen = false
            let flushPending () =
                for p in pending do binds.Add p
                pending.Clear()
            let bindAs (id: IRId) (e: IRExpr) =
                if opaqueSeen then raise BodyReadsCannotSplit
                flushPending ()
                binds.Add((id, e))
            let bind (e: IRExpr) : IRExpr =
                let ty = typeOf e
                if not (bodyReadsScalarType ty || bodyReadsUnitType ty) then raise BodyReadsCannotSplit
                let t = builder.FreshId()
                bindAs t e
                IRVar (t, ty)
            let event (root: bool) (n: IRExpr) = if root then n else bind n
            // a scalar read a later event of this statement may write: a
            // module value, or a local the statement assigns
            let snapVar (id: IRId) (ty: IRType) =
                not (deferredIds.Contains id) && not (callables.ContainsKey id)
                && bodyReadsScalarType ty && (not (locals.Contains id) || assigned.Contains id)
            let needsSnap (e: IRExpr) =
                let found = ref false
                iterIRExpr (fun n -> match n with IRVar (id, ty) when snapVar id ty -> found.Value <- true | _ -> ()) e
                found.Value
            // WALKER: whitelist -- ANF of a statement spine in interpreter order; default: a read in an unlisted node raises BodyReadsCannotSplit, so topStmt keeps the statement byte-identical (do-not-touch)
            let rec spine (root: bool) (e: IRExpr) : IRExpr =
                match e with
                | IRLit _ | IRParam _ -> e
                | IRVar (id, ty) ->
                    if deferredIds.Contains id then raise BodyReadsCannotSplit
                    elif snapVar id ty then
                        if opaqueSeen then raise BodyReadsCannotSplit
                        let ph = builder.FreshId()
                        pending.Add((ph, e))
                        IRVar (ph, ty)
                    else e
                | _ when isRead e -> event root (helperCall e)
                | IRBinOp (m, (IRAnd | IROr as op), l, r, loc) ->
                    let l' = spine false l
                    if not (hasRead r) && inert r && not (needsSnap r) then IRBinOp (m, op, l', r, loc)
                    else
                        match region r with
                        // a right operand that needs ordering is a block: written as
                        // the `if` it means (the C++ lane renders an `if` arm block
                        // as a sequenced IIFE; a block operand of `&&` would be
                        // flattened ahead of the statement)
                        | IRLet _ as r' ->
                            let n =
                                match op with
                                | IRAnd -> IRIf (l', r', IRLit (IRLitBool false))
                                | _ -> IRIf (l', IRLit (IRLitBool true), r')
                            event root n
                        | r' -> event root (IRBinOp (m, op, l', r', loc))
                | IRBinOp (m, op, l, r, loc) ->
                    let l' = spine false l
                    let r' = spine false r
                    let n = IRBinOp (m, op, l', r', loc)
                    if inert n then n else event root n
                | IRUnaryOp (op, a) ->
                    let n = IRUnaryOp (op, spine false a)
                    if inert n then n else event root n
                | IRTupleProj (a, i, fl) ->
                    let n = IRTupleProj (spine false a, i, fl)
                    if inert n then n else event root n
                | IRFieldAccess (a, fld) ->
                    let n = IRFieldAccess (spine false a, fld)
                    if inert n then n else event root n
                | IRTuple es -> IRTuple (es |> List.map (spine false))
                | IRComplex (a, b) ->
                    let a' = spine false a
                    IRComplex (a', spine false b)
                | IRFma (a, b, c) ->
                    let a' = spine false a
                    let b' = spine false b
                    IRFma (a', b', spine false c)
                | IRExtent (IRVar (id, ty), dim) when deferredIds.Contains id && not (staticExtent ty dim) -> raise BodyReadsCannotSplit
                | IRExtent _ when not (hasRead e) -> e
                | IRIndex (a, idxs, ident) ->
                    // a checked read of a stored array: base, then indices
                    let a' = spine false a
                    let idxs' = idxs |> List.map (spine false)
                    event root (IRIndex (a', idxs', ident))
                | IRApp ((IRVar _ as fn), args, rt) ->
                    let args' = args |> List.map (spine false)
                    event root (withAppParts e (fn, args', rt))
                | IRIf (c, t, fl) ->
                    let c' = spine false c
                    let t' = region t
                    let f' = region fl
                    let n = IRIf (c', t', f')
                    if inert n && not (needsSnap t' || needsSnap f') then n else event root n
                | IRMatch (s, cases) when hasRead e ->
                    let s' = spine false s
                    let cases' = cases |> List.map (fun c -> { c with Guard = c.Guard |> Option.map region; Body = region c.Body })
                    event root (IRMatch (s', cases'))
                | IRLet (x, v0, b) ->
                    let v' = spine true v0
                    bindAs x v'
                    spine root b
                | IRAssign (target, value) ->
                    let value' = spine false value
                    // WALKER: whitelist -- admits var / inert-index assignment targets; default false = "not admitted", safe because splitDeferredBodyReadsModule's spine raises BodyReadsCannotSplit and topStmt leaves the statement unchanged
                    let rec lvalueOk (t: IRExpr) =
                        match t with
                        | IRVar _ -> true
                        | IRIndex (a, idxs, _) -> lvalueOk a && idxs |> List.forall (fun i -> inert i && not (hasRead i))
                        | _ -> false
                    if not (lvalueOk target) || hasRead target then raise BodyReadsCannotSplit
                    event root (withAssignParts e (target, value'))
                | IRForRange (vid, lo, hi, body) when root ->
                    let lo' = spine false lo
                    let hi' = spine false hi
                    IRForRange (vid, lo', hi', region body)
                | IRBreakIf c when root -> IRBreakIf (spine false c)
                | _ ->
                    if hasRead e then raise BodyReadsCannotSplit
                    elif inert e && not (needsSnap e) then e
                    else
                        // an opaque event (a fold, a map, an array call): kept in
                        // place, so nothing after it in this statement may be bound
                        if not root then opaqueSeen <- true
                        e
            let residual = spine true v
            // an unflushed snapshot is read where it stood: no event follows it
            let unflushed = pending |> Seq.map (fun (ph, orig) -> (ph, orig)) |> Map.ofSeq
            let residual =
                if unflushed.IsEmpty then residual
                else mapIRExpr (fun n -> match n with IRVar (id, _) when unflushed.ContainsKey id -> unflushed[id] | n -> n) residual
            (List.ofSeq binds, residual)
        // A nested region (an arm, a right operand, a loop body): every
        // statement holding a read is normalized; a region without one is kept.
        and region (e: IRExpr) : IRExpr =
            if not (hasRead e) then e
            else
                // ONE read and nothing else that acts: the call replaces the read
                // in place (no block), nothing to order
                let light (v: IRExpr) =
                    let n = ref 0
                    iterIRExpr (fun x -> if isRead x then n.Value <- n.Value + 1) v
                    n.Value = 1 && otherwiseInert v && not (readOffSpine v)
                let inPlace (v: IRExpr) = mapIRExpr (fun x -> if isRead x then helperCall x else x) v
                match e with
                | IRLet (id, v, rest) ->
                    let (pre, v') =
                        if not (hasRead v) then ([], v)
                        elif light v then ([], inPlace v)
                        else normStmt v
                    wrapLets pre (IRLet (id, v', region rest))
                | e when light e -> inPlace e
                | e ->
                    let (pre, r) = normStmt e
                    wrapLets pre r
        let topStmt (v: IRExpr) : (IRId * IRExpr) list * IRExpr =
            match v with
            | IRCompute (IRVar (d, _)) when not closure && (inlineValue d).IsSome -> ([], IRCompute (inlineValue d).Value)
            | IRMask (IRVar (d, dty), pred) when not closure && (inlineValue d).IsSome ->
                let h = builder.FreshId()
                ([ (h, IRCompute (inlineValue d).Value) ], IRMask (IRVar (h, dty), pred))
            | _ ->
            if not (hasRead v) || not (admissible v) then ([], v)
            elif not closure && readMaps v = 1 && not (readOffSpine v) && otherwiseInert v then ([], v)
            else
                try normStmt v
                with BodyReadsCannotSplit -> ([], v)
        // ---- the off-spine placement (see hazardsOf above) ----
        // the array helper: `__bfa<id>_<map>() = d |> compute` (the binder
        // read by name, L22 (2)), one per (caller, map), located and filed as
        // the read helper is
        let arrHelperFor = System.Collections.Generic.Dictionary<IRId, IRCallable>()
        let arrHelperCall (d0: IRId) : IRExpr =
            let d = mapRoot d0 |> Option.defaultValue d0
            let h =
                match arrHelperFor.TryGetValue d with
                | true, h -> h
                | _ ->
                    // (a top-level-block map has no binder a helper can name:
                    // its value is inlined, blockMaps)
                    let (name, ty, body) =
                        match Map.tryFind d blockMaps with
                        | Some (n, v) -> (n, typeOf v, IRCompute v)
                        | None -> (allMaps[d].Name, allMaps[d].Type, IRCompute (IRVar (d, allMaps[d].Type)))
                    let hid = builder.FreshId()
                    let c =
                        mkCallable builder { defaultLambdaOptions with NameOverride = Some $"__bfa{hid}_{name}"; IdOverride = Some hid }
                            [] body ty [] false [] [] false false 256 false
                    let c = { c with SourceName = f.SourceName; HoistFrame = Some false }
                    arrHelperFor[d] <- c
                    minted.Add((c, d, f.Id))
                    Optimize.HoistDeclTable.record hid (Optimize.HoistDeclSource.LocatedAsCallable f.Id)
                    c
            IRApp (IRVar (h.Id, mkFuncArrow [] h.RetType), [], h.RetType)
        // the extent helper: `__bfe<id>_<map>() = extents(d)[dim]`, for a run-time
        // extent (the bounds check of a read `d(i)` holds one), one per
        // (caller, map, axis), located and filed as the read helper is
        let extentHelperFor = System.Collections.Generic.Dictionary<IRId * int, IRCallable>(HashIdentity.Structural)
        let extentHelperCall (d0: IRId) (dim: int) (rt: IRType) : IRExpr =
            let d = mapRoot d0 |> Option.defaultValue d0
            let h =
                match extentHelperFor.TryGetValue ((d, dim)) with
                | true, h -> h
                | _ ->
                    // (a top-level-block map: its value is inlined, blockMaps)
                    let (name, body) =
                        match Map.tryFind d blockMaps with
                        | Some (n, v) ->
                            let t = builder.FreshId()
                            (n, IRLet (t, IRCompute v, IRExtent (IRVar (t, typeOf v), dim)))
                        | None -> (allMaps[d].Name, IRExtent (IRVar (d, allMaps[d].Type), dim))
                    let hid = builder.FreshId()
                    let c =
                        mkCallable builder { defaultLambdaOptions with NameOverride = Some $"__bfe{hid}_{name}"; IdOverride = Some hid }
                            [] body rt [] false [] [] false false 256 false
                    let c = { c with SourceName = f.SourceName; HoistFrame = Some false }
                    extentHelperFor[(d, dim)] <- c
                    minted.Add((c, d, f.Id))
                    Optimize.HoistDeclTable.record hid (Optimize.HoistDeclSource.LocatedAsCallable f.Id)
                    c
            IRApp (IRVar (h.Id, mkFuncArrow [] h.RetType), [], h.RetType)
        // a map, or a module alias of one (mapRoot), that may fail and that
        // module code has not stored before every call
        let placeableMap (d: IRId) =
            match mapRoot d with
            | Some r -> mayFail d && not (stored.Contains d) && not (stored.Contains r)
            | None -> blockMaps.ContainsKey d && mayFail d
        let placeableRead (e: IRExpr) =
            match e with
            | IndexOfNamed (d, _, (_ :: _ as idxs), _) -> placeableMap d && bodyReadsScalarType (typeOf e) && keysRewritable idxs
            | _ -> false
        let placeableArg (a: IRExpr) =
            match a with
            | IRVar (d, _) -> placeableMap d
            | _ -> false
        // `off`: the node sits off the statement's spine (hazardsOf's positions;
        // every loop step counts: a read placed there forces per step, the
        // interpreter's own reading)
        // (every other node goes to the generic ExprShape descent; an unapplied
        // loop object is returned unchanged: it evaluates nothing)
        let rec placeIn (off: bool) (e: IRExpr) : IRExpr =
            match e with
            | _ when off && placeableRead e ->
                let (ExprShape (children, rebuild)) = e
                helperCall (rebuild (children |> List.map (placeIn true)))
            | IRExtent (IRVar (d, ty), dim) when off && placeableMap d && not (staticExtent ty dim) -> extentHelperCall d dim (typeOf e)
            | IRApp (fn, args, rt) when off && args |> List.exists placeableArg ->
                let args' = args |> List.map (fun a -> if placeableArg a then (match a with IRVar (d, _) -> arrHelperCall d | _ -> a) else placeIn true a)
                withAppParts e (placeIn true fn, args', rt)
            | IRIf (c, t, fl) -> IRIf (placeIn off c, placeIn true t, placeIn true fl)
            | IRMatch (s, cases) ->
                IRMatch (placeIn off s, cases |> List.map (fun cs -> { cs with Guard = cs.Guard |> Option.map (placeIn true); Body = placeIn true cs.Body }))
            | IRBinOp (m, (IRAnd | IROr as op), l, r, loc) -> IRBinOp (m, op, placeIn off l, placeIn true r, loc)
            | IRGuard (c, b) when ifRuleIsScalar e -> IRGuard (placeIn off c, placeIn true b)
            | IRChoice (l, r) when ifRuleIsScalar e -> IRChoice (placeIn off l, placeIn true r)
            | IRForRange (v, lo, hi, body) -> IRForRange (v, placeIn off lo, placeIn off hi, placeIn true body)
            | IRObjectFor _ | IRMethodFor _ | IRCompose _ | IRComposeObj _ | IRComposeMeth _ -> e
            | ExprShape ([], _) -> e
            | ExprShape (children, rebuild) -> rebuild (children |> List.map (placeIn off))
        let placeStmt (v: IRExpr) : IRExpr =
            if (hazardsOf stored v).IsEmpty then v else
            let v' = placeIn false v
            match hazardsOf stored v' with
            | [] -> v'
            | ((subject, where), d, how) :: _ ->
                // the binding's name as the program spells it (qualified when
                // another module binds it: qualifyModuleNames runs later)
                let (name, bound) =
                    match allModules |> List.tryFindIndex (fun m -> m.Bindings |> List.exists (fun b -> b.Id = d)) with
                    | Some i ->
                        let m = allModules[i]
                        let b = m.Bindings |> List.find (fun b -> b.Id = d)
                        if Blade.Types.TypeOrigins.isMainModule i allModules.Length then (b.Name, b.Name)
                        else ($"{moduleQualifier i m.Name}.{b.Name}", b.Name)
                    | None -> (match Map.tryFind d blockMaps with Some (n, _) -> (n, n) | None -> ("m", "m"))
                let what = $"`{name}`"
                refuseLowering (funcDeclSpan f)
                    ($"{subject} in the body of '{f.SourceName}' forces the deferred computation {what} {how}: it is evaluated only when that {where} runs, and no compiled lane can force it inside the {where} for this use -- each would force it when the statement starts, where it may fail on a run that never takes the {where} (formalism 10.2). "
                     + $"Force it before the statement (`let v = {name} |> compute`, or read it in a statement of its own) and read `v` in the {where}, or compute it where it is bound (`let {bound} = ... |> compute`).")
        // (the run-time extent in such a read's bounds check goes with it when the
        // map may fail: left bare, it would keep the capture the read gave up)
        let inPlaceAll (v: IRExpr) =
            if not closureReads then v
            else
                v |> mapIRExpr (fun x ->
                    match x with
                    | _ when anyMapRead x -> helperCall x
                    | IRExtent (IRVar (d, ty), dim) when placeableMap d && not (staticExtent ty dim) -> extentHelperCall d dim (typeOf x)
                    | _ -> x)
        let stmt (v: IRExpr) : (IRId * IRExpr) list * IRExpr =
            let (pre, r) = if rewrite then topStmt v else ([], v)
            let (pre, r) = if place then (pre |> List.map (fun (id, x) -> (id, placeStmt x)), placeStmt r) else (pre, r)
            let folds (x: IRExpr) =
                if not blockFolds then x
                else mapIRExpr (fun n -> match n with IRReduce (IRVar (d, _), k, i) when blockMaps.ContainsKey d -> IRReduce (arrHelperCall d, k, i) | n -> n) x
            (pre |> List.map (fun (id, x) -> (id, folds (inPlaceAll x))), folds (inPlaceAll r))
        // WALKER: spine -- a callable body's let chain; default stmt e = "the tail statement", safe because stmt rewrites only an admissible statement and otherwise returns it unchanged
        let rec rewriteBody (e: IRExpr) : IRExpr =
            match e with
            | IRLet (id, v, rest) ->
                let (pre, v') = stmt v
                wrapLets pre (IRLet (id, v', rewriteBody rest))
            | e ->
                let (pre, r) = stmt e
                wrapLets pre r
        { f with Body = rewriteBody f.Body }
    // G241: in a closure capturing a deferred module map each read is an
    // ordinary forcing use AT ITS POSITION at each call (a closure binding
    // forces nothing). Its reads become helper calls and the map leaves its
    // captures: the C++ closure copy-captured the module binder at the
    // binding, which nothing had declared (BL9002). Until wave 3 only for a
    // lambda that a named function body calls (and nothing else names).
    // Decision-6 wave 3, rule (c) (the owner, 2026-12-09; lead rulings L12,
    // L14, L18): a LAMBDA BODY IS A FUNCTION BODY, in every position. The
    // G241 rewrite above is generalized to every callable with a deferred
    // module-map capture -- a lambda or a block-local function, formed
    // anywhere and called, passed, stored, returned, rebound or used as a
    // kernel (map / fold kernel, join leg, composition or functor stage, sort
    // or group key: L18, the owner, reads privately too; no kernel exception):
    // its reads become read-helper calls (a private force at each executed
    // read) and an off-spine whole-array argument an array helper, exactly as
    // in a named function body (lead ruling L22: the named function is the
    // reference for every use shape). A map its body no longer names leaves
    // its captures; every other whole-array use stays a bare read of the
    // binder and KEEPS its capture entry, as the marker "this body names
    // deferred module map d" -- never "force d where the closure is formed"
    // nor "at a traversal's prelude": each lane evaluates it privately where
    // the executing statement uses it (L22 (3)).
    // (an imported module's map is no capture -- the body names its binder --
    // and is read as a named function body reads it)
    let namesImportedMap (c: IRCallable) =
        existsIRExpr (fun n -> match n with IRVar (id, _) -> allMaps.ContainsKey id && not (maps.ContainsKey id) | _ -> false) c.Body
    let closures' =
        modul.Functions |> List.choose (fun c ->
            if not (isPlainNamedFn c)
               && (c.Captures |> List.exists (fun cap -> maps.ContainsKey cap.Id || (mapRoot cap.Id).IsSome || blockMaps.ContainsKey cap.Id) || namesImportedMap c) then
                let c' = processFunc true c
                if obj.ReferenceEquals(c', c) then None
                else
                    // the deferred captures its rewritten body no longer names
                    // (directly or through a callable it names) leave
                    let refs = collectVarRefsIR c'.Body
                    let viaCallables =
                        refs |> Seq.collect (fun r ->
                            match callables.TryGetValue r with
                            | true, g -> g.Captures |> List.map _.Id
                            | _ -> []) |> Set.ofSeq
                    let caps = c'.Captures |> List.filter (fun cap -> not (allDeferredIds.Contains cap.Id) || refs.Contains cap.Id || viaCallables.Contains cap.Id)
                    Some (c.Id, { c' with Captures = caps })
            else None)
        |> Map.ofList
    // the closure rewrite first: a named body applying such a closure then
    // sees its new captures (no deferred capture left to forbid its rewrite)
    for KeyValue (_, c) in closures' do callables[c.Id] <- c
    // (L22) a stale capture entry is a defect: the entry of a MODULE MAP (or of
    // a module alias of one, mapRoot) is only the marker "this body names d",
    // so a callable whose body (the extents its
    // types carry included) no longer names d -- directly or through a
    // callable it names -- loses the entry: a read the rewrite made a helper
    // call, a nested callable that lost its own entry, a fold the type
    // checker fused into a copy of d's producer (TypeCheckInferReduce,
    // alreadyMaterializedLet). To a fixpoint, for any depth of nesting.
    let rewritten = System.Collections.Generic.Dictionary<IRId, IRCallable>()
    for KeyValue (k, c) in closures' do rewritten[k] <- c
    let mutable trimAgain = true
    while trimAgain do
        trimAgain <- false
        for c0 in modul.Functions do
            let c = match rewritten.TryGetValue c0.Id with | true, c -> c | _ -> c0
            if not (isPlainNamedFn c) && c.Captures |> List.exists (fun cap -> (mapRoot cap.Id).IsSome || blockMaps.ContainsKey cap.Id) then
                let refs = System.Collections.Generic.HashSet<IRId>(collectVarRefsIR c.Body)
                for x in Optimize.embeddedExtentExprs c.Body do refs.UnionWith(collectVarRefsIR x)
                let viaCallables =
                    refs |> Seq.collect (fun r ->
                        match callables.TryGetValue r with
                        | true, g when r <> c.Id -> g.Captures |> List.map _.Id
                        | _ -> []) |> Set.ofSeq
                let caps = c.Captures |> List.filter (fun cap -> ((mapRoot cap.Id).IsNone && not (blockMaps.ContainsKey cap.Id)) || refs.Contains cap.Id || viaCallables.Contains cap.Id)
                if caps.Length <> c.Captures.Length then
                    let c' = { c with Captures = caps }
                    rewritten[c.Id] <- c'
                    callables[c.Id] <- c'
                    trimAgain <- true
    capMemo.Clear()
    let functions' =
        modul.Functions |> List.map (fun f ->
            match rewritten.TryGetValue f.Id with
            | true, c -> c
            | _ -> processFunc false f)
    let changed = List.exists2 (fun (a: IRCallable) b -> not (obj.ReferenceEquals(a, b))) modul.Functions functions'
    if minted.Count = 0 && not changed then modul
    else
        // each helper just before its first caller (callee before caller in
        // any list-order consumer); the C++ order key is the map's binding
        let byCaller = minted |> Seq.groupBy (fun (_, _, caller) -> caller) |> Map.ofSeq
        { modul with
            Functions =
                functions' |> List.collect (fun f ->
                    match Map.tryFind f.Id byCaller with
                    | Some hs -> (hs |> Seq.map (fun (h, _, _) -> h) |> List.ofSeq) @ [ f ]
                    | None -> [ f ])
            // keyed on the CALLER (emitted just before it): the helper sees the
            // deferred context its caller does -- a map a top-level statement
            // forced before the caller's definition is read stored by both
            DerivedFuncOrigins =
                minted |> Seq.fold (fun acc (h, _, caller) -> Map.add h.Id caller acc) modul.DerivedFuncOrigins }

let private lowerTypedProgramWith (openEnded: bool) (program: TypedProgram) (rawProgram: Program option) (builder: IRBuilder) : IRProgram =
    // (BLADE_PHASE_TIMING: the lowering up to and through the write rules --
    // what an editor tier reporting them would pay; deep review R12, gap 5)
    let swLower = System.Diagnostics.Stopwatch.StartNew()
    // ONE begin: a fresh object of every optimizer plan table (OptimizePlans.fs:
    // the plans are keyed by let id and let ids restart per compile, so nothing an
    // earlier program in this flow planned -- the test harness compiles hundreds
    // -- may reach this one), with the generators' BLAS / LAPACK gates as probes.
    Blade.OptimizePlans.beginOptimization Blade.LinAlgPatterns.blasAvailable Blade.LinAlgPatterns.lapackAvailable
    Blade.OptimizePlans.updatePlans (fun p -> { p with IdentityInputs = program.StructuralIdentities })
    // The raw decl list callers hand us is the program they PARSED, not the
    // one `TypeCheck.typeCheck` desugared inside itself -- so the icechunk
    // checkout rewrite is applied again here, ahead of Phase 0's
    // `resolveStatics` (whose `providerRoots` scan reads exactly this list,
    // and whose miss is silent). Idempotent -- a rewritten binding loads a
    // path carrying `@`, which the repo-handle scan declines -- and
    // reference-equal for programs with no `import icechunk`. Errors cannot
    // arise on this path: typecheck ran `expand` first and rejected them.
    // (and the names of constants, `pi`, which the checker replaced too)
    let rawProgram = rawProgram |> Option.map (Blade.Unfold.nameConstants >> Blade.ProviderDesugar.desugarOrIdentity)
    Blade.StageZero.refuseZeroMovingStages program   // a stage over an uncomputed guard / choice that could move a zero (G335)
    let env = { emptyTypedEnv() with Builder = builder }
    // A name the program assigns anywhere holds no body (the shared test,
    // G448). Without the surface program nothing is known: no body at all.
    let assigned : string -> bool =
        match rawProgram with
        | Some p ->
            let names = p.Modules |> List.collect (fun m -> List.ofSeq (Blade.Unfold.assignedNamesOf m.Decls)) |> Set.ofList
            fun n -> names.Contains n
        | None -> fun _ -> true
    for m in program.Modules do
        for d in m.Decls do
            match d with
            | TDeclFunction fd when not (assigned fd.Name) ->
                env.FoldBodies[fd.FuncId] <- (fd.Params |> List.map (_.VarId), fd.Body)
            | TDeclLet b when not (assigned b.Name) ->
                (match b.Value.Kind with
                 | TExprLambda li -> env.FoldBodies[b.VarId] <- (li.Params |> List.map (_.VarId), li.Body)
                 | _ -> ())
            | _ -> ()
    // (placeRoutines, below)
    let madeAt =
        [ for m in program.Modules do
            for d in m.Decls do
                match d with
                | TDeclFunction fd when Blade.ElabShapes.domainOfGenerated fd.SourceName <> "" -> (fd.SourceName, fd.Body.Span)
                | _ -> () ]
        |> List.groupBy fst |> List.map (fun (n, xs) -> (n, List.map snd xs)) |> Map.ofList
    let mutable currentExports = Map.empty<string, ModuleExport>
    let mutable irModules = []
    
    let rawModules =
        match rawProgram with
        | Some p -> p.Modules |> List.map (fun m -> Some m.Decls)
        | None -> program.Modules |> List.map (fun _ -> None)

    // Hand the back end a name -> span table for its refusals (see
    // IR.recordDeclSpan). The surface program is the ONLY place these spans
    // still exist; a codegen refusal reported without one is a diagnostic the
    // user cannot locate. Recorded for every top-level `let`/`static`/
    // `function`; declarations without a surface form simply have no entry and
    // fall back to `noSpan`, exactly as before.
    IR.resetDeclSpans ()
    match rawProgram with
    | Some p ->
        // Every name a pattern binds points at the same declaration span; a
        // destructuring `let a, b = ...` has one source line for both.
        let rec patNames (pat: Pattern) : string list =
            match pat.Kind with
            | PatVar n -> [n]
            | PatTuple ps -> ps |> List.collect patNames
            | PatCons (h, t) -> patNames h @ patNames t
            | PatStruct (_, flds) -> flds |> List.collect (snd >> patNames)
            | PatVariant (_, Some inner) | PatGuarded (inner, _) | PatTyped (inner, _) -> patNames inner
            | _ -> []
        // Keyed by the name codegen will look the declaration up under, which
        // for a non-main module is its QUALIFIED name (qualifyModuleNames):
        // recording the bare name would both miss the lookup and let an
        // imported module's `x` shadow main's own `x` span.
        let carriers = ResizeArray<string * Span>()
        p.Modules |> List.iteri (fun i m ->
            let modName = m.Name |> String.concat "."
            let q = moduleQualifier i modName
            let isMain = Blade.Types.TypeOrigins.isMainModule i p.Modules.Length
            let valueKey (n: string) = if isMain then n else $"{q}.{n}"
            let funcKey (n: string) = if isMain then n else $"{moduleCppPrefix q}__{n}"
            for d in m.Decls do
                match d.Value with
                | DeclLet b | DeclStatic b ->
                    for n in patNames b.Pattern do IR.recordDeclSpan (valueKey n) d.Span
                    // the hidden tuple a destructuring binds, by the checker's name for it
                    match b.Pattern.Kind with
                    | PatVar _ -> ()
                    | _ -> carriers.Add ("_(" + String.concat "," (patNames b.Pattern) + ")", d.Span)
                | DeclFunction fd -> IR.recordDeclSpan (funcKey fd.Name) d.Span
                | _ -> ())
        // That name is never qualified, so two destructurings can share it: located
        // only where the program holds one (gap G983).
        for (n, spans) in Seq.groupBy fst carriers do
            if Seq.length spans = 1 then IR.recordDeclSpan n (snd (Seq.head spans))
    | None -> ()

    for (tmod, rawDecls) in List.zip program.Modules rawModules do
        let moduleName = tmod.Name |> Option.map (String.concat ".") |> Option.defaultValue ""
        let envWithExports = { env with ModuleExports = currentExports }
        let (irModule, exports) = lowerTypedModule envWithExports tmod rawDecls
        currentExports <- Map.add moduleName exports currentExports
        irModules <- irModules @ [irModule]
    irModules <- withoutUnreadTables irModules

    // The blocks of a compound over a packed group are one plain axis from here on (decision G1095).
    let irModules = Blade.PackedBlocks.rewriteModules env.Builder irModules

    // Monomorphize arity-polymorphic functions first: Poly<T^N> packs
    // get expanded into N concrete params per call site, whichever module
    // the call is in. After this, every function has a fixed param count
    // matching its call sites.
    let irModules = IRMono.monomorphizePacksModules irModules env.Builder

    // HM monomorphization: substitute function-boundary type variables (e.g.
    // `T` in `Array<T like Idx<n>>`, or `T` extracted from `Poly<T^N>`'s base
    // type) with concrete types learned from each call site. Runs after Poly so
    // per-param/per-arg unification is straightforward -- each pack has already
    // been expanded.
    //
    // WHOLE-PROGRAM, and it has to be: specialization is driven by call sites,
    // so a generic DEFINED in module A and CALLED from module B learned nothing
    // while this ran inside the loop -- A saw no call site and dropped it, B did
    // not own it, and the call reached validateIR still carrying `IRTInfer`
    // (BL6001). That is what stopped a Blade-source stdlib from exporting a
    // generic function; `stdlib/stats.blade`'s `mean(row: T^1) -> T^0` is the
    // motivating case. See IRMono.monomorphizeHMFunctionsModules for why merging is
    // sound and how the result is split back; a single-module program is
    // unaffected, down to the ids the builder mints.
    let irModules = IRMono.monomorphizeHMFunctionsModules program.DerivedTypeVars irModules env.Builder
    // Each type-variable cast (`T(n)`) is now an ordinary cast to its instance's element.
    let irModules = irModules |> List.map (IRMono.resolveTypeVarCastsModule >> IRMono.elideRealConjugatesModule)

    // SHAPE monomorphization: a function over a symbolic extent (`Idx<n>`)
    // gets a specialized copy per distinct call-site extent signature, with
    // the cosmetic `IRParam` extent placeholders rewritten to `IRLit`. Must
    // run AFTER both monomorphizers (each creates call sites this one reads,
    // and neither carries extents itself) and before the combinator-producing
    // rewrites below, so the array types those build inherit the literals
    // rather than needing a second rewrite.
    //
    // It is the one pass here that runs over the WHOLE PROGRAM rather than per
    // module, which is what lets a literal-shaped call in module A specialize
    // a function defined in module B. That needs every module's arity/HM
    // monomorphization to have happened first -- hence the split loop -- and
    // costs nothing else: a module's exports are fixed by `lowerTypedModule`
    // before any of these passes run, so hoisting them out of the loop cannot
    // change what a later module sees, and for a single-module program the
    // builder mints exactly the same ids in exactly the same order as before.
    let irModules = IRMono.shapeMonomorphizeModules irModules env.Builder
    let irModules = IRMono.separateLocalCallables irModules env.Builder
    let irModules = irModules |> List.map inlineModuleFunctionAliases
    let irModules = Blade.IRDeferredTupleProj.substituteModules irModules   // G326: `t[k]` of a named wholly-deferred tuple IS its member, before every judgment
    refuseUncountableStorage irModules
    refuseUnorderableSortKeys irModules
    // R11: every call's arguments and every arithmetic operand, at the instance
    // (before the optimizer inlines a call boundary away).
    refuseArgumentConversions builder irModules
    // G560: an argument whose length only the run knows meets a stated one
    let (irModules, comparingTwins) = compareDeclaredLengths (settleLengthChecks irModules) builder
    // F12 (G349): a map in a value position whose consumer cannot take a
    // deferred map (a call argument, a block folded eagerly) is forced where it
    // stands, at module level as in every callable body (forceCallableBody),
    // before the write and ordering judgments read the program
    let irModules =
        irModules |> List.map (fun m ->
            let bindings =
                m.Bindings |> List.map (fun b ->
                    let v' = forceValuePositions b.Value
                    if obj.ReferenceEquals (v', b.Value) then b else { b with Value = v' })
            { m with Bindings = bindings })
    // G45: an effectful named map runs once, at its definition, in every
    // scope (before the join refusal: a join over a stored map writes nothing)
    let irModules =
        let allFuncs = irModules |> List.collect _.Functions
        irModules |> List.map (forceEffectfulModuleLets allFuncs)
    // what a callable returns is the caller's own storage (G364), before every
    // judgment below reads which names share one
    let irModules = detachReturnedStorage openEnded env.Builder irModules |> ownReboundLocals env.Builder
    refuseWritingJoinLegs irModules
    refuseForeignKernelCaptures irModules
    let swRules = System.Diagnostics.Stopwatch.StartNew()
    let irModules = refuseDeferredWritesAndUnorderedIfs builder env.Splices irModules
    if Blade.Toolchain.envFlag Blade.Knobs.phaseTiming false then
        eprintfn "[phase] lower: through the write rules: %d ms (the rules alone: %d ms)" swLower.ElapsedMilliseconds swRules.ElapsedMilliseconds

    // Every struct the program declares, for `zero` at a struct type
    // (IRMono.resolveTypedZerosModule): the struct may live in another module
    // than the zero that names it.
    let zeroStructFields =
        let m =
            irModules
            |> List.collect _.Types
            |> List.choose (fun td -> match td with IRTDStruct (n, fs) -> Some (n, fs) | _ -> None)
            |> Map.ofList
        fun (name: string) -> Map.tryFind name m
    // Every callable of the program, as the monomorphizers left it: the
    // optimizer resolves a callee defined in ANOTHER module here (a callee's
    // effect summary does not change under the per-module rewrites below).
    // the repro demand on every fold use in a `where repro` body (gap G80):
    // whole-program, so a twin lives in the module that defines its origin
    let (irModules, reproTwins) = reproFoldUsesProgram irModules env.Builder
    let programFuncs = irModules |> List.collect _.Functions
    // Every module's binding names: the modules share one C++ `main` scope, so
    // a plan that mints an emitter name checks the WHOLE program's spellings
    // (stream-group-aggregate's `__sga` guard, round 4 wave 10 lane a, A3).
    let programBindingNames = lazy (irModules |> List.collect (fun m -> m.Bindings |> List.map _.Name))
    let programNames = lazy (irModules |> List.collect (fun m -> m.Bindings |> List.map (fun b -> (b.Id, b.Name))) |> Map.ofList)
    // Every module's type declarations (the EnumIdx key backstop, R3).
    let programTypeDefs = irModules |> List.collect _.Types
    // The same snapshot with constant-scrutinee matches folded, as every module's
    // optimizer folds them first: the unseeded-seed resolution judges writes on
    // the code the emitters will see, imported callables included (gap G74).
    let foldedProgramFuncs =
        lazy (programFuncs |> List.map (fun f -> { f with Body = IRMono.foldConstMatchesExpr f.Body }))
    // Every id each module's executable code, types and side tables name
    // (Optimize.moduleReferencedIds: the SAME traversal the census walks --
    // binding values, every side-table operand executed at a binding's site,
    // function bodies and captures, declared and embedded types, provider
    // sources): compaction and private-transpose admission run per module,
    // so ANOTHER module's references must reach them as uncertified uses.
    // Computed lazily once for a multi-module program.
    let moduleRefs =
        lazy (irModules |> List.map (fun m -> (m.Name, Optimize.moduleReferencedIds m)))
    // Call elision's program-wide value-reference census (a callee in another
    // module: Optimize.CallElideProgram), over the modules as they reach the
    // optimizer.
    Optimize.CallElideProgram.install (Optimize.programValueRefs irModules)
    // ... and every module's `let f = lambda ..`, so that the never-written
    // closure of one module resolves a call of another's (gap G612).
    Blade.OptimizeTranspose.CallableLetProgram.install irModules
    let irModules =
        // TAILCALLS-OFF: monomorphization and the optimizer walk whole modules; a span-less BL7006 from them is
        // reported at the deepest declaration (IR.deepestDeclarationSpan), the likeliest to have run a walker dry.
        StackGuard.atWith (fun () -> Blade.IR.deepestDeclarationSpan irModules) (fun () ->
        irModules |> List.map (fun irModule ->
        // Rewrite raw array-typed binops into object_for combinators now
        // that pack-element operand types are concrete (post Poly+HM):
        // `A[i] + A[j]` on rank>=1 pack elements couldn't be recognized as
        // an array op at lowering time (its element type was an unresolved
        // var), so it gets the same elementwise-loop lowering top-level
        // `x + y` does.
        // Generic zeros first: each specialization's `zero` becomes its own
        // literal (so a broadcast built below carries the right scalar type).
        let irModule = IRMono.resolveTypedZerosModule zeroStructFields irModule
        // The literal body of an arity-polymorphic function's empty-pack arm is inlined at its calls (G455)...
        let irModule = IRMono.inlineLiteralArityBasesModule irModule
        // Float literals beside a generic operand a clone made Float32 /
        // Complex64 adapt now, as the checker adapts them beside a concrete one.
        let irModule = IRMono.adaptFloatLiteralsModule irModule
        // ...and a generic `(*)` fold's implicit `1` seed takes its instance's type.
        let irModule = IRMono.adaptFoldOneSeedsModule irModule
        // ...and a specialization at an integer EnumIdx that computes on its
        // values is refused (keys are represented as positions, D2).
        IRMono.refuseEnumKeyArithModule programTypeDefs irModule
        let irModule = IRMono.lowerArrayBinOpsModule irModule env.Builder programFuncs
        // Array operators recovered after arity specialization can expose a
        // literal-only scalar base inside a newly minted broadcast kernel.
        // Its concrete cell partner now supplies the literal width.
        let irModule = IRMono.adaptFloatLiteralsModule irModule
        // every unseeded fold's seed by its EFFECTIVE route (gap G74), before any
        // optimizer pass reads a seed (the repro twins of gap G80 are in place)
        let irModule = resolveUnseededSeedsModule (foldedProgramFuncs.Force()) irModule
        // an extent read of a deferred map reads its operand's shape (gap G234)
        let irModule = resolveDeferredExtentsModule irModule
        // `x |> compute` of a STORED array is its copy: respelled as the bare
        // name, so every lane and every optimizer pass below sees the
        // copy-on-bind binding `let b = x` (formalism 10.2; round K, lane k10b)
        let irModule = Blade.OptimizeAnalysis.normalizeStoredComputeCopies programFuncs irModule
        // ... and inside a function the copy goes where nobody writes either name while
        // it lives (rule `copy-elision v1`, gap G1313). Gate: BLADE_COPY_ELIDE.
        let irModule = Blade.OptimizeCopyElision.elideLocalCopies programFuncs irModule
        // Every id another module names: the transpose normal form's and the
        // read-only alias plan's never-written closure treats such a name as
        // unjudged (Blade.Optimize.aliasWriteClosure). This is also PM19's and
        // C04's COMPLETE foreign-demand evidence. A private transpose has no
        // CompoundInits entry, so that shortcut would silently erase foreign
        // binding/type/side-payload observers.
        let foreignRefs =
            if irModules.Length < 2 then Set.empty
            else moduleRefs.Force() |> List.filter (fun (n, _) -> n <> irModule.Name) |> List.map snd |> Set.unionMany
        // Source diagnostics, borrow judgments, effective seeds and specialization
        // are final. Algebra works on individual map uses before fusion.
        let irModule, added = OptimizeAlgebra.run env.Builder programFuncs foreignRefs irModule
        let programFuncs = added @ programFuncs
        // The NaN rule (decision G848): the tests go in here, once, ahead of every pass
        // that moves or drops a store. Knob: BLADE_NAN_POISON, off by default.
        let irModule =
            if Knobs.nanPoisonOn () then NanPoison.markModule env.Builder foreignRefs programNames.Value programTypeDefs irModule else irModule
        // PM19 terminal selection must run before IRLift/CSE and every
        // schedule side table (the transpose normal form's alias plan
        // included). It reads explicit seeds only, after their resolution
        // above; a removed private mask can never orphan a membership plan.
        let irModule = Optimize.fuseSelectedTerminalModule env.Builder programFuncs foreignRefs irModule
        // The semantic-equivalence optimization stage (Blade.Optimize --
        // see its charter): constant-scrutinee match folding (which also
        // resolves symbolic ranks per specialization), elementwise-chain
        // fusion and kernel-invariant hoisting (BLADE_HOIST; its callee
        // facts resolve through `programFuncs`, the whole program's
        // callables), in that order. Runs after the monomorphizers and the
        // binop rewrite (so specialized literals and late-minted
        // pack-element combinators are candidates), before
        // liftInlineFormsModule (so lifted forms inherit the optimized
        // shape), and in Lowering rather than a back end so codegen and the
        // interpreter consume one tree. Per-pass gates: BLADE_FUSION,
        // BLADE_FREEZE_IDIOM (the latter's recognition runs pre-lowering at
        // inferRecArray, where the idiom's shape is still declarative), and
        // BLADE_CSE / BLADE_POOL_REUSE for the two passes below. Because
        // both lanes consume the optimized tree, the interpreter differential
        // CANNOT see an optimizer bug (both print the same wrong answer); the
        // lane that can is `blade test opt-diff` (tests/OptDiff.fs), which
        // compares every gate OFF against every gate ON.
        // The transpose normal form (Blade.Optimize.normalizeTransposesModule,
        // P2 of docs/plans/plan-identity-transpose-compute.md): a chain of
        // transposes composes to one permutation, an identity disappears. A
        // semantic normal form every lane consumes; first among the optimizer
        // passes, so the passes below (C04's private transpose partial folds
        // included) see the base. Gate: BLADE_TRANSPOSE_ELIDE.
        // The private mirror (Blade.OptimizePrivateMirror.selectModule, rule
        // `private-mirror v1`): a certified pair space computed under a
        // declared dense layout becomes its triangle and a reconstruction.
        // FIRST, ahead of every pass and plan below, so each sees the form
        // the emitters emit; the interpreter turns it back at its own entry
        // (denseForInterpreter). Gate: BLADE_PRIVATE_MIRROR.
        let irModule = Blade.OptimizePrivateMirror.selectModule programFuncs irModule
        let irModule = Optimize.normalizeTransposesModule env.Builder programFuncs foreignRefs (irModules.Length < 2) irModule
        // (a single-module program: compute elision's top-level mode reads the
        // print selection's names, which name the program's own bindings)
        // A function that folds its argument, called on a map: the fold runs over the map's terms (`mean(x * y)`).
        // Ahead of fusion and call elision, which then see the written-out fold. Gate: BLADE_CALL_ELIDE.
        let irModule = Blade.OptimizeCallElision.inlineFoldCallees env.Builder programFuncs irModule
        let nanIdFloor = env.Builder.CurrentId ()
        let irModule = Optimize.optimizeModuleWithForeignCensus env.Builder programFuncs (irModules.Length < 2) foreignRefs irModule
        // ... and behind the passes that fuse maps, the NaN tests a later one covers go. Gate: BLADE_NAN_PROVE.
        let irModule =
            if Knobs.nanPoisonOn () then NanPoison.dropRedundant env.Builder foreignRefs programNames.Value nanIdFloor programTypeDefs irModule else irModule
        // Lift inline forms (mask/sort/intersect/union/group_by/group_keys
        // appearing in non-let-RHS positions) into auto-let bindings so
        // codegen sees the canonical "let-bound" pattern uniformly.
        // The rebinding refusals read a call through a function-valued
        // parameter through what the program passes for it: the write
        // analysis's callback table over this module (the one
        // `Optimize.scheduleMayWriteWithCallbacksIn` joins), so only a truly
        // unreadable callee counts as a rebinding. Built on first use: only a
        // program with a rebound array name ever asks.
        let liftCallbacks = lazy ((OptimizeAnalysis.scheduleFactsWith true programFuncs irModule).Callbacks)
        let irModule = IRLift.liftInlineFormsModuleWith (fun id -> liftCallbacks.Force () id) foreignRefs programFuncs irModule env.Builder
        // S2/S4, SECOND APPLICATION -- and it has to be here, not only at
        // `lowerTypedExpr` time. `lowerArrayBinOpsModule` SYNTHESIZES fresh
        // `IRApplyCombinator` nodes (an array-vs-array binop becomes
        // `method_for(zip ..) <@> kernel`), and it runs long after
        // `forceCallableBody` walked each callable's body. A synthesized
        // combinator landing in a FUNCTION-BODY let RHS therefore arrives at
        // codegen unforced, which is the shape genFuncBodyScoped refuses
        // outright (BL9001, "'__vN' as a name with no declaration behind it").
        // Measured on `examples/lswosa.blade`: `mod2`/`cos_sum`/`sin_sum` are
        // each a sum of two rank-1 per-frequency folds, six such lets in one
        // body.
        //
        // FUNCTIONS ONLY. At module level the deferred protocol is real --
        // `genBinding`/`genComputeBinding` materialize a bare combinator under
        // the binding's own name -- so `Bindings` is deliberately untouched.
        // Both passes are idempotent (an already-`IRCompute`-wrapped node
        // matches neither), so re-running over bodies that were forced at
        // lowering changes nothing.
        let irModule =
            { irModule with
                Functions =
                    irModule.Functions
                    |> List.map (fun f -> { f with Body = forceCallableBody (fun _ -> false) f.Body }) }
        // Scratch reuse across barriers (Blade.Optimize.planPoolReuse): runs
        // HERE, after the second S2/S4 application, because its candidates
        // are the forced (`IRCompute`-wrapped) body-local applies and the
        // bare ones left behind are exactly the deferred join operands it
        // must see through. Records into OptimizePlans.PoolReuseTable for codegen.
        // Let-level CSE over repeatable values first (fewer lets, fewer
        // pools), then the scratch-reuse plan over what remains. Gates:
        // BLADE_CSE, BLADE_POOL_REUSE (Optimize.cseEnabled/poolReuseEnabled).
        let irModule = Optimize.cseModule irModule
        // The fields of a stacked recursion row (OptimizeRowDest, gap G1262): the
        // stack a step ends in is taken apart, each field stored in its place.
        // An IR rewrite, every lane. Gate: BLADE_ROW_DEST.
        let irModule = OptimizeRowDest.storeStackedRowsModule env.Builder irModule
        // Divisions whose dividend is never negative (OptimizeRanges.markSignFreeModule):
        // behind CSE, which merges expressions, and ahead of the plans below, which
        // copy them. A mark on the node; both compiled lanes read it, the
        // interpreter needs none. Gate: BLADE_SIGN_FREE_DIVISION.
        let irModule = OptimizeRanges.markSignFreeModule programFuncs foreignRefs irModule
        Optimize.planPoolReuse (Optimize.scheduleMayRetainIn programFuncs irModule) irModule
        // Hot-row fold scheduling (Blade.Optimize.planHotRowFolds): a side
        // table like the scratch-reuse plan, read by both emitters; the
        // interpreter runs the tree as written. Gate: BLADE_HOT_ROW.
        Optimize.planHotRowFolds env.Builder programFuncs irModule
        // Membership hoisting (Blade.Optimize.planMembershipHoist, round 3
        // B-T1): a `contains(B, x)` probed once per cell of a host binding
        // (mask predicate, map or fold kernel) reads ONE search structure
        // built over the stored set B right before the host; side table,
        // both emitters; the interpreter runs the as-written scan. Gate:
        // BLADE_MEMBER_HOIST. It runs BEFORE compaction fusion, whose
        // membership-probe certificate (T4c, Part B) reads its plans.
        Optimize.planMembershipHoist programFuncs irModule
        // Compaction fusion (Blade.Optimize.planCompactionFusion): the
        // mask -> compound -> fold chain's side table, read by both emitters;
        // the interpreter runs the tree as written. Gate:
        // BLADE_COMPACTION_FUSION.
        Optimize.planCompactionFusion programFuncs foreignRefs irModule
        // Hash equijoin (Blade.Optimize.planEquiJoin, round 3 W3-2, item
        // T2): an inline rank-2 equijoin compound becomes a stable CSR build
        // over the right keys plus a left-major / right-minor probe in the
        // C++ lane; side table, the interpreter runs the as-written tree.
        // Gate: BLADE_HASH_JOIN.
        Optimize.planEquiJoin programFuncs foreignRefs irModule
        // Join to aggregate (Blade.OptimizeJoinAgg.planJoinAggregate, round
        // 4 wave 4 D2): an unprinted equijoin read only by strict folds and
        // extents is never stored -- each fold walks the probe at its own
        // site. Side table, the C++ emitter. Gate: BLADE_JOIN_AGG.
        OptimizeJoinAgg.planJoinAggregate programFuncs foreignRefs irModule
        // Streamed key grouping to aggregate (Blade.OptimizeStreamGroup, round
        // 4 wave 4 H2 / ST08): an unprinted group_by over a streamed variable
        // read only by per-group strict folds keeps one state per group per
        // fold in the windowed pass, no pool. Gate: BLADE_STREAM_GROUP_AGG.
        OptimizeStreamGroup.planStreamGroupAggregate programFuncs (programBindingNames.Force()) foreignRefs irModule
        // The sort form (Blade.OptimizeSort.planSortForms, round 4 wave 4
        // D1): a range operand sorted as its iota in place, a total pure
        // key cached once per element; side table, the C++ emitter reads
        // it, the interpreter runs the as-written sort. Gate: BLADE_SORT_FORM.
        OptimizeSort.planSortForms programFuncs irModule
        // The sort terminal (Blade.OptimizeSort.planSortTerminal, round 4
        // wave 5 D5 / G127): a sort read only by one strict fold feeds the fold
        // in sorted order under the spool grant; s never stored. Gate:
        // BLADE_SORT_TERMINAL.
        OptimizeSort.planSortTerminal programFuncs (foreignRefs) (irModules.Length < 2) irModule
        // Compact row classes (Blade.Optimize.planCompactRowClasses): a
        // compact rank-2 producer's orbit-fold class partials computed behind
        // each packed row; side table, both emitters. Gate:
        // BLADE_COMPACT_ROW_CLASSES.
        Optimize.planCompactRowClasses programFuncs irModule
        // The row-owned pull scatter's five-party audit (Blade.Optimize.
        // planOrbitPull, round 3 D-P3): facts only, read by the C++ emitter's
        // rank-3 scatter dispatch; no IR change. Knob: BLADE_ORBIT_PULL (the
        // emitter's).
        Optimize.planOrbitPull programFuncs irModule
        // The row orbit action's five-party audit (Blade.Optimize.
        // planOrbitActions, round 3 D-P2 / gap G73): facts only, read by both
        // emitters' action admission (OrbitFold.orbitActionAdmissible); no IR
        // change. Knob: BLADE_ORBIT_ACTIONS (the emitters').
        Optimize.planOrbitActions programFuncs irModule
        // Aggregate-only grouping (Blade.Optimize.planGroupAggregate, round 3
        // W3-1 / gap G71): a function-body `group_keys` consumed only by
        // per-group aggregate peels advances every peel's chain in ONE pass
        // over the rows in source order (no perm, no gather); side table,
        // both emitters; the interpreter runs the as-written CSR. Gate:
        // BLADE_GROUP_AGG.
        Optimize.planGroupAggregate programFuncs irModule
        // The read-only alias plan (Blade.Optimize.planAliasElision): an
        // assignable top-level `let X = Y` whose two names are never written
        // shares Y's storage instead of copying it (the symmetric transpose
        // alias, the identity transpose chain). A side table, both emitters;
        // the interpreter keeps its copy. Last, over the final tree. Gate:
        // BLADE_TRANSPOSE_ELIDE.
        Optimize.planAliasElision programFuncs (foreignRefs) irModule
        // The LU column-major companion (Blade.Optimize.planLuCompanion, gap
        // G109): a never-written top-level factor keeps ?getrf's column-major
        // scratch for its top-level solves (the routed arm only). Side table,
        // C++ emitter. Gate: BLADE_LU_COMPANION.
        Optimize.planLuCompanion programFuncs (foreignRefs) irModule
        // The structural group view (Blade.Optimize.planStructuralGroupView,
        // PM57): a top-level group_by over contiguous segments whose source,
        // grouped array and derived values are never written reads its rows
        // in the source's storage (and its ungroup shares it). Verdicts only;
        // the C++ emitter records the decision. Gate: BLADE_GROUP_VIEW.
        Optimize.planStructuralGroupView programFuncs (foreignRefs) irModule
        // The group row map share (Blade.Optimize.planGroupRowMap, G90): a
        // top-level `ungroup` of a per-group map over a structural grouping
        // shares the map's pool (its rows are already in axis order). Verdicts
        // only; the C++ emitter records the decision. Gate: BLADE_GROUP_ROWMAP.
        Optimize.planGroupRowMap programFuncs (foreignRefs) irModule
        // The stream group fold (Blade.Optimize.planStreamGroupFold, lane G
        // item G4 / G133): a group_by over a streamed variable whose one
        // reader is the next binding's fold peel streams each run into one
        // window and folds it there; no pool. Gate: BLADE_STREAM_GROUP_FOLD.
        Optimize.planStreamGroupFold programFuncs (foreignRefs) (irModules.Length < 2) irModule
        // The keyed-cell projection (Blade.Optimize.planKeyedCellProjection,
        // lane G item G6 / PM44): a `.read` used only by literal keyed reads
        // keeps its whole validating sweep but no array. Gate:
        // BLADE_KEYED_PROJECTION.
        Optimize.planKeyedCellProjection (foreignRefs) (irModules.Length < 2) irModule
        // The stream mask replay (Blade.Optimize.planStreamMaskReplay, lane D
        // item D1 / G142): a mask over a streamed variable read only by its
        // compound is never stored -- its sweep counts, the gather replays the
        // predicate. Reads CompactionTable. Gate: BLADE_STREAM_MASK_REPLAY.
        Optimize.planStreamMaskReplay programFuncs (foreignRefs) (irModules.Length < 2) irModule
        // The checker's stored-alias identity verdicts (plan 2.1 second step,
        // rule `alias-identity v1`), each applied one cross-checked against
        // the plan above. Records only; no IR change.
        Optimize.recordAliasIdentity programFuncs (foreignRefs) irModule
        // The streamed provider sink (Blade.Optimize.planProviderSinkStream,
        // round 4 wave 3, D1 / gap G91): a top-level map whose only consumer
        // is one Zarr write is produced and written in bounded blocks at the
        // write, never stored. After every plan whose claims it reads, before
        // the sibling maps (which read its claim). Verdicts only; the C++
        // emitter records the applied decision. Gate: BLADE_SINK_STREAM.
        Optimize.planProviderSinkStream programFuncs foreignRefs (irModules.Length < 2) irModule
        // The assembly destination fill (Blade.Optimize.planAssemblyDest, round 4
        // wave 4, F2 / PM26): a private cellwise map whose only observer is a
        // transpose / stack / join is never stored; the assembly computes each
        // cell into its destination. After the sink stream (whose claims it
        // reads), before the sibling maps (which read its claim). Verdicts only;
        // the C++ emitter records the applied decision. Gate: BLADE_ASSEMBLY_DEST.
        Optimize.planAssemblyDest programFuncs foreignRefs (irModules.Length < 2) irModule
        // The row destination (OptimizeRowDest.planRowDest, gap G520): a
        // recursion step that is no cell expression writes its final map
        // straight into the trajectory's row. Verdicts only; the C++ time
        // loop's emitter takes the plan. Gate: BLADE_ROW_DEST.
        OptimizeRowDest.planRowDest programFuncs foreignRefs irModule
        // The integers a kernel may name in a wrap or a bound (OptimizeWrapSplit):
        // read by both emitters' split of the innermost loop.
        OptimizeWrapSplit.noteIntConstants programFuncs irModule
        // Sibling maps (Blade.Optimize.planSiblingMaps, round 4 wave 2, PM04):
        // two to eight stored maps of one spine over one input index space share
        // ONE traversal, fused at the last sibling; side table, both emitters;
        // the interpreter runs the maps as written. LAST of the plans: it reads
        // every other plan's claims and the scratch-reuse decisions, and the
        // early pool-release schedule below reads its protected ids. Gate:
        // BLADE_SIBLING_MAPS.
        Optimize.planSiblingMaps programFuncs foreignRefs (irModules.Length < 2) irModule
        // Blocked sweeps (Blade.OptimizeBlockedSweep): the stored maps a
        // reduction join folds are computed inside its loop, a block at a
        // time. After the sibling maps, whose members it leaves alone. Side
        // table, the C++ emitter. Gate: BLADE_BLOCKED_SWEEP.
        OptimizeBlockedSweep.planBlockedSweeps programFuncs foreignRefs (irModules.Length < 2) irModule
        irModule))
    // A05 consumes every module's final executable/type/side payload and ALL
    // established owners. No planner runs after these typed resource barriers.
    let irModules = EarlyPoolRelease.scheduleModules builder irModules
    // G239: a function body forces a deferred module map at each read
    // position (splitDeferredBodyReadsModule): after every planner and the
    // release schedule (its lets are scalar and own no pool), before
    // dead-polymorph elimination and qualification.
    // (first, an uncomputed array that is a whole `if` or `match` arm: G1058)
    let irModules = computeDeferredArms builder irModules
    let irModules =
        irModules |> List.map (splitDeferredBodyReadsModule builder irModules)
    let irModules =
        irModules |> List.map (fun m -> { m with Functions = m.Functions |> List.map returnBareCalls })

    // DEAD-POLYMORPH ELIMINATION, last and whole-program: a lambda lifted out
    // of a never-instantiated generic keeps that generic's type vars in its
    // body, and (with concrete params) is not an hmFunc, so no monomorphizer
    // drops it. Unreachable from any binding, it can only ever be a BL6001.
    // Must run after EVERY specializing pass -- each can make a function
    // concrete or mint new references -- and before validateIR.
    // The declaration-span table TRAVELS WITH THE PROGRAM (gap G76): carried
    // in the record (IRProgram.DeclSpans), so every `{ p with .. }` copy --
    // qualifyModuleNames' multi-module arm among them (the second Codex look
    // of W4-3, NEW 3: an object-keyed attachment made before it was lost for
    // every multi-module program) -- keeps it; a consumer in another flow
    // (the interpreter differential) installs it.
    let program = IRValidate.eliminateDeadPolymorphs { Modules = irModules; DeclSpans = Map.empty }
    // Module namespacing, after every pass that could mint or specialize a
    // member (see qualifyModuleNames).
    let program = program |> qualifyModuleNames
    OptimizePrivateMemo.planProgram program.Modules
    // a repro twin is located at its origin's declaration (gap G80)
    copyTwinDeclSpans program (comparingTwins @ reproTwins)
    // a kernel-invariant hoist's minted callables are located as the per-cell
    // evaluation was (gap G151)
    copyHoistDeclSpans program (Optimize.HoistDeclTable.all ())
    // a routine an elaborator made is located at the declaration that uses it (gap G1206)
    placeRoutines madeAt program
    { program with DeclSpans = (IR.declSpansCell ()).Value }

// Typecheck warning surfacing (shared by every CLI lane)

/// Every typecheck warning channel, drained and assembled as coded, spanned
/// Diagnostics. Three producers feed it: `TypeEnv.WarningLog` (the checker's
/// own `emitWarning`s: BL4001/BL4003/BL4004/BL4010/BL9001, which survive the
/// checker's ERROR path); `ML.Equiv.CertSuggestions` (stage-6a certificate
/// suggestions, BL4011, filled by the ML elaborator); and
/// `ML.Galilean.GalCertSuggestions`, the galilean twin (BL4014), drained
/// AFTER the equiv channel so a file earning both reads equiv-then-galilean,
/// each channel in its own insertion order.
///
/// `skipPins` drops the BL4010 PIN SUGGESTIONS for `--strict-pins`, which has
/// already re-reported exactly those as errors (every other BL4010 -- the
/// constrained-domain advisories -- stays). BL4011 and BL4014 are deliberately
/// NOT dropped: strict-pins owns the STORAGE decision, and a certificate
/// owns no storage decision at all, so neither has a promoted-to-error twin
/// a filter here would be de-duplicating.
let typeCheckWarningDiagnostics (skipPins: bool) : Blade.Diagnostics.Diagnostic list =
    // Only the BL4010s `--strict-pins` actually promoted: a pin suggestion is
    // written to BOTH channels with one message and one span, so that pair is
    // the identity. BL4010 is also the code of the constrained-domain
    // advisories (a `range<Domain>` enumerated as a key table, or proved
    // empty), which are not pin suggestions, have no promoted-to-error twin,
    // and so must survive the filter.
    let promoted =
        if skipPins then Set.ofList (Blade.TypeCheckIde.PinSuggestions.get ()) else Set.empty
    let own =
        Blade.TypeEnv.WarningLog.get ()
        |> List.filter (fun d -> not (d.Code = "BL4010" && promoted.Contains (d.Message, d.Span)))
    let certs =
        Blade.ML.Equiv.CertSuggestions.get ()
        |> List.map (fun (msg, span) ->
            Blade.Diagnostics.mkWarning "BL4011" Blade.Diagnostics.PhConstraints span msg)
    let galCerts =
        Blade.ML.Galilean.GalCertSuggestions.get ()
        |> List.map (fun (msg, span) ->
            Blade.Diagnostics.mkWarning "BL4014" Blade.Diagnostics.PhConstraints span msg)
    (own @ certs @ galCerts) |> List.distinct

/// The surfacing helper: one format, one stream for every CLI lane. Warnings
/// render exactly like errors (`warning[BL4010]: ...` + snippet) and go to
/// STDERR everywhere: warnings are diagnostics, and diagnostics belong on
/// stderr so `blade check` / `blade emit` stdout stays pipeable.
let printTypeCheckWarnings (useColor: bool) (sm: Blade.Diagnostics.SourceMap option)
                           (skipPins: bool) : unit =
    match typeCheckWarningDiagnostics skipPins with
    | [] -> ()
    | ds -> eprintfn "%s" (Blade.Diagnostics.Render.renderAll useColor sm ds)

// TAILCALLS-OFF: StackGuard's BL7006 can rise from the PARSE and the TYPE CHECK, which report by Result,
// so nothing on these entry points' path catches it: each entry turns it into its own coded error, once.
// Every other exception keeps the path it had.
// It is a compile unit (StackGuard.compileUnit): a BL7006 swallowed inside it by a catch-all is answered too.
let private frontGuarded (f: unit -> 'r) (onTooDeep: Blade.Diagnostics.Diagnostic -> 'r) : 'r =
    StackGuard.compileUnit f onTooDeep

// Convenience functions for testing

/// Lower a whole program: every write of it is in sight.
let lowerTypedProgram (program: TypedProgram) (rawProgram: Program option) (builder: IRBuilder) : IRProgram =
    lowerTypedProgramWith false program rawProgram builder

/// Lower a REPL or notebook session's program so far: a later cell may write what an earlier one bound.
let lowerSessionProgram (program: TypedProgram) (rawProgram: Program option) (builder: IRBuilder) : IRProgram =
    lowerTypedProgramWith true program rawProgram builder

/// Main pipeline: Parse -> TypeCheck -> Lower
let lower (source: string) : Result<IRProgram, string> =
    frontGuarded (fun () ->
        match Blade.Parser.parseProgram source with
        | Ok program ->
            match Blade.TypeCheck.typeCheck program with
            | Ok (typedProgram, builder, _) ->
                // Warnings go to stderr so the pipeline output (the IR program)
                // stays clean; no SourceMap/TTY here, so rendering degrades to
                // headers + `--> file:line:col` locations.
                printTypeCheckWarnings false None false
                // Lowering can THROW on a failed compile-time provider load; keep
                // this convenience entry point from surfacing an unhandled exception.
                (try Ok (lowerTypedProgram typedProgram (Some program) builder)
                 with Blade.Diagnostics.BladeDiagnosticException d -> Error d.Message | ex -> Error ex.Message)
            | Error errors ->
                let msgs = errors |> List.map Blade.TypeEnv.formatCompileError
                Error (String.concat "\n" msgs)
        | Error e -> Error $"Parse error at {e.Line}:{e.Col}: {e.Message}")
        (fun d -> Error (Blade.Diagnostics.Render.renderShort d))

/// Everything `lowerDiag` does AFTER the parse. Shared by the single-file,
/// multi-file and already-parsed entry points so they cannot drift.
/// Env-gated phase timing (`BLADE_PHASE_TIMING=1`): one `[phase] <name>: <ms>`
/// line per pipeline phase on stderr. See docs/plan-compile-speed.md Stage 0.
let phaseTimingEnabled () = Blade.Toolchain.envFlag Blade.Knobs.phaseTiming false

let phaseMark (sw: System.Diagnostics.Stopwatch) (name: string) : unit =
    if phaseTimingEnabled () then
        eprintfn "[phase] %s: %d ms" name sw.ElapsedMilliseconds
    sw.Restart()

/// THE LOWERING FUNNEL (K17): the diagnostic a driver reports for an exception out of `lowerTypedProgram`
/// (this file's compile driver, `blade check`, the REPL, the IDE's full tier), or out of the `component_` a
/// session drives (ReplSession, the compiled lane). The one carrier keeps its own
/// diagnostic: a refusal keeps its code, an internal failure is BL9001, an environment failure BL2011, a
/// stack-guard trip BL7006. An exception from OUTSIDE the compiler -- a file or directory that cannot be read,
/// a native library that will not load, a provider's resolution error, a store's malformed JSON -- keeps the
/// funnel's own code and its message (`code`: BL6001 at the CLI, BL6002 in the REPL and the IDE), as before.
/// Any other exception is a defect of the compiler (a missing key, an incomplete match, a null): BL9001 naming
/// the phase and the exception's type, never a user error.
let funnelDiagnosticIn (component_: string) (code: string) (ex: exn) : Blade.Diagnostics.Diagnostic =
    let asFunnel () = Blade.Diagnostics.mkError code Blade.Diagnostics.PhIRValidate Blade.Ast.noSpan ex.Message
    match ex with
    | Blade.Diagnostics.BladeDiagnosticException d -> d
    | :? System.IO.IOException | :? System.UnauthorizedAccessException | :? System.DllNotFoundException
    | :? System.BadImageFormatException | :? System.Text.Json.JsonException
    | :? Blade.Types.ProviderResolutionError -> asFunnel ()
    // Listed apart: a corrupt compressed chunk or archive raises it from the .NET decompressors, and it derives
    // from SystemException, not IOException.
    | :? System.IO.InvalidDataException -> asFunnel ()
    | :? System.TypeInitializationException as tix when (tix.InnerException :? System.DllNotFoundException) -> asFunnel ()
    | _ ->
        Blade.Diagnostics.Codes.internalFailure
            { Component = component_
              Message = (if System.String.IsNullOrWhiteSpace ex.Message then (match ex.GetType().FullName with null -> ex.GetType().Name | n -> n) else ex.Message)
              Subject = Some ("exception", (match ex.GetType().FullName with null -> ex.GetType().Name | n -> n))
              Span = Blade.Ast.noSpan }

/// The funnel of lowering itself.
let funnelDiagnostic (code: string) (ex: exn) : Blade.Diagnostics.Diagnostic = funnelDiagnosticIn "lowering" code ex

let private lowerCheckedProgram (program: Program)
    : Result<IRProgram * string list, Blade.Diagnostics.Diagnostic list> =
    let sw = System.Diagnostics.Stopwatch.StartNew()
    match frontGuarded (fun () -> Ok (Blade.TypeCheck.typeCheck program)) Error with
    | Error d -> Error [ d ]
    | Ok tc ->
    phaseMark sw "typecheck"
    match tc with
    | Error errors ->
        Error (errors |> List.map Blade.TypeEnv.diagnosticOfCompileError)
    | Ok (typedProgram, builder, warnings) ->
        // Lowering can THROW when a compile-time provider load fails
        // (e.g. `netcdf.load("missing.nc")` raises from tryInvokeProvider).
        // Convert it to a coded diagnostic so the compile driver reports it
        // cleanly instead of crashing.
        try
            let r = Ok (lowerTypedProgram typedProgram (Some program) builder, warnings)
            phaseMark sw "lower"
            r
        // A phase that refuses by exception with its OWN coded diagnostic
        // (IRMono's base-case-free recursion refusal) keeps its code; a
        // compile-time provider load that failed outside the compiler is
        // BL6001's "a lowering stage reported a failure" (BL6002 is the
        // positional refusal); a defect is BL9001 (funnelDiagnostic).
        with ex -> Error [ funnelDiagnostic "BL6001" ex ]

/// Structured-diagnostics entry: like `lower`, but errors stay as coded,
/// spanned Diagnostics, warnings come back structured, and the retained
/// source text returns as a SourceMap for snippet rendering. `fileName`
/// (when known) is stamped into spans and keys the SourceMap.
let private lowerDiagUnguarded (fileName: string option) (source: string)
    : Result<IRProgram * string list, Blade.Diagnostics.Diagnostic list> * Blade.Diagnostics.SourceMap =
    Blade.PerfCounters.refresh ()
    let key = defaultArg fileName "<input>"
    let sm = Blade.Diagnostics.SourceMap.ofSources [ (key, source) ]
    let sw = System.Diagnostics.Stopwatch.StartNew()
    let parsed = frontGuarded (fun () -> Ok (Blade.Parser.parseProgramWithFile fileName source)) Error
    phaseMark sw "parse"
    let result =
        match parsed with
        | Error d -> Error [ d ]
        | Ok (Error e) -> Error [ Blade.Parser.diagnosticOfParseError fileName e ]
        | Ok (Ok program) -> lowerCheckedProgram program
    result, sm

/// Multi-FILE twin of `lowerDiag`. `sources` is (path, source) in dependency
/// order with the ENTRY LAST -- what `ModuleResolve.resolveEntry` returns --
/// and every span keeps its own file, so the SourceMap (keyed on the same
/// paths) renders snippets for members as readily as for the entry.
///
/// Parsing goes through `ModuleResolve.parseResolved` rather than
/// `Parser.parseMultiSource` because the latter renames a header-less module
/// after its FILE NAME, which is right for the corpus harness and wrong for an
/// absolute path; see the note there.
let private lowerDiagMultiUnguarded (sources: (string * string) list)
    : Result<IRProgram * string list, Blade.Diagnostics.Diagnostic list> * Blade.Diagnostics.SourceMap =
    Blade.PerfCounters.refresh ()
    let sm = Blade.Diagnostics.SourceMap.ofSources sources
    let sw = System.Diagnostics.Stopwatch.StartNew()
    let parsed = frontGuarded (fun () -> Blade.ModuleResolve.parseResolved sources) Error
    phaseMark sw "parse(multi)"
    let result =
        match parsed with
        | Error d -> Error [ d ]
        | Ok program -> lowerCheckedProgram program
    result, sm

/// The CLI's front door: resolve `filePath`'s imports to files, then lower the
/// whole set.
///
/// The entry file is parsed HERE, once, and the AST is handed to the resolver
/// (which needs only its header and imports) and then to the checker. Both
/// used to parse it independently, so every compile paid for the entry file
/// twice.
///
/// A file whose imports all resolve to builtin pseudo-modules (or that has no
/// imports at all) is checked from that one parse with the SourceMap keyed on
/// `filePath` -- same key, same spans, same everything as before the module
/// layer existed.
let private lowerFileDiagUnguarded (filePath: string) (source: string)
    : Result<IRProgram * string list, Blade.Diagnostics.Diagnostic list> * Blade.Diagnostics.SourceMap =
    Blade.PerfCounters.refresh ()
    let selfSm () = Blade.Diagnostics.SourceMap.ofSources [ (filePath, source) ]
    let sw = System.Diagnostics.Stopwatch.StartNew()
    match frontGuarded (fun () -> Ok (Blade.Parser.parseProgramWithFile (Some filePath) source)) Error with
    | Error d -> Error [ d ], selfSm ()
    | Ok parsedEntry ->
    phaseMark sw "parse"
    match parsedEntry with
    | Error e ->
        // A file that does not parse has no imports to resolve: resolution
        // swallowed this error and the single-file path reported it.
        Error [ Blade.Parser.diagnosticOfParseError (Some filePath) e ], selfSm ()
    | Ok program ->
        let r =
            match program.Modules with
            | [ m ] -> Blade.ModuleResolve.resolveParsedEntry filePath source m
            | _ -> Blade.ModuleResolve.resolveEntry filePath source
        match r.Errors, r.Files with
        | [], [ _single ] -> lowerCheckedProgram program, selfSm ()
        | [], files ->
            let sm = Blade.Diagnostics.SourceMap.ofSources (Blade.ModuleResolve.sourcesOf files)
            sw.Restart()
            let parsedAll = frontGuarded (fun () -> Blade.ModuleResolve.parseResolvedFiles files) Error
            phaseMark sw "parse(members)"
            let result =
                match parsedAll with
                | Error d -> Error [ d ]
                | Ok whole -> lowerCheckedProgram whole
            result, sm
        | ds, _ -> Error ds, Blade.ModuleResolve.sourceMapOf r

/// The three structured entries above, each ONE COMPILE UNIT (TAILCALLS-OFF, StackGuard.compileUnit): a BL7006
/// raised out of the front end, or raised inside it and swallowed by a catch-all, is this entry's coded error.
let lowerDiag (fileName: string option) (source: string)
    : Result<IRProgram * string list, Blade.Diagnostics.Diagnostic list> * Blade.Diagnostics.SourceMap =
    StackGuard.compileUnit (fun () -> lowerDiagUnguarded fileName source)
        (fun d -> Error [ d ], Blade.Diagnostics.SourceMap.ofSources [ (defaultArg fileName "<input>", source) ])

let lowerDiagMulti (sources: (string * string) list)
    : Result<IRProgram * string list, Blade.Diagnostics.Diagnostic list> * Blade.Diagnostics.SourceMap =
    StackGuard.compileUnit (fun () -> lowerDiagMultiUnguarded sources)
        (fun d -> Error [ d ], Blade.Diagnostics.SourceMap.ofSources sources)

let lowerFileDiag (filePath: string) (source: string)
    : Result<IRProgram * string list, Blade.Diagnostics.Diagnostic list> * Blade.Diagnostics.SourceMap =
    StackGuard.compileUnit (fun () -> lowerFileDiagUnguarded filePath source)
        (fun d -> Error [ d ], Blade.Diagnostics.SourceMap.ofSources [ (filePath, source) ])
/// Harness twin of `lower`: the same parse -> typecheck -> lower pipeline and
/// the same `Result`, but the typecheck warnings come back as coded
/// `Diagnostic`s instead of being rendered to stderr.
///
/// It exists because `lower`'s unconditional `printTypeCheckWarnings` is a
/// LEAK when the caller is the test suite: ~4k corpus files per run sprayed
/// their warnings into the console with no SourceMap and no file name (so each
/// one rendered as a bare `--> line:col`), interleaved with the parallel
/// progress lines of whichever tests happened to be running. Handing the
/// warnings back lets the runner hold each test's warnings against that test's
/// own `// WARN:` pins.
///
/// Two deliberate differences from `lower`:
///
///   * The drain happens on the typecheck-ERROR arm too, where `lower` prints
///     nothing. The warning channels survive the checker's error path — that
///     is exactly what `Cli.compileFile` relies on at its `Error ds` arm — so a
///     program that earned warnings before being refused really did earn them,
///     and the pin discipline can hold a reject-probe to them like any other
///     test.
///   * Nothing is printed, ever. Whether a warning is expected is a question
///     only the caller can answer.
///
/// On the Ok arm the drain happens BEFORE `lowerTypedProgram`, exactly where
/// `lower` prints, so the captured set is the set `lower` would have printed.
/// On a PARSE error nothing is drained: the checker never ran, so it never
/// reset the (AsyncLocal, reset-per-`typeCheck`) channels, and draining them
/// would hand this file the PREVIOUS file's warnings.
let lowerCaptured (source: string) : Result<IRProgram, string> * Blade.Diagnostics.Diagnostic list =
    // Resolve FILE-BACKED imports (stdlib `units.SI`, `plot`, ...) exactly
    // like the path-bearing entry points do, so the corpus lane exercises the
    // same program the run/serve lanes compile. The synthetic entry path
    // anchors the stdlib probe at the working directory (the corpus runs from
    // the repo root, where <cwd>/stdlib exists); pseudo-modules (ml, display,
    // ...) are exempt inside the resolver, and a source with no file imports
    // resolves to just itself -- the historical single-source pipeline.
    // Before this, `import units.SI` in a corpus test was a silent no-op and
    // every unit name it was supposed to bring in degraded to a bare float.
    let entryPath =
        System.IO.Path.Combine(System.IO.Directory.GetCurrentDirectory(), "__corpus_entry__.blade")
    frontGuarded (fun () ->
        let r = Blade.ModuleResolve.resolveEntry entryPath source
        match r.Errors with
        | (d: Blade.Diagnostics.Diagnostic) :: _ ->
            Error $"{d.Code}: {d.Message}", []
        | [] ->
        match Blade.ModuleResolve.parseResolvedFiles r.Files with
        | Ok program ->
            match Blade.TypeCheck.typeCheck program with
            | Ok (typedProgram, builder, _) ->
                let warnings = typeCheckWarningDiagnostics false
                let result =
                    // Lowering can THROW on a failed compile-time provider load; keep
                    // this convenience entry point from surfacing an unhandled exception.
                    try Ok (lowerTypedProgram typedProgram (Some program) builder)
                    with Blade.Diagnostics.BladeDiagnosticException d -> Error d.Message | ex -> Error ex.Message
                result, warnings
            | Error errors ->
                let warnings = typeCheckWarningDiagnostics false
                let msgs = errors |> List.map Blade.TypeEnv.formatCompileError
                Error (String.concat "\n" msgs), warnings
        | Error d ->
            Error $"Parse error: {d.Message}", [])
        (fun d -> Error $"{d.Code}: {d.Message}", [])

/// Parse a list of sources as one program; an import none of them answers is
/// refused here, by its code (ModuleResolve.unansweredImports).
let private parseListedSources (sources: (string * string) list) : Result<Program, string> =
    match Blade.Parser.parseMultiSource sources with
    | Error e -> Error $"Parse error at {e.Line}:{e.Col}: {e.Message}"
    | Ok program ->
        match Blade.ModuleResolve.unansweredImports program with
        | [] -> Ok program
        | missing -> Error (missing |> List.map (fun d -> $"{d.Code}: {d.Message}") |> String.concat "\n")

/// Lower multiple source files into a single IR program with cross-module imports
let private lowerMultiSourceUnguarded (sources: (string * string) list) : Result<IRProgram, string> =
    match parseListedSources sources with
    | Ok program ->
        match Blade.TypeCheck.typeCheck program with
        | Ok (typedProgram, builder, _) ->
            printTypeCheckWarnings false None false
            // Lowering can THROW on a failed compile-time provider load.
            (try Ok (lowerTypedProgram typedProgram (Some program) builder)
             with Blade.Diagnostics.BladeDiagnosticException d -> Error d.Message | ex -> Error ex.Message)
        | Error errors ->
            let msgs = errors |> List.map Blade.TypeEnv.formatCompileError
            Error (String.concat "\n" msgs)
    | Error msg -> Error msg

/// `lowerMultiSourceUnguarded` as one compile unit (TAILCALLS-OFF, StackGuard.compileUnit).
let lowerMultiSource (sources: (string * string) list) : Result<IRProgram, string> =
    StackGuard.compileUnit (fun () -> lowerMultiSourceUnguarded sources) (fun d -> Error $"{d.Code}: {d.Message}")

/// The multi-source twin of `lowerCaptured`, on exactly the same terms: same
/// pipeline as `lowerMultiSource`, warnings returned rather than printed,
/// drained on the typecheck-error arm as well as the Ok arm, and NOT drained
/// after a parse error (where the checker never ran to reset the channels).
let lowerMultiSourceCaptured (sources: (string * string) list)
    : Result<IRProgram, string> * Blade.Diagnostics.Diagnostic list =
    frontGuarded (fun () ->
        match parseListedSources sources with
        | Ok program ->
            match Blade.TypeCheck.typeCheck program with
            | Ok (typedProgram, builder, _) ->
                let warnings = typeCheckWarningDiagnostics false
                let result =
                    try Ok (lowerTypedProgram typedProgram (Some program) builder)
                    with Blade.Diagnostics.BladeDiagnosticException d -> Error d.Message | ex -> Error ex.Message
                result, warnings
            | Error errors ->
                let warnings = typeCheckWarningDiagnostics false
                let msgs = errors |> List.map Blade.TypeEnv.formatCompileError
                Error (String.concat "\n" msgs), warnings
        | Error msg -> Error msg, [])
        (fun d -> Error $"{d.Code}: {d.Message}", [])

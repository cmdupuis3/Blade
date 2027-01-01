// Expression-emission support: the CUDA device dialect gate, complex-type
// vocabulary, operator rendering, capture forwarding, fresh-return facts,
// dep-idx extent solving, and the fp-reassoc lane/SIMD builders.
module Blade.CodeGenExprSupport

open Blade.IR
open Blade.IRLoopStructure
open Blade.IRStorage
open Blade.IRLift
open Blade.IRMono
open Blade.IRPrint
open Blade.IRValidate
open Blade.Types
open Blade.EmitCpp
open Blade.ReynoldsCore
open Blade.CodeGenState

// CUDA device dialect (complex over CUDA): std::complex's operators are
// HOST-ONLY under nvcc, so device code speaks thrust::complex instead
// (layout-compatible, both T[2]). The extern "C" wrapper SIGNATURES keep the
// std:: spelling (text-copied into the host .cpp; cudaMemcpy's void* params
// reinterpret with no casts). The gate below lets kernel BODIES emit thrust
// vocabulary while host rendering is unaffected.

/// The emission state's `Scope.CudaDeviceDialect` (CppEmission, CodeGenState.fs).
let internal cudaDeviceDialectCell () : bool ref = (emission ()).Scope.CudaDeviceDialect

/// Whether device-dialect (thrust) complex rendering is active.
let inCudaDeviceDialect () : bool = (cudaDeviceDialectCell ()).Value

/// Run `f` with device-dialect complex rendering ON, restoring on exit.
let withCudaDeviceDialect (f: unit -> 'a) : 'a =
    let cell = cudaDeviceDialectCell ()
    let prev = cell.Value
    cell.Value <- true
    try f () finally cell.Value <- prev

/// Device (.cu kernel / device-buffer) spelling of an element type: complex
/// maps to thrust::complex; everything else matches elemTypeToCpp. Matched
/// via AnyPrimElem FIRST so a unit-annotated or idx-tagged complex erases to
/// the thrust type (the .cu has no host typedef aliases).
let cudaDevElemTypeToCpp (ty: IRType) : string =
    match ty with
    | AnyPrimElem ETComplex64 -> "thrust::complex<float>"
    | AnyPrimElem ETComplex128 -> "thrust::complex<double>"
    | _ -> elemTypeToCpp ty

/// Spelling of a complex scalar type in the current dialect.
let complexCppTypeName (et: ElemType) : string =
    match et, inCudaDeviceDialect () with
    | ETComplex64, false -> "std::complex<float>"
    | ETComplex64, true -> "thrust::complex<float>"
    | _, false -> "std::complex<double>"
    | _, true -> "thrust::complex<double>"


/// Extract the element type from an expression that should be array-shaped or scalar.
/// On failure (type not array/scalar after upstream inference), record a codegen
/// warning and emit a `#error` line as the rendered code. The point is to fail
/// loudly rather than silently emit code that might miscompile -- e.g., indexing
/// with a float, or narrowing int64 keys to double in a sort comparator.
/// Returns (elemType as IRType, optional error code).
let inferElemTypeStrict (ctx: CodeGenContext) (ind: string) (expr: IRExpr) (opName: string) : IRType * string list =
    match inferExprType expr with
    | ArrayElem arr -> (arr.ElemType, [])
    | IRTScalar _ as t -> (t, [])
    | t ->
        let msg = sprintf "%s: could not determine element type from expression (got %s) -- likely a typechecker or IR bug" opName (Blade.IRPrint.ppIRType t)
        let errLines = codegenError ctx ind msg
        // Sentinel: the #error makes the C++ refuse to compile, so the
        // Float64 we return is never actually exercised in valid output.
        (IRTScalar ETFloat64, errLines)


/// Variant of inferElemTypeStrict for ctx-less callers (e.g. inside
/// `exprToCpp`). On failure, records a warning into the ambient
/// exprWarnings collector and returns the sentinel `BLADE_UNRESOLVED_INLINE_ELEM_TYPE`
/// (not a valid C++ identifier fragment in context) so a regression surfaces
/// as a precise g++ "unknown type name" error rather than a silent `double`.
let inferInlineElemTypeStr (opName: string) (form: IRExpr) : string =
    let arrExpr =
        match form with
        // IRMask deliberately NOT extracted: its result elem is Bool (the
        // presence array), independent of the source elem -- fall through to
        // `form` so inferExprType's IRMask arm answers.
        | IRSort (a, _)
        | IRIntersect (a, _) | IRUnion (a, _) -> a
        | IRUnique a -> a
        // stack/join carry no type of their own (Ir.CarriedType leaves the
        // rank-changing assembly combinators untyped); their result element
        // type is their operands', which TypeCheck has already unified.
        | IRStack (a :: _) | IRJoin (a :: _, _) | IRSubset (a, _, _, _) -> a
        // eigh's RESULT is a tuple, which has no single element type -- asking
        // this function for one would collect a spurious "unresolvable element
        // type" warning and hand back the poison sentinel on a perfectly good
        // program. Answer the OPERAND's element type instead. The value is
        // never consumed (materializeEighForm ignores the caller's string and
        // derives BOTH element types itself, since Q's and LAM's can differ),
        // so this arm exists purely to keep the diagnostic honest.
        | IREigh a -> a
        | IRLu a -> a
        | _ -> form
    match inferExprType arrExpr with
    | ArrayElem a -> elemTypeToCpp a.ElemType
    // AnyPrimElem, not IRTScalar: a scalar under a TRANSPARENT wrapper --
    // IRTUnitAnnotated (physical units) or IRTIdxTagged (nominal index tag)
    // -- is a perfectly resolved element type. Both wrappers preserve their
    // inner type and erase at codegen (elemTypeToCpp/irTypeToCpp already
    // unwrap them), so matching only the bare form made a kernel-local
    // `let d = a - b` over Float<meters> elements collect a spurious
    // "likely a typechecker or IR bug" warning.
    | AnyPrimElem et -> primTypeToCpp et
    | t ->
        let cell = exprWarningsCell ()
        cell.Value <- cell.Value @
            [sprintf "%s: could not determine element type from inline form (got %s) -- likely a typechecker or IR bug" opName (Blade.IRPrint.ppIRType t)]
        "BLADE_UNRESOLVED_INLINE_ELEM_TYPE"


// C++ Expression Generation

/// Convert binary operator to C++ string
let binOpToCpp = function
    | IRAdd -> "+" | IRSub -> "-" | IRMul -> "*" | IRDiv -> "/"
    | IRMod -> "%" | IRCaret -> "pow"  // Special handling needed
    | IREq -> "==" | IRNeq -> "!=" 
    | IRLt -> "<" | IRLe -> "<=" | IRGt -> ">" | IRGe -> ">="
    | IRAnd -> "&&" | IROr -> "||"
    | IRMath2 name -> name   // call-shaped, like IRCaret; see renderMath2

/// Render a BINARY math intrinsic. Call-shaped rather than infix, the same
/// exception `^` already needs (`pow(l, r)`), so every IRBinOp emission site
/// routes IRMath2 here before reaching binOpToCpp.
///   atan2(y, x)    -> blade_libm::atan2(y, x)
///   log_base(x, b) -> (blade_libm::log(x) / blade_libm::log(b))
/// There is no std::log_base; the quotient IS the definition, and emitting it
/// inline keeps the interpreter's mirror (Numerics.evalArith) a one-liner over
/// the same two std::log calls. Both operands are real by construction
/// (TypeCheck rejects complex ones), so no complex coercion is needed. In the
/// CUDA device dialect the names go UNQUALIFIED, matching renderUnaryOpTyped's
/// real-operand rule -- CUDA's device overloads live in the global namespace.
/// ONE ADDRESSED SAMPLE (IRRandAt, D13): `blade_rand::<kind>_one(key,
/// stream, index[, weights pool, k], pars..)` -- the fill's own transform at
/// one address (rand_runtime.hpp). `args` are rendered: key, stream, index,
/// then the Float64 parameters.
let renderRandAt (kind: string) (args: string list) (weights: (string * int) option) : string =
    match args with
    | key :: stream :: index :: pars ->
        let w =
            match weights with
            | Some (wStr, k) -> $", nested_array_utilities::pool_base(({wStr}).data), (size_t){k}LL"
            | None -> ""
        let ps = pars |> List.map (fun p -> $", (double)({p})") |> String.concat ""
        $"blade_rand::{kind}_one((int64_t)({key}), (int64_t)({stream}), (int64_t)({index}){w}{ps})"
    | _ -> "/* malformed IRRandAt */ 0"

///   hypot(a, b)    -> blade_libm::hypot(a, b)
///   min / max      -> blade_arith::minimum<T>(a, b), T the C++ type of the result. In a
///                     device body, where that header is not, the same rule over CUDA's fmin / fmax,
///                     which skip a NaN; the sign of a zero is the device library's there.
let renderMath2 (resultCpp: string) (name: string) (lStr: string) (rStr: string) : string =
    // Host: blade_libm:: -- the run-time libm, never a compile-time fold, and
    // its overloads round a Float32 pair once to float (the arithmetic
    // contract, docs/formalism.md section 2.4; blade_runtime.hpp).
    let q (fn: string) = if inCudaDeviceDialect () then fn else "blade_libm::" + fn
    match name with
    | "log_base" when not (inCudaDeviceDialect ()) -> $"(blade_own::log({lStr}) / blade_own::log({rStr}))"
    | "log_base" | "libm.log_base" -> $"""({(q "log")}({lStr}) / {(q "log")}({rStr}))"""
    | "min" | "max" ->
        let (l, r) = ($"({resultCpp})({lStr})", $"({resultCpp})({rStr})")
        if not (inCudaDeviceDialect ()) then $"blade_arith::{name}imum<{resultCpp}>({lStr}, {rStr})"
        elif resultCpp = "double" || resultCpp = "float" then $"(isnan({l}) || isnan({r}) ? {l} + {r} : f{name}({l}, {r}))"
        else $"""({l} {(if name = "min" then "<" else ">")} {r} ? {l} : {r})"""
    | _ -> $"{(q name)}({lStr}, {rStr})"

/// Convert unary operator to C++ string
let unaryOpToCpp = function
    | IRNeg -> "-"
    | IRNot -> "!"
    | IRConj -> "std::conj"   // function-call form; exprToCppCore
                              // special-case IRConj for the complex-vs-real
                              // decision (real conj is the identity)
    // std::real/std::imag/std::arg are <complex> free functions with C++11
    // arithmetic-type overloads (std::real(double)=x, std::imag(double)=0,
    // std::arg(double)=0/pi), so they render through the generic unary arm on
    // both complex and real operands with no special-casing.
    | IRReal -> "std::real"
    | IRImag -> "std::imag"
    | IRArg -> "std::arg"
    // lgamma and digamma are Blade's OWN (blade_runtime.hpp), not libm's: the
    // interpreter has to reproduce them bit for bit and can borrow neither
    // ucrtbase's nor .NET's (there is no .NET gamma, and no libm psi at all).
    // Both sides run the same hand-rolled series -- see the header, and
    // Interp/Numerics.fs lgammaLanczos / digammaSeries.
    | IRMath "lgamma" -> "blade_rt::lgamma"
    | IRMath "digamma" -> "blade_rt::digamma"
    // a half goes to the even neighbour: nearbyint in the rounding mode every
    // program starts in, one instruction, where std::round goes away from zero
    | IRMath "round" -> "std::nearbyint"
    | IRMath "sign" -> "blade_arith::sign"
    | IRMath name -> "std::" + mathBaseName name  // function-call form via the generic
                                     // `op(expr)` unary arm
    // Explicit numeric cast. Complex targets use the constructor form
    // (std::complex<T>(x) -- also the licensed spelling for the EXPLICIT
    // complex<float>(complex<double>) narrowing ctor); everything else is
    // static_cast. complexCppTypeName picks thrust:: in the device dialect;
    // static_cast is dialect-neutral.
    | IRCast ((ETComplex64 | ETComplex128) as et, _) -> complexCppTypeName et
    | IRCast (et, _) -> $"static_cast<{primTypeToCpp et}>"
    // (the test itself is rendered with its message and place: renderUnaryOpTyped)
    | IRNanTest _ -> "blade_rt::nan_test"
    | IRIsNan -> "blade_rt::is_nan"

/// Namespace-qualified spelling of a <complex>-vocabulary function in the
/// current dialect (std:: on the host, thrust:: inside CUDA device bodies).
let complexFnName (name: string) : string =
    (if inCudaDeviceDialect () then "thrust::" else "std::") + name

/// True iff a type's underlying scalar is a complex element type. Used to
/// decide whether conj must emit std::conj (complex) or is the identity (real).
let rec isComplexType (t: IRType) : bool =
    match t with
    | IRTScalar (ETComplex64 | ETComplex128) -> true
    | IRTIdxTagged (inner, _) -> isComplexType inner
    | IRTUnitAnnotated (inner, _) -> isComplexType inner
    | _ -> false

/// Project an IRType to its underlying scalar element type, if any.
let rec scalarElemOf (t: IRType) : ElemType option =
    match t with
    | IRTScalar et -> Some et
    | IRTIdxTagged (inner, _) -> scalarElemOf inner
    | IRTUnitAnnotated (inner, _) -> scalarElemOf inner
    | _ -> None

/// The real intrinsics whose value is the RUN-TIME platform libm's
/// (blade_runtime.hpp `blade_libm`; docs/formalism.md section 2.4). The
/// interpreter's mathBackend routes the same names to ucrtbase.
let libmRuntimeNames : Set<string> =
    Set.ofList [ "exp"; "log"; "log10"; "sin"; "cos"; "tan"; "sinh"; "cosh"; "tanh"
                 "asin"; "acos"; "atan"; "erf"; "log2"; "log1p"; "expm1" ]

/// The functions with a VECTOR FORM in src/cpp/blade_vecmath.h, by libm's names: `pow` is `^` with a floating
/// exponent (IRElemPow over reals), `atan2` is `IRMath2 "atan2"`, the others are `IRMath name`. A loop that calls one of them can still be
/// vectorized; any other name of `libmRuntimeNames` keeps it scalar.
let vectorMathFunctions : string list =
    [ "exp"; "log"; "pow"; "sin"; "cos"; "tanh"; "sinh"; "cosh"; "log10"; "atan"; "atan2" ]

/// The COMPLEX intrinsics, likewise the run-time library's (blade_runtime.hpp
/// binds each to its C99 function -- cexp, clog, csqrt, ..., catan -- behind
/// the same no-fold barrier). sqrt is in this set although real sqrt is not:
/// complex sqrt is not correctly rounded, so a fold is NOT the run-time value.
let complexLibmRuntimeNames : Set<string> =
    Set.ofList [ "exp"; "log"; "sqrt"; "sin"; "cos"; "tan"; "sinh"; "cosh"; "tanh"
                 "asin"; "acos"; "atan" ]

let private isComplexElem (et: ElemType) =
    match et with ETComplex64 | ETComplex128 -> true | _ -> false

// ---------------------------------------------------------------------------
// WHERE `Float64(x)` of an Int64 takes the split conversion (both lanes)
//
// Two spellings of ONE value: the plain conversion (`static_cast<double>` /
// `sitofp i64`) and the exact split (blade_arith::i64_to_f64 / EmitLlvm's
// emitI64ToF64: high word through the packed int32 convert, low word through
// the 2^52 magic exponent, the exact sum rounded once). Each is the double
// nearest the integer, ties to even, bit for bit -- so choosing between them
// moves no value and no pin, in any lane or build. They differ only in COST:
// AVX2 has no packed int64 -> double, so a loop holding the plain form does
// not vectorize (g++ refuses it; LLVM scalarizes it per lane, bench gaps
// G30/G33), while in SCALAR code the split is ~6 instructions where the plain
// form is one -- +27% on the bench's serial input generators, a scalar
// recurrence of integer ops around one `Float64(h)` per cell (bench
// loose-ends item 1).
//
// So the split is taken only in the code the cell loops of a CLOSED-FORM
// DOMAIN run: the domain map kernel itself (rendered inline in the nest) and
// every callable it reaches (band's `phi`, inlined into the run by the back
// end). Everywhere else the plain conversion stands. The set is a property of
// the whole module, computed once per emission (`i64SplitReachOf`) and read
// at each function's emission; the inline kernel sets the scope itself.
// ---------------------------------------------------------------------------

/// The map kernels of every `method_for(range<R>) <@> k` over a closed-form
/// domain in `e`, as callables.
let private domainMapKernelsIn (e: IRExpr) : IRCallable list =
    let acc = ResizeArray<IRCallable>()
    let rec walk (x: IRExpr) =
        (match x with
         | IRApplyCombinator info
             when info.Arrays |> List.exists (function
                      | IRRange ([ ix ], _) -> (match ix.Extent with IRSparseKeys (SkDomain _) -> true | _ -> false)
                      | _ -> false) ->
             (match resolveCallable info.Kernel with Some cl -> acc.Add cl | None -> ())
         | _ -> ())
        childrenOf x |> List.iter walk
    walk e
    List.ofSeq acc

/// The ids of every domain map kernel in the module and of every callable it
/// reaches through calls -- the bodies that take the split.
let i64SplitReachOf (modul: IRModule) : Set<IRId> =
    let roots =
        (modul.Bindings |> List.collect (fun b -> domainMapKernelsIn b.Value))
        @ (modul.Functions |> List.collect (fun f -> domainMapKernelsIn f.Body))
    let seen = System.Collections.Generic.HashSet<IRId>()
    let rec visit (cl: IRCallable) =
        if seen.Add cl.Id then
            let rec calls (x: IRExpr) =
                (match x with
                 | IRApp (f, _, _) -> (match resolveCallable f with Some callee -> visit callee | None -> ())
                 | _ -> ())
                childrenOf x |> List.iter calls
            calls cl.Body
    roots |> List.iter visit
    Set.ofSeq seen

/// Install the module's split set (i64SplitReachOf); emission entry points
/// call it once, before any body is rendered.
let setI64SplitReach (ids: Set<IRId>) : unit = (emission ()).Facts.I64SplitReach <- ids

/// Does this callable's body take the split?
let i64SplitReaches (id: IRId) : bool =
    Set.contains id (emission ()).Facts.I64SplitReach

/// Is the code being rendered right now in split scope?
let i64SplitInScope () : bool = (emission ()).Scope.I64SplitScope

/// Render `f` with the split scope set to `on`, restoring it after.
let withI64SplitScope (on: bool) (f: unit -> 'a) : 'a =
    let scope = (emission ()).Scope
    let saved = scope.I64SplitScope
    scope.I64SplitScope <- on
    try f () finally scope.I64SplitScope <- saved

/// Is `vid` the cell loop of a product recurrence's front interior (TypeCheckDomainInduction, rule `rec-front-interior`)? Its
/// body has no branch and no dependence between cells, so it takes the split: the plain conversion would keep it scalar.
let frontInteriorLoop (vid: IRId) : bool = (Blade.OptimizePlans.plans ()).FrontInteriors.ContainsKey vid

/// Quote a Blade string value as a C++ string literal. Escapes the minimal
/// set that would otherwise break the surrounding "..." token: backslash,
/// double-quote, and the four common control characters. Other characters
/// pass through, including UTF-8 multibyte sequences (which are valid as
/// raw bytes inside a C++ "..." literal).
let escapeStringLit (s: string) : string =
    let sb = System.Text.StringBuilder()
    sb.Append('"') |> ignore
    for c in s do
        match c with
        | '\\' -> sb.Append("\\\\") |> ignore
        | '"'  -> sb.Append("\\\"") |> ignore
        | '\n' -> sb.Append("\\n") |> ignore
        | '\r' -> sb.Append("\\r") |> ignore
        | '\t' -> sb.Append("\\t") |> ignore
        | '\000' -> sb.Append("\\0") |> ignore
        | _ -> sb.Append(c) |> ignore
    sb.Append('"') |> ignore
    sb.ToString()

/// The call that ends the program where a run-time check (IRConstraintCheck) fails. A
/// NaN's stop also says what made it, when the program was built to know (nan_stop).
let checkPanic (code: string) (message: string) (span: Blade.Ast.Span) : string =
    if code = "BL8018" then $"blade_rt::nan_stop({escapeStringLit message}, {panicSpanArgs span})"
    else $"blade_rt::panic(\"{code}\", {escapeStringLit message}, {panicSpanArgs span})"

/// Render a function-call unary op, choosing the spelling by operand type and
/// active dialect. Host rendering is unaryOpToCpp verbatim. In the CUDA device
/// dialect: complex operands use thrust:: (thrust has no free real()/imag(), so
/// those emit __host__ __device__ member accessors instead); real operands emit
/// math intrinsics UNQUALIFIED (`exp(x)`) since CUDA's device overloads live in
/// the global namespace. Used by exprToCppCore.
let renderUnaryOpTyped (op: IRUnaryOp) (operandTy: IRType) (inner: string) : string =
    // std::complex<float>'s constructor takes a float: a Float64 rounds to one explicitly (gap G810).
    let inner =
        match op, scalarElemOf operandTy with
        | IRCast (ETComplex64, _), Some ETFloat64 -> $"static_cast<float>({inner})"
        | _ -> inner
    if inCudaDeviceDialect () then
        if isComplexType operandTy then
            match op with
            | IRReal -> $"({inner}).real()"
            | IRImag -> $"({inner}).imag()"
            | IRArg -> $"thrust::arg({inner})"
            | IRMath name -> $"thrust::{mathBaseName name}({inner})"
            | _ -> $"{(unaryOpToCpp op)}({inner})"
        else
            match op with
            | IRMath "round" -> $"rint({inner})"
            | IRMath "sign" -> $"(({inner}) > 0 ? 1.0 : ({inner}) < 0 ? -1.0 : (double)({inner}))"
            | IRMath name -> $"{mathBaseName name}({inner})"
            | _ -> $"{(unaryOpToCpp op)}({inner})"
    else
        match op, scalarElemOf operandTy with
        // (its quiet twin stands in the vector pass of a replayed loop: check-replay v1)
        // (a test without a place of its own is located as every guard of its declaration is)
        | IRNanTest (site, loc), _ ->
            let at = if loc.Span.StartLine > 0 then panicSpanArgs loc.Span else declPanicArgs ()
            $"blade_rt::nan_test({inner}, {escapeStringLit (nanSiteMessage site)}, {at})"
        // Float -> integer cast: truncation of a value the target can hold,
        // else a BL8014 panic (blade_rt::f2i; docs/formalism.md section 2.4).
        // A bare static_cast is UB on NaN / out-of-range (x86 answers the
        // INT_MIN sentinel) where the interpreter used to saturate.
        | IRCast ((ETInt64 | ETInt32 | ETNat32 | ETNat64) as et, loc), Some (ETFloat64 | ETFloat32) ->
            // The cast's source position rides into the panic's `--> file:line`.
            let at = panicSpanArgs loc.Span
            (match et with
             | ETInt64 -> $"blade_rt::f2i64({inner}, {at})"
             | ETNat32 -> $"blade_rt::f2in32({inner}, {at})"
             | ETNat64 -> $"blade_rt::f2in64({inner}, {at})"
             | _ -> $"blade_rt::f2i32({inner}, {at})")
        // the magnitude of an unsigned value is the value (std::abs has no overload)
        | IRMath "abs", Some (ETNat32 | ETNat64) -> $"({inner})"
        // Int64 -> Float64 in a closed-form domain's cell code: the exact
        // split (blade_arith::i64_to_f64), which vectorizes on AVX2 (bench gap
        // G30). Elsewhere the plain static_cast below -- the same double (see
        // "WHERE `Float64(x)` of an Int64 takes the split" above).
        | IRCast (ETFloat64, _), Some ETInt64 when i64SplitInScope () ->
            $"blade_arith::i64_to_f64({inner})"
        // A transcendental on a REAL operand: blade_libm::, the run-time
        // platform libm (never folded at compile time), whose overloads
        // evaluate a Float32 operand in double and round once to float and
        // widen an integral one -- the arithmetic contract (docs/formalism.md
        // section 2.4), mirrored by Interp/Numerics.evalMath. Real sqrt/floor/
        // ceil keep std::: correctly rounded, so a fold is the run-time value,
        // and sqrt must stay the vectorizable builtin.
        // exp in the default regime is Blade's own (blade_math.h), as Numerics.math1.
        | IRMath name, et when isOwnMath name && not (et |> Option.exists isComplexElem) ->
            $"blade_own::{name}({inner})"
        | IRMath name, et when libmRuntimeNames.Contains (mathBaseName name)
                               && not (et |> Option.exists isComplexElem) ->
            $"blade_libm::{mathBaseName name}({inner})"
        // A transcendental on a COMPLEX operand: blade_libm::'s complex
        // overloads, the C99 library function behind the same barrier (the
        // contract covers complex intrinsics too; complex<float> evaluates in
        // double and rounds each component once).
        | IRMath name, Some et when isComplexElem et && complexLibmRuntimeNames.Contains (mathBaseName name) ->
            $"blade_libm::{mathBaseName name}({inner})"
        // A Complex64's magnitude and phase follow the same rule: evaluated
        // over the Complex128 widening (the interpreter's complexAbs / atan2
        // in double), the magnitude rounded once to its Float32 node type --
        // never libstdc++'s float cabsf/cargf, which the interpreter has no
        // twin of.
        | IRMath "abs", Some ETComplex64 ->
            $"static_cast<float>(std::abs(std::complex<double>({inner})))"
        | IRArg, Some ETComplex64 ->
            $"std::arg(std::complex<double>({inner}))"
        | _ -> $"{(unaryOpToCpp op)}({inner})"

/// Coerce a rendered scalar operand to match std::complex's SAME-TYPE-ONLY
/// operator overload set (`complex<double> * 2` and `complex<double> *
/// complex<float>` both fail template deduction): integers and mismatched-width
/// floats cast to the component real type; a narrower complex widens via
/// std::complex's converting constructor. Matching types pass through unchanged.
let coerceComplexOperand (resultElem: ElemType) (operandElem: ElemType) (rendered: string) : string =
    match resultElem with
    | ETComplex128 ->
        match operandElem with
        | ETComplex128 | ETFloat64 -> rendered
        | ETComplex64 -> $"{(complexCppTypeName ETComplex128)}({rendered})"
        | ETFloat32 | ETInt64 | ETInt32 | ETNat32 | ETNat64 -> $"(double)({rendered})"
        | _ -> rendered
    | ETComplex64 ->
        match operandElem with
        | ETComplex64 | ETFloat32 -> rendered
        | ETInt64 | ETInt32 | ETNat32 | ETNat64 -> $"(float)({rendered})"
        | _ -> rendered
    | _ -> rendered

/// Emit a binop, inserting complex-operand coercions when the promoted result
/// is complex. `renderBin` is the caller's fallback (`(l op r)`), used verbatim
/// for the common non-complex path so nothing changes there.
let emitBinOpWithComplexCoercion
        (op: IRBinOp) (l: IRExpr) (r: IRExpr) (lStr: string) (rStr: string)
        (inferTy: IRExpr -> IRType) (binToCpp: IRBinOp -> string) : string =
    match scalarElemOf (inferTy l), scalarElemOf (inferTy r) with
    | Some le, Some re ->
        match promoteElemType le re with
        | Some ((ETComplex64 | ETComplex128) as resElem) ->
            let lC = coerceComplexOperand resElem le lStr
            let rC = coerceComplexOperand resElem re rStr
            // Complex64 x Complex64 `*` / `/`: Blade's own float algorithms
            // (blade_arith::c64_mul / c64_div), the interpreter's twins --
            // not libgcc's __mulsc3 / __divsc3 (round 6, Complex64 fidelity).
            // A real divided by a Complex64 is the full complex division
            // too (libstdc++'s operator/(T, complex) divides complex(s) by z).
            match resElem, op with
            | ETComplex64, (IRMul | IRDiv) when isComplexElem le && isComplexElem re && not (inCudaDeviceDialect ()) ->
                let fn = if op = IRMul then "c64_mul" else "c64_div"
                $"blade_arith::{fn}({lC}, {rC})"
            // A Complex128 product under a name: `x * y` itself, NaN recovery included, and
            // the spelling a replayed block swaps for the naive product (replayedLoop).
            | ETComplex128, IRMul when isComplexElem le && isComplexElem re && not (inCudaDeviceDialect ()) ->
                $"blade_arith::c128_mul({lC}, {rC})"
            | ETComplex64, IRDiv when isComplexElem re && not (inCudaDeviceDialect ()) ->
                $"blade_arith::c64_div(std::complex<float>({lC}), {rC})"
            | _ -> $"({lC} {(binToCpp op)} {rC})"
        | _ -> $"({lStr} {(binToCpp op)} {rStr})"
    | _ -> $"({lStr} {(binToCpp op)} {rStr})"

/// The integer literal an operand IS, if it is one (`3`, `-1`).
let private intLiteralOf (e: IRExpr) : int64 option =
    match e with
    | SizedIntLit n -> Some n
    | NegIntLit n -> Some (0L - n)
    | _ -> None

/// Render `/`, `%` and `^` under the ARITHMETIC CONTRACT (docs/formalism.md
/// section 2.4), which the interpreter (Interp/Numerics.fs) and the LLVM lane
/// (EmitLlvm.emitBinOp) implement identically:
///
///   * integer `/` `%` : a zero divisor panics BL8013 and MIN / -1 wraps
///     (blade_rt::idiv / imod). A nonzero literal divisor other than -1 can
///     do neither, so it stays a plain `/` -- the common `n / 2` costs
///     nothing and keeps its kernel's shadow frame elided.
///   * integer `^`     : exact, wrapping (blade_arith::ipow_nn); a
///     non-literal exponent may be negative, which panics (blade_rt::ipow).
///     It used to emit `pow(b, e)` -- a double, so 3^39 came back rounded and
///     an Int64 binding of it failed -Werror=float-conversion.
///   * real or complex `^` an INTEGER : blade_arith::fpowi / fpowif / cpowi,
///     repeated squaring in the base's type (a negative exponent is the
///     reciprocal of the positive power) -- never libm pow.
///   * real `^` real   : blade_arith::fpow (x*x at exponent 2, else libm pow),
///     rounded ONCE to Float32 when that is the node's type (pow(float, long)
///     is a double; storing it in a float was an implicit narrowing).
///
///   * complex `^` a floating or complex exponent : blade_libm::pow,
///     libstdc++'s algorithm over the run-time library functions (never
///     folded at compile time).
///
/// None = the caller's ordinary rendering. The CUDA device dialect keeps the
/// old `pow(l, r)` / infix spelling: device bodies cannot reach blade_rt or
/// blade_libm (host-only).
/// Which operand of a binop is a bare integer literal that ADAPTS to an Int32 or
/// Nat32 partner (IR.typeOf's literal rule, formalism 2.4: "`i32 + 1` is Int32"):
/// (left adapts, right adapts). Such a literal renders as a plain `int` or
/// `unsigned` (adaptedLiteralToCpp) and the operation takes the 32-bit helpers, so the
/// C++ lane wraps and compares at 32 bits on every data model (an `L`
/// literal is 64-bit on LP64 and would widen `x + 1L > x`).
let int32AdaptedLiterals (inferTy: IRExpr -> IRType) (l: IRExpr) (r: IRExpr) : bool * bool =
    let isI32 (e: IRExpr) = scalarElemOf (inferTy e) = Some ETInt32
    match l, r with
    | IRLit (IRLitInt n), _ when fitsInt32 n && isI32 r -> (true, false)
    | _, IRLit (IRLitInt n) when fitsInt32 n && isI32 l -> (false, true)
    | IRLit (IRLitInt n), _ when fitsNat32 n && scalarElemOf (inferTy r) = Some ETNat32 -> (true, false)
    | _, IRLit (IRLitInt n) when fitsNat32 n && scalarElemOf (inferTy l) = Some ETNat32 -> (false, true)
    | _ -> (false, false)

/// An Int32-adapted integer literal as a C++ `int` token (INT32_MIN has no
/// literal spelling of its own).
let int32LiteralToCpp (n: int64) : string =
    if n = int64 System.Int32.MinValue then "(-2147483647 - 1)" else string n

/// An adapted literal (int32AdaptedLiterals) beside `partner`.
let adaptedLiteralToCpp (inferTy: IRExpr -> IRType) (partner: IRExpr) (n: int64) : string =
    if scalarElemOf (inferTy partner) = Some ETNat32 then $"{n}U" else int32LiteralToCpp n

/// An Int64 literal as a C++ token: `LL` (long long, 64 bits on EVERY data
/// model). `L` is a `long`, 32 bits on Windows (LLP64), so two `L` literals
/// folded in 32 bits -- `1000000L * 3000L` was -1294967296 where Blade's
/// Int64 product is 3000000000. INT64_MIN has no literal spelling of its own.
/// The one Int64-literal renderer every emission site uses.
let int64LiteralToCpp (n: int64) : string =
    if n = System.Int64.MinValue then "(-9223372036854775807LL - 1)" else $"{n}LL"

let renderContractBinOp
        (op: IRBinOp) (l: IRExpr) (r: IRExpr) (lStr: string) (rStr: string)
        (inferTy: IRExpr -> IRType) (loc: SrcLoc) : string option =
    let isInt et = match et with ETInt32 | ETInt64 | ETNat32 | ETNat64 -> true | _ -> false
    // An Int32-adapted literal counts as Int32 for the helper's width.
    let (lAdapt, rAdapt) = int32AdaptedLiterals inferTy l r
    let wOf (le: ElemType) (re: ElemType) =
        if (le = ETInt64 && not lAdapt) || (re = ETInt64 && not rAdapt) then "64" else "32"
    // The fault's source position, for the panic's `--> file:line`: constants
    // the guard reads only on its cold path (blade_runtime.hpp idiv/imod/ipow).
    let at = panicSpanArgs loc.Span
    match op with
    // Device integer `^`: EXACT and wrapping like the host's (section 2.4),
    // never the double `pow` it used to become. Only a literal nonnegative
    // exponent reaches here -- the negative-exponent panic cannot be raised
    // on the device, so a variable exponent is refused before rendering
    // (CodeGenCuda.cudaScalarNodeOk). The helper is emitted into the .cu
    // (getCudaFileContent) whenever a kernel names it.
    | IRCaret when inCudaDeviceDialect () ->
        match scalarElemOf (inferTy l), scalarElemOf (inferTy r), intLiteralOf r with
        | Some le, Some re, Some n when isInt le && isInt re && n >= 0L ->
            let w = if le = ETInt32 || le = ETNat32 then "32" else "64"
            Some $"blade_dev_ipow{w}({lStr}, {rStr})"
        | _ -> None
    // (the device library's own fmod, one overload per width)
    | IRMod when inCudaDeviceDialect () ->
        match scalarElemOf (inferTy l), scalarElemOf (inferTy r) with
        | Some (ETFloat32 | ETFloat64), Some (ETFloat32 | ETFloat64) -> Some $"fmod({lStr}, {rStr})"
        | _ -> None
    | IRDiv | IRMod | IRCaret when not (inCudaDeviceDialect ()) ->
        match scalarElemOf (inferTy l), scalarElemOf (inferTy r) with
        | Some le, Some re when isInt le && isInt re && (isUnsigned le || isUnsigned re) ->
            // Unsigned (formalism 2.4): unsigned division; a power keeps its base's type,
            // and only a signed exponent can be negative. (A power is taken modulo 2^64,
            // whose residue holds the one modulo 2^32.)
            let baseCpp = primTypeToCpp (if op = IRCaret || isUnsigned le then le else re)
            let w = if baseCpp = "uint32_t" then "32" else "64"
            match op, intLiteralOf r with
            | (IRDiv | IRMod), Some n when n > 0L -> None
            | IRDiv, _ -> Some $"blade_rt::idivn{w}({lStr}, {rStr}, {at})"
            | IRMod, _ -> Some $"blade_rt::imodn{w}({lStr}, {rStr}, {at})"
            | _, Some n when n >= 0L -> Some $"blade_arith::ipow_nn<{baseCpp}>({lStr}, {rStr})"
            | _ when isUnsigned re ->
                Some $"static_cast<{baseCpp}>(blade_arith::ipow_nn<uint64_t>(static_cast<uint64_t>({lStr}), {rStr}))"
            | _ -> Some $"static_cast<{baseCpp}>(blade_rt::ipow64(static_cast<int64_t>({lStr}), {rStr}, {at}))"
        | Some le, Some re when isInt le && isInt re ->
            let w = if op = IRCaret then (if le = ETInt32 then "32" else "64") else wOf le re
            match op, intLiteralOf r with
            // A dividend proved non-negative divides unsigned (rule `sign-free-division`):
            // the same quotient and remainder without the correction for a negative
            // dividend. g++ finds that only where it still sees the operand's range, which
            // it loses in the body of a parallel loop (an outlined function).
            | (IRDiv | IRMod), Some n when n > 0L && loc.SignFree ->
                let sym = if op = IRDiv then "/" else "%"
                if w = "64" then Some $"static_cast<int64_t>(static_cast<uint64_t>({lStr}) {sym} {n}ULL)"
                else Some $"static_cast<int32_t>(static_cast<uint32_t>({lStr}) {sym} {n}U)"
            | (IRDiv | IRMod), Some n when n <> 0L && n <> -1L -> None
            | IRDiv, _ -> Some $"blade_rt::idiv{w}({lStr}, {rStr}, {at})"
            | IRMod, _ -> Some $"blade_rt::imod{w}({lStr}, {rStr}, {at})"
            | _, Some n when n >= 0L -> Some $"blade_arith::ipow_nn{w}({lStr}, {rStr})"
            | _ -> Some $"blade_rt::ipow{w}({lStr}, {rStr}, {at})"
        // Float `%` is C's fmod (formalism 2.4; G843): C++ has no operator for
        // it. Two floats take the float overload.
        | Some (ETFloat32 | ETFloat64), Some (ETFloat32 | ETFloat64) when op = IRMod -> Some $"std::fmod({lStr}, {rStr})"
        | Some le, Some re when op = IRCaret ->
            // The C++ EVALUATION width, not the node type: Float32 with an
            // integer computes in float (a literal exponent adapts, `s ^ 2`
            // over a Float32 `s` is a Float32), exactly as `s * 2` does.
            let isReal et = match et with ETFloat32 | ETFloat64 | ETInt32 | ETInt64 | ETNat32 | ETNat64 -> true | _ -> false
            // AN INTEGER EXPONENT keeps the base's type and is computed by
            // repeated squaring (formalism 2.4: the exponent of `^` is
            // polymorphic) -- blade_arith::fpowi / fpowif / cpowi, never libm
            // pow. An Int32 exponent widens to the int64_t parameter
            // implicitly (exact; no cast spelled -- `static_cast<T>(` reads as
            // a call through a value to the shadow-frame scan).
            if isInt re && (isComplexElem le || le = ETFloat64 || le = ETFloat32) then
                let e = rStr
                let s = if isUnsigned re then "n" else "i"   // an unsigned exponent is never negative
                if isComplexElem le then Some $"blade_arith::cpow{s}({lStr}, {e})"
                elif le = ETFloat64 then Some $"blade_arith::fpow{s}({lStr}, {e})"
                else Some $"blade_arith::fpow{s}f({lStr}, {e})"
            // Complex `^` with a FLOATING (or complex) exponent:
            // blade_libm::pow, the libstdc++ algorithm over the
            // no-fold barrier functions (blade_runtime.hpp). A real operand
            // is cast to the component type first so the call lands on one
            // of the three (complex|real, complex|real) overloads exactly.
            elif isComplexElem le || isComplexElem re then
                match promoteElemType le re with
                | Some ((ETComplex64 | ETComplex128) as resElem) ->
                    Some $"blade_libm::pow({(coerceComplexOperand resElem le lStr)}, {(coerceComplexOperand resElem re rStr)})"
                | _ -> None
            elif not (isReal le && isReal re) then None
            else
                // Blade's own pow, or the platform's where the lowering marked the call
                let ns = if loc.PlatformMath then "blade_arith" else "blade_own"
                if le = ETFloat64 || re = ETFloat64 then Some $"{ns}::fpow({lStr}, {rStr})"
                else Some $"{ns}::fpowf({lStr}, {rStr})"
        | _ -> None
    | _ -> None

/// Render a float as a C++ double literal. `sprintf "%g"` would violate two
/// invariants: ROUND-TRIP precision (%g truncates to 6 sig figs, breaking any
/// test pinned finer than 1e-6) and FLOAT SPELLING (%g renders 2.0 as the bare
/// token `2`, an int literal, so `2.0 / 3.0` becomes integer division = 0).
/// "R" is shortest-round-trip; invariant culture guards decimal-comma locales;
/// the suffix check restores the `.0` spelling.
let floatToCppLiteral (f: float) : string =
    if System.Double.IsNaN f then "std::numeric_limits<double>::quiet_NaN()"
    elif System.Double.IsPositiveInfinity f then "std::numeric_limits<double>::infinity()"
    elif System.Double.IsNegativeInfinity f then "(-std::numeric_limits<double>::infinity())"
    else
        let s = f.ToString("R", System.Globalization.CultureInfo.InvariantCulture)
        if s.Contains "." || s.Contains "e" || s.Contains "E" then s else s + ".0"

/// The Float32 twin: an `f`-suffixed C++ literal, so float-context arithmetic
/// stays in float (a width-less `1.0` would promote the op to double and then
/// narrow at the store -- rejected by -Werror=float-conversion).
let float32ToCppLiteral (f: float32) : string =
    if System.Single.IsNaN f then "std::numeric_limits<float>::quiet_NaN()"
    elif System.Single.IsPositiveInfinity f then "std::numeric_limits<float>::infinity()"
    elif System.Single.IsNegativeInfinity f then "(-std::numeric_limits<float>::infinity())"
    else
        let s = f.ToString("R", System.Globalization.CultureInfo.InvariantCulture)
        (if s.Contains "." || s.Contains "e" || s.Contains "E" then s else s + ".0") + "f"

/// Convert IRLit to C++ literal string
let litToCpp (lit: IRLit) : string =
    match lit with
    | IRLitInt n -> int64LiteralToCpp n
    | IRLitFloat f -> floatToCppLiteral f
    | IRLitFloat32 f -> float32ToCppLiteral f
    | IRLitBool b -> if b then "true" else "false"
    | IRLitString s -> $"std::string({(escapeStringLit s)})"
    | IRLitUnit -> "((void)0)"  // Valid C++ no-op; should be elided by callers

// isRaggedArrayType / isRaggedRowType / isDepIdxArrayType /
// isCompoundArrayType / isSparseArrayType are declared ABOVE the
// irTypeToCpp/elemTypeToCpp recursion group (search "Array-SHAPE predicates"),
// so that `cppArrayTypeStr` can join that group and every signature-rendering
// site inside it reaches the same wrapper decision.

/// Array types whose storage is the plain dense pool + pointer skeleton that
/// `deallocate` walks. Ragged, compound and dep-idx layouts carry side tables
/// (lens/offsets/row pointers, compound_index_t) with their own ownership rules.
/// (Declared here rather than in the deallocation registry below because the
/// copy-in-place mut eligibility analysis and the registry both need it.)
let isFreeableDenseArrayType (at: IRArrayType) : bool =
    not (isCompoundArrayType at) && not (isSparseArrayType at)
    && not (isRaggedArrayType at) && not (isDepIdxArrayType at)

/// The C++ address of the block that `leading` subscripts select from a dense array of `rank` axes: the pool's base and
/// one stride a subscript, in place of a walk through the row tables. The one spelling of a flat address in the C++ lane.
///
/// The caller owes two proofs. The axes are plain (`isPlainDenseAxis`). And the array has its first row: the row table of
/// a streamed source's window does not (CodeGenCuda, `__rows`), nor does an array whose first axis has no cell, so the
/// address belongs inside a loop over that axis.
///
/// The strides are read from `extents`, not taken from the type: a declared length does not prove how many cells an
/// array has (compiler-guide, "Optimizer passes"). Where the extents table is in sight, g++ folds them.
let denseBlockAddress (cppName: string) (rank: int) (leading: string list) : string =
    if leading.IsEmpty || leading.Length >= rank then
        Blade.Failure.internalError "C++ generator (flat address)" "a block needs at least one leading subscript and one axis left"
    let stride k = [ for d in k + 1 .. rank - 1 -> $"{cppName}.extents[{d}]" ] |> String.concat " * "
    let baseCell = cppName + ".data" + String.replicate (rank - 1) "[0]"
    leading |> List.mapi (fun k i -> $"({i}) * {stride k}") |> List.fold (fun acc term -> $"{acc} + {term}") baseCell

/// `denseBlockAddress` from the array's type: None unless every axis is plain.
let denseBlockAddressOf (arr: IRArrayType) (cppName: string) (leading: string list) : string option =
    let rank = arr.IndexTypes.Length
    if arr.IsVirtual || leading.IsEmpty || leading.Length >= rank || not (List.forall isPlainDenseAxis arr.IndexTypes) then None
    else Some (denseBlockAddress cppName rank leading)

/// Keyed wrappers (sparse, compound) whose flat data goes with a share of the index: one teardown
/// name serves both (nested_array_types.hpp, deallocate_sparse).
/// This is a layout check only: callers must also prove FreshPool and no escape.
let isFreeableKeyedArrayType (at: IRArrayType) : bool =
    (isSparseArrayType at || isCompoundArrayType at) && not at.IsVirtual
    && not (isRaggedArrayType at || isDepIdxArrayType at)
    && Blade.Optimize.holdsNoStorage at.ElemType

/// The storage `deallocate<promote<T, R>, nullptr>` frees: dense, every cell stored,
/// a view of nothing. A layout check only, as isFreeableKeyedArrayType is.
let isPlainDensePool (ty: IRType) : bool =
    match ty with
    | ArrayElem at ->
        isFreeableDenseArrayType at && not at.IsVirtual
        && classifyOutputStorage ty = AllocDense
        && not (hasRealSymmetry (buildSymmVec ty))
    | _ -> false

// Copy-in-place mut cell (analysis lives with the deallocation block further down)

/// The emission state's `Facts.CopyInPlaceMuts` (CppEmission, CodeGenState.fs).
let copyInPlaceMutsCell () : Map<IRId, int> ref = (emission ()).Facts.CopyInPlaceMuts

/// The single decision point shared by the two IRAssign emission arms and
/// computeScopeEscapes: does THIS assign compile to a copy-into-place?
/// Returns (targetId, rhsId, element count). Eligibility already proved that
/// every whole-array assign to an eligible target has a plain-IRVar RHS of the
/// same static shape, so matching the two id slots here is sufficient.
let copyInPlaceAssign (target: IRExpr) (value: IRExpr) : (IRId * IRId * int) option =
    match target, value with
    | LVVar tid, IRVar (rid, _) ->
        match Map.tryFind tid (copyInPlaceMutsCell ()).Value with
        | Some n -> Some (tid, rid, n)
        | None -> None
    | _ -> None

// Owned-move whole-array reassignment (gap G92; analysis in CodeGenLoopNest,
// `computeOwnedMoveAssigns`, where the freshness helpers live).

/// BLADE_OWNED_MOVE: unset/`1`/`on` = a whole-array reassignment `T = R` of
/// an OWNED array binding frees T's previous pool before T takes R's (the
/// analysis below); `0`/`off` = the plain wrapper move, which drops T's
/// previous pool on the floor (the pre-G92 emission, for A/B). Read per call.
let ownedMoveEnabled () : bool = Blade.Toolchain.envFlag Blade.Knobs.ownedMove true

/// The emission state's `Facts.OwnedMoveAssigns` (CppEmission, CodeGenState.fs).
let ownedMoveAssignsCell () : Map<IRId, IRId> ref = (emission ()).Facts.OwnedMoveAssigns

/// The single decision point for an owned move: Some (T, R) when THIS
/// assign is an admitted one. A copy-into-place assign never is (that
/// transform keeps T's one pool and takes precedence).
let ownedMoveAssign (target: IRExpr) (value: IRExpr) : (IRId * IRId) option =
    match target, value with
    | LVVar tid, IRVar (rid, _) when (copyInPlaceAssign target value).IsNone ->
        match Map.tryFind rid (ownedMoveAssignsCell ()).Value with
        | Some t when t = tid -> Some (tid, rid)
        | _ -> None
    | _ -> None

/// Is an owned-move target's type (as THIS emission sees it: a shape clone's
/// own) of LITERAL extents only? Then every extents table of its pools is a
/// `static constexpr` (or another static pool's), so the move needs no table
/// ownership at all; a run-time-shaped target moves only a value whose
/// registration OWNS its table (fable review: a borrowed `<input>.extents`
/// would die at its lender's free).
let ownedMoveStaticShape (target: IRExpr) : bool =
    match inferExprType target with
    | ArrayElem at ->
        not at.IndexTypes.IsEmpty
        && at.IndexTypes |> List.forall (fun ix ->
            ix.Rank = 1 && List.isEmpty ix.Dependencies
            && (match ix.Extent with IRLit (IRLitInt n) -> n > 0L | _ -> false))
    | _ -> false

/// Is the let `id = value` the target of an admitted owned move, its shape static?
/// The plan proves its body the sole owner (read in place only), so the pool it
/// holds last dies at the block's end.
let ownedMoveTarget (id: IRId) (value: IRExpr) : bool =
    let keyed =
        match inferExprType value with
        | ArrayElem at -> isFreeableKeyedArrayType at
        | _ -> false
    (keyed || ownedMoveStaticShape value)
    && (emission ()).Facts.OwnedMoveAssigns.Value |> Map.exists (fun _ tid -> tid = id)
    // (what a held target gives up waits in the frame of a body; a block has none)
    && not ((emission ()).Facts.OwnedMoveHeld.Value.Contains id)

/// The name of the `GivenUp` beside the array `name`.
let inlineGivenUp (name: string) : string = avoidUserSpelled (name + "__gone")

/// Is this assignment one the owned move renders where it stands? A held target's
/// (gap G964) is, when a live frame keeps what it gives up: a let of an expression
/// block has no frame, and the block frees each array through its first name.
let ownedMoveRuns (target: IRExpr) (value: IRExpr) : bool =
    match ownedMoveAssign target value with
    | Some (tid, _) ->
        let emission = emission ()
        not (emission.Facts.OwnedMoveHeld.Value.Contains tid)
        || emission.Tables.AllocScopeStack.Value |> List.exists (fun f -> f.Keeps.Contains tid)
    | None -> false

// cppArrayTypeStr is defined ABOVE, inside the irTypeToCpp/elemTypeToCpp
// recursion group, so that arrowSlotTypeForFuncSig (which renders
// std::function<> slots and lives in that group) reaches the SAME wrapper
// decision the declaration sites use.

/// P0 (compound-index materialization keystone): emit the C++ that builds a
/// `compound_index_t<RANK>` from a Blade bool mask VALUE, independent of any
/// provider, so any source-level compound producer (dense-array scatter,
/// range<CompoundIdx> driver, fill_random-built compound) can materialize the
/// index the same way. `maskName` names an in-scope `Array<bool, RANK>` mask,
/// `rank` is RANK, `idxName` is the base name for the emitted index variable.
///
/// Emits (in order):
///   std::array<size_t, RANK> <idxName>_extents = { <maskName>.extents[0], ... };
///   size_t <idxName>_grid = <maskName>.extents[0] * ... ;
///   bool* <idxName>_pool = nested_array_utilities::pool_base(<maskName>.data);
///   compound_index_t<RANK>* <idxName> = new compound_index_t<RANK>("<idxName>", <idxName>_extents, <idxName>_pool);
///
/// `walked`: a loop runs over the index itself (range<CompoundIdx<m>>), so the
/// tuple table is built at construction. Every other index builds it on its
/// first use, and most programs have none.
///
/// Flattening relies on allocate<>'s single-contiguous-pool invariant: pool_base
/// gives the row-major (DFS) flat buffer whose cells compound_index_t's bits
/// number, so the mask bit order matches the index's tuple enumeration.
/// Returns (emitted lines, index variable name). Heap-allocated; the caller owns
/// bundling it into a Compound<T,RANK> wrapper (P0b).
let genCompoundIndexFromMask (walked: bool) (maskName: string) (rank: int) (idxName: string) : string list * string =
    let extentTerms = [ for d in 0 .. rank - 1 -> $"{maskName}.extents[{d}]" ]
    let extentsInit = String.concat ", " extentTerms
    let gridExpr = String.concat " * " extentTerms
    let walkedArg = if walked then $", compound_index_t<{rank}>::walked" else ""
    let lines =
        if rank = 1 then
            // RANK-1 COMPACTION (bench gap G9): the specialization
            // compound_index_t<1> builds its kept-position table straight
            // from the flat bool pool -- a count pass and one branchless fill,
            // no std::vector<bool> copy and no hash node per present cell.
            // Same locals (`_grid`, `_pool`) as the general arm so the
            // consumers that read them (the CUDA range driver) see one shape.
            [ $"size_t {idxName}_grid = {gridExpr};"
              $"bool* {idxName}_pool = nested_array_utilities::pool_base({maskName}.data);"
              $"compound_index_t<1>* {idxName} = new compound_index_t<1>(\"{idxName}\", {idxName}_grid, {idxName}_pool); // rank-1 compaction: kept positions, no hash" ]
        else
            [ $$"""std::array<size_t, {{rank}}> {{idxName}}_extents = { {{extentsInit}} };"""
              $"size_t {idxName}_grid = {gridExpr};"
              $"bool* {idxName}_pool = nested_array_utilities::pool_base({maskName}.data);"
              $"compound_index_t<{rank}>* {idxName} = new compound_index_t<{rank}>(\"{idxName}\", {idxName}_extents, {idxName}_pool{walkedArg});" ]
    (lines, idxName)

/// `blade plan`'s line for how a `compound(dense, mask)` binding is
/// REPRESENTED (rule `compound`): a rank-1 mask takes the compaction
/// representation, a rank-k mask the mask's own bits with a count per word. Both lanes build the same representation
/// for everything the LLVM lane accepts (it refuses every compound that is
/// not a rank-1, trailing-free compaction), so the record holds for either.
let recordCompoundRepresentation (subject: string) (leadRank: int) (trailingDims: int) : unit =
    let trail = if trailingDims = 0 then "no trailing dims" else $"{trailingDims} trailing dim(s) per kept cell"
    if leadRank = 1 then
        recordCodegenDecision "compound" subject Blade.Effects.Applied
            [ "representation: rank-1 compaction (count pass + branchless kept-position fill, gather by position; no hash table; keyed reads by binary search over the kept positions)"
              $"rank-1 mask over one dense axis; {trail}" ]
    else
        recordCodegenDecision "compound" subject Blade.Effects.Applied
            [ $"representation: mask bits with a kept-cell count per word (compound_index_t<{leadRank}>; a keyed read is two loads and a popcount; no hash table; the tuple table is built on its first use)"
              $"rank-{leadRank} mask; {trail}" ]

/// Both the packed key builder and the streaming nest use signed Euclidean bounds.
let domainQuotientCpp (d: int64) (x: string) =
    if d = 1L then x else
    let m = abs d
    let adjust = if d > 0L then "-", "<" else "+", ">"
    let op, cmp = adjust
    $"((({x}) / {m}LL) {op} ((({x}) %% {m}LL) {cmp} 0))"


/// Emit the construction of a standalone `sparse_index_t<RANK>` -- the sparse
/// twin of genCompoundIndexFromMask, keyed on the SparseKeysSource branch:
///
///   SkStatic entries -- the key table is a compile-time constant; emit it as a
///       braced vector literal. No runtime array is consulted (desync-proof).
///   SkDomain plan -- a closed form: one run of the last field per solution of the
///       outer ones.
///   SkRuntime keys   -- loop the named keys array (rank-1, std::tuple elements
///       for arity >= 2, plain integers for a rank-1 sparse) into the vector.
///       `keysName` is the resolved C++ name of that array. A coordinate held
///       as text goes in as its label's position (`label_positions`).
///
/// Key order is preserved verbatim in both branches (given order == iteration
/// order). The index is heap-allocated; duplicate keys throw at construction
/// (sparse_index_t's ctor). Caller owns dealloc registration.
let genSparseIndexFromKeys (source: SparseKeysSource) (keysName: string option) (rank: int) (idxName: string) : string list =
    // Keys known here are the same at every evaluation: the table is `static`, built
    // the first time the site runs, and each evaluation takes a share of it. (A map
    // in a kernel used to rebuild it, one hash node a key, for every outer cell.)
    let shared = $"sparse_index_t<{rank}>* {idxName} = nested_array_utilities::share_sparse_index(&{idxName}__table);"
    match source with
    | SkStatic entries ->
        let rows =
            entries
            |> List.map (fun e -> $$"""{ {{(e |> List.map string |> String.concat ", ")}} }""")
            |> String.concat ", "
        [ $$"""static sparse_index_t<{{rank}}> {{idxName}}__table("{{idxName}}", std::vector<std::array<size_t, {{rank}}>>{ {{rows}} });"""
          shared ]
    | SkDomain plan ->
        // Closed-form enumeration (docs/plans/structural/06): nested loops,
        // level k over [lo_k, hi_k] with the ends affine in the earlier
        // levels, pushing each solution in lex order -- the same order the
        // interpreter and the compile-time certificate produce. Exactly the
        // solutions are visited (plus an empty inner loop at a dead prefix
        // of an unprojected general bound); the box is never scanned.
        let r = plan.Levels.Length
        let var k = $"__d{k}"
        let affine (f: DomainAffine) =
            f.Coefs |> List.fold (fun acc (j, a) -> $"{acc} + {a}LL * {var j}") $"({f.Const}LL)"
            |> domainQuotientCpp f.Divisor
        let boundExpr (isLower: bool) (b: DomainBound) =
            let fn = if isLower then "std::max<int64_t>" else "std::min<int64_t>"
            match b |> List.map affine with
            | [] -> if isLower then "INT64_MIN" else "INT64_MAX"
            | first :: rest -> rest |> List.fold (fun acc t -> $"{fn}({acc}, {t})") first
        let last = r - 1
        let opens =
            List.take last plan.Levels |> List.mapi (fun k lvl ->
                let ind = String.replicate (k + 1) "    "
                $"{ind}for (int64_t {var k} = {boundExpr true lvl.Lo}; {var k} <= {boundExpr false lvl.Hi}; ++{var k}) {{")
        let ind = String.replicate r "    "
        let prefix = [ for k in 0 .. last - 1 -> $"(size_t){var k}" ] @ [ "0" ] |> String.concat ", "
        let closes = [ for k in last .. -1 .. 1 -> String.replicate k "    " + "}" ]
        let run = $"sparse_index_t<{rank}>::key_run"
        [ $"// enumerable domain {plan.Name}: {plan.Card} solution(s) in closed form, lex order (docs/plans/structural/06)"
          $"static sparse_index_t<{rank}> {idxName}__table(\"{idxName}\", []() {{"
          $"    std::vector<{run}> __runs;" ]
        @ opens
        @ [ $"{ind}const int64_t __lo = {boundExpr true plan.Levels[last].Lo}, __hi = {boundExpr false plan.Levels[last].Hi};"
            $"{ind}if (__lo <= __hi) __runs.push_back({{ {{ {{ {prefix} }} }}, __lo, __hi }});" ]
        @ closes
        @ [ "    return __runs;"
            "}());"
            shared ]
    | SkRuntime (_, labels) ->
        match keysName with
        | Some kn ->
            let labelsAt c = List.tryItem c labels |> Option.flatten
            let position c (cell: string) =
                if (labelsAt c).IsSome then $"{idxName}_labels{c}({cell})" else $"(size_t)({cell})"
            let entryInit =
                if rank = 1 then $$"""{ {{position 0 $"{kn}[__r]"}} }"""
                else
                    [ for c in 0 .. rank - 1 -> position c $"std::get<{c}>({kn}[__r])" ]
                    |> String.concat ", "
                    |> sprintf "{ %s }"
            [ for c in 0 .. rank - 1 do
                match labelsAt c with
                | Some (tag, texts) ->
                    let table = texts |> List.map escapeStringLit |> String.concat ", "
                    yield $$"""const nested_array_utilities::label_positions {{idxName}}_labels{{c}}({{escapeStringLit tag}}, { {{table}} });"""
                | None -> () ]
            @ [ $"std::vector<std::array<size_t, {rank}>> {idxName}_keys({kn}.extents[0]);"
                $"for (size_t __r = 0; __r < {kn}.extents[0]; __r++) {idxName}_keys[__r] = {entryInit};"
                $"sparse_index_t<{rank}>* {idxName} = new sparse_index_t<{rank}>(\"{idxName}\", std::move({idxName}_keys));" ]
        | None ->
            [ refusalErrorLine "" "SparseIdx: runtime keys variable not found in scope at codegen" ]

/// Where a callable's captured bindings get their C++ names when its body is
/// rendered (F8: one helper for what were sixteen hand folds in two variants).
/// The two policies are two different LEXICAL situations, not two styles:
type CaptureNamePolicy =
    /// The body is rendered as its OWN C++ function (a lifted callable, its
    /// std::function closure, a CUDA __global__ kernel): every capture is a
    /// PARAMETER of that function, declared under the capture's own name, so
    /// that name must replace whatever the enclosing scope called the
    /// binding.
    | CapturesAreParameters
    /// The body is rendered INLINE in the enclosing scope (a loop nest, a
    /// peel, a fused kernel, a row map): the binding is read where it lives,
    /// under the name that scope EMITTED for it -- a block-local `let k` is
    /// `__v<id>` there, not `k` -- so an id the map already knows keeps its
    /// name and the capture's source name only fills a gap. Overwriting here
    /// re-spells the binding to its source name: an undeclared identifier,
    /// or worse, a different binding of the same name (a module-level `k`).
    | EnclosingNamesWin

/// Extend `names` with `captures` under `policy` (see CaptureNamePolicy).
let withCaptureNames (policy: CaptureNamePolicy) (captures: CaptureInfo list) (names: Map<IRId, string>) : Map<IRId, string> =
    captures |> List.fold (fun (m: Map<IRId, string>) (c: CaptureInfo) ->
        match policy with
        // a deferred-module-value MARKER is no parameter (L22 (3)): the body names the
        // module binding and evaluates it privately, so its name stays the module's
        | CapturesAreParameters when isDeferredCaptureMarker c.Id -> m
        | CapturesAreParameters -> Map.add c.Id c.Name m
        | EnclosingNamesWin -> if Map.containsKey c.Id m then m else Map.add c.Id c.Name m) names

/// Whole-identifier-token occurrence test. For code already
/// rendered to text, where the question is whether it NAMES something: a
/// registered allocation in genFuncBody's fallthrough return (`return r;`,
/// `return std::make_tuple(r0, r1);`), a match arm's binder in its body. A
/// substring test would false-positive on `r_extents` or `rows`.
let containsIdentToken (text: string) (name: string) : bool =
    System.Text.RegularExpressions.Regex.IsMatch(
        text,
        "(?<![A-Za-z0-9_])" + System.Text.RegularExpressions.Regex.Escape(name) + "(?![A-Za-z0-9_])")

/// Resolve a capture to the C++ identifier naming it in the SCOPE where the
/// forwarding closure is emitted. A capture's `Name` is its SOURCE name,
/// correct for params/module-level bindings, but a block-local `let` is
/// renamed to `__v<id>` when its IRLet chain is flattened -- forwarding the
/// source name there would reference an undeclared identifier. Resolve
/// through the active name map (`names`/`ctx.VarNames`) and fall back to
/// the source name when unmapped.
let captureForwardName (names: Map<IRId, string>) (c: CaptureInfo) : string =
    Map.tryFind c.Id names |> Option.defaultValue c.Name

// GROUPED-CAPTURE FORWARDING.
//
// A `group_by` result is a row-pointer table (`Array<T*, 1>`, see
// genGroupByBinding) whose per-row lengths live OUTSIDE the value, in the
// driving `group_keys` binding's side state (`<gk>__ngroups`,
// `<gk>__offsets`). A lifted callable that captures one therefore needs
// three things the plain capture path cannot give it:
//
//   1. the row table typed as what it IS (`Array<T*, 1>&`) -- the IR rank-2
//      type would render `Array<T, 2>&`, which the call site's actual
//      `Array<T*, 1>` value cannot bind to;
//   2. the gk side state, forwarded as trailing hidden params (`size_t
//      __gk<id>__ngroups, const size_t* __gk<id>__offsets`), ONE pair per
//      DISTINCT gk across the captures -- the grouped-zip peel requires
//      co-grouped operands to resolve to the SAME stem, so two captures
//      grouped by one gk must share a pair;
//   3. a `ctx.GroupedArrays` seed in the callable's body context mapping the
//      capture's body-scope name to that stem, so every downstream consumer
//      (tryRaggedPeel, tryGroupedZipPeel, the peel-result extent sites)
//      resolves lengths exactly as it does in the frame that built the group.
//
// Parameter names and argument spellings agree by POSITION, not by text: the
// signature always spells the stem off the gk's VAR ID (`__gk<id>`), while a
// call site spells whatever the gk is named in ITS scope -- the emitted
// binding name where the gk is local (`__v<id>`/`gk`), or `__gk<id>` when the
// caller is itself a lifted callable holding the forwarded pair.
//
// Which capture is grouped comes from a module-level pre-pass
// (computeGroupedCaptureFacts): binding var id of a group_by result -> the
// gk binding's var id, harvested from `IRLet (id, IRGroupBy (_, IRVar gk), _)`
// in every function body plus module-level group_by bindings. HM
// specialization preserves body let ids (only param VarIds are remapped), so
// one fact set serves the original, the spec, and every lambda clone.
/// The emission state's `Facts.GroupedCaptureFacts` (CppEmission, CodeGenState.fs).
let groupedCaptureFactsCell () : Map<IRId, IRId> ref = (emission ()).Facts.GroupedCaptureFacts

let groupedCaptureGkOf (c: CaptureInfo) : IRId option =
    Map.tryFind c.Id (groupedCaptureFactsCell ()).Value

/// The C++ spelling of a gk's side-state stem in the CURRENT scope: the gk's
/// emitted name where it is in scope, `__gk<id>` (the forwarded-pair param
/// stem) where it is not.
let gkSidecarStem (names: Map<IRId, string>) (gkId: IRId) : string =
    match Map.tryFind gkId names with
    | Some n -> n
    | None -> $"__gk{gkId}"

/// Distinct gk ids across a callable's captures, in first-appearance order
/// (the order both the signature and every call site iterate).
let groupedCaptureGks (caps: CaptureInfo list) : IRId list =
    caps |> List.choose groupedCaptureGkOf |> List.distinct

/// Trailing hidden params carrying the gk side state, as (C++ type, name)
/// pairs -- the tail of CodeGen.captureParamDecls, which every declaration of
/// a lifted callable's signature renders.
let gkSidecarParams (caps: CaptureInfo list) : (string * string) list =
    groupedCaptureGks caps
    |> List.collect (fun gkId ->
        [ ("size_t", $"__gk{gkId}__ngroups")
          ("const size_t*", $"__gk{gkId}__offsets") ])

/// The trailing hidden parameter of a closure that points a captured array of its maker
/// at another one (Facts.FrameTargets): the arrays its maker holds to the end of the
/// call (`frame_pools`), as a (C++ type, name) pair. The name is the same everywhere, so
/// it is the argument too.
let framePoolsParam (caps: CaptureInfo list) : (string * string) list =
    let targets = (emission ()).Facts.FrameTargets.Value
    if caps |> List.exists (fun c -> targets.ContainsKey c.Id) then [ ("nested_array_utilities::frame_pools*", "__fr_pools") ] else []

/// Capture ARGUMENTS at a call/wrapper site: the regular captures resolved
/// through the active name map, then the gk side-state pairs in the same
/// order the signature declares them.
let captureForwardArgs (names: Map<IRId, string>) (caps: CaptureInfo list) : string list =
    // A `.stream` capture forwarded from a scope that does not materialize it
    // names an array no C++ declaration carries: forward the deferred refusal
    // sentinel instead (CodeGenState, "STREAMED VALUES NEVER REACH C++").
    // a deferred-module-value MARKER is never forwarded (L22 (3)): the callee's body
    // evaluates the map privately where its executing statement uses it
    let caps = caps |> List.filter (fun c -> not (isDeferredCaptureMarker c.Id))
    (caps |> List.map (fun c ->
        let n = captureForwardName names c
        match streamedValueSentinel c.Id n with
        | Some sentinel -> sentinel
        | None ->
        // ... and a capture of a DEFERRED map nothing stored (gap G279)
        match deferredCaptureSentinel c.Id n with
        | Some sentinel -> sentinel
        | None -> n))
    @ (groupedCaptureGks caps
       |> List.collect (fun gkId ->
           let stem = gkSidecarStem names gkId
           [ $"{stem}__ngroups"; $"{stem}__offsets" ]))
    @ (framePoolsParam caps |> List.map snd)

/// The pre-pass behind groupedCaptureGkOf: every `let <id> = group_by(_, gk)`
/// in any function body (and any module-level group_by binding) contributes
/// id -> gk's var id. Installed by genModule/genModuleSplit alongside the
/// other module-level fact caches.
let computeGroupedCaptureFacts (modul: IRModule) : Map<IRId, IRId> =
    let acc = System.Collections.Generic.Dictionary<IRId, IRId>()
    let strip e = match e with IRCompute inner -> inner | e -> e
    let note (id: IRId) (v: IRExpr) =
        match strip v with
        | IRGroupBy (_, gkE) ->
            (match strip gkE with
             | IRVar (gkId, _) -> acc[id] <- gkId
             | _ -> ())
        | _ -> ()
    let walkBody (b: IRExpr) =
        iterIRExpr (fun e ->
            match e with
            | IRLet (id, v, _) -> note id v
            | _ -> ()) b
    for bind in modul.Bindings do
        note bind.Id bind.Value
        walkBody bind.Value
    for f in modul.Functions do
        walkBody f.Body
    // G90: a per-group map over a grouped value (its result keeps the member
    // axis) is a grouped value over the SAME grouping, so a callable capturing
    // it needs that grouping's sidecar too. Transitive (a map of a map).
    // A COPY of a grouped value (`let h2 = h`, the grouped-copy arm) carries
    // its grouping too. Iterated to convergence (a chain of maps and copies).
    let changed = ref true
    let rec spineTail (e: IRExpr) = match e with IRLet (_, _, rest) -> spineTail rest | t -> t
    let derived (id: IRId) (v: IRExpr) =
        if not (acc.ContainsKey id) then
            // a BLOCK whose value is a grouped let (`let h = { let t = <map>; t }`)
            // carries that grouping too
            match strip (spineTail v) with
            | IRApplyCombinator info ->
                (match info.Arrays, info.OutputType with
                 | [ IRVar (src, _) ], ArrayElem oa
                     when acc.ContainsKey src
                          && oa.IndexTypes |> List.exists (fun ix -> ix.IxKind = IxKGroupMember) ->
                     acc[id] <- acc[src]
                     changed.Value <- true
                 | _ -> ())
            | IRVar (src, ArrayElem at)
                when acc.ContainsKey src
                     && at.IndexTypes |> List.exists (fun ix -> ix.IxKind = IxKGroupMember) ->
                acc[id] <- acc[src]
                changed.Value <- true
            | _ -> ()
    while changed.Value do
        changed.Value <- false
        for bind in modul.Bindings do
            derived bind.Id bind.Value
            iterIRExpr (fun e -> match e with IRLet (id, v, _) -> derived id v | _ -> ()) bind.Value
        for f in modul.Functions do
            iterIRExpr (fun e -> match e with IRLet (id, v, _) -> derived id v | _ -> ()) f.Body
    acc |> Seq.map (fun kv -> (kv.Key, kv.Value)) |> Map.ofSeq

/// EXTENTS-ONLY GROUP_BY: which group_by bindings never have their VALUES read.
///
/// A grouped array's only legal consumers are ragged peels, and a peel whose
/// kernel touches its row solely through `extents(row)` reads the row's LENGTH
/// -- which the emitter computes from the gk offsets, not from the gathered
/// buffer. So if EVERY use of a group_by result is such a peel, the gather is
/// dead: `genGroupByBinding` still emits the row-pointer table (the peel indexes
/// it to build each RaggedRow) but skips the
/// per-group `new[]` and the O(n) copy, leaving the rows null. That is legal --
/// the pointer is read, never dereferenced -- and `delete[] nullptr` is a no-op,
/// so teardown is unchanged.
///
/// The user-facing point: `extents(gk)` is the direct spelling for per-group
/// sizes, and this makes the older `method_for(group_by(v, gk)) <@> lambda(r) ->
/// extents(r)` cost the same, so nobody has to know which one is fast.
///
/// FAIL-SAFE. The walk marks a binding BAD on any occurrence it cannot classify,
/// and only the classified-good set survives; an unrecognised use therefore
/// keeps the gather. Both directions are pinned (sql-group-by/043).
let computeExtentsOnlyGroupBys (modul: IRModule) : Set<IRId> =
    let strip e = match e with IRCompute inner -> inner | e -> e
    // Every id bound to a group_by, module-level or inside a body.
    let groupByIds = System.Collections.Generic.HashSet<IRId>()
    let noteBind (id: IRId) (v: IRExpr) =
        match strip v with IRGroupBy _ -> groupByIds.Add id |> ignore | _ -> ()
    for bind in modul.Bindings do
        noteBind bind.Id bind.Value
        iterIRExpr (fun e -> match e with IRLet (id, v, _) -> noteBind id v | _ -> ()) bind.Value
    for f in modul.Functions do
        iterIRExpr (fun e -> match e with IRLet (id, v, _) -> noteBind id v | _ -> ()) f.Body
    if groupByIds.Count = 0 then Set.empty else

    // A kernel is extents-only when its SOLE parameter is reached exclusively
    // through IRExtent. Counting works because iterIRExpr visits the IRExtent
    // node and its IRVar child both, so a row read any other way lifts `total`
    // without lifting `underExtent`.
    let kernelExtentsOnly (kernel: IRExpr) : bool =
        match resolveCallable kernel with
        | Some c when c.Params.Length = 1 ->
            let pid = c.Params[0].VarId
            let mutable total = 0
            let mutable underExtent = 0
            iterIRExpr (fun e ->
                match e with
                | IRVar (i, _) when i = pid -> total <- total + 1
                | IRExtent (IRVar (i, _), _) when i = pid -> underExtent <- underExtent + 1
                | _ -> ()) c.Body
            total > 0 && total = underExtent
        | _ -> false

    // Sole grouped operand of a peel: co-iteration (Arrays > 1) binds rows from
    // several tables and is never elided.
    let soleGroupedOperand (info: ApplyInfo) : IRId option =
        match info.Arrays |> List.map strip with
        | [IRVar (gid, _)] when groupByIds.Contains gid -> Some gid
        | _ -> None

    // `bad` = the binding has at least one use that could read VALUES.
    //
    // Structural walk, not a count: an extents-only peel mentions its operand in
    // BOTH `Loop` and `Arrays`, so those subtrees are skipped wholesale rather
    // than tallied. Every other route to an `IRVar` naming a group_by marks it,
    // which is what makes the default "gather". The kernel is still walked -- it
    // is an IRVar naming a callable, and the callable's BODY is visited via
    // modul.Functions.
    let bad = System.Collections.Generic.HashSet<IRId>()
    // ExprShape is TOTAL (a leaf yields an empty child list), so it is the last
    // arm and needs no fallback after it.
    let rec scan (e: IRExpr) =
        match e with
        | IRApplyCombinator info ->
            (match soleGroupedOperand info with
             | Some _ when kernelExtentsOnly info.Kernel -> scan info.Kernel
             | _ -> (match e with ExprShape (cs, _) -> cs |> List.iter scan))
        | IRVar (i, _) when groupByIds.Contains i -> bad.Add i |> ignore
        | ExprShape (cs, _) -> cs |> List.iter scan
    for bind in modul.Bindings do scan bind.Value
    for f in modul.Functions do scan f.Body
    // The AUTO-PRINT is a consumer too: a printed top-level grouped array
    // shows its rows' VALUES (genPrintStatements, via the grouping's offsets),
    // so its gather is live. Only a binding the print selection leaves out
    // (`--print`, BLADE_PRINT) -- or one inside a function body, which is
    // never printed -- can still lose its gather to the rule above.
    let selection = printSelection ()
    for bind in modul.Bindings do
        match strip bind.Value with
        | IRGroupBy _ when (match selection with None -> true | Some names -> Set.contains bind.Name names) ->
            bad.Add bind.Id |> ignore
        | _ -> ()
    // Elidable is exactly the COMPLEMENT of `bad`, which is why a group_by
    // nothing consumes at all is elided too: its gather is dead for the same
    // reason, just more obviously. (Tracking the extents-only peels positively
    // and intersecting would exclude that case for no benefit -- an unused
    // binding has no use to classify, not an unclassifiable one.)
    Set.ofSeq groupByIds - Set.ofSeq bad

/// The emission state's `Facts.ExtentsOnlyGroupBys` (CppEmission, CodeGenState.fs).
let extentsOnlyGroupBysCell () : Set<IRId> ref = (emission ()).Facts.ExtentsOnlyGroupBys

/// The emission state's `Tables.GroupedBindings` (CppEmission, CodeGenState.fs).
let groupedBindingsCell () : Map<IRId, string * string> ref = (emission ()).Tables.GroupedBindings

let noteGroupedBinding (id: IRId) (cppName: string) (gkName: string) : unit =
    let cell = groupedBindingsCell ()
    cell.Value <- Map.add id (cppName, gkName) cell.Value

/// The emission state's `Tables.GroupRowMaps` (CppEmission, CodeGenState.fs).
let groupRowMapsCell () : Map<string, string> ref = (emission ()).Tables.GroupRowMaps

let noteGroupRowMap (cppName: string) (gkName: string) : unit =
    let cell = groupRowMapsCell ()
    cell.Value <- Map.add cppName gkName cell.Value

/// The grouping a just-emitted row map named `cppName` reads its lengths from,
/// CONSUMED (a later binding of the same C++ name in another scope must not
/// inherit it).
let tryGroupRowMap (cppName: string) : string option =
    let cell = groupRowMapsCell ()
    match Map.tryFind cppName cell.Value with
    | Some gk -> cell.Value <- Map.remove cppName cell.Value; Some gk
    | None -> None

// CLOSURE VALUES CAPTURE BY VALUE.
//
// A lifted callable takes its captures as trailing `T&` parameters, and a
// closure VALUE over it (a lambda in value position, `let f = lambda ...`)
// is a C++ lambda forwarding them. That closure used to capture `[&]`, which
// is only sound while the closure is used inside the frame that owns the
// captured locals. A closure RETURNED from a function -- `function mk(i) =
// lambda(j) -> i * 10 + j` -- outlived `mk`'s frame and read a dead `i`: the
// compiled lane printed 3 for `mk(2)(3)` where the interpreter printed 23.
//
// A captured binding that is never REBOUND after its definition has one
// value for its whole life, so copying it into the closure is the same
// program as referring to it, and the copy survives any frame. Copying is the
// default: the clause is `[=] ... mutable` (`mutable` because the lifted
// signature binds each capture to a non-const `T&`, which the copy then
// satisfies). An array capture copies the `Array<>` WRAPPER -- a data pointer
// and an extents pointer, not the cells -- and its storage is already kept
// alive past the frame: computeScopeEscapes pins every captured binding
// ("Seed 2 -- captures"), so a closure never reads a freed pool.
//
// A REBOUND capture (`n = n + k`, written by the closure or by its scope)
// is taken by reference: copying it would give the closure its own `n`,
// silently diverging from the interpreter's shared cell (Interp/Value.fs
// VClosure). The mode is chosen PER NAME (gap G778), by where `n` lives:
//
//   - `n` a LOCAL: the type checker keeps the closure inside the scope of `n`
//     (TypeCheckValidate.collectMutCaptureEscapes, BL4005): it may be called,
//     used as a kernel, or let-bound, but never returned, stored, or passed
//     where it could be kept. Everything it captures outlives it, and the
//     clause is `[&]`.
//   - `n` a MODULE binding: it lives as long as the program, so the checker
//     lets the closure escape -- and only `n` may be a reference then. The
//     other captures (the maker's parameters and lets) die with the maker's
//     frame and are copied as above: `[=, &n = n] ... mutable`. The
//     init-capture spells one reference for a main() local, a namespace-scope
//     object (which a plain `&n` may not name) and a lifted callable's `T& n`
//     parameter (the reference is to the object, not to the parameter).
//     One `[&]` for the whole closure read a dead `k` in
//     `function mk(k) = lambda(x) -> x * k + base` once `base` was reassigned.
//
// Element writes into an ARRAY (`a(i) = v`) are not rebinds -- the copied
// wrapper shares the cells -- so they leave a capture copyable.
//
// The consumer-local `__wrap_<id>` closures (genCallableWrapper) keep `[&]`
// unconditionally: they are generated by a loop emitter, named by nothing but
// that emitter, and dead before the statement that declared them ends.
/// The emission state's `Facts.ReboundVarIds` (CppEmission, CodeGenState.fs).
let reboundVarIdsCell () : Set<IRId> ref = (emission ()).Facts.ReboundVarIds

/// The C++ type a let of a block or a function body is declared with: `auto`, but for a
/// function variable that some assignment REBINDS. Every closure has a C++ type of its own, and
/// a variable declared with the first one's takes no other (BL9002, gap G1463): it is a
/// `std::function`, as a module binding of a function is.
let letDeclType (id: IRId) (value: IRExpr) : string =
    match inferExprType value with
    | FuncElem _ as t when (reboundVarIdsCell ()).Value.Contains id -> irTypeToCpp t
    | _ -> "auto"

/// The emission state's `Facts.FunctionParamIds` (CppEmission, CodeGenState.fs).
let functionParamIdsCell () : Set<IRId> ref = (emission ()).Facts.FunctionParamIds

let computeFunctionParamIds (modul: IRModule) : Set<IRId> =
    modul.Functions
    |> List.filter (fun f -> not (f.Name.StartsWith "__lambda"))
    |> List.collect (fun f -> f.Params |> List.map _.VarId)
    |> Set.ofList

/// Every binding id some assignment REBINDS: the root of an assignment
/// target, unless the target lies inside an element of an array (a store into
/// cells a copied wrapper shares). A struct field write rebinds its root --
/// the struct is copied by value.
let computeReboundVarIds (modul: IRModule) : Set<IRId> =
    let acc = System.Collections.Generic.HashSet<IRId>()
    // The binding a store REBINDS, walking through fields; None once the walk
    // passes an array subscript (the store lands in shared cells). The type
    // checker's twin (TypeCheckValidate.collectMutCaptureEscapes, storeRoot)
    // must judge at least the local ones rebound: it refuses the escapes that
    // `[&]` cannot survive. A tuple member is stored in its tuple, so a
    // store through `t[0].x` rebinds `t`, as the twin's TExprTupleIndex arm says.
    // WALKER: spine -- follows an assignment target's chain (field, tuple projection, non-array subscript) to the binding it rebinds; default None = "rebinds no captured binding": the store lands in array cells a copied wrapper shares, or the root is an IRParam (no closure captures it by id), or the target is one renderAssignExpr refuses (LVOther), so a by-value capture never misses a write
    let rec storeRoot (e: IRExpr) =
        match e with
        | IRVar (id, _) -> Some id
        | IRFieldAccess (b, _) -> storeRoot b
        | IRTupleProj (b, _, _) -> storeRoot b
        | IRIndex (b, _, _) ->
            (match inferExprType b with
             | ArrayElem _ -> None
             | _ -> storeRoot b)
        | _ -> None
    let visit (e: IRExpr) =
        match e with
        | IRAssign (target, _) -> storeRoot target |> Option.iter (acc.Add >> ignore)
        | _ -> ()
    for b in modul.Bindings do iterIRExpr visit b.Value
    for f in modul.Functions do iterIRExpr visit f.Body
    Set.ofSeq acc

/// The emission state's `Facts.ReboundLocalIds` (CppEmission, CodeGenState.fs).
let reboundLocalIdsCell () : Set<IRId> ref = (emission ()).Facts.ReboundLocalIds

/// The bindings of `rebound` that a let inside a function body or inside a module
/// binding's value introduces. One this misses is captured by name, which is
/// right for a local too: the set only keeps `[&]` where the checker made it sound.
let computeReboundLocalIds (modul: IRModule) (rebound: Set<IRId>) : Set<IRId> =
    if Set.isEmpty rebound then Set.empty else
    let acc = System.Collections.Generic.HashSet<IRId>()
    let visit (e: IRExpr) =
        match e with
        | IRLet (id, _, _) when rebound.Contains id -> acc.Add id |> ignore
        | _ -> ()
    for b in modul.Bindings do iterIRExpr visit b.Value
    for f in modul.Functions do iterIRExpr visit f.Body
    Set.ofSeq acc

/// The capture clause and lambda specifier of a closure VALUE whose C++ body is
/// `body` over these captures, each with the C++ name it has where the closure is
/// formed: `("[=]", " mutable")` when none is rebound, `("[&]", "")` when a rebound
/// one is a local (the closure stays in its scope) or when all of them are rebound
/// module bindings, else `("[=, &n = n]", " mutable")` with the rebound names the
/// body spells (see CLOSURE VALUES CAPTURE BY VALUE).
let closureValueCaptureOf (body: string) (caps: (IRId * string) list) : string * string =
    let rebound = (reboundVarIdsCell ()).Value
    let locals = (reboundLocalIdsCell ()).Value
    let (shared, copied) = caps |> List.partition (fun (id, _) -> Set.contains id rebound)
    if List.isEmpty shared then ("[=]", " mutable")
    elif List.isEmpty copied || shared |> List.exists (fun (id, _) -> Set.contains id locals) then ("[&]", "")
    else
        // Only a name the body spells is captured: a composition's operand may
        // share a binding this scope has no name for (the operand holds it).
        let names = shared |> List.map snd |> List.distinct |> List.filter (containsIdentToken body)
        let refs = names |> List.map (fun n -> $", &{n} = {n}") |> String.concat ""
        ($"[={refs}]", " mutable")

/// Does a closure value over these captures share the arrays of the function being
/// rendered (gap G641)? The function may return it, or a copy of it, so its `frame_pools` is
/// counted (`__fr_own`, Facts.ClosureFrames) and the closure captures one more owner; the
/// last copy frees the arrays, wherever it was kept.
let private sharesArrays (caps: CaptureInfo list) : bool =
    (emission ()).Scope.FramePools |> Option.exists _.Shared
    && caps |> List.exists (fun c -> not (Blade.Optimize.holdsNoStorage c.Type))

/// `closureValueCaptureOf` for a forwarding closure over a lifted callable's
/// captures; `args` is the argument text it forwards (`captureForwardArgs`). A
/// grouped capture's gk side state is captured beside it, by value.
let closureValueCapture (names: Map<IRId, string>) (args: string) (caps: CaptureInfo list) : string * string =
    let (clause, spec) =
        closureValueCaptureOf args
            ((caps |> List.map (fun c -> (c.Id, captureForwardName names c)))
             @ (groupedCaptureGks caps |> List.map (fun gk -> (gk, gkSidecarStem names gk))))
    if sharesArrays caps && clause.StartsWith "[=" then ($"{clause.TrimEnd(']')}, __fr_own = __fr_own]", spec) else (clause, spec)

/// The call `text` a closure value over `callable` makes. A closure it returns reads the
/// same arrays, and shares them too (gap G641).
let closureValueCall (callable: IRCallable) (text: string) : string =
    match stripUnits callable.RetType with
    | FuncElem _ when sharesArrays callable.Captures -> $"nested_array_utilities::keep_alive({irTypeToCpp callable.RetType}({text}), __fr_own)"
    | _ -> text

/// A function of one argument held as a VALUE: a function-typed parameter, a closure a call returned.
let isCellFunctionValue (fn: IRExpr) : bool =
    match stripUnits (inferExprType fn) with
    | FuncElem ([ _ ], _) -> true
    | _ -> false

/// What a `sort` key and a `mask` predicate may be: a known callable of one parameter, or such a value.
let isCellFunction (fn: IRExpr) : bool =
    match resolveCallable fn with
    | Some callable -> callable.Params.Length = 1
    | None -> isCellFunctionValue fn

let cellFunctionRefusal (op: string) : string =
    let role = if op = "sort" then "key" else "predicate"
    $"{op}: the {role} is not a function of one cell"

/// Wrapper-emission helper: a local C++ closure mediating between a lifted
/// function's signature (regular + capture params) and a consumer's expected
/// shape (regular params only), so `IRVar(callable.Id, funcType)` can stand in
/// wherever the callable is called with just its regular params.
///
/// Shape: `auto __wrap_<id>_<suffix> = [&](P1 p1, P2 p2) { return <fnName>(p1, p2, c1, c2); };`
///
/// Captures are hidden from the wrapper's signature and forwarded by reference
/// via `[&]`, matching the `T& cap_name` capture-param signature `genFuncDef`
/// emits on the lifted side. `[&]` is sound HERE (unlike a closure value --
/// closureValueCapture) because the wrapper is consumer-local: the emitter
/// that asked for it is its only user, within the statement it emits. Resolved
/// through `names` (`captureForwardName`) so
/// a renamed block-local `let` (`__v<id>`) forwards its EMITTED identifier.
///
/// Return type is `auto`: avoids computing an explicit type for IRTInfer/
/// synthesized RetTypes and handles void returns for free (C++14 deduces void).
///
/// Wrapper name = callable id + caller-supplied suffix, to disambiguate one
/// callable referenced from multiple consumer sites in the same C++ scope
/// (suffix is typically the let binding's name or a fresh counter; pass "" when
/// the caller guarantees a single emission per scope).
///
/// Returns (code lines, wrapper name); callers prepend the lines and use the
/// name wherever they'd otherwise inline the lambda body.
let genCallableWrapper (names: Map<IRId, string>) (suffix: string) (callable: IRCallable) : string list * string =
    let safeName = sanitizeCppName callable.Name
    let wrapperName =
        if suffix = "" then $"__wrap_{callable.Id}"
        else $"__wrap_{callable.Id}_{suffix}"
    let paramSig =
        callable.Params
        |> List.map (fun p ->
            match p.Type with
            | ArrayElem arr -> $"{(cppArrayTypeStr arr)} {p.Name}"
            | _ -> $"{(irTypeToCpp p.Type)} {p.Name}")
        |> String.concat ", "
    let regularArgs = callable.Params |> List.map (_.Name)
    // (a kernel that hands up what it returns, handUpParams: nobody holds arrays through a wrapper)
    let noHolder = if (emission ()).Facts.HandsUp.Value.Contains callable.Id then [ "nullptr" ] else []
    let captureArgs = captureForwardArgs names callable.Captures @ noHolder
    let allArgs = (regularArgs @ captureArgs) |> String.concat ", "
    // A `where repro` kernel is a noinline function (BLADE_REPRO_FN), so a fold paid a call for every cell. Inside a
    // function that carries the same attribute a kernel that IS one operation on its two parameters is written out: one
    // rounding either way, and with contraction off around it nothing can fuse with it.
    let oneOperation =
        match callable.Params, callable.Body with
        | [ p0; p1 ], IRBinOp (_, (IRAdd | IRMul as op), IRVar (a, _), IRVar (b, _), _)
            when callable.IsRepro && callable.Captures.IsEmpty && (emission ()).Unit.ReproAttrDepth.Value > 0
                 && a = p0.VarId && b = p1.VarId
                 && (match stripUnits p0.Type, stripUnits p1.Type with
                     | IRTScalar (ETFloat64 | ETFloat32 as x), IRTScalar y -> x = y
                     | _ -> false) ->
            let opStr = if op = IRAdd then "+" else "*"
            Some $"({p0.Name} {opStr} {p1.Name})"
        | _ -> None
    let result = oneOperation |> Option.defaultValue $"{safeName}({allArgs})"
    let code =
        [$$"""auto {{wrapperName}} = [&]({{paramSig}}) { return {{result}}; };"""]
    (code, wrapperName)

/// The emission state's `Facts.FreshReturnFacts` (CppEmission, CodeGenState.fs).
let freshReturnFactsCell () : Map<IRId, FreshReturn> ref = (emission ()).Facts.FreshReturnFacts

/// The emission state's `Tables.GroupingStaticRows` (CppEmission, CodeGenState.fs).
let groupingStaticRowsCell () : Map<IRId, int64> ref = (emission ()).Tables.GroupingStaticRows

let noteGroupingStaticRows (id: IRId) (n: int64) : unit =
    let cell = groupingStaticRowsCell ()
    cell.Value <- Map.add id n cell.Value

/// The fresh-return fact for whatever callable an expression in callee position
/// resolves to (module function or synthetic). Unresolvable => NotFresh.
let freshReturnOf (calleeExpr: IRExpr) : FreshReturn =
    match resolveCallable calleeExpr with
    | Some c -> (freshReturnFactsCell ()).Value |> Map.tryFind c.Id |> Option.defaultValue NotFresh
    | None -> NotFresh

/// Flatten a body's nested IRLet chains into (id, value) pairs plus the residual
/// return expression. Deliberately a verbatim mirror of genFuncBody's local
/// `deepUnroll`, including the nested-value hoist: the escape analysis must see
/// EXACTLY the statement list codegen will emit, or an allocation could land in a
/// frame whose escape set was computed from a different shape.
// WALKER: spine -- verbatim mirror of genFuncBodyWith's deepUnroll over the IRLet chain; default ([], expr) = "end of the chain", safe because the escape analysis must see exactly the statement list codegen emits, and it does
let rec deepUnrollBody (expr: IRExpr) : (IRId * IRExpr) list * IRExpr =
    match expr with
    | IRLet (id, value, body) ->
        let (innerLets, innerFinal) = deepUnrollBody value
        let (restLets, restFinal) = deepUnrollBody body
        match innerLets with
        | [] -> ((id, value) :: restLets, restFinal)
        | _ -> (innerLets @ [(id, innerFinal)] @ restLets, restFinal)
    | _ -> ([], expr)

/// A two-level ragged or dependent-index array type: `Ragged<T>` in C++.
let internal isTwoLevelRagged (at: IRArrayType) : bool =
    at.IndexTypes.Length = 2 && (isRaggedArrayType at || isDepIdxArrayType at)

/// Is this forced map the ragged peel's elementwise form (CodeGenCuda.
/// genRaggedElementwisePeel; its dispatch, tryApplyRaggedPeel, restated)? One
/// ragged operand that is not a grouping, a ragged result, a kernel of one
/// parameter. That form makes one pool and one row table, `rows[g] = pool +
/// offsets[g]` with `offsets[0] = 0`, so row 0 starts the pool; it BORROWS the
/// operand's extents, lens and offsets. A map over a `group_by` result gives
/// each row a block of its own and is not this form.
let internal isRaggedRows (at: IRArrayType) : bool =
    at.IndexTypes.Length = 2
    && at.IndexTypes[0].IxKind <> IxKGroupOuter
    && (isRaggedFamilyKind at.IndexTypes[1].IxKind || at.IndexTypes[1].IxKind = IxKDepInner)

let private raggedMapOwnsOnePool (info: ApplyInfo) : bool =
    match info.ArrayTypes, info.OutputType with
    | [ operand ], ArrayElem out when info.Arrays.Length = 1 && isRaggedRows operand && isRaggedRows out ->
        (match resolveCallable info.Kernel with
         | Some k -> k.Params.Length = 1
         | None -> false)
    | _ -> false

/// A value of this type names no array and no function: scalars, and tuples,
/// structs and sum types of those (gap G711). `arraysToo`: a type whose arrays are
/// allowed, their cells judged the same way (see blockReleases). A type that holds
/// itself answers no.
let namesNoStorage (arraysToo: bool) (ty: IRType) : bool =
    let rec go (seen: Set<string>) (t: IRType) =
        Blade.Optimize.holdsNoStorage t
        || (match stripUnits t with
            | ArrayElem at -> arraysToo && go seen at.ElemType
            | IRTTuple ts -> ts |> List.forall (go seen)
            | IRTNamed n when not (seen.Contains n) ->
                (match IR.tryLookupStructFieldsByName n |> Option.orElseWith (fun () -> IR.tryLookupPayloadsByName n) with
                 | Some parts -> parts |> List.forall (fun (_, part) -> go (seen.Add n) part)
                 | None -> false)
            | _ -> false)
    go Set.empty ty

/// Is this a computed `<|>`, `<|:>`, `guard` or `sequence` whose cells are copied into
/// one plain dense pool, under a table of lengths of its own (genComputeChoiceBinding
/// and its neighbours)? Nothing in it refers to an operand then. (IR.isFreshPoolFormWith,
/// which the optimizer shares, says no to these forms as they stand uncomputed.)
let forcedChoiceOwnsItsPool (e: IRExpr) : bool =
    match e with
    | IRCompute inner when not (Blade.IRLift.isArrayStage e) ->
        (match Blade.IRLift.stripComputes inner with
         | IRChoice _ | IRFallback _ | IRGuard _ | IRSequence _ ->
             let ty = stripUnits (inferExprType e)
             isPlainDensePool ty
             && (match ty with ArrayElem at -> namesNoStorage false at.ElemType | _ -> false)
         | _ -> false)
    | _ -> false

/// The stages of a `<$>` over an array, the first one applied first, and the form
/// they stand on (gap G628: `f <$> c |> compute`); None for anything else.
let arrayStageParts (e: IRExpr) : (IRExpr list * IRExpr) option =
    // WALKER: spine -- the stages of a `<$>`, through compute; default = the form they stand on, which each asker names
    let rec go (stages: IRExpr list) (x: IRExpr) =
        match x with
        | IRCompute y -> go stages y
        | IRFunctorMap (f, y) -> go (f :: stages) y
        | form -> (stages, form)
    if Blade.IRLift.isArrayStage e then Some (go [] e) else None

/// Is this let a stored array, which a stage over its NAME maps cell by cell
/// (CodeGenBinding.genComputeBinding's concrete-array arm)?
let private isStoredLet (scopeLets: (IRId * IRExpr) list) (src: IRId) : bool =
    scopeLets |> List.exists (fun (id, value) ->
        id = src
        && (match value with
            | IRCompute (IRVar _) -> false
            | IRCompute _ | IRArrayLit _ -> true
            | _ -> false))

/// Does a `<$>` stage over an array store its cells in a pool, and an extents
/// table, of its own? Over a stored let of the scope it is an ordinary map of that
/// array; over a map it is folded into the map's kernel (IR.composeFunctorWrappers)
/// and stores what the map alone would. Over a choice, a guard, a composition or a
/// deferred name the result may borrow an operand's extents: false.
let stageOwnsItsPool (scopeLets: (IRId * IRExpr) list) (e: IRExpr) : bool =
    match arrayStageParts e with
    | Some (_, IRVar (src, _)) -> isStoredLet scopeLets src
    | Some (_, (IRApplyCombinator _ as map)) -> isFreshPoolFormWith (fun _ -> false) map
    | _ -> false

/// Is this composition two scalar stages over one ragged array (gap G628)? Each
/// stage is then the ragged peel's elementwise map (genComposeApply), so the result
/// is one pool under one row table, over the operand's static length tables; the
/// first stage's array is the emitting scope's.
let isRaggedPipeline (info: ComposeApplyInfo) : bool =
    match info.InputArrays |> List.map (inferExprType >> stripUnits), stripUnits info.OutputType with
    | [ ArrayElem operand ], ArrayElem out -> isRaggedRows operand && isRaggedRows out
    | _ -> false

/// Is this arm of a returned choice a call written in one piece: its arguments are
/// names, literals, numbers computed from them, and calls of the same kind? (One that
/// needs statements is made into a function of its own first, CodeGenReturns.)
let rec isPlainCallArm (a: IRExpr) : bool =
    StackGuard.check "returned choice" Blade.Ast.noSpan
    // WALKER: whitelist -- one argument: names, literals, scalar arithmetic and calls; default false = "needs statements", safe because the choice is then not proved and the caller frees nothing
    let rec plain (x: IRExpr) =
        match x with
        | IRVar _ | IRParam _ | IRLit _ -> true
        | IRBinOp (IRElementwise, _, l, r, _) -> (inferExprType x).IsIRTScalar && plain l && plain r
        | IRUnaryOp (_, y) -> (inferExprType x).IsIRTScalar && plain y
        | IRApp _ -> isPlainCallArm x
        | _ -> false
    match a with
    | IRApp (IRVar _, args, _) -> args |> List.forall plain
    | _ -> false

/// The arms of a returned `if` or match: names, and calls written in one piece. A name
/// a pattern binds is a part of what was matched, which the choice does not follow.
// WALKER: whitelist -- the arms of a returned choice; default None = "an arm that is neither a name nor a plain call", safe because no copy is made and the caller then frees nothing
let rec private copiedChoiceArms (a: IRExpr) : IRExpr list option =
    StackGuard.check "returned choice" Blade.Ast.noSpan
    match a with
    | IRVar _ | IRParam _ -> Some [ a ]
    | IRApp _ when isPlainCallArm a -> Some [ a ]
    | IRIf (_, x, y) -> Option.map2 (@) (copiedChoiceArms x) (copiedChoiceArms y)
    | IRMatch (_, cases) when not cases.IsEmpty ->
        cases |> List.map (fun c ->
            copiedChoiceArms c.Body |> Option.filter (fun arms ->
                let bound = patternBoundIds c.Pattern
                arms |> List.forall (function IRVar (id, _) -> not (bound.Contains id) | _ -> true)))
        |> List.reduce (Option.map2 (@))
    | _ -> None

/// May this name be one of the `mut` parameters `lent`, or part of one? A let is, when
/// its value names one and makes no array of its own.
/// (A name bound inside an arm counts too: `if k > 0 then { let r = m(k); held = r } ..`.)
let mayBeLentWith (lent: Set<IRId>) (ownedCall: IRExpr -> bool) (scopeLets: (IRId * IRExpr) list) (id: IRId) : bool =
    let everyLet =
        lazy (
            let nested = ResizeArray<IRId * IRExpr>()
            for (_, v) in scopeLets do iterIRExpr (fun n -> match n with IRLet (id, w, _) -> nested.Add ((id, w)) | _ -> ()) v
            scopeLets @ List.ofSeq nested)
    let rec mayBeLent (seen: Set<IRId>) (id: IRId) =
        StackGuard.check "returned choice" Blade.Ast.noSpan
        lent.Contains id
        || (not (seen.Contains id)
            && (let seen = seen.Add id
                let names (v: IRExpr) = v |> existsIRExpr (function IRVar (i, _) -> mayBeLent seen i | IRParam _ -> true | _ -> false)
                (match resolveCallable (IRVar (id, IRTUnit)) with
                 | Some c -> c.Captures |> List.exists (fun cap -> mayBeLent seen cap.Id)
                 | None -> false)
                || everyLet.Force() |> List.exists (fun (l, v) ->
                    (l = id && not (isFreshPoolFormWith (fun _ -> false) v || (v.IsIRAppAt && ownedCall v)) && names v)
                    || (v |> existsIRExpr (function IRAssign (LVVar t, r) when t = id -> names r | _ -> false)))))
    not lent.IsEmpty && mayBeLent Set.empty id

/// May an arm of a returned choice, a name, be a `mut` parameter handed back?
let private armHandsBackLent (ownedCall: IRExpr -> bool) (scopeLets: (IRId * IRExpr) list) (arm: IRExpr) : bool =
    let lent = (emission ()).Facts.LentParamIds.Value
    not lent.IsEmpty && (match arm with IRVar (id, _) -> mayBeLentWith lent ownedCall scopeLets id | _ -> true)

/// A returned `if` over arrays the body copies (ragged ones: gaps G625, G640;
/// keyed ones: G527; dense ones: G706, G715), so that the caller owns what it
/// receives and every array an arm NAMES stays its owner's, taken or not:
///   * every arm a name, one of this body's lets among them (`if first then a
///     else b`), or a let bound to such an `if` (`let r = if first then a else
///     b; r`): the arm taken is copied;
///   * a name beside a call whose array the caller would own (`ownedCall`;
///     `if first then a else make()`): the named arms are copied, each inside its
///     own arm, and a call's array is handed on.
/// The copy has a pool of its own (a ragged one a row table too, a keyed one a
/// share of the key table), made before the body's frees (genFuncBodyScoped). Four
/// places ask, and must agree: raggedPoolProof, computeFreshReturnFacts, the escape
/// and heap rules (computeScopeEscapes, literalsLeavingScope), and that return. The
/// answer reads the expression's shape, the body's lets and the facts alone. A choice
/// among parameters and module names only makes no copy, except of keyed arrays; and
/// none is made where an arm may be a `mut` parameter, which the function hands back
/// as the caller's own array (formalism 2.7; `let r = if ..` is the body's own, and
/// copied).
let private choiceWith (ownedCall: IRExpr -> bool) (scopeLets: (IRId * IRExpr) list) (e: IRExpr) : bool =
    let handsBackLent = armHandsBackLent ownedCall scopeLets
    let copied (named: bool) (choice: IRExpr) =
        let ty = inferExprType choice
        match choice, ty with
        | (IRIf _ | IRMatch _), ArrayElem at when (isTwoLevelRagged at || isFreeableKeyedArrayType at || isPlainDensePool ty)
                                    && namesNoStorage false at.ElemType ->
            (match copiedChoiceArms choice with
             | None -> false
             | Some arms ->
                 let (calls, names) = arms |> List.partition _.IsIRAppAt
                 if not named && names |> List.exists handsBackLent then false
                 elif calls.IsEmpty then
                     (isFreeableKeyedArrayType at && not named)
                     || names |> List.exists (function IRVar (id, _) -> scopeLets |> List.exists (fun (l, _) -> l = id) | _ -> false)
                 // (bound to a name, a call's array would be copied and dropped;
                 // a named `|> compute` in the condition has the return bound to one)
                 else
                     not named && not names.IsEmpty && calls |> List.forall ownedCall
                     && not (existsIRExpr _.IsIRCompute choice))
        | _ -> false
    match e with
    | IRVar (id, _) ->
        (match scopeLets |> List.tryFind (fun (l, _) -> l = id) with
         | Some (_, v) -> copied true v
         | None -> false)
    | _ -> copied false e

/// Does a call of `callee` hand back a ragged array of ONE pool under ONE row
/// table whose row 0 starts the pool, both made by the call (gaps G595, G628): a
/// literal, an elementwise map (a `<$>` stage or a `>>@` pipeline over one, gap
/// G628), or a copy of either (choiceWith)? Then
/// the caller frees both and nothing else: the length tables are `static
/// constexpr` in every ragged producer, or the operand's own, which are static
/// for the same reason. `fresh` judges a callee
/// as freshCallChoice's does; freshness says nobody else holds the storage, this
/// says how it was allocated. Asked of a callee's own return, and of a member
/// of the tuple or struct it returns.
let private raggedPoolProof (fresh: IRCallable -> bool) =
    let rec fromCall (seen: Set<IRId>) (f: IRExpr) =
        StackGuard.check "returned ragged array" Blade.Ast.noSpan
        match resolveCallable f with
        | Some c when not (seen.Contains c.Id) && fresh c ->
            let (lets, retExpr) = deepUnrollBody c.Body
            let seen = seen.Add c.Id
            choiceWith (ownedCall seen) lets retExpr || tail seen lets retExpr
        | _ -> false
    // WALKER: whitelist -- a call, judged by its callee; default false = "storage of another origin", as `tail`
    and ownedCall (seen: Set<IRId>) (e: IRExpr) =
        match e with
        | IRApp (f, _, _) -> fromCall seen f
        | _ -> false
    // WALKER: whitelist -- a returned literal, elementwise map, stage or pipeline, a name bound to one, a forwarding call or a choice of those; default false = "storage of another origin", safe because the caller then frees nothing (a leak)
    and tail (seen: Set<IRId>) (lets: (IRId * IRExpr) list) (e: IRExpr) =
        StackGuard.check "returned ragged array" Blade.Ast.noSpan
        match e with
        | IRArrayLit (_, at) -> isTwoLevelRagged at
        | IRCompute (IRApplyCombinator info) -> raggedMapOwnsOnePool info
        | IRCompute (IRComposeApply info) -> isRaggedPipeline info
        // a `<$>` stage (gap G628): the map it is folded into, or an elementwise
        // map of a stored array by its first stage
        | IRFunctorMap _ | IRCompute (IRFunctorMap _) ->
            (match arrayStageParts e with
             | Some (_, IRApplyCombinator info) -> raggedMapOwnsOnePool info
             | Some (first :: _, IRVar (src, ty)) ->
                 (match stripUnits ty with ArrayElem at -> isRaggedRows at | _ -> false)
                 && isStoredLet lets src
                 && (match resolveCallable first with Some k -> k.Params.Length = 1 | None -> false)
             | _ -> false)
        | IRApp (f, args, _) ->
            fromCall seen f
            // a call that may hand back an array of this body, or make one (LentOrNew,
            // gap G964): what it makes is a pool of this kind (classifyLent), so the
            // arrays it may hand back decide
            || (not (resolveCallable f |> Option.exists fresh)
                && (let ragged = args |> List.filter (fun a -> match inferExprType a with ArrayElem at -> isTwoLevelRagged at | _ -> false)
                    not ragged.IsEmpty && ragged |> List.forall (fun a -> a.IsIRVar && tail seen lets a)))
        | IRIf (_, a, b) -> tail seen lets a && tail seen lets b
        | IRVar (id, _) ->
            match lets |> List.tryFind (fun (i, _) -> i = id) with
            | Some (_, v) -> tail seen (lets |> List.filter (fun (i, _) -> i <> id)) v
            | None -> false
        | _ -> false
    (fromCall Set.empty, tail Set.empty)

/// raggedPoolProof of a callee's return.
let returnsRaggedPoolWith (fresh: IRCallable -> bool) (callee: IRExpr) : bool =
    fst (raggedPoolProof fresh) callee

/// raggedPoolProof of a value a body names, over that body's lets.
let bindsRaggedPoolWith (fresh: IRCallable -> bool) (lets: (IRId * IRExpr) list) (value: IRExpr) : bool =
    snd (raggedPoolProof fresh) lets value

let private ownedCallWith (fresh: IRCallable -> bool) (call: IRExpr) : bool =
    match call, inferExprType call with
    | IRApp (f, _, _), ArrayElem at when isTwoLevelRagged at -> returnsRaggedPoolWith fresh f
    | IRApp (f, _, _), _ -> resolveCallable f |> Option.exists fresh
    | _ -> false

/// choiceWith under a callee judgment: the facts under construction, or the
/// installed ones.
let copiedChoiceWith (fresh: IRCallable -> bool) (scopeLets: (IRId * IRExpr) list) (e: IRExpr) : bool =
    choiceWith (ownedCallWith fresh) scopeLets e

/// A name for a choice one arm of which may be a `mut` parameter, as a MEMBER of the
/// returned literal: the lift names a member ahead of a later one that writes, `((if k ==
/// 0 then x else [7, 8]), { x(1) = 5; .. })`, and that arm is the caller's own array (gap
/// G829). It is handed on as it is. (Where the source bound the choice to a name, the
/// caller copies what it may be told apart by, Lowering.detachReturnedStorage.)
let namesLentChoice (fresh: IRCallable -> bool) (scopeLets: (IRId * IRExpr) list) (e: IRExpr) : bool =
    match e with
    | IRVar (id, _) ->
        (match scopeLets |> List.tryFind (fun (l, _) -> l = id) with
         | Some (_, ((IRIf _ | IRMatch _) as choice)) ->
             copiedChoiceArms choice |> Option.exists (List.filter (fun arm -> not arm.IsIRAppAt) >> List.exists (armHandsBackLent (ownedCallWith fresh) scopeLets))
         | _ -> false)
    | _ -> false

/// The installed fresh-return fact of a callable.
let returnsFreshPool (c: IRCallable) : bool = freshReturnOf (IRVar (c.Id, IRTUnit)) = FreshPool

let copiedChoice (scopeLets: (IRId * IRExpr) list) (e: IRExpr) : bool =
    copiedChoiceWith returnsFreshPool scopeLets e

/// Is this value a call whose result is a ragged array the caller owns?
let ownsReturnedRagged (value: IRExpr) : bool =
    match value, stripUnits (inferExprType value) with
    | IRApp (f, _, _), ArrayElem at when isTwoLevelRagged at -> returnsRaggedPoolWith returnsFreshPool f
    | _ -> false

/// deallocate_ragged_storage's arguments for a wrapper `ownsReturnedRagged`
/// accepts, read off the wrapper: its row table, and the pool row 0 starts.
let raggedStorageArgs (wrapper: string) : string =
    $"{wrapper}.data, ({wrapper}.extents[0] > 0 ? {wrapper}.data[0] : nullptr)"

/// ROW DESTINATION (Blade.OptimizeRowDest): the row argument's cell type, and
/// the trailing parameter a planned step function declares for it.
let rowDestElem (p: Blade.OptimizePlans.RowDestPlan) : string =
    match inferExprType p.Row with
    | ArrayElem at -> elemTypeToCpp at.ElemType
    | _ -> "double"
/// The plan of the step function in callee position.
let rowDestPlanOf (callee: IRExpr) : Blade.OptimizePlans.RowDestPlan option =
    match callee with
    | IRVar (fid, _) -> Blade.OptimizeRowDest.RowDestTable.tryCallee fid
    | _ -> None

let rowDestParams (f: IRId) : (string * string) list =
    match Blade.OptimizeRowDest.RowDestTable.tryCallee f with
    | Some p -> [ (denseType (rowDestElem p) p.Cells.Length, "__row_dest") ]
    | None -> []

/// The trailing hidden parameter of a function that hands up what it returns
/// (Facts.HandsUp): the holder of the caller, or null.
let handUpParams (f: IRId) : (string * string) list =
    if (emission ()).Facts.HandsUp.Value.Contains f then [ ("nested_array_utilities::frame_pools*", "__fr_caller") ] else []

/// Is `e` a call of such a function?
let isHandUpCall (e: IRExpr) : bool =
    match e with
    | IRApp (IRVar (f, _), _, _) -> (emission ()).Facts.HandsUp.Value.Contains f
    | _ -> false

/// The callee of a marker around a call (CodeGenExpr.renderKeptCall): the arrays the call
/// makes for whoever holds the value go to the open `frame_pools` where the call stands.
/// Written around the calls that are arms of a choice nobody else can free (keepChosenCalls).
let keepMarker = "__fr_keep"

/// The call under such a marker.
[<return: Struct>]
let (|KeptCall|_|) (e: IRExpr) : IRExpr voption =
    match e with
    | IRApp (IRParam (marker, _, _), [ call ], _) when marker = keepMarker -> ValueSome call
    | _ -> ValueNone

/// `choice` with each call among its arms that makes its caller an array put under that
/// marker. For a choice no rule of ownership covers: some arm hands on somebody else's array,
/// or runs a statement.
let keepChosenCalls (choice: IRExpr) : IRExpr =
    let makes (e: IRExpr) =
        match e with
        | IRApp (IRVar _ as f, _, _) when not (Blade.Optimize.holdsNoStorage (inferExprType e)) ->
            (match freshReturnOf f with FreshPool | FreshMembers _ | LentOrNew (_, true) | LentMembers _ -> (rowDestPlanOf f).IsNone | _ -> false)
        | _ -> false
    let mark (call: IRExpr) = let ty = inferExprType call in IRApp (IRParam (keepMarker, 0, ty), [ call ], ty)
    // (the value a block ends in)
    let rec tail (e: IRExpr) = match e with IRLet (_, _, rest) -> tail rest | e -> e
    // WALKER: spine -- the arms of ifs, matches, blocks and literals down to the calls; default e = "no call that makes an array", left as it is
    let rec arm (e: IRExpr) : IRExpr =
        StackGuard.check "arms of a choice" Blade.Ast.noSpan
        match e with
        | IRIf (c, a, b) -> IRIf (c, arm a, arm b)
        | IRMatch (s, cases) -> IRMatch (s, cases |> List.map (fun c -> { c with Body = arm c.Body }))
        // (`{ let t = f(x); t }`, `t(0)`: the call is the arm under a name)
        | IRLet (id, v, rest) -> IRLet (id, (if makes v && (collectVarRefsIR (tail rest)).Contains id then mark v else v), arm rest)
        | IRTuple es -> IRTuple (es |> List.map arm)
        | IRStructLit (n, fs) -> IRStructLit (n, fs |> List.map (fun (f, v) -> (f, arm v)))
        | e when makes e -> mark e
        | e -> e
    arm choice

/// Is the row a map's kernel body yields ALWAYS storage its own callee made
/// (G518)? A call of a fresh-returning function, behind any lets and on every
/// side of an `if`: the row copy then frees it. A branch that hands a view
/// through (`if c then f(r) else r`) answers no, and the row stays leaked.
// WALKER: spine -- lets and if arms down to the body's value; default false = "not proved fresh", safe because the row is then copied and not freed (a leak, never a free of shared storage)
let rec rowValueIsFresh (body: IRExpr) : bool =
    match body with
    | IRApp (f, _, _) -> freshReturnOf f = FreshPool
    | IRLet (_, _, rest) -> rowValueIsFresh rest
    | IRIf (_, a, b) -> rowValueIsFresh a && rowValueIsFresh b
    | IRMatch (_, cases) -> not cases.IsEmpty && cases |> List.forall (fun c -> rowValueIsFresh c.Body)
    | _ -> false

// ---------------------------------------------------------------------------
// Kernel body: expression-shaped, or call the lifted callable?
// (docs/plan-kernel-body-materialization.md sections 3 and 5, stage S2)
// ---------------------------------------------------------------------------
//
// The loop emitters that serve `<@> |> compute` render the kernel body as ONE
// C++ expression (`genKernelExprWithReynolds` -> `exprToCpp`). There is no
// statement scope there, so a body that MATERIALIZES an array -- a kernel-local
// `let` bound to a computed array -- has nowhere to put the allocation and the
// fill loop, and `exprToCppCore` refuses it with a sentinel.
//
// The lifted form of the SAME body already compiles correctly:
// `genFuncBodyScoped` is a full statement context (alloc, fill nest, scope-owned
// free) and the callable is emitted for every kernel regardless. So the fix is
// not new emission machinery -- it is ROUTING: when the body is not
// expression-shaped, call the lifted callable instead of inlining its text.
// `genObjectForApplication` already takes exactly this route for the sibling
// `IRApp(IRObjectFor ...)` shape.
//
// CONSERVATISM DIRECTION. A false "not expression-shaped" costs one non-inlined
// call per output cell. A false "expression-shaped" reintroduces a sentinel, i.e.
// a program that does not compile. So the predicate names only the node classes
// `exprToCppCore` refuses UNCONDITIONALLY -- which is also what makes this change
// unable to regress a passing test: every body it re-routes emits a
// `BLADE_CODEGEN_ERROR_` sentinel today, and a sentinel is already a failed
// compile. Inline forms (mask/sort/intersect/transpose/...) are deliberately NOT
// in the list: `renderLetExpr` materializes those into an IIFE prelude and they
// work inline today.

/// True iff `e` is a node `exprToCppCore` refuses outright in expression
/// position. Deliberately narrow -- see the conservatism note above. Defined
/// in IRLift (the optimizer's kernel-invariant hoist asks the same question,
/// gap G151); restated here under its old name.
let internal isNonExpressionNode (e: IRExpr) : bool = Blade.IRLift.isNonExpressionNode e

/// Does the kernel body render as a single C++ expression? False when a
/// materializing node appears anywhere in it (including as an `IRLet` RHS, which
/// is the shape stage S2's Lowering half now produces for a kernel-local array).
/// Defined in IRLift beside `isNonExpressionNode`.
let kernelBodyIsExpressionShaped (body: IRExpr) : bool = Blade.IRLift.kernelBodyIsExpressionShaped body

/// True iff a RETURN expression branches (`if`/`match`) and at least one of the
/// leaves it can return is a materializing form. Follows only the return spine
/// -- branch arms and let-chain tails -- because that is the set of leaves the
/// return arm would have to find a destination for. Consumed by
/// `genFuncBodyScoped`'s return dispatch (stage S4) to refuse that shape with an
/// accurate message instead of letting each arm reach an unrelated sentinel.
// WALKER: spine -- follows the return spine (if / match arms, let tails); default isNonExpressionNode leaf = "this leaf's own verdict", safe because genFuncBodyScoped only uses true to refuse early with an accurate message, false keeps the general return path
let rec internal branchingReturnMaterializes (e: IRExpr) : bool =
    match e with
    | IRIf (_, t, f) -> branchingReturnMaterializes t || branchingReturnMaterializes f
    | IRMatch (_, cases) -> cases |> List.exists (fun c -> branchingReturnMaterializes c.Body)
    | IRLet (_, _, body) -> branchingReturnMaterializes body
    | leaf -> isNonExpressionNode leaf

/// The calls a choice of tuples or structs picks from (`if up then pair(x) else
/// pair(y)`): the callees of its arms, or None when an arm is no call of a known one.
let carrierCallees (e: IRExpr) : IRCallable list option =
    // WALKER: whitelist -- a call, or the arms of an `if` or a match that are calls; default None = "storage of another origin", safe because nothing is then freed
    let rec go (e: IRExpr) : IRCallable list option =
        StackGuard.check "returned choice" Blade.Ast.noSpan
        match e with
        | IRApp (f, _, _) -> resolveCallable f |> Option.map List.singleton
        | IRIf (_, a, b) -> Option.map2 (@) (go a) (go b)
        | IRMatch (_, cases) when not cases.IsEmpty -> cases |> List.map (fun c -> go c.Body) |> List.reduce (Option.map2 (@))
        | _ -> None
    match stripUnits (inferExprType e) with
    | IRTTuple _ | IRTNamed _ -> go e
    | _ -> None

/// Route a nest whose kernel body is not expression-shaped through a CALL to the
/// lifted callable: the body becomes `IRApp(IRVar(callable.Id, ...), params)`,
/// which `exprToCppCore`'s IRApp arm renders as `__lambda_N(<peeled args>,
/// <captures>)` -- capture arguments resolved through `captureForwardName` on the
/// SAME name map the emitter already builds, so a renamed block-local forwards
/// its EMITTED spelling (memory/block-local-capture-forwarding.md).
///
/// Applied at every CodeGen site that builds a `LoopNestCodeGen`, i.e. BEFORE
/// the flat-elementwise fast path, the nest, the fused tree and the device
/// emitters see it. That ordering is deliberate: `tryGenFlatElementwiseNest`'s
/// own gates (notably the OpenMP licence check at "OmpRequested && not
/// allParallel") still decide flat-vs-nest exactly as before -- this changes WHAT
/// the body renders as, never WHICH emitter renders it.
///
/// Abstains (leaving today's sentinel) for:
///   * a Reynolds kernel -- the permutation sum is rendered by substituting
///     param names, and while the call form survives that substitution, no
///     measured program combines Reynolds with a materializing body; keep the
///     loud refusal rather than ship an unexercised path;
///   * an unresolvable kernel, or one with no params.
///
/// An ARRAY-returning callable is NO LONGER an abstention (stage S3): the call
/// form is exactly how a whole row gets produced per outer cell, and
/// `genLoopNestStreamed`'s row-write arm copies the returned pool into the
/// output row. That pairing is deliberate -- the S0 typecheck guard
/// (`arrayValuedComputeBody`) and this abstention came out in the same change.
///
/// A kernel whose callable names a deferred MODULE value (a marker capture, L22 (3):
/// a whole-array use of the map in the body) is routed through the call too: the
/// lifted body evaluates the map privately at its executing statement, where an
/// inlined body would name a map nothing declared (decision 6, L18).
///
/// So is a body that NAMES AN ARRAY A CALL MADE (G519: `lambda(s) -> { let m =
/// half(u); m(5) }`; a ragged one, G627; a tuple or struct holding fresh ones,
/// G640), or a ROW of one (`let w = half2(u)(1)`, G627: a view into an array
/// nothing else names). It renders inline, but the inline block has no scope exit
/// to free `m` at, so it leaked once a cell; the lifted body frees it.
let private bindsFreshCallArray (body: IRExpr) : bool =
    let fresh (call: IRExpr) =
        match call with
        | IRApp (f, _, ty) ->
            ((match ty with ArrayElem at -> isFreeableDenseArrayType at || isFreeableKeyedArrayType at | _ -> false) && freshReturnOf f = FreshPool)
            || ownsReturnedRagged call
        | _ -> false
    body |> existsIRExpr (fun e ->
        match e with
        | IRLet (_, (IRApp (f, _, _) as call), _) ->
            fresh call || (match freshReturnOf f with FreshMembers _ -> true | _ -> false)
        | IRLet (_, (IRIf _ | IRMatch _ as choice), _) ->
            carrierCallees choice |> Option.exists (List.forall (fun c -> (freshReturnOf (IRVar (c.Id, IRTUnit))).IsFreshMembers))
        | IRLet (_, (IRIndex ((IRApp _ as call), _, _) as row), _) ->
            (match stripUnits (inferExprType row) with ArrayElem _ -> fresh call | _ -> false)
        | _ -> false)

/// A form's statements on ONE line, for the block of an expression: a line that is
/// a comment is left out, or it would comment out every statement after it (the
/// unfilled buffer of `IRUninit` ends with one).
let joinedStmts (stmts: string list) : string =
    stmts
    |> List.filter (fun s -> not (s.StartsWith("//", System.StringComparison.Ordinal)) || s.Contains '\n')
    |> String.concat " "

/// Does the body name a RAGGED or dependent-index LITERAL (gap G597: `lambda(i) ->
/// { let r = [[1.0], [2.0, 3.0]]; r(1, 0) }`)? The lifted body stores it as any
/// function's: automatic arrays for plain numbers that stay, else a pool its scope
/// frees. Inline it would be one pool a cell (materializeInlineForm).
let bindsRaggedLiteral (body: IRExpr) : bool =
    body |> existsIRExpr (function
        | IRLet (_, IRArrayLit (_, at), _) -> isTwoLevelRagged at
        | _ -> false)

/// Is a kernel with this body CALLED from its nest rather than inlined into it
/// (the two body rules of routeKernelBodyThroughCall, a ragged literal the body
/// names, and a select stored into a buffer of its own, G631: the called body
/// frees the buffer)?
let kernelBodyNeedsCall (body: IRExpr) : bool =
    not (kernelBodyIsExpressionShaped body) || bindsFreshCallArray body || bindsRaggedLiteral body || holdsSelectBuffer body

/// A coordinate parameter spelled as what its nest writes, or as an operand
/// (`let r = method_for(range<I>) <@> lambda(r) -> A(r)`, a fold's accumulator),
/// is a declaration inside that name's scope and would hide it from the store and
/// the peels: it takes a name of its own (gap G1000).
let private unshadowedCoordinates (codeGen: LoopNestCodeGen) : LoopNestCodeGen =
    let arrays = Set.ofList (codeGen.OutputName :: codeGen.InputArrayNames)
    let hides (e: ElementBinding) = not e.Virtual.IsRealArray && arrays.Contains e.ParamName
    if codeGen.Bindings |> List.exists (fun b -> b.Elements |> List.exists hides) then
        { codeGen with
            Bindings =
                codeGen.Bindings |> List.map (fun b ->
                    { b with
                        Elements =
                            b.Elements |> List.map (fun e ->
                                if hides e then { e with ParamName = avoidUserSpelled $"{e.ParamName}__p{e.ParamVarId}" } else e) }) }
    else codeGen

/// The nest as the C++ emitters take it: a body no expression can hold is called.
let routeKernelBodyThroughCall (info: ApplyInfo) (cg: LoopNestCodeGen) : LoopNestCodeGen =
    let cg = unshadowedCoordinates cg
    let namesDeferredModuleValue =
        match resolveKernel info.Kernel with
        | Some rk -> rk.Callable.Captures |> List.exists (fun c -> isDeferredCaptureMarker c.Id)
        | None -> false
    if cg.HasReynolds || cg.IsAntisymmetric then cg
    elif not namesDeferredModuleValue && not (kernelBodyNeedsCall cg.KernelExpr) then cg
    else
        match resolveKernel info.Kernel with
        | Some rk when not (List.isEmpty rk.Callable.Params)
                       && not rk.Reynolds.HasReynolds ->
            let paramTypes = rk.Callable.Params |> List.map (_.Type)
            let funcTy = mkFuncArrow paramTypes rk.Callable.RetType
            let args = rk.Callable.Params |> List.map (fun p -> IRVar (p.VarId, p.Type))
            { cg with KernelExpr = IRApp (IRVar (rk.Callable.Id, funcTy), args, rk.Callable.RetType) }
        | _ -> cg

/// Evaluate a DepIdx inner-extent formula for a specific outer index value:
/// substitute the concrete integer `i` for the outer record's IRVar Id and
/// fold constants. None means something can't be reduced statically (free
/// variables, IRParam, non-arithmetic ops); used to produce the `_lens` table
/// for DepIdx literals, where None currently errors out (no runtime eval yet).
// WALKER: evaluator -- statically evaluates a DepIdx inner-extent formula (int literal, the outer var, + - * / %, negation); default None = "not static", safe because the _lens table builder then refuses the literal
let rec evalDepIdxExtent (outerId: IRId) (i: int64) (expr: IRExpr) : int64 option =
    match expr with
    | IRLit (IRLitInt n) -> Some n
    | IRVar (vid, _) when vid = outerId -> Some i
    | IRBinOp (_, op, l, r, _) ->
        match evalDepIdxExtent outerId i l, evalDepIdxExtent outerId i r with
        | Some a, Some b ->
            match op with
            | IRAdd -> Some (a + b)
            | IRSub -> Some (a - b)
            | IRMul -> Some (a * b)
            | IRDiv when b <> 0L -> Some (a / b)
            | IRMod when b <> 0L -> Some (a % b)
            | _ -> None
        | _ -> None
    | IRUnaryOp (IRNeg, e) -> evalDepIdxExtent outerId i e |> Option.map (fun n -> -n)
    | _ -> None

/// The number of scalar cells an operand's backing pool is KNOWN to hold, as a
/// C++ expression, or `"0"` when the storage class doesn't statically settle it.
/// Consumed by the shim's `row_major_base` capacity bound: the contiguity probe
/// sees only `double**` (row STARTS, never LENGTHS), so it can't distinguish a
/// dense 2x2 (4 cells) from an n=2 packed-symmetric pool (3 cells) -- both
/// satisfy `rows[i] == base + i*ld`, and handing BLAS the packed pool's base
/// reads one element past it. The cell count is the only thing that separates
/// them. `"0"` (refuse) is deliberate for anything not provably dense rank-2:
/// unknown storage falls to staging, not a guessed capacity. Currently
/// unreachable in practice (only dense operands reach a linalg route; compact
/// ones are refused at typecheck, BL4004) -- guards a future surface widening.
let internal denseCellCountOfArray (arr: IRArrayType) (name: string) : string =
    if arr.IsVirtual then "0" else
    // Dense rank-2 <=> two stored slots, each a plain dense axis of rank 1.
    // `IxDense` is the compiler's one classification of "plain dense index";
    // a symmetry-like, compound, ragged or dependent slot lands in a sibling
    // arm and yields "0" here.
    let denseSlot (ix: IRIndexType) =
        (match ix with IxDense -> true | _ -> false) && ix.Rank <= 1
    match arr.IndexTypes with
    | [ i0; i1 ] when denseSlot i0 && denseSlot i1 ->
        $"({name}.extents[0] * {name}.extents[1])"
    | _ -> "0"

let internal denseCellCountExpr (ty: IRType) (name: string) : string =
    match ty with
    | ArrayElem arr -> denseCellCountOfArray arr name
    | _ -> "0"

/// The singular-matrix panic message, spelled ONCE. Four readers have to agree
/// on it byte for byte: `materializeSolveForm`'s native guard, the same form's
/// LAPACK `info` check, the interpreter's `Interp/ArrayOps.solveArray`, and any
/// corpus `// ABORT:` pin. Two of those four live in other files, so this
/// binding is the anchor a reviewer greps for, not a saving of characters.
///
/// Kept free of the operand's name and of the failing column index on purpose:
/// the LAPACK arm learns the column from `info` and the native arm from `k`,
/// but a message that differed between the arms would make the corpus pin
/// gate-dependent -- and a gate-dependent abort pin is a test that passes for
/// the wrong reason on exactly one machine.
let internal solveSingularMessage =
    "solve(A, b): the matrix is SINGULAR -- LU factorization found an exactly-zero pivot"

/// One dimension's extent, read off the OPERAND'S OWN index record. THE RULE
/// LIVES HERE; `literalOrRuntimeExtentOfArray` below is its string shape.
///
/// Two callers need the two different answers, which is why the rule is split
/// out rather than folded into the renderer: a loop bound wants TEXT with a
/// runtime fallback, while a `static constexpr` return-extents table has to
/// know STRUCTURALLY whether every axis is literal. Deciding the latter by
/// inspecting the rendered text would make an emitted table's storage class
/// depend on string formatting.
///
/// This is `genLoopBoundExpr`'s first arm (`IRLit (IRLitInt n) -> "%d"`),
/// factored so the loop NEST and the INTRINSIC/dispatch emitters cannot
/// disagree about a bound that is by construction the same number. The nest has
/// baked literals since Phase 4; the intrinsics did not, which is the whole of
/// the reported "runtime .extents[] read despite a literal Idx<n>" symptom at
/// those sites. The gemv and syrk dispatches each carried their own inline copy
/// of this match until they were routed through here.
///
/// SOUNDNESS. `IRMono.shapeMonomorphizeModule` writes a literal into `Extent` only
/// when every occurrence of that symbolic name was pinned to the SAME literal,
/// and `shapeRewriteType` confines the rewrite to the `Extent` field -- it never
/// touches a body's `extents(A)` read. So a literal in the record is a statement
/// about the runtime array, not a hope about it, and `<name>.extents[dim]` holds
/// that same value: the allocation's extents table is filled FROM this record.
///
/// RECORD POSITION IS NOT AXIS POSITION, and this is where that used to bite.
/// A packed multi-component record is ONE record covering SEVERAL dense axes
/// (`SymIdx<2, m>` is one record, two axes), so `List.item dim IndexTypes` is
/// the wrong record the moment any record ahead of `dim` has arity > 1. The
/// earlier rule sidestepped that by declining outright whenever the record at
/// the naive position had `Rank <> 1` -- safe, but it also declined the case it
/// was reading correctly, which is every axis of a compact operand (`decompact`
/// bounds itself by `A.extents[0]` over an `AntiIdx<r, n>` slot).
///
/// The mapping is a PREFIX-SUM WALK over record arities, the same walk
/// `IR.typeOf`'s decompact arm already does to find the record owning a given
/// dimension. It is exact rather than conservative because a record of arity r
/// contributes r dense axes that ALL carry that record's extent -- `IR.typeOf`
/// states this by construction, expanding a wreath slot into
/// `List.replicate axes { ... Extent = baseExtent ... }` -- and the emitted
/// extents TABLE is filled in that same dense-axis space (an n=3 antisymmetric
/// rank-2 operand emits `A_extents[0] = 3; A_extents[1] = 3;`). So the record's
/// `Extent` and `<name>.extents[dim]` are two spellings of one number for every
/// axis the record covers, which is exactly the licence this function needs.
///
/// Arity is read as `max 1 ix.Rank`, matching `IR.typeOf`'s walk and the
/// `sumBy (fun ix -> max 1 ix.Rank)` dense-rank count used by the array-form
/// emitters, so a 0/absent arity spans one axis here and everywhere else.
///
/// ONE DECLINE remains, to `.extents[]` (the pre-existing behaviour, never a
/// guess): the walk runs off the end of the record list, i.e. the operand has
/// fewer dense axes than `dim` -- nothing to read.
///
/// Non-dense storage classes are NOT special-cased here. A compound/sparse
/// operand has no `.extents` member at all and a `RaggedRow` carries `.len`, so
/// the runtime fallback is equally wrong for them; every caller therefore tests
/// its own storage class BEFORE reaching this (see `genReduceForm`'s
/// `isCompoundOperand`/`isRaggedRowOperand` pair for the canonical shape), and
/// adding a redundant guard here would only hide a caller that forgot to.
let internal literalExtentOfArray (arr: IRArrayType) (dim: int) : int64 option =
    // Walk records, accumulating the dense axes each one spans, until `dim`
    // falls inside one. Running off the end = fewer axes than `dim`.
    let rec ownerOf (axesSoFar: int) (remaining: IRIndexType list) : IRIndexType option =
        match remaining with
        | [] -> None
        | ix :: rest ->
            let span = max 1 ix.Rank
            if dim < axesSoFar + span then Some ix else ownerOf (axesSoFar + span) rest
    match ownerOf 0 arr.IndexTypes with
    | Some ix -> (match ix.Extent with IRLit (IRLitInt n) -> Some n | _ -> None)
    | None -> None

/// `literalExtentOfArray` as a C++ expression: the literal when the record
/// settles the axis, else the runtime `<name>.extents[dim]` read that every
/// intrinsic emitter used to hardcode. The payoff is not the removed load (any
/// compiler hoists an invariant one) but the TRIP COUNT -- see the note on the
/// `IRType` wrapper below.
let internal literalOrRuntimeExtentOfArray (arr: IRArrayType) (name: string) (dim: int) : string =
    match literalExtentOfArray arr dim with
    | Some n -> string n
    | None -> $"{name}.extents[{dim}]"

/// The same answer as `literalOrRuntimeExtentOfArray`, PAIRED with whether the
/// rendered text is a literal -- the `(value, isLiteral)` shape
/// `emitExtentsTable` consumes. The pairing has to come from the match that
/// chose the text (see emitExtentsTable's note), so it lives here rather than
/// at the extents sites, and `literalOrRuntimeExtentOfArray` above stays the
/// value-only spelling for loop bounds.
let internal extentDimOfArray (arr: IRArrayType) (name: string) (dim: int) : string * bool =
    match literalExtentOfArray arr dim with
    | Some n -> (string n, true)
    | None -> ($"{name}.extents[{dim}]", false)

/// THE shared companion-extents rule. Every emitter that materializes an
/// `Array<T,R>` needs a table for its shape; this decides which of the two
/// forms that table takes, and reports back whether the caller now OWNS it.
///
/// Default (any entry is a runtime read): a HEAP table. `Array<T,R>` stores
/// only a POINTER to its extents, so a stack `size_t[R]` would make the
/// wrapper non-returnable -- the pool outlives the frame but the extents
/// pointer dangles, and a caller reading `c.extents[d]` gets garbage. Heap
/// extents make the wrapper self-describing across a call boundary, at the
/// cost of a `delete[]` the scope has to remember (`Some name`).
///
/// WHEN EVERY ENTRY IS LITERAL none of that management is needed: a
/// `static constexpr const size_t[R]` table has STATIC storage duration, which
/// satisfies the same constraint strictly more safely -- it outlives every
/// wrapper naming it and every copy of that wrapper unconditionally, there is
/// nothing to free, and nothing to get wrong if a frame is torn down early.
/// It is the form the rectangular array-literal path already hands back across
/// a function return, chosen there for exactly this reason. `allocate<>` and
/// `deallocate<>` both take `const size_t extents[]` and `Array<T,R>::extents`
/// is a `const size_t*`, so the array-to-pointer decay leaves the stored
/// pointer identical in type and in every read (`NAME[d]` indexes an array the
/// same way it indexed a pointer). Being constexpr, the static also costs no
/// `__cxa_guard` even when the declaration sits inside a loop body.
/// `None` is returned as the owned name, which is what suppresses the free.
///
/// A MIXED table keeps the heap: a constexpr initializer cannot name a runtime
/// `.extents[]` read, and half-baking it would need two tables. RANK 0 keeps
/// the heap too -- `new size_t[0]` is legal where `const size_t t[0]` is not.
///
/// `dims` pairs each entry's RENDERED value with whether it is a literal. That
/// pairing is the caller's job precisely because the answer is structural: it
/// must fall out of the same match that chose the text (an `IRLit` arm vs an
/// `.extents[]` arm), never out of re-inspecting the rendered string.
///
/// DEFINED HERE, far above the allocation registry it used to sit beside,
/// because `materializeInlineForm`'s builders are in the `exprToCppCore` rec
/// group and every one of them needs this rule: their results are returned
/// out of function bodies, which is exactly the case a frame-local table
/// cannot survive.
let emitExtentsTable (ind: string) (extentsName: string) (rank: int)
                     (dims: (string * bool) list) : string list * string option =
    if rank > 0 && dims |> List.forall snd then
        ([ $"""{ind}static constexpr const size_t {extentsName}[{rank}] = {{ {(dims |> List.map fst |> String.concat ", ")} }};""" ],
         None)
    else
        match (emission ()).Tables.AllocScopeStack.Value with
        | frame :: _ -> frame.HeapTables <- Set.add extentsName frame.HeapTables
        | [] -> ()
        (($"{ind}size_t* {extentsName} = new size_t[{rank}];")
         :: (dims |> List.mapi (fun d (e, _) -> $"{ind}{extentsName}[{d}] = {e};")),
         Some extentsName)

/// The join's shape table, shared by its producer and returned-table proof.
/// Names affect only the rendered reads; literal flags come from the same
/// extentDimOfArray decision emitExtentsTable consumes.
let joinExtentDims (at: IRArrayType) (sources: (IRExpr * string) list) (dim: int) : (string * bool) list =
    let joinedDims =
        sources |> List.map (fun (x, s) ->
            match inferExprType x with
            | ArrayElem st -> extentDimOfArray st s dim
            | _ -> ($"{s}.extents[{dim}]", false))
    let joined = (joinedDims |> List.map fst |> String.concat " + ", joinedDims |> List.forall snd)
    let firstName = sources |> List.head |> snd
    [ for d in 0 .. at.IndexTypes.Length - 1 ->
        if d = dim then joined else extentDimOfArray at firstName d ]

/// WHO OWNS THE SHAPE TABLE OF A RETURNED ARRAY (gaps G515, G706). An `Array<T, R>`
/// holds a pointer to its lengths, and the form that makes an array decides where
/// they lie: a static table, a heap table of its own, or an operand's table. A
/// caller sees none of that, so the return settles it. For a function whose array
/// the caller owns (FreshPool, or a member of FreshMembers):
///   * every length of the declared type is known at compile time, or the body
///     itself fixes them all (computeFixedTableReturns): the caller frees the
///     cells only;
///   * a length only the run knows: the table is on the heap, it is the array's
///     own, and the caller frees it after the cells.
/// The callee's return keeps the promise (CodeGen.settleReturnedTable: an array
/// with another table gets a copy of it, `with_own_extents`), and every place that
/// frees such an array asks here, of the CALLEE's type: a caller may know a length
/// its callee did not.
let returnedTypeOwnsTable (ty: IRType) : bool =
    match stripUnits ty with
    // (`function f(n) = 0..n` returns the array of the positions under the range's type)
    | ArrayElem at when isPlainDensePool (if at.IsVirtual then mkArrayLike { at with IsVirtual = false } else ty) ->
        [ 0 .. arrayRank at - 1 ] |> List.exists (fun d -> (literalExtentOfArray at d).IsNone)
    | _ -> false

/// The members of a returned tuple or struct literal, by path, those of a literal
/// inside it among them; [] for any other expression.
let returnedMembers (retExpr: IRExpr) : (FreshReturnMember * IRExpr) list =
    // WALKER: spine -- the members of nested tuple and struct literals; default = one member, whatever it is
    let rec within (path: FreshReturnMember) (e: IRExpr) : (FreshReturnMember * IRExpr) list =
        StackGuard.check "returned members" Blade.Ast.noSpan
        match e with
        | IRTuple es -> es |> List.mapi (fun i e -> within (path @ [ TupleReturnMember i ]) e) |> List.concat
        | IRStructLit (_, fs) -> fs |> List.collect (fun (f, e) -> within (path @ [ StructReturnMember f ]) e)
        | _ -> [ (path, e) ]
    match retExpr with
    | IRTuple _ | IRStructLit _ -> within [] retExpr
    | _ -> []

/// The member of `carrier` at a path.
let selectReturnedMember (carrier: IRExpr) (path: FreshReturnMember) : IRExpr =
    path |> List.fold (fun e step ->
        match step with
        | TupleReturnMember i -> IRTupleProj (e, i, false)
        | StructReturnMember f -> IRFieldAccess (e, f)) carrier

/// ... and its C++ text, off the carrier's.
let returnedMemberText (carrier: string) (path: FreshReturnMember) : string =
    path |> List.fold (fun text step ->
        match step with
        | TupleReturnMember i -> $"std::get<{i}>({text})"
        | StructReturnMember f -> $"{text}.{fieldCppName f}") carrier

/// The steps of a tuple projection: a flat index counts the leaves of the tuples
/// inside the tuple (`let (a, (b, c)) = t` reads c as leaf 2).
let tupleSteps (tuple: IRExpr) (i: int) (isFlat: bool) : FreshReturnMember =
    let rec leaf (ty: IRType) (i: int) : FreshReturnMember =
        match stripUnits ty with
        | IRTTuple ts ->
            let rec find (k: int) (i: int) (ts: IRType list) =
                match ts with
                | t :: rest ->
                    let n = (flattenTupleLeaves t).Length
                    if i < n then TupleReturnMember k :: leaf t i else find (k + 1) (i - n) rest
                | [] -> [ TupleReturnMember i ]
            find 0 i ts
        | _ -> []
    if isFlat then leaf (inferExprType tuple) i else [ TupleReturnMember i ]

/// The path `e` selects off the name `isCarrier` accepts, [] for the name itself.
// WALKER: spine -- projections and fields down to a name; default None = "no part of the carrier", which the caller judges as an ordinary expression
let rec returnedMemberPath (isCarrier: IRId -> bool) (e: IRExpr) : FreshReturnMember option =
    match e with
    | IRVar (id, _) when isCarrier id -> Some []
    | IRTupleProj (b, i, isFlat) -> returnedMemberPath isCarrier b |> Option.map (fun p -> p @ tupleSteps b i isFlat)
    | IRFieldAccess (b, f) -> returnedMemberPath isCarrier b |> Option.map (fun p -> p @ [ StructReturnMember f ])
    | _ -> None

/// The arrays such a value brings, each the holder's own (FreshMembers): those of the
/// callee, or of every callee of a choice when they agree on where the arrays stand and
/// how each is stored. `factOf`: the facts under construction, or the installed ones.
let membersMadeWith (factOf: IRCallable -> FreshReturn) (e: IRExpr) : (FreshReturnMember * IRType) list option =
    let kind (ty: IRType) =
        match ty with
        | ArrayElem at -> Some (at.ElemType, arrayRank at, isFreeableKeyedArrayType at, isTwoLevelRagged at, returnedTypeOwnsTable ty)
        | _ -> None
    match carrierCallees e |> Option.map (List.map factOf) with
    | Some (FreshMembers members :: rest)
            when rest |> List.forall (function
                    | FreshMembers other -> List.map (fun (p, t) -> (p, kind t)) other = List.map (fun (p, t) -> (p, kind t)) members
                    | _ -> false) -> Some members
    | _ -> None

/// ... under the installed facts.
let membersMade (e: IRExpr) : (FreshReturnMember * IRType) list option =
    membersMadeWith (fun c -> freshReturnOf (IRVar (c.Id, IRTUnit))) e

/// The functions, and members of what they return, that fix every length at compile
/// time though the declared type leaves one open (a generic `x > 0.0` made for a
/// literal of three cells). Their table is static, so nobody frees it, and a copy on
/// the heap would only be one more block to lose where a caller cannot free.
/// Answered for the forms whose table emitExtentsTable makes from the type (a
/// literal, a map) and for a tail call of such a function; every other form may hold
/// an operand's table, and stays with the copy.
let computeFixedTableReturns (modul: IRModule) : Set<IRId * FreshReturnMember option> =
    // WALKER: whitelist -- a literal, a map, a name bound to one, or a tail call; default false = "a table of another origin", safe because the return then settles it
    let rec fixedTable (seen: Set<IRId>) (lets: (IRId * IRExpr) list) (e: IRExpr) : bool =
        StackGuard.check "returned shape table" Blade.Ast.noSpan
        let fixedLengths (e: IRExpr) = isPlainDensePool (inferExprType e) && not (returnedTypeOwnsTable (inferExprType e))
        match e with
        | IRArrayLit _ | IRCompute (IRApplyCombinator _) -> fixedLengths e
        | IRVar (id, _) when not (seen.Contains id) ->
            lets |> List.tryPick (fun (l, v) -> if l = id then Some v else None)
            |> Option.exists (fixedTable (seen.Add id) lets)
        | IRApp (f, _, _) ->
            (match resolveCallable f with
             | Some c when not (seen.Contains c.Id) && freshReturnOf f = FreshPool ->
                 not (returnedTypeOwnsTable c.RetType)
                 || (let (lets, retExpr) = deepUnrollBody c.Body
                     fixedTable (seen.Add c.Id) lets retExpr)
             | _ -> false)
        | _ -> false
    // The callees a choice of tuples picks from: whoever holds the choice cannot tell
    // which one made its arrays, so all of them keep the promise of the type.
    let chosen =
        let ids = System.Collections.Generic.HashSet<IRId>()
        let visit (e: IRExpr) =
            match e with
            | IRIf _ | IRMatch _ -> carrierCallees e |> Option.iter (List.iter (fun c -> ids.Add c.Id |> ignore))
            | _ -> ()
        for f in modul.Functions do iterIRExpr visit f.Body
        for b in modul.Bindings do iterIRExpr visit b.Value
        ids
    modul.Functions
    |> List.collect (fun c ->
        let callee = IRVar (c.Id, IRTUnit)
        match freshReturnOf callee with
        | NotFresh -> []
        | fact ->
            let (lets, retExpr) = deepUnrollBody c.Body
            let whole = Set.singleton c.Id
            match fact, retExpr with
            | FreshPool, _ -> if fixedTable whole lets retExpr then [ (c.Id, None) ] else []
            | FreshMembers _, (IRTuple _ | IRStructLit _) when not (chosen.Contains c.Id) ->
                returnedMembers retExpr
                |> List.filter (snd >> fixedTable whole lets) |> List.map (fun (p, _) -> (c.Id, Some p))
            | _ -> [])
    |> Set.ofList

/// Does this member of what the function returns bring a table to free?
let memberOwnsTable (callee: IRId) (path: FreshReturnMember) (ty: IRType) : bool =
    returnedTypeOwnsTable ty && not ((emission ()).Facts.FixedTableReturns.Value.Contains (callee, Some path))

/// ... asked of the call that made the carrier.
let returnsMemberTable (call: IRExpr) (path: FreshReturnMember) (ty: IRType) : bool =
    match carrierCallees call with
    | Some callees -> callees |> List.forall (fun c -> memberOwnsTable c.Id path ty)
    | None -> false

/// Does a call of `callee` hand its caller an array with a table to free?
let returnsOwnTable (callee: IRExpr) : bool =
    match resolveCallable callee with
    // (a planned step may hand back the row it was given: OptimizeRowDest)
    | Some c -> freshReturnOf callee = FreshPool && returnedTypeOwnsTable c.RetType && (rowDestPlanOf callee).IsNone
                && not ((emission ()).Facts.FixedTableReturns.Value.Contains (c.Id, None))
    | None -> false

/// The table of an array a call hands back whole, for the binding `name`: the line
/// that keeps the ORIGINAL table, and the name to free it by. A later owned move
/// can repoint the wrapper; scope exit must never delete that replacement's table.
/// Registration keeps the table under the pool's existing owner/escape guard.
let bindReturnedTable (ind: string) (owns: bool) (name: string) : string list * string option =
    if not owns then ([], None)
    else
        let ex = avoidUserSpelled (name + "__owned_extents")
        ([ $"{ind}const size_t* {ex} = {name}.extents;" ], Some ex)

/// A dense pool stored PACKED (a symmetric or antisymmetric group) under literal
/// lengths, its cells free of storage: what a caller or an owned move may free with
/// the arguments the allocation itself was made with (gap G981).
let packedOwnedType (t: IRType) : bool =
    match t with
    | ArrayElem at ->
        isFreeableDenseArrayType at && not at.IsVirtual && Blade.Optimize.holdsNoStorage at.ElemType
        && not at.IndexTypes.IsEmpty
        && at.IndexTypes |> List.forall (fun ix ->
            List.isEmpty ix.Dependencies && (match ix.Extent with IRLit (IRLitInt n) -> n > 0L | _ -> false))
        && (match classifyOutputStorage t with
            | AllocSymmetric | AllocAntisymmetric | AllocPerGroupStrict _ -> true
            | AllocDense -> hasRealSymmetry (buildSymmVec t)
            | AllocWreath _ | AllocUnsupported _ -> false)
    | _ -> false

/// The free of the packed pool a call of `f` hands its caller, whole or as the member
/// `path`: what the callee's own allocation recorded. None before `f` is emitted.
let returnedPackedFree (f: IRExpr) (path: FreshReturnMember option) : (string * string) option =
    resolveCallable f |> Option.bind (fun c ->
        match (emission ()).Tables.ReturnedPacked.TryGetValue (struct (c.Id, path)) with
        | true, free -> Some free
        | _ -> None)

/// A match rendered with `arm`'s text for each of its arms. An arm names what its
/// pattern binds as the match does (CodeGenExpr.renderMatchExpr, `__match_<id>`).
let matchOverText (render: IRExpr -> string) (arm: IRExpr -> string) (e: IRExpr) : string =
    match e with
    | IRMatch (scrutinee, cases) ->
        let textOf (c: IRMatchCase) =
            let bound = patternBoundIds c.Pattern
            c.Body |> mapIRExpr (function IRVar (id, ty) when bound.Contains id -> IRParam ($"__match_{id}", 0, ty) | x -> x) |> arm
        render (IRMatch (scrutinee, cases |> List.map (fun c -> { c with Body = IRParam (textOf c, 0, inferExprType c.Body) })))
    | _ -> arm e

/// A choice of arrays where one arm's call makes a heap table of lengths and another's
/// does not, as C++ text in which each new array brings one: the holder of the choice
/// then frees them alike (freshChoiceText, newArrayOwnsTable). None for any other choice,
/// and where an arm's call may also hand an array back, whose table is not ours to copy.
let settledChoiceTables (render: IRExpr -> string) (choice: IRExpr) : string option =
    // (does it bring one, may the arm be given one)
    // WALKER: spine -- the calls that are arms, under ifs and matches; default [] = "makes no array", a name, a row or a member
    let rec tables (e: IRExpr) : (bool * bool) list =
        match e with
        | IRIf (_, a, b) -> tables a @ tables b
        | IRMatch (_, cases) -> cases |> List.collect (fun c -> tables c.Body)
        | IRApp (f, _, _) ->
            (match freshReturnOf f, resolveCallable f with
             | FreshPool, Some _ -> [ (returnsOwnTable f, true) ]
             | LentOrNew (_, true), Some c -> [ (returnedTypeOwnsTable c.RetType, false) ]
             | _ -> [])
        | _ -> []
    // WALKER: evaluator -- the same arms, each rendered in its place; default = the arm as written
    let rec select (e: IRExpr) : string =
        StackGuard.check "choice of arrays" Blade.Ast.noSpan
        match e with
        | IRIf (c, a, b) -> $"(({render c}) ? {select a} : {select b})"
        | IRMatch _ -> matchOverText render select e
        | IRApp (f, _, _) when freshReturnOf f = FreshPool && not (returnsOwnTable f) -> $"nested_array_utilities::with_own_extents({render e})"
        | _ -> render e
    let arms = match choice with IRIf _ | IRMatch _ -> tables choice | _ -> []
    if arms |> List.exists fst && arms |> List.exists (fst >> not) && arms |> List.forall (fun (owns, given) -> owns || given)
    then Some (select choice) else None

/// Does anything `value` runs assign a whole array to the name `id`?
let private repointsName (value: IRExpr) (id: IRId) : bool =
    let seen = System.Collections.Generic.HashSet<IRId>()
    let rec within (e: IRExpr) =
        StackGuard.check "value that may hand an array back" Blade.Ast.noSpan
        e |> existsIRExpr (fun n ->
            match n with
            | IRAssign (LVVar t, _) -> t = id
            | _ ->
                match resolveCallable n with
                | Some c when seen.Add c.Id -> within c.Body
                | _ -> false)
    within value

/// A VALUE THAT MAKES AN ARRAY OR HANDS SOMEBODY ELSE'S BACK. A call does so where its
/// callee may (LentOrNew, gap G964): `let r = pick(k, x)` with `function pick(k, x: mut
/// A) = if k > 0 then x else snap(x)`. A choice does so where one arm is a call that
/// makes its array and another a name (gap G1107): `let w = if k > 0 then f(a) else a`.
/// Some the arrays whose storage it may be: the value is its holder's to free exactly
/// when it stands in none of them (`newArrayTest`, asked right after the value is
/// evaluated). None when it never makes one, or when the test could not be asked: an
/// argument that is no name, or a name something the value runs points at another array.
/// `madeToo`: only a value that may also make its array; otherwise one that never does
/// answers as well (`x = same(x)` then moves nothing).
/// The second part: for each way it makes an array, whether that brings a heap table of
/// lengths.
let private handingBackParts (value: IRExpr) : (IRExpr list * bool list) option =
    let comparable (e: IRExpr) =
        match inferExprType e with
        | ArrayElem at as ty ->
            not at.IsVirtual && Blade.Optimize.holdsNoStorage at.ElemType
            && (isFreeableKeyedArrayType at || isTwoLevelRagged at || isPlainDensePool ty)
        | _ -> false
    // WALKER: spine -- members down to the name they are read off; default None = "no name"
    let rec rootOf (e: IRExpr) =
        match e with
        | IRVar (id, _) -> Some id
        | IRTupleProj (b, _, _) | IRFieldAccess (b, _) -> rootOf b
        | _ -> None
    // does anything the value runs assign a whole array to a member of anything?
    let repointsMembers =
        lazy (
            let seen = System.Collections.Generic.HashSet<IRId>()
            let rec within (e: IRExpr) =
                StackGuard.check "value that may hand an array back" Blade.Ast.noSpan
                e |> existsIRExpr (fun n ->
                    match n with
                    | IRAssign ((IRFieldAccess _ | IRTupleProj _), _) -> true
                    | _ ->
                        match resolveCallable n with
                        | Some c when seen.Add c.Id -> within c.Body
                        | _ -> false)
            within value)
    let named (e: IRExpr) =
        match rootOf e with
        | Some id ->
            (not ((reboundVarIdsCell ()).Value.Contains id) || not (repointsName value id))
            && (e.IsIRVar || not (repointsMembers.Force()))
        | None -> false
    // WALKER: whitelist -- a call, the arms of a choice, the names and rows an arm may be; default None = "storage nobody can compare with", safe because the holder then frees nothing (a leak)
    let rec parts (arm: bool) (e: IRExpr) : (IRExpr list * bool list) option =
        StackGuard.check "value that may hand an array back" Blade.Ast.noSpan
        let both a b = Option.map2 (fun (l, m) (l', m') -> (l @ l', m @ m')) a b
        match e with
        | IRApp (f, args, _) when comparable e && (rowDestPlanOf f).IsNone ->
            (match freshReturnOf f, resolveCallable f with
             | LentOrNew (positions, mayBeNew), Some c when args.Length = c.Params.Length ->
                 let lent = positions |> List.map (fun i -> List.item i args)
                 if lent |> List.forall (fun a -> a.IsIRVar && named a) then Some (lent, (if mayBeNew then [ returnedTypeOwnsTable c.RetType ] else []))
                 else None
             | FreshPool, Some _ when arm && (match inferExprType e with ArrayElem at when isTwoLevelRagged at -> returnsRaggedPoolWith returnsFreshPool f | _ -> true) ->
                 Some ([], [ returnsOwnTable f ])
             | _ -> None)
        | IRIf (_, a, b) -> both (parts true a) (parts true b)
        | IRMatch (_, cases) when not cases.IsEmpty ->
            cases |> List.map (fun c ->
                parts true c.Body |> Option.filter (fun (lent, _) ->
                    let bound = patternBoundIds c.Pattern
                    lent |> List.forall (fun l -> match rootOf l with Some id -> not (bound.Contains id) | None -> false)))
            |> List.reduce both
        | (IRVar _ | IRTupleProj _ | IRFieldAccess _) when arm && comparable e && named e -> Some ([ e ], [])
        // (a stored array with a `|> compute` of its own renders as its name, gap G1072)
        | IRCompute (IRVar _ as stored) when arm -> parts true stored
        // a row of a dense array: a view into its pool
        | IRIndex (whole, idxs, _) when arm && comparable e && isPlainDensePool (inferExprType e) && comparable whole
                                        && isPlainDensePool (inferExprType whole) && not (idxs |> List.exists _.IsIRTuple) && named whole ->
            Some ([ whole ], [])
        | _ -> None
    match value, inferExprType value with
    | (IRApp _ | IRIf _ | IRMatch _), ArrayElem _ when comparable value ->
        (match parts false value with
         // (a call that may hand an array back settles its own table, and another arm's could differ)
         | Some (lent, made) when (match value with IRApp _ -> true | _ -> made |> List.distinct |> List.length < 2 || (settledChoiceTables (fun _ -> "") value).IsSome) -> Some (List.distinct lent, made)
         | _ -> None)
    | _ -> None

let handingBackCall (madeToo: bool) (value: IRExpr) : IRExpr list option =
    match handingBackParts value with
    | Some ((_ :: _ as lent), made) when not madeToo || not made.IsEmpty -> Some lent
    | _ -> None

let mayBeNewCall (value: IRExpr) : IRExpr list option = handingBackCall true value

/// A CALL WHOSE TUPLE OR STRUCT BRINGS ARRAYS ONLY THE CALLER CAN TELL APART (LentMembers,
/// gap G964): each member the call may have made, and the arguments it may stand in
/// instead. None when an argument is no name, or a name the call points at another array.
let mayBeNewMembers (call: IRExpr) : (LentMember * IRExpr list) list option =
    // a name that stands for the same array when the call is over
    let keepsItsArray (arg: IRExpr) =
        match arg with
        | IRVar (id, _) -> not ((reboundVarIdsCell ()).Value.Contains id) || not (repointsName call id)
        | _ -> false
    match call with
    | IRApp (f, args, _) ->
        (match freshReturnOf f, resolveCallable f with
         | LentMembers members, Some c when (rowDestPlanOf f).IsNone && args.Length = c.Params.Length ->
             let made = members |> List.filter _.MayBeNew |> List.map (fun m -> (m, m.Positions |> List.map (fun i -> List.item i args)))
             if made |> List.forall (snd >> List.forall keepsItsArray) then Some made else None
         | _ -> None)
    | _ -> None

/// Does the array such a value made bring a heap table of lengths? (One it hands
/// back brings its owner's. The arms of a choice agree: settledChoiceTables.)
let newArrayOwnsTable (value: IRExpr) : bool =
    match value with
    | IRApp (f, _, _) -> resolveCallable f |> Option.exists (fun c -> returnedTypeOwnsTable c.RetType)
    | _ -> handingBackParts value |> Option.exists (snd >> List.exists id)

/// ... for one argument, and an array of rank `rank`.
let private newArrayTestAt (render: IRExpr -> string) (rank: int) (arg: IRExpr) (name: string) : string =
    match inferExprType arg with
    | ArrayElem at when arrayRank at <> rank -> $"!nested_array_utilities::stands_in({name}, {render arg})"
    | _ -> $"{name}.data != {render arg}.data"

/// The C++ test that the array `name`, just returned, stands in no pool of the
/// arguments `lent`: a whole array handed back is the argument's own storage, a row
/// of it points into the argument's pool.
let newArrayTest (render: IRExpr -> string) (call: IRExpr) (lent: IRExpr list) (name: string) : string =
    let rank = match inferExprType call with ArrayElem at -> arrayRank at | _ -> 0
    lent |> List.map (fun arg -> newArrayTestAt render rank arg name) |> String.concat " && "

/// The name of the flag that holds such a test.
let isNewFlag (name: string) : string = avoidUserSpelled (name + "__is_new")

/// The flags of such a call's members, asked right after it: the C++ name of each member's
/// flag, and the lines that declare them. A member is new when it stands in no argument and
/// is none of the members before it, so that two names for one array free it once.
/// `carrier`: the C++ name of the tuple or struct.
let newMemberTests (render: IRExpr -> string) (carrier: string) (members: (LentMember * IRExpr list) list) : (LentMember * string * string) list =
    let rankOf (ty: IRType) = match ty with ArrayElem at -> arrayRank at | _ -> 0
    let kind (ty: IRType) = match ty with ArrayElem at -> Some (elemTypeToCpp at.ElemType, arrayRank at, isFreeableKeyedArrayType at) | _ -> None
    members |> List.mapi (fun i (m, lent) ->
        let name = returnedMemberText carrier m.Path
        let earlier =
            members |> List.take i
            |> List.filter (fun (e, _) -> kind e.Type = kind m.Type)
            |> List.map (fun (e, _) -> $"{name}.data != {returnedMemberText carrier e.Path}.data")
        let given = lent |> List.map (fun arg -> newArrayTestAt render (rankOf m.Type) arg name)
        let test = match given @ earlier with [] -> "true" | tests -> String.concat " && " tests
        (m, isNewFlag $"{carrier}_{i}", test))

/// An `if` whose every arm is a call returning storage of its own (`if c then f(a) else g(b)`, gap G527): one arm runs, so
/// the value is that callee's fresh pool, whichever it is. `fresh` judges a callee: the facts under construction, or the
/// installed ones.
let freshCallChoice (fresh: IRExpr -> bool) (e: IRExpr) : bool =
    // WALKER: whitelist -- the arms of a returned `if`; default false = "an arm that may name existing storage", safe because the caller then frees nothing
    let rec arm (a: IRExpr) =
        match a with
        | IRApp (f, _, _) -> fresh f
        | IRIf (_, x, y) -> arm x && arm y
        | IRMatch (_, cases) -> not cases.IsEmpty && cases |> List.forall (fun c -> arm c.Body)
        | _ -> false
    match e with
    | IRIf _ | IRMatch _ -> arm e
    | _ -> false

/// freshCallChoice over the installed facts.
let returnsFreshChoice (e: IRExpr) : bool =
    freshCallChoice (fun f -> freshReturnOf f = FreshPool) e

/// Such a choice of ragged arrays, each arm's one the caller owns (ownsReturnedRagged)?
let choosesReturnedRagged (value: IRExpr) : bool =
    match value, stripUnits (inferExprType value) with
    | (IRIf _ | IRMatch _), ArrayElem at when isTwoLevelRagged at -> freshCallChoice (returnsRaggedPoolWith returnsFreshPool) value
    | _ -> false

/// Such a choice as C++ text, and whether its array brings a heap table to free
/// (returnsOwnTable): where one arm's callee makes one and another's does not, the
/// other arm copies its own to the heap (settledChoiceTables, which every rendering of
/// a choice asks).
let freshChoiceText (render: IRExpr -> string) (choice: IRExpr) : string * bool =
    // WALKER: spine -- the arms freshCallChoice admitted, nested ifs down to the calls
    let rec callees (e: IRExpr) =
        match e with
        | IRIf (_, a, b) -> callees a @ callees b
        | IRMatch (_, cases) -> cases |> List.collect (fun c -> callees c.Body)
        | IRApp (f, _, _) -> [ returnsOwnTable f ]
        | _ -> [ false ]
    (render choice, callees choice |> List.exists id)

/// Does every call a row value (rowValueIsFresh) may come from bring a heap table?
// WALKER: spine -- the leaves rowValueIsFresh reads; a leaf that is no owned call brings none the caller frees
let rec rowValueOwnsTable (body: IRExpr) : bool =
    match body with
    | IRApp (f, _, _) -> returnsOwnTable f
    | IRLet (_, _, rest) -> rowValueOwnsTable rest
    | IRIf (_, a, b) -> rowValueOwnsTable a && rowValueOwnsTable b
    | IRMatch (_, cases) -> not cases.IsEmpty && cases |> List.forall (fun c -> rowValueOwnsTable c.Body)
    | _ -> false

/// A `group_by` result's extents table (G1): `[ngroups, 0, offsets[0 ..
/// ngroups]]` -- slot 1 is ragged, and the grouping's offsets ride along, so
/// a read of group i's rows is checked against its own length (`extents[2 +
/// i + 1] - extents[2 + i]`, renderExtentExpr) wherever the grouped value
/// goes, a kernel it is captured into included.
let emitGroupedExtentsTable (ind: string) (extentsName: string) (gkName: string) : string list * string option =
    ([ $"{ind}size_t* {extentsName} = new size_t[3 + {gkName}__ngroups];"
       $"{ind}{extentsName}[0] = {gkName}__ngroups;"
       $"{ind}{extentsName}[1] = 0; /* inner extent is ragged */"
       $"{ind}for (size_t __g = 0; __g <= {gkName}__ngroups; __g++) {extentsName}[2 + __g] = {gkName}__offsets[__g];" ],
     Some extentsName)

/// The word a dispatch marker comment leads with, for a route resolved by
/// `LinAlgPatterns.resolveNodeRoute`. Names the BACKEND because that's the only
/// place the choice is observable (host cblas / device cuBLAS / Blade's own
/// loops all compute the same matrix to within rounding). `None` is unreachable
/// from call sites (only built on the routed arm) and answers the host word
/// rather than raising -- a comment is not the place to fail a compile.
let internal dispatchMarkerTag (resolved: (Blade.LinAlgPatterns.LinAlgBackend * string) option) : string =
    match resolved with
    | Some (Blade.LinAlgPatterns.CudaBlas, _) -> "cublas"
    | _ -> "linalg"

/// Is this binary operation commutative? (a op b) = (b op a)
let isCommutativeOp (op: IRBinOp) : bool =
    match op with
    | IRAdd | IRMul | IREq | IRNeq | IRAnd | IROr -> true
    | _ -> false

/// Is this binary operation associative? (a op b) op c = a op (b op c)
/// Only ops that are BOTH commutative and associative get flattened.
let isAssociativeOp (op: IRBinOp) : bool =
    match op with
    | IRAdd | IRMul | IRAnd | IROr -> true
    | _ -> false

// ---- Parallel-fold reorder licence (docs/plan-cpp-perf-exploitation.md section 2) --
//
// `reduce(xs, k)` is parallelized only when `k` carries `where ... omp` AND the
// reorder is licensed. A chunked fold reassociates and reorders, so the licence
// is exactly "commutative and associative":
//
//   * `comm(a, b)` declared on the kernel -- the user's word, already
//     cross-checked against body parity at typecheck (CommContradictsBody);
//     associativity is the part `omp` itself asserts (the plan's trust model,
//     the same escape hatch comm's PBottom case uses);
//   * a recognised BUILTIN body, which carries both outright and needs nothing
//     declared.
//
// TypeCheck refuses `omp` with neither (BL4016), so reaching codegen unlicensed
// means the front end and this file disagreed; the emitters then fall back to
// the serial loop with a visible marker rather than parallelizing on a licence
// nobody granted.
//
// The SAME predicate answers "may this serial chain become lanes / an `omp simd
// reduction`?" -- spent by DEFAULT since 2026-10-17 (`fpReassocEnabled`), and
// withheld only by the repro build (BLADE_FP_REPRO=1), which is a polarity, never
// the licence itself. An unlicensed user kernel stays serial in every build.

/// The builtin binary op a 2-parameter fold callable's body IS, when the body is
/// exactly `p0 <op> p1` (either argument order) and `op` is both commutative and
/// associative. None for anything else -- including a body that merely CONTAINS
/// such an op, which carries no such guarantee.
///
/// Paired with TypeCheck.isBuiltinFoldBodySurface / isBuiltinFoldBodyTyped,
/// which answer the same question at the surface and typed levels for the
/// BL4016 diagnostic. Deliberately narrow at all three sites so "recognised
/// builtin" means one thing.
let foldKernelBuiltinOp (callable: IRCallable) : IRBinOp option =
    match callable.Params, callable.Body with
    | [p0; p1], IRBinOp (_, op, l, r, _) when isCommutativeOp op && isAssociativeOp op ->
        // A param reference lowers as IRVar over the param's VarId; IRParam
        // (positional) is accepted too so a callable built by either convention
        // is recognised.
        let slotOf (e: IRExpr) =
            match e with
            | IRVar (id, _) ->
                if id = p0.VarId then Some 0 elif id = p1.VarId then Some 1 else None
            | IRParam (_, idx, _) ->
                if idx = p0.Index then Some 0 elif idx = p1.Index then Some 1 else None
            | _ -> None
        (match slotOf l, slotOf r with
         | Some a, Some b when a <> b -> Some op
         | _ -> None)
    | _ -> None

/// A fold kernel over (accumulator a, cell x) that PICKS one of the two by one
/// comparison: a maximum, a minimum, in any spelling (either comparison, either
/// order of its operands or of its arms). The answer is the kind number of
/// blade_select_fold.h:
///
///   0  a > x ? a : x     2  x > a ? x : a     4  a < x ? a : x     6  x < a ? x : a
///   1  a >= x ? a : x    3  x >= a ? x : a    5  a <= x ? a : x    7  x <= a ? x : a
///
/// The two columns differ on a NaN (0, 1, 4, 5 take the cell, the others keep the
/// accumulator) and the two rows on +0 against -0.
/// Folding with such a kernel needs NO licence: the runtime form has the serial
/// chain's bits, NaNs and the zero's sign included.
///
/// `max` and `min` themselves are kinds 8 and 9: a NaN is kept and -0.0 is below
/// 0.0, so the value does not depend on the order at all. Of integers, which have
/// neither, they are kinds 0 and 4.
let foldKernelPick (callable: IRCallable) : int option =
    match callable.Params, callable.Body with
    | [ p0; p1 ], IRBinOp (_, IRMath2 ("max" | "min" as name), IRVar (l, _), IRVar (r, _), _)
        when (l = p0.VarId && r = p1.VarId || l = p1.VarId && r = p0.VarId) && stripUnits p0.Type = stripUnits p1.Type ->
        (match stripUnits p0.Type with
         | IRTScalar (ETFloat64 | ETFloat32) -> Some (if name = "max" then 8 else 9)
         | IRTScalar (ETInt64 | ETInt32) -> Some (if name = "max" then 0 else 4)
         | _ -> None)
    | [ p0; p1 ], IRIf (IRBinOp (_, op, l, r, _), t, e) ->
        let slotOf (e: IRExpr) =
            match e with
            | IRVar (id, _) -> if id = p0.VarId then Some 0 elif id = p1.VarId then Some 1 else None
            | IRParam (_, idx, _) -> if idx = p0.Index then Some 0 elif idx = p1.Index then Some 1 else None
            | _ -> None
        // `chosen` op' `other`, the comparison read from the side of the `then` arm
        let flipped = match op with IRGt -> Some IRLt | IRGe -> Some IRLe | IRLt -> Some IRGt | IRLe -> Some IRGe | _ -> None
        let same = flipped |> Option.map (fun _ -> op)
        let scalar (ty: IRType) =
            match stripUnits ty with
            | IRTScalar (ETFloat64 | ETFloat32 | ETInt64 | ETInt32) -> true
            | _ -> false
        (match slotOf l, slotOf r, slotOf t, slotOf e with
         | Some sl, Some sr, Some st, Some se when sl <> sr && st <> se && scalar p0.Type && stripUnits p0.Type = stripUnits p1.Type ->
             (if sl = st then same else flipped)
             |> Option.bind (fun cmp ->
                 let cellFirst = if st = 1 then 2 else 0
                 match cmp with
                 | IRGt -> Some (cellFirst + 0)
                 | IRGe -> Some (cellFirst + 1)
                 | IRLt -> Some (cellFirst + 4)
                 | IRLe -> Some (cellFirst + 5)
                 | _ -> None)
         | _ -> None)
    | _ -> None

/// A fold kernel over tuples that PICKS one of its two whole arguments by comparing one component, as the library's
/// argmax does: `if x[0] > best[0] then x else best`. The answer is the comparison's kind (`foldKernelPick`'s numbers,
/// read on that component), whether the kernel also lets the first NaN win (`|| (x[0] != x[0] && best[0] == best[0])`,
/// kinds 2 and 6 only), and the component. The fold then is a search for one cell: the tuple need be built only there.
type PickBy = { Kind: int; NanFirst: bool; Component: int }

let foldKernelPickBy (callable: IRCallable) : PickBy option =
    match callable.Params, callable.Body with
    | [ p0; p1 ], IRIf (cond, t, e) ->
        let whole (e: IRExpr) =
            match e with
            | IRVar (id, _) -> if id = p0.VarId then Some 0 elif id = p1.VarId then Some 1 else None
            | _ -> None
        let part (e: IRExpr) =
            match e with
            | IRTupleProj (v, k, _) -> whole v |> Option.map (fun slot -> (slot, k))
            | _ -> None
        let scalarAt (k: int) =
            match stripUnits p0.Type with
            | IRTTuple ts when k < ts.Length && ts |> List.forall (fun t -> (stripUnits t).IsIRTScalar) ->
                (match stripUnits ts[k] with
                 | IRTScalar (ETFloat64 | ETFloat32 | ETInt64 | ETInt32) -> true
                 | _ -> false)
            | _ -> false
        let comparison (cmp: IRExpr) =
            match cmp, whole t, whole e with
            | IRBinOp (_, op, l, r, _), Some st, Some se when st <> se ->
                (match part l, part r with
                 | Some (sl, kl), Some (sr, kr) when sl <> sr && kl = kr && scalarAt kl ->
                     let side = if sl = st then Some op else (match op with IRGt -> Some IRLt | IRGe -> Some IRLe | IRLt -> Some IRGt | IRLe -> Some IRGe | _ -> None)
                     let cellFirst = if st = 1 then 2 else 0
                     (match side with
                      | Some IRGt -> Some (cellFirst + 0, kl)
                      | Some IRGe -> Some (cellFirst + 1, kl)
                      | Some IRLt -> Some (cellFirst + 4, kl)
                      | Some IRLe -> Some (cellFirst + 5, kl)
                      | _ -> None)
                 | _ -> None)
            | _ -> None
        // x[k] != x[k] && best[k] == best[k], in either order
        let firstNan (k: int) (e: IRExpr) =
            let selfTest op slot (e: IRExpr) =
                match e with
                | IRBinOp (_, o, l, r, _) -> o = op && part l = Some (slot, k) && part r = Some (slot, k)
                | _ -> false
            match e with
            | IRBinOp (_, IRAnd, a, b, _) ->
                (selfTest IRNeq 1 a && selfTest IREq 0 b) || (selfTest IRNeq 1 b && selfTest IREq 0 a)
            | _ -> false
        if stripUnits p0.Type <> stripUnits p1.Type then None
        else
            match comparison cond with
            | Some (kind, k) -> Some { Kind = kind; NanFirst = false; Component = k }
            | None ->
                match cond with
                | IRBinOp (_, IROr, cmp, nan, _) ->
                    (match comparison cmp with
                     | Some ((2 | 6 as kind), k) when firstNan k nan -> Some { Kind = kind; NanFirst = true; Component = k }
                     | _ -> None)
                | _ -> None
    | _ -> None

/// Gap G42: a projection chain (`t[1]`, `t[0][1]`, flat or structural steps)
/// rooted at a binding the C++ lane holds as a FLAT tuple (flatTupleIdsCell)
/// -> (root, the flat position of the selected part's first leaf, the selected
/// part's IR type). None when the root is not such a binding, or a step does
/// not fit the type (the ordinary render then reports it).
let flatTupleProjection (e: IRExpr) : (IRExpr * int * IRType) option =
    // WALKER: spine -- peels an IRTupleProj chain to its root; default (root, steps) = "the root", safe because flatTupleProjection answers Some only for an IRVar root in flatTupleIdsCell and otherwise the ordinary tuple-projection render runs
    let rec peel (x: IRExpr) (steps: (int * bool) list) =
        match x with
        | IRTupleProj (inner, i, fl) -> peel inner ((i, fl) :: steps)
        | root -> (root, steps)
    match peel e [] with
    | (IRVar (id, rootTy) as root), steps when not steps.IsEmpty && (flatTupleIdsCell ()).Value.Contains id ->
        let step (state: (IRType * int) option) (i: int, isFlat: bool) =
            match state with
            | None -> None
            | Some (ty, off) ->
                match stripUnits ty with
                | IRTTuple ts when not isFlat && i >= 0 && i < ts.Length ->
                    let before = ts |> List.take i |> List.sumBy (fun t -> (IR.flattenTupleLeaves t).Length)
                    Some (ts[i], off + before)
                | IRTTuple _ as tt when isFlat ->
                    let leaves = IR.flattenTupleLeaves tt
                    if i >= 0 && i < leaves.Length then Some (leaves[i], off + i) else None
                | _ -> None
        steps |> List.fold step (Some (rootTy, 0))
        |> Option.map (fun (ty, off) -> (root, off, ty))
    | _ -> None

/// Does evaluating this callable WRITE something another evaluation could
/// observe -- transitively, through every callable its body names (calls,
/// kernels of inner folds and maps, lifted lambdas)? An assignment is LOCAL
/// (not a write) when its target's root is a `let` bound inside the walked
/// body itself -- a local accumulator, a local scratch array, a let-rec
/// buffer -- the typechecker's own notion of "a binding outside the body"
/// (formalism §5.2), except that a local bound directly to another NAME
/// (`let t = G`) may alias it and counts. Every other assignment counts, and
/// so does a call through a head that does not resolve to a callable (a
/// function-typed value: may do anything). Conservative: a "may".
///
/// Read by `foldReorderLicensed`: formalism §5.2 accepts a serial body's
/// write to a captured `let mut` as an ORDERED side effect, and a `comm`
/// clause says the kernel's VALUE is symmetric -- not that its applications
/// may be reordered, chunked across threads, or interleaved with the
/// element evaluations they used to follow (gap G41).
/// The walk itself is Blade.Optimize.exprMayWriteWith, shared with
/// Lowering's join-leg refusal (gap G43); here it resolves callees through
/// the codegen callable table.
/// The emission state's `Facts.ProgramLetValues` (CppEmission, CodeGenState.fs).
let programLetValuesCell () : Map<IRId, IRExpr> ref = (emission ()).Facts.ProgramLetValues

let computeProgramLetValues (modul: IRModule) : Map<IRId, IRExpr> =
    let acc = System.Collections.Generic.Dictionary<IRId, IRExpr>()
    let note (e: IRExpr) = iterIRExpr (fun n -> match n with IRLet (id, v, _) -> acc[id] <- v | _ -> ()) e
    for b in modul.Bindings do
        acc[b.Id] <- b.Value
        note b.Value
    for f in modul.Functions do note f.Body
    acc |> Seq.map (fun kv -> (kv.Key, kv.Value)) |> Map.ofSeq

/// The emission state's `Facts.ProgramCallbackArgs` (CppEmission, CodeGenState.fs).
let programCallbackArgsCell () : Map<IRId, IRExpr list> ref = (emission ()).Facts.ProgramCallbackArgs

/// The emission state's `Facts.ProgramMutableArrayLets` (CppEmission, CodeGenState.fs).
let programMutableArrayLetsCell () : Set<IRId> ref = (emission ()).Facts.ProgramMutableArrayLets

/// The plain-index array shapes, dense or ragged / dependent-index, whose
/// assignable let deep-copies its initializer in every lane
/// (genVarAliasBinding, the interpreter's IRLet arm, the LLVM lane's copyArr;
/// formalism 2.7).
let isDenseCopyLetType (t: IRType) : bool =
    match t with
    | ArrayElem at -> isPlainOrRaggedCopyIndexList at.IndexTypes
    | _ -> false

/// `let x = Z` (Z an existing dense array) whose x is assignable: x holds a
/// private copy, so a write through x writes nothing Z's other names see.
/// The same rule Lowering's write facts use (its `copied`).
let isCopiedArrayLet (id: IRId) : bool =
    Set.contains id (programMutableArrayLetsCell ()).Value
    && (match Map.tryFind id (programLetValuesCell ()).Value with
        | Some (IRVar (_, ty)) -> isDenseCopyLetType (stripUnits ty)
        | _ -> false)

let computeProgramCallbackArgs (modul: IRModule) : Map<IRId, IRExpr list> =
    // the SAME collector Lowering uses (Optimize.callbackTable)
    Blade.Optimize.callbackTable resolveCallable modul.Functions (modul.Bindings |> List.map (fun b -> (b.Id, b.Value)))

let private codegenWriteFacts (deferred: Map<IRId, IRExpr>) : Blade.Optimize.WriteFacts =
    { Resolve = resolveCallable
      OuterLet = (fun id ->
          match Map.tryFind id deferred with
          | Some v -> Some v
          | None -> Map.tryFind id (programLetValuesCell ()).Value)
      // an assignable dense `let x = Z` deep-copies Z in every lane (gap G46:
      // the C++ kernel-body let copies too now), so a write through x is local
      CopiedLet = isCopiedArrayLet
      UnknownIsWrite = true
      // a callback joins EVERY argument its call sites pass (Codex finding 22)
      MovesInto = (fun r -> Map.tryFind r (emission ()).Facts.OwnedMoveAssigns.Value)
      KeepsNothing = (fun f -> (emission ()).Facts.ClosedFrames.Value.Contains f)
      Callbacks = (fun id ->
          match Map.tryFind id (programCallbackArgsCell ()).Value with
          | Some args when not args.IsEmpty -> Some args
          | _ -> None) }
let callableMayWrite (callable: IRCallable) : bool =
    Blade.Optimize.callableMayWriteWith (codegenWriteFacts Map.empty) callable

/// `callableMayWrite`'s rule over a bare kernel BODY (a loop nest's
/// `KernelExpr`), every callable it names judged transitively; `deferred`
/// (ctx.DeferredComputations) lets it follow a named unforced computation the
/// body reads to the kernels that run when it is read.
let exprMayWriteIn (deferred: Map<IRId, IRExpr>) (body: IRExpr) : bool =
    Blade.Optimize.exprMayWriteWith (codegenWriteFacts deferred) body

let exprMayWrite (body: IRExpr) : bool = exprMayWriteIn Map.empty body

/// The declarations that read a loop nest's run-time bounds once, above it, and
/// each level's constant. Levels over one text (a triangle, two axes of one
/// array) share it. The caller owns the proof that the body cannot move a bound
/// (CodeGenLoopNest.hoistNestBounds, readBoundsOnce below).
let internal declareLoopBounds (levels: (int * string) list) : string list * Map<int, string> =
    if levels.IsEmpty then ([], Map.empty)
    else
        // numbered like scalarPreReads' locals: two nests can share one C++ scope
        let cell = (emission ()).Handoffs.PreReadNests
        cell.Value <- cell.Value + 1
        let nestNo = cell.Value
        let read = levels |> List.distinctBy snd |> List.map (fun (k, bound) -> (bound, $"__lb{nestNo}_{k}"))
        let nameOf = Map.ofList read
        (read |> List.map (fun (bound, name) -> $"const size_t {name} = {bound};"),
         levels |> List.map (fun (k, bound) -> (k, Map.find bound nameOf)) |> Map.ofList)

/// THE BOUNDS OF A LOOP WRITTEN BY HAND (no LoopNestCodeGen: `A [+] B`, a copy,
/// a guard's or a choice's cells), read once above it (gap G816): the
/// declarations to emit before the outermost header, and each level's bound
/// text. `bounds` are literalOrRuntimeExtentOfArray's texts, outermost first; a
/// literal is no load and stays.
///
/// The proof is hoistNestBounds': the text names the extents table of an array
/// bound before the loop, a table is written only where its array is made, and
/// the loop's own stores go to the cells of a fresh pool. `mayWrite` says that
/// something the loop calls may write (it could rebind the array): then every
/// header keeps its read.
let internal readBoundsOnce (mayWrite: bool) (bounds: string list) : string list * string list =
    let isLiteral (b: string) = fst (System.Int64.TryParse b)
    if mayWrite then ([], bounds)
    else
        let (decls, nameOf) = declareLoopBounds (bounds |> List.indexed |> List.filter (fun (_, b) -> not (isLiteral b)))
        (decls, bounds |> List.mapi (fun k b -> Map.tryFind k nameOf |> Option.defaultValue b))

/// May calling the kernel `e` write (callableMayWrite)? One that does not
/// resolve may.
let internal kernelMayWrite (e: IRExpr) : bool =
    match resolveCallable e with
    | Some c -> callableMayWrite c
    | None -> true

/// A NAME IS READ WHERE IT IS WRITTEN (LEAD.md L10 and its correction, L20;
/// decision-6 reviewer N1). The ORDERED emissions -- a root call whose
/// arguments, or a tuple whose members, are bound to temporaries before the
/// assembly (CodeGenBinding.genOrderedCallBinding / genMemberOrderedTupleBinding,
/// a function body's splitOrderedArgs) -- leave a plain name in place, so the
/// name is read at the assembly, AFTER every later part's temporary. A name
/// some assignment REBINDS (computeReboundVarIds: a scalar or function-typed
/// `let mut`, a whole array assignment `arr = [7]`; an element write is not a
/// rebinding) then read the value a later part wrote: `rd3(arr3, swap3(1),
/// arr3(0))` passed the new array where the interpreter passes the old one.
/// Part `k` is such a name, and some LATER part may write (exprMayWrite,
/// transitive through every callable it names): the name must be read at its
/// own position. For an array the read copies the WRAPPER (`auto`, the
/// storage pointer and extents), so the old storage is what the call sees and
/// an element write through a `mut` parameter still reaches it (identity).
let nameReadBeforeWrites (name: IRExpr) (later: IRExpr list) : bool =
    match name with
    | IRVar (id, _) when (reboundVarIdsCell ()).Value.Contains id -> later |> List.exists exprMayWrite
    | _ -> false

/// `nameReadBeforeWrites` for part `k` of `parts` against the parts after it.
let nameReadBeforeLaterWrite (parts: IRExpr list) (k: int) : bool =
    nameReadBeforeWrites parts[k] (List.skip (k + 1) parts)

/// THE RETENTION FACTS (gap G221; Blade.Optimize.retentionAnalyzer): may a call
/// of this callable leave a reference to storage it was handed in storage that
/// outlives the call? Same write facts as callableMayWrite.
let callableMayRetain (callable: IRCallable) : bool =
    Blade.Optimize.callableMayRetainWith (codegenWriteFacts Map.empty) callable

/// Is every reference to storage gone when a call of `callable` ends, but for its value?
let callKeepsNothing (frame: Set<IRId>) (callable: IRCallable) : bool =
    Blade.Optimize.callKeepsNothingWith (codegenWriteFacts Map.empty) frame callable

/// The same of a block of statements.
///
/// An owned move into a name of the function around the block gives that name an array of the
/// block's. In a function which holds arrays to its end the move may be a plain one, whose
/// array the end of the call frees, so there it is kept; in main it frees by itself.
let blockKeepsNothing (block: IRExpr) : bool =
    let lets = System.Collections.Generic.HashSet<IRId>()
    block |> iterIRExpr (function IRLet (id, _, _) -> lets.Add id |> ignore | _ -> ())
    let facts = codegenWriteFacts Map.empty
    let facts = if (emission ()).Scope.FramePools.IsSome then { facts with MovesInto = (fun _ -> None) } else facts
    Blade.Optimize.blockKeepsNothingWith facts (Set.ofSeq lets) block

/// One checker (one summary table) for a scope's statements: `locals` are the
/// scope's own lets (a whole rebinding of one is local), `privates` the lets
/// whose cells a direct store fills privately.
let retentionChecker () : Set<IRId> -> Set<IRId> -> IRExpr -> bool =
    Blade.Optimize.retentionCheckerWith (codegenWriteFacts Map.empty)

/// The same, taking each whole assignment `T = R` of `moves` for the pool transfer it is proposed to be: the owned-move
/// planner's reading, which declines them all when one of them fails its own checks.
let retentionCheckerMoving (moves: Map<IRId, IRId>) : Set<IRId> -> Set<IRId> -> IRExpr -> bool =
    Blade.Optimize.retentionCheckerWith { codegenWriteFacts Map.empty with MovesInto = (fun r -> Map.tryFind r moves) }

/// May evaluating this expression (a consumer an emitter frees a temporary
/// after) retain a reference to storage it reads? Fail closed.
let exprMayRetain (e: IRExpr) : bool = retentionChecker () Set.empty Set.empty e

/// Does this fold kernel demand REPRODUCIBLE evaluation? True when the
/// callable itself is a `where repro` function, or when it is the
/// eta-expanded wrapper around one (`lambda(a, b) -> f(a, b)` -- the shape a
/// named function takes in kernel position; the wrapper carries no clause of
/// its own, so the demand is read off the callee). A repro demand VETOES the
/// reorder licence below even when `comm` grants it: comm says reordering is
/// mathematically sound, repro says the operation sequence is the contract.
let foldKernelReproVetoed (callable: IRCallable) : bool =
    callable.IsRepro
    || (match callable.Body with
        | IRApp ((IRVar _) as f, _, _) ->
            (match resolveCallable f with
             | Some callee -> callee.IsRepro
             | None -> false)
        | _ -> false)

/// May a fold through `callable` be reordered/reassociated across threads?
/// Answers only the LICENCE question -- whether omp was requested is separate
/// (callable.IsOmpParallel), so the two can be reported independently.
/// `where repro` vetoes unconditionally: this one predicate gates the OpenMP
/// fold paths, every K-lane / `omp simd reduction` fold form, and the LLVM
/// lane's fast-math flags, so the veto lands on all of them at once. (The
/// BUILD-wide twin, BLADE_FP_REPRO=1, is `fpReassocEnabled` -- checked beside
/// this predicate at each site, because the predicate is also read as a FACT
/// about the kernel, e.g. by the Path B chunk plan, whose route selection must
/// not depend on a build knob.)
///
/// A kernel that WRITES (`callableMayWrite`) is never licensed, whatever its
/// clauses: its applications are ordered side effects (formalism §5.2), so
/// every reordered form -- a Path B team reached through the MAP's
/// `omp(i: 1)`, K lanes that evaluate eight elements before combining them,
/// the LLVM fast-math flags -- would change what the program does, not just
/// its rounding (gap G41). The front end's BL4005 ban covers only a PARALLEL
/// body, and a `comm` fold kernel is not one.
///
/// A CLAUSE licence (`comm`, or a deduced commutativity) needs ASSOCIATIVITY
/// too, proved over the integers / reals (ledger G444,
/// Deduce.proveFoldAssociative, grafted as `FoldAssoc`): a commutative kernel
/// that is not associative (`(a + b) / 2.0`) keeps the ascending serial
/// chain in every lane and build. A builtin operator body is associative by
/// itself.
let foldReorderLicensed (callable: IRCallable) : bool =
    not (foldKernelReproVetoed callable)
    && not (callableMayWrite callable)
    && ((foldKernelBuiltinOp callable).IsSome
        || foldClauseLicensed callable)


/// The licence as the CLAUSES state it, before associativity (G444): what a
/// fold's other refusals are judged against, so a kernel that may fail is
/// reported as such (`foldReassocRefusal`) whether or not it is also
/// unproved associative. Never an admission on its own.
let foldReorderClaimed (callable: IRCallable) : bool =
    not (foldKernelReproVetoed callable)
    && not (callableMayWrite callable)
    && (callable.IsCommutative
        || not (List.isEmpty callable.CommGroups)
        || (foldKernelBuiltinOp callable).IsSome)

/// Why a fold whose clauses claim the licence does not have it: the kernel is
/// not proved associative (G444). None when it is licensed or claims nothing.
let foldAssocRefusal (callable: IRCallable) : string option =
    if not (foldReorderClaimed callable) || foldReorderLicensed callable then None
    else
        let why = match callable.FoldAssoc with FoldAssocNotProved why -> why | _ -> "associativity not proved"
        Some $"{why}; the `comm` licence alone does not reassociate a fold, G444"

/// The `blade plan` fold-form text of a fold `foldReorderLicensed` refuses,
/// naming the write when that is the reason.
let unlicensedFoldForm (callable: IRCallable) : string =
    if callableMayWrite callable then
        "serial (the fold kernel writes a captured binding: its applications are ordered side effects; no licence -- comm, omp on the fold or the map -- reorders or threads them)"
    elif foldKernelReproVetoed callable then
        // the kernel's own `where repro`, or the ENCLOSING repro function's
        // demand its lifted kernel inherits (Lowering's InRepro; gap G74)
        "serial (no reorder licence: a `where repro` demand -- the kernel's own or its enclosing function's -- keeps the ordered chain)"
    else
        match foldAssocRefusal callable with
        | Some why -> $"serial ({why})"
        | None -> "serial (no reorder licence)"

/// An operand's extent along `dim`, as a C++ expression: the LITERAL when the
/// operand's own index record carries one, else the runtime `.extents[dim]`
/// read that every intrinsic emitter used to hardcode.
///
/// This is the rule the gemv/syrk dispatches apply to their `n`, lifted so the
/// intrinsic/IIFE emitters can share it instead of each restating
/// `.extents[0]`. Baking is sound because Phase 4
/// (`IRMono.shapeMonomorphizeModule`) writes a literal into `IRIndexTypeG.Extent`
/// only when EVERY occurrence of the symbolic name was pinned to the SAME
/// literal, and `shapeRewriteType` confines the rewrite to `Extent` -- it never
/// touches a body's `extents(A)` read. Deliberately matches `IRLit (IRLitInt
/// n)` ONLY, not the broader literal-arithmetic evaluation `renderExtentExpr`
/// does: this is a loop bound in a hot emitter, and the narrow rule is the one
/// with an existing precedent.
///
/// The payoff is not the removed load (any compiler hoists an invariant one)
/// but the TRIP COUNT: a literal bound lets GCC unroll and vectorize a short
/// fiber sweep that an opaque `.extents[0]` leaves as a counted loop.
let literalOrRuntimeExtent (ty: IRType) (name: string) (dim: int) : string =
    // Delegates to the IRArrayType core (defined earlier, next to the gram/
    // matmul emitters' uses) so the dense-axis -> record mapping is done
    // identically at every site; parallel implementations of this rule have
    // twice existed and both times disagreed on exactly that mapping.
    match ty with
    | ArrayElem at -> literalOrRuntimeExtentOfArray at name dim
    | _ -> $"{name}.extents[{dim}]"

/// The deterministic K-lane accumulation body, as unindented C++ statements.
/// SHARED by every `fpReassocEnabled ()` site so the emitted shape -- and
/// therefore the numeric answer -- cannot drift between them, and so it stays
/// the same shape Path B's chunked fold already uses (Round C, measured).
///
/// Emits, for the caller's lane count `K` (`foldLaneCount`, or
/// `laneCountForStreams` where the body reads several operand streams) and the
/// half-open range `[lo, hi)`:
///
///   T L0 = elem(lo + 0); ... T L7 = elem(lo + 7);   // seed: no identity needed
///   size_t i = lo + 8;
///   for (; i + 8 <= hi; i += 8) {                   // 8 INDEPENDENT chains
///       combine(L0, elem(i + 0)); ... combine(L7, elem(i + 7));
///   }
///   if (i < hi) { combine(L0, elem(i)); i++; }      // tail: at most K-1 left,
///   ... (through L6) ...                            // lane K-1 can never get one
///   combine(L0, L1); ... combine(L0, L7);           // fixed ASCENDING combine
///
/// and returns that list together with the name of the lane holding the result
/// (`L0`). No pragma of any kind: this is pure instruction-level parallelism,
/// so it is safe to drop inside an already-parallel loop nest (a `#pragma omp
/// parallel for` there would nest teams) and the answer does not depend on any
/// team size. Callers own the `hi - lo < K` short fallback and the disposal of
/// the result lane.
///
/// SEPARATE NAMED LOCALS, not `T lane[K]`: an array kept live by index
/// arithmetic can defeat scalar replacement, leaving every lane update a
/// load-modify-store to the stack -- reintroducing exactly the latency the
/// lanes exist to remove. The fully-unrolled K-1 tail is the price.
///
/// `combine acc rhs` renders one complete fold statement (semicolon included),
/// which is what lets `+=` (prodsum) and `acc = W(acc, x)` (reduce) share this.
///
/// `k` is passed IN rather than read from `foldLaneCount` here because the
/// budget rule (`laneCountForStreams`) makes it a function of the body's
/// operand-stream count; every caller must therefore state the K its emitted
/// order is a function of. Callers whose body reads one stream pass
/// `foldLaneCount` and emit exactly what they emitted before the parameter
/// existed.
let internal fpReassocLaneStmts
        (k: int)
        (elemStr: string)
        (lanePrefix: string)
        (idxName: string)
        (loExpr: string)
        (hiExpr: string)
        (elemAt: string -> string)
        (combine: string -> string -> string)
        : string list * string =
    let lane (l: int) = $"{lanePrefix}{l}"
    // Lane l's seed index. `lo` is the literal 0 at the intrinsic sites, and
    // `0 + 3` would be noise there; everywhere else it is a hoisted `const`.
    let atLo (l: int) = if loExpr = "0" then string l else $"{loExpr} + {l}"
    let stmts =
        [ for l in 0 .. k - 1 -> $"{elemStr} {(lane l)} = {(elemAt (atLo l))};" ]
        @ [ $"size_t {idxName} = {(atLo k)};"
            $$"""for (; {{idxName}} + {{k}} <= {{hiExpr}}; {{idxName}} += {{k}}) {""" ]
        @ [ for l in 0 .. k - 1 ->
              "    " + combine (lane l) (elemAt ($"{idxName} + {l}")) ]
        @ [ "}" ]
        @ [ for l in 0 .. k - 2 ->
              $$"""if ({{idxName}} < {{hiExpr}}) { {{(combine (lane l) (elemAt idxName))}} {{idxName}}++; }""" ]
        @ [ for l in 1 .. k - 1 -> combine (lane 0) (lane l) ]
    (stmts, lane 0)

/// The C++ `reduction(<op>:acc)` operator for a builtin fold body, when OpenMP
/// knows an identity for it. `+` and `*` only: those are the two whose private
/// initializer (0 / 1) is unambiguous for every element type Blade folds, and
/// they are the ones the plan's Path A commits to. `&&`/`||` are licensed by
/// `isCommutativeOp`/`isAssociativeOp` and ARE valid OpenMP reduction
/// identifiers, but no Blade fold reaches these sites with a `bool` element
/// type today, so they are left out rather than shipped unmeasured; everything
/// else licensed goes down the manual chunked path (Path B) or the K-lane form,
/// neither of which needs an identity at all.
///
/// DEFINED HERE, far above Path A's chunked-fold reader, because the
/// BLADE_FP_REASSOC simd form needs it from `simdReducibleElem`'s neighbourhood
/// onwards -- `fpReassocSimdOp` sits with the rest of the knob's machinery, and
/// F# is order-dependent. Same reason `foldLaneCount` and the licence
/// predicates live up here.
let ompReductionOperator (op: IRBinOp) : string option =
    match op with
    | IRAdd -> Some "+"
    | IRMul -> Some "*"
    | _ -> None

/// Is `elemStr` a C++ type OpenMP's builtin `+`/`*` reduction identifiers are
/// defined for, and that a SIMD lane can hold?
///
/// The list is closed on purpose. `reduction(+:x)` on a class type is not a
/// portable construct (whether the builtin identifiers apply to a type with an
/// `operator+` is compiler-dependent, and `declare reduction` would be the
/// portable spelling), and `std::complex<double>` and `std::string` both reach
/// `elemTypeToCpp`. A fold over either keeps the K-lane form, which needs no
/// identity and no vector lane -- it is plain instruction-level parallelism
/// over whatever `combine` the caller passes.
let internal simdReducibleElem (elemStr: string) : bool =
    match elemStr with
    | "double" | "float" | "int32_t" | "int64_t" -> true
    | _ -> false

/// The `omp simd reduction` accumulation body, as unindented C++ statements:
/// the SECOND emission form BLADE_FP_REASSOC can spend its licence on, and a
/// sibling of `fpReassocLaneStmts` rather than a replacement for it.
///
/// Emits, for the half-open range `[lo, hi)` and an accumulator the caller has
/// already DECLARED AND SEEDED:
///
///   BLADE_OMP_SIMD_REDUCTION(+:acc)
///   for (size_t i = lo; i < hi; i++) {
///       acc = acc + elem(i);
///   }
///
/// WHY THIS CAN BEAT THE LANES. Both forms buy the same thing -- independent
/// partial sums that break the serial dependence chain through the fold -- but
/// they ask for it at different levels. The lane form asks for it in SCALARS and
/// relies on the C++ compiler's SLP pass to pack K named locals into vectors;
/// where that pass packs them through a shuffle network the packing costs as
/// much as the chain it removed (measured: the dot shape, where 8 named lanes
/// land at parity with the serial chain through a vunpck/vpermpd permute
/// storm). The simd form asks for it in VECTORS directly: the vectorizer owns
/// the accumulator, so the partials are born in lanes and never marshalled.
///
/// WHAT IT COSTS. The lane count -- and therefore the summation order -- stops
/// being a property of the emitted text and becomes a property of the compiler
/// and its flags (vector width, unroll factor, whether it vectorized at all).
/// That is a trade the knob is allowed to make and the lane form was not: see
/// the contract note at `fpReassocEnabled`, which the policy change to
/// "optimized Release builds are non-repro" is what licenses.
///
/// NO SHORT FALLBACK, no seed lanes, no tail peel, no fixed combine order: the
/// loop IS the serial loop, and every reassociation is the pragma's. That is
/// why this emitter is four lines and its sibling is twenty -- and why a `hi -
/// lo` below the vector width is not a special case here (the vectorizer emits
/// its own scalar remainder).
///
/// `accName` must name a plain local: OpenMP reduction list items may not be
/// struct members or dereferences. Every caller passes either its own IIFE
/// accumulator or `bindingCppName`, both of which are locals.
///
/// `prelude` is emitted at the top of the loop body, before the accumulate.
/// Empty for the `prodsum` IIFE, whose element is just a subscript product; the
/// reduce-over-computation site puts the level's ELEMENT PEELS there, so that
/// its body expression is written straight into the vectorized loop rather than
/// behind a lambda the vectorizer would have to see through. (The lane form has
/// to use a lambda -- it evaluates the body at K different indices and would
/// otherwise re-render it K times -- which is exactly the asymmetry that makes
/// one shared `elemAt` insufficient here.)
let internal fpReassocSimdStmts
        (opStr: string)
        (accName: string)
        (idxName: string)
        (loExpr: string)
        (hiExpr: string)
        (prelude: string list)
        (elemAt: string -> string)
        : string list =
    [ $"BLADE_OMP_SIMD_REDUCTION({opStr}:{accName})"
      $$"""for (size_t {{idxName}} = {{loExpr}}; {{idxName}} < {{hiExpr}}; {{idxName}}++) {""" ]
    @ (prelude |> List.map (fun s -> "    " + s))
    @ [ $"    {accName} = {accName} {opStr} {(elemAt idxName)};"
        "}" ]

/// The reduction operator the simd form would use for a fold through
/// `callable` over `elemStr` elements -- `None` when the simd form is not
/// available and the caller must keep the K-lane form.
///
/// TWO conditions, and they are different in kind. The ELEMENT TYPE condition
/// is portability (see `simdReducibleElem`). The OP condition is that OpenMP's
/// reduction clause names an OPERATOR, not a function: a `comm`-declared user
/// kernel is licensed to be reassociated but its combine is a call
/// `w(acc, x)`, which is not a reduction-statement form -- there is no identity
/// to seed private copies with and no operator to name in the clause. Such a
/// fold keeps the lane form, which needs neither. So the split is:
///
///   builtin `+`/`*` body  -> simd form (this returns Some)
///   comm-declared kernel  -> K-lane form (this returns None)
///
/// and `foldReorderLicensed` -- unchanged -- still gates whether either is
/// reached at all.
let internal fpReassocSimdOp (callable: IRCallable) (elemStr: string) : string option =
    if not (simdReducibleElem elemStr) then None
    else foldKernelBuiltinOp callable |> Option.bind ompReductionOperator

/// Is a domain fold's MAP kernel free of side effects, so that its cells may
/// be evaluated in another order (the diagonal walk) or on a thread team? The
/// fold's licence covers only the COMBINE; nothing has vetted the map body the
/// way BL4005 vets an omp body: a map kernel may assign a captured `let mut`
/// or print in serial code, and then the cell order (or a team) is observable.
/// Conservative: no assignment anywhere in the body, and every callee either a
/// function whose effect summary rules out mutation and output or a lambda
/// whose body passes the same test.
let domainMapKernelPure (body: IRExpr) : bool =
    let visited = System.Collections.Generic.HashSet<IRId>()
    let rec ok (e: IRExpr) : bool =
        match e with
        | IRAssign _ -> false
        | IRApp (f, _, _) ->
            let calleeOk =
                match f with
                | IRVar _ ->
                    (match resolveCallable f with
                     | Some cl when not cl.Effects.Unknown -> not cl.Effects.Mutates && not cl.Effects.EmitsOutput
                     | Some cl -> (not (visited.Add cl.Id)) || ok cl.Body
                     | None -> false)
                | _ -> ok f
            calleeOk && (childrenOf e |> List.forall ok)
        | _ -> childrenOf e |> List.forall ok
    ok body

/// The order a FOLD over a closed-form domain walks its cells.
type DomainFoldOrder =
    /// k = i - j outermost, a contiguous run of i inside (Types.domainDiagonal).
    | DomainDiagonalOrder of Blade.Types.DomainDiagonal
    /// The plan's lexicographic affine nest, and why the diagonal was declined.
    | DomainLexOrder of reason: string

/// THE one decision, shared by `blade plan`'s `[domain-enum v1]` line, the C++
/// domain fold arm (CodeGenBinding) and the LLVM lane's domain folds, so the
/// lanes walk the same order and the plan says which and why (docs/formalism.md,
/// "Diagonal order of a licensed band fold"). The diagonal is taken only under
/// the REORDER LICENCE on a builtin `+`/`*` fold -- a `BLADE_FP_REPRO=1` build,
/// a `where repro` fold kernel and any other kernel keep the lex order and its
/// bits -- over a band (two fields, a difference bounded on both sides with
/// unit slope) whose map kernel subscripts no matrix (a diagonal strides a
/// matrix by a row). `mapKernelBody` None = unknown, which keeps the lex order.
let domainFoldOrder (foldCallable: IRCallable option) (mapKernelBody: IRExpr option) (plan: DomainPlan) : DomainFoldOrder =
    match Blade.Types.domainDiagonal plan with
    | None -> DomainLexOrder "not a band: no two-field conjunct bounds the difference of the fields from both sides with unit slope"
    | Some dg ->
    match foldCallable with
    | None -> DomainLexOrder "the fold kernel does not resolve to a callable"
    | Some cl when (foldKernelBuiltinOp cl).IsNone ->
        DomainLexOrder "the fold kernel is not the builtin + or *: only a builtin reduction may walk the band by diagonal"
    | Some cl when foldKernelReproVetoed cl -> DomainLexOrder "the fold kernel is `where repro`: the lexicographic order is the contract"
    | Some _ when not (Blade.CodeGenState.fpReassocEnabled ()) ->
        DomainLexOrder "BLADE_FP_REPRO=1: a repro fold keeps the lexicographic order"
    | Some _ when not (Blade.CodeGenState.domainDiagonalEnabled ()) -> DomainLexOrder "BLADE_DOMAIN_DIAGONAL=0"
    | Some _ when (match mapKernelBody with Some b -> Blade.IR.kernelSubscriptsRank2 b | None -> true) ->
        DomainLexOrder "the map kernel subscripts a matrix, which a diagonal walk would stride by a row"
    | Some _ when (match mapKernelBody with Some b -> not (domainMapKernelPure b) | None -> true) ->
        DomainLexOrder "the map kernel may assign a capture or emit output: its cells' side effects keep the lexicographic order"
    | Some _ -> DomainDiagonalOrder dg

/// `blade plan`'s rendering of a domain fold's order.
let domainFoldOrderText (plan: DomainPlan) (order: DomainFoldOrder) : string =
    match order, plan.Levels with
    | DomainDiagonalOrder dg, [ l0; l1 ] ->
        $"order: diagonal (k = {l0.Field} - {l1.Field} outer, k in [{dg.KLo}, {dg.KHi}]; {l0.Field} inner and contiguous) -- a licensed fold over a difference-bounded band: same cells, same per-cell arithmetic, and a term depending only on {l0.Field} - {l1.Field} is invariant in the inner run"
    | DomainDiagonalOrder _, _ -> "order: diagonal"
    | DomainLexOrder why, _ -> $"order: lexicographic ({why})"


/// The element types the packed register tiles take, as the C++ type name.
let packedTileElem (elemStr: string) : bool = elemStr = "double" || elemStr = "float"

/// The BLAS-style letter of a packed-tile entry (`dgemm_nn` / `sgemm_nn`).
let packedTileLetter (elemStr: string) : string = if elemStr = "float" then "s" else "d"

let private roundUpTo (width: int64) (n: int64) : int64 = (n + width - 1L) / width * width

/// Is the packed native matmul kernel (blade_packed_gemm.hpp's `?gemm_nn`)
/// worth it for an M x K times K x N product? THE one statement of the rule:
/// the matmul emitter decides at compile time on the literal extents, and the
/// header carries no runtime copy to drift from it.
///
/// The tile has the extents in its type, reads A in place and packs B only from
/// 24 rows on, so it beats the i-t-j loop almost from the start. Measured on 616
/// shapes (m 3..24, k 2..24, n 1..33; g++ 14, one thread, Emerald Rapids) in
/// Float64 under the AVX-512 tile, the 32-byte tile and the 32-byte tile for
/// znver3, and in Float32 under AVX-512: of the 530 shapes the rule takes, 4 run
/// slower than 0.9 of the loop on one of them (k = 2 each time), the geometric
/// mean is 2.7 to 3.9 times faster. One row, or one column, is a product with a
/// vector and stays with the loop.
let packedGemmWorth (m: int64) (k: int64) (n: int64) : bool =
    m >= 3L && n >= 2L && m * k * n >= 48L

/// Is the same tile (`?gemm_nt`) worth it for gram(A, B) over two arrays, m
/// rows by p rows over k samples? THE one statement of the rule, on the literal
/// extents. A cost model in tenths of a MAC, because the jam it replaces is much
/// faster than matmul's loop: the tile pays for packing B's transpose (padded
/// to whole vectors), for touching the output and a fixed cost. Fitted to 560
/// shapes (m 3..24, k 2..24, p 2..33) on the same four builds as
/// `packedGemmWorth`, minding the worst of them: the worst shape taken runs at
/// 0.6 of the jam in Float64 (32-byte tile, k = 4) and at 0.25 in Float32.
let packedGramWorth (elemStr: string) (m: int64) (k: int64) (p: int64) : bool =
    let (pack, fixedCost, width) = if elemStr = "float" then (10L, 800L, 16L) else (8L, 200L, 8L)
    let pPad = roundUpTo width p
    m >= 3L && p >= 2L
    && 10L * m * k * p > pack * k * pPad + 32L * m * pPad + fixedCost

/// Does a two-operand contraction (`LinAlgPatterns.classifyContraction`) go to
/// the register tile (`blade_pgemm::contract`): m broadcast rows, k summed terms,
/// n columns stored side by side? It is matmul's product, or gram's when the
/// vectorized operand is read by rows (`byRows`), and has that rule.
let contractionWorth (elemStr: string) (byRows: bool) (m: int64) (k: int64) (n: int64) : bool =
    if byRows then packedGramWorth elemStr m k n else packedGemmWorth m k n

/// The tile's shape as `blade plan` states it: the C++ compiler's target
/// decides (blade_tiles.h), so the emitter names both.
let registerTileText (elemStr: string) : string =
    if elemStr = "float" then "6x16 register tile, 8x48 with AVX-512"
    else "6x8 register tile, 8x24 with AVX-512"

/// Inside a `where repro` body of a build that contracts, products are rounded
/// before they are added (the emitted function carries fp-contract=off), and a tile
/// lives outside that function. The rectangular tile has a form that rounds them
/// itself (`SEP`, blade_packed_gemm.hpp); the triangular tiles do not and decline.
let tileMustRound () : bool =
    Blade.LinAlgPatterns.reproScopeActive () && not (Blade.Knobs.fpContractOff ())
let tileMustRoundText = "inside a `where repro` body every product is rounded before it is added, and this tile would fuse the two"

/// What the packed-triangle tile replaces. The three run at very different
/// speeds, so each has its own crossover.
type TriangleRival =
    /// The unroll-and-jammed gram(A, A) nest, the inline chain of a short row,
    /// or the serial fold of a repro build.
    | RivalChain
    /// The K-lane fold per cell (blade_fold_lanes.hpp).
    | RivalLaneFold

/// Is the packed-triangle SYRK tile (blade_packed_gemm.hpp's `?syrk_tri`)
/// worth it for a p x p same-array row contraction over k samples? THE one
/// statement of the rule, decided at compile time on the literal extents (the
/// header carries no copy). Cost models in MACs, fitted to 262 shapes per
/// element type (p 4..201, k 4..1001; g++ 14, one thread, Emerald Rapids)
/// under the AVX-512 tile, the 32-byte tile and the 32-byte tile for znver3.
/// Against a chain the tile pays per row, per output cell and a fixed cost.
/// Against the lane fold, which runs at the same width without packing, it
/// wins later the longer the rows are: a Float32 fold over 1001 samples is
/// the faster one up to p = 93. Its edge was then checked on 58 emitted
/// programs of 11 to 101 samples, because a kernel bench reads the short folds
/// too slow. Below p = 10 a tile is mostly padding.
/// The LLVM lane asks the same rule for the same nest (`commNestRival`): its
/// per-cell dot is vectorized under the same licence as the lane fold. Its own
/// crossover has not been measured.
let packedTriWorth (elemStr: string) (rival: TriangleRival) (p: int64) (k: int64) : bool =
    match rival with
    | RivalChain when elemStr = "float" ->
        p >= 10L && 7L * k * p * p > 40L * k * p + 40L * p * p + 20000L
    | RivalChain ->
        p >= 10L && 2L * k * p * p > 10L * k * p + 5L * p * p + 5000L
    | RivalLaneFold when elemStr = "float" -> p >= 11L && p * (k + 280L) > 120L * k
    | RivalLaneFold -> p >= 10L && p * (3L * k + 200L) > 120L * k + 900L

/// The tile's sample-block cap, passed to `?syrk_tri` as its `kcMax` so the
/// plan line and the header cannot disagree: k samples run in
/// nkb = ceil(k / cap) BALANCED blocks of ceil(k / nkb) (k = 1001: 3 x 334).
/// 336 keeps the 6 x KC A micro-panel (16 KB) resident in Zen 3's 32 KB L1d
/// beside the streaming B lines; 256 / 336 / 400 measured within 2% at
/// 1601 x 1001, 192 ~5% slower (more output reload passes).
let syrkTileKcMax = 336L

/// The balanced sample block the header derives from `syrkTileKcMax` (stated
/// here only for the `blade plan` line).
let syrkTileKc (k: int64) : int64 =
    if k <= 0L then 0L
    else
        let nkb = (k + syrkTileKcMax - 1L) / syrkTileKcMax
        (k + nkb - 1L) / nkb

/// BLADE_TILE_TUNE: the packed-tile drivers' SPEED-ONLY parameters, for A/B
/// sweeps -- `key=value` pairs separated by commas or spaces, unknown keys
/// ignored, a malformed value = the default. No bit depends on any of them
/// (every cell is one owner's chain in one order whatever the visiting order
/// or block size), so they need no licence and apply under BLADE_FP_REPRO=1.
/// Read per call; they change the EMISSION (the driver's arguments), so the
/// exe cache keys on them for free.
///   syrk_g   row panels per GROUP in dsyrk_tri / blade_dsyrk_tri_f64 (1..8):
///            G A micro-panels are packed together and each column panel is
///            read once from L3 and reused G times from L1 (default 4;
///            1 = the previous order, every column panel from L3 per row panel)
///   anti_kc  sample-block cap INSIDE an antisym tile visit (P and Q partials
///            spilled and reloaded exactly between balanced blocks; 0 = the
///            whole chain in one block, the default)
///   anti_g   row panels per GROUP in dantisym_tri / blade_dantisym_tri_f64:
///            unset = per regime (`antisymRowGroup`: 1, the previous order,
///            for a serial tile; the cache budget for a TEAM-ELIGIBLE one --
///            licence, thread emission, static work cap >= 2), 0 = the
///            compile-time cache budget, 1..8 = forced
///   tri_edge the syrk / simplex EDGE tiles' kloop (blade_tiles.h
///            blade_tri_tile_edge): 1 = only the accumulators with a real lane
///            (the default), 0 = the full 6 x 8 kloop
///   epi_blk  the cell epilogue's producer block between lane-state feeds
///            (`cellEpiBlock`: default 256, a multiple of the lane block)
///   epi_blk_r  the cell-chain mini-block (`cellEpiBlockR`: default 0 = one
///            fused loop)
///   sel_cap  the compaction's single-pass selectivity cap in KiB (read by
///            the optimizer, Optimize.compactionSelCapBytes: default 262144
///            = 256 MiB of n + 1 private cells across the compound's buffers)
/// The parser itself is Blade.Toolchain.tileTune (the optimizer reads it too).
let tileTune (key: string) (dflt: int64) : int64 = Blade.Toolchain.tileTune key dflt

/// dsyrk_tri's row panels per group (BLADE_TILE_TUNE syrk_g), clamped to the
/// drivers' TRI_G_MAX = 8.
let syrkRowGroup () : int64 = max 1L (min 8L (tileTune "syrk_g" 4L))

/// The antisym tile's sample-block cap (BLADE_TILE_TUNE anti_kc); 0 = whole.
let antisymKcMax () : int64 = max 0L (tileTune "anti_kc" 0L)

/// The L2 budget the antisym row-panel groups are sized against: half of Zen
/// 3's 512 KiB per-core L2, the rest left to the output lines, the P / Q
/// spills, the packing stream and the other data the visit touches.
let antisymRowGroupBudgetBytes = 256L * 1024L

/// The antisym driver's STATIC work cap on its team (blade_packed_gemm.hpp
/// `dantisym_tri`: T = max(1, min(omp_get_max_threads(), (p * p * n) >> 20)),
/// a team only when T > 1 and not inside an enclosing parallel region),
/// computed here without overflow. A cap below 2 means the driver runs
/// serially whatever the thread count.
let antisymTeamWorkCap (p: int64) (n: int64) : bigint =
    (bigint (max 0L p) * bigint (max 0L p) * bigint (max 0L n)) / bigint (1L <<< 20)

/// The plan phrases of anti_g's per-regime default (`antisymRowGroup`).
/// Why a tile is in the SERIAL regime, by cause.
let antisymNoTeamRequested =
    "no thread team is requested for this tile (no omp licence on the kernel, thread emission off, or the LLVM lane)"
let antisymNoTeamByWorkCap (cap: bigint) =
    $"the driver's static work cap (p * p * n) >> 20 = {cap} admits no team of two, so the tile runs serially at any thread count"
let antisymSerialDefaultNote (why: string) =
    $"row groups of 1 (the serial-tile default: {why}; G = 1 measured faster than the cache-budget groups serially, round 3; BLADE_TILE_TUNE anti_g=0 selects the cache-budget groups)"
/// The suffix of the TEAM-ELIGIBLE regime's cache-budget phrase.
let antisymTeamEligibleNote (cap: bigint) =
    $"; the team-eligible-tile default: the omp licence, thread emission and the driver's static work cap (p * p * n) >> 20 = {cap} >= 2 make this tile ELIGIBLE for the driver's thread team -- the runtime team is min(OMP_NUM_THREADS, cap), none at one thread or inside an enclosing parallel region -- and the cache-budget groups measured faster than G = 1 under mt8, round 3; BLADE_TILE_TUNE anti_g=1 keeps the previous order"

/// dantisym_tri's row panels per group and the plan phrase that states why
/// (BLADE_TILE_TUNE anti_g; the C++ driver's and the LLVM core's rowGroup).
/// A GROUP packs G row panels' X(i) / Y(i) pairs (G x 2 x RM x n doubles per
/// thread) and visits each column panel's X(j) / Y(j) pair (2 x RN x n
/// doubles) with every member in turn: each member rereads the pair; the
/// modeled lower-cache traffic assumes one fetch per group and residency
/// across its visits (a model, not a measured fetch count).
/// DEFAULT (anti_g unset) PER REGIME (round 3, W2-0b; the wave-1 harness
/// A/B, bench/results/stats.csv, labels r3old / r3new (the former bench/notes/round3/w1-ab.md, in git history at cf2028cc), three interleaved sessions per mirror,
/// pooled n = 63): a SERIAL tile takes G = 1, the previous order (the cache
/// budget measured 1.0-2.0% SLOWER serially: 1.010 llvm, 1.020 cpp); a
/// TEAM-ELIGIBLE tile takes the cache-budget policy (measured 4.8% FASTER
/// under mt8: 0.952 [0.929, 0.987] cpp). Team-eligible = the driver is asked
/// for a team (`teamRequested`: the kernel's omp licence AND thread emission
/// on -- the driver's own `threaded` argument, unchanged) AND its STATIC work
/// cap (`antisymTeamWorkCap`, (p * p * n) >> 20) is at least 2: below that the
/// driver never forms a team (29 x 11: cap 0; 61 x 401: cap 1; 193 x 401: 14;
/// the bench's 1201 x 401: 551). Everything else is serial: thread emission
/// off (BLADE_OMP_THREADS=1/0/off), no licence, a cap below 2, or the LLVM
/// lane (no thread runtime). ELIGIBILITY, not a guaranteed team: at run time
/// OMP_NUM_THREADS=1 or an enclosing parallel region still runs the call
/// serially (with the cache-budget G, which no bit depends on). The regime
/// is the tile's own, not the build's: an unlicensed tile in a threaded build
/// runs serially, which is the serial measurement's situation. anti_g = 0:
/// the cache-budget policy in either regime, the largest fitting G in
/// {4, 2}, otherwise 1, with
///     G * 2 * RM * n * 8 + 2 * RN * n * 8 <= 256 KiB,
/// decided at COMPILE time on the literal n (the header carries no copy of
/// the rule). The budget covers the ACTIVE B pair -- the one column panel the
/// group is visiting -- not the whole packed B (n = 401: 4 groups' A pairs
/// 150.4 KiB + the B pair 50.1 KiB = 200.5 KiB, G = 4; n = 1001: G = 2 needs
/// 312.8 KiB, G = 1). The fallback G = 1 need not fit either (6x8 at n = 1201
/// needs 269,024 B): it is simply the previous order. 1..8 forces G (in
/// either regime). No bit depends on G: the group visits the same (i0, j0)
/// tile calls with the same arguments, in another order.
/// `paired` = the 4 x 4 schedule (RM = RN = 4), else the sequential 6 x 8.
/// `teamRequested` = the C++ lane's `threaded` driver argument (licence AND
/// thread emission); always false in the LLVM lane.
let antisymRowGroup (p: int64) (n: int64) (paired: bool) (teamRequested: bool) : int64 * string =
    let rm, rn = if paired then 4L, 4L else 6L, 8L
    let cap = antisymTeamWorkCap p n
    let teamEligible = teamRequested && cap >= 2I
    let bytes (g: int64) = g * 2L * rm * n * 8L + 2L * rn * n * 8L
    let budgetPolicy (why: string) =
        let budget = antisymRowGroupBudgetBytes
        match [ 4L; 2L ] |> List.tryFind (fun g -> bytes g <= budget) with
        | Some g -> g, $"row groups of {g} (cache budget {bytes g / 1024L} KiB of {budget / 1024L} KiB{why})"
        | None ->
            let over = (bytes 2L + 1023L) / 1024L
            1L, $"row groups of 1 -- cache budget: B pair + 2 row panels = {over} KiB > {budget / 1024L} KiB{why}"
    match tileTune "anti_g" -1L with
    | v when v >= 1L ->
        let g = min 8L v
        g, $"row groups of {g} (BLADE_TILE_TUNE anti_g={g})"
    | v when v < 0L && not teamRequested ->
        1L, antisymSerialDefaultNote antisymNoTeamRequested
    | v when v < 0L && not teamEligible ->
        1L, antisymSerialDefaultNote (antisymNoTeamByWorkCap cap)
    | v when v < 0L ->
        budgetPolicy (antisymTeamEligibleNote cap)
    | _ -> budgetPolicy ""

/// The syrk / simplex edge tiles' kloop (BLADE_TILE_TUNE tri_edge): 1 = the
/// live-accumulator variants (default), 0 = the full 6 x 8 kloop. Speed only.
let triTileEdge () : int64 = if tileTune "tri_edge" 1L = 0L then 0L else 1L

/// The fold-form phrase for `triTileEdge` (both lanes' plan lines).
let triEdgeNote (edge: int64) : string =
    if edge <> 0L then ", live-accumulator edges" else ", full-kloop edges (BLADE_TILE_TUNE tri_edge=0)"

/// The row-slot form's STATIC WORK GATE (BLADE_TILE_TUNE rowslots_min,
/// bench gap G35): the total number of inner fold steps (outer rows x each
/// row's fold cells) below which a threaded complete-row fold is declined
/// and the serial walk kept -- a team plus a slot array is not free, and a
/// row of a handful of adds does not pay for it. Default 2^18 = 262144 is
/// PROVISIONAL: chosen on operation counts alone (it declines the bench's
/// input-checksum rows and admits its logical-walk checksums), with no
/// timing behind it yet. Speed-only: no bit depends on it.
let rowSlotsMin () : int64 = max 0L (tileTune "rowslots_min" 262144L)

/// BLADE_FOLD_ROW_SLOTS, a POLICY knob (round 3, W2-0a):
///   unset / `1` / `on` / `true` = under BLADE_FP_REPRO=1 (or BLADE_FP_REASSOC=0) a
///             `where omp` fold whose outer level's value is one complete
///             scalar fold per index runs those row folds on the thread team
///             into indexed slots, then the outer chain serially (G35) --
///             EXCEPT where the ordered orbit scatter admits the same walk:
///             there the scatter takes precedence (measured faster under mt8
///             repro, round 3: pairkernel 0.841, comoment3 0.843 of the row
///             slots' time, bench/results/stats.csv, labels r3old / r3new (the former bench/notes/round3/w1-ab.md, in git history at cf2028cc));
///   `prefer` = the row slots win wherever both admit (the round-2 order);
///   `0` / `off` / `false` = no row slots at all (the serial walk, or the
///             scatter where it admits the walk).
/// Any other spelling reads as the default. Emission-only (C++ lane; the
/// LLVM lane has no thread runtime). FUNCTIONS, read per call.
type RowSlotsPolicy =
    | RowSlotsOff
    | RowSlotsAdmit
    | RowSlotsPrefer

let foldRowSlotsPolicy () : RowSlotsPolicy =
    match Blade.Toolchain.envSwitch Blade.Knobs.foldRowSlots with
    | Blade.Toolchain.SwitchOff -> RowSlotsOff
    | Blade.Toolchain.SwitchOther t when t.ToLowerInvariant() = "prefer" -> RowSlotsPrefer
    | _ -> RowSlotsAdmit

let foldRowSlotsEnabled () : bool = foldRowSlotsPolicy () <> RowSlotsOff

/// `BLADE_FOLD_ROW_SLOTS=prefer`: a taken row-slot form wins over an
/// admitted ordered orbit scatter (the round-2 precedence).
let foldRowSlotsPreferred () : bool = foldRowSlotsPolicy () = RowSlotsPrefer

/// B1's producer block between lane-state feeds (BLADE_TILE_TUNE epi_blk,
/// round-2 cell epilogues): cells per block, default 256 (2 KB of double).
/// It MUST be a positive multiple of the lane block B = K * 32 / sizeof(T)
/// (a feed consumes whole blocks only); any other value is ignored and the
/// default is used (256 is a multiple of every B: 16 / 32 / 64). Speed only:
/// the lane tree is fixed by B, not by the block, so no bit depends on it.
let cellEpiBlock (laneBlock: int64) : int64 =
    let v = tileTune "epi_blk" 256L
    if v > 0L && laneBlock > 0L && v % laneBlock = 0L then v else 256L

/// B1-repro / B2r's cell-loop mini-block (BLADE_TILE_TUNE epi_blk_r): 0 (the
/// default: a chosen simple competitive value -- the round-2 drop sweep over
/// 8-64 showed no consistent winner, without paired uncertainty) =
/// one fused loop; n > 0 strip-mines the cell loop into n-cell blocks. Speed
/// only: the chain visits the same cells in the same order either way.
let cellEpiBlockR () : int64 = max 0L (tileTune "epi_blk_r" 0L)

/// The ordered orbit scatter's row GROUP (BLADE_TILE_TUNE scatter_g; default
/// 4, clamped to 1..8): canonical rows fed together, so the group's row chains
/// take one column per step and each column chain takes G terms in row order.
/// Speed only: every chain receives its source sequence for any G (the group
/// order proof in OrbitFold.planStrict's header), so no bit depends on it.
let scatterRowGroup () : int = int (max 1L (min 8L (tileTune "scatter_g" 4L)))

/// The ordered orbit scatter's column BLOCK (BLADE_TILE_TUNE scatter_b;
/// default 64, clamped to 8..1024): columns whose G terms are formed into the
/// term buffer before the column and row chains consume them. Speed only.
let scatterColBlock () : int = int (max 8L (min 1024L (tileTune "scatter_b" 64L)))

/// The LLVM lane's scatter row chains for a builtin `+` on double at G % 4 = 0
/// (BLADE_TILE_TUNE scatter_vrow): default 1 = explicit `<4 x double>` adds (one
/// vertical add per column per 4 chains, the C++ lane's v4d), 0 = scalar chains.
/// Speed only (each lane is one chain either way); measured within noise.
let scatterVectorRows () : bool = tileTune "scatter_vrow" 1L <> 0L

/// BLADE_GEMM_TILE: unset / `1` / `on` = the packed register tile is the
/// native arm of f64 matmul and of gram(A, B) over two arrays above their
/// crossovers (default); `0` / `off` keeps the i-t-j loop and the dense gram
/// jam, for A/B. A function, read per call.
let gemmTileEnabled () : bool = Blade.Toolchain.envFlag Blade.Knobs.gemmTile true

/// BLADE_SYRK_TILE: unset / `1` / `on` = the packed-triangle SYRK tile is the
/// BLAS-off arm of the same-array `comm` row contraction (default); `0` / `off`
/// keeps the plain per-cell nest, for A/B. A FUNCTION, read per call, so a
/// harness can pin it mid-process. It changes the emission, so the exe cache
/// keys on it for free.
let syrkTileEnabled () : bool = Blade.Toolchain.envFlag Blade.Knobs.syrkTile true

/// BLAS-ON PRECEDENCE (bench gap G28, 2026-10-19): with the BLAS gate on, a
/// real same-array `comm` row contraction or `gram(A, A)` node that the
/// tile would take ANYWAY (literal extents above `packedTriWorth`, knob on)
/// goes to the tile, not to host `?syrk`. Measured at the bench's gram shape
/// (p = 1601, k = 1001, Zen 3): the tile 57.96 ms serial / 15.58 ms at 8
/// threads against an explicit `dsyrk` caller's 62.5-65.4 / 19.3-20.0 ms --
/// and the BLAS route additionally stages a dense p x p buffer and repacks
/// it (blade_linalg.hpp). The library keeps everything the tile does not
/// cover: complex (herk), runtime extents, small shapes -- and an
/// explicit device route (BLADE_CUBLAS) is never preempted. BLADE_SYRK_TILE=0
/// hands the eligible shapes back to `?syrk`. The values move from the
/// library's blocked association to the serial chain per cell (ulps; the
/// bench pins hold at their tolerance -- re-validated with `run.py check
/// gram` in the blas regime).
///
/// WHICH SIDE wins at an eligible shape is `LinAlgPatterns.blasPreference`
/// (BLADE_BLAS_PREFER, env or blade.toolchain.json): `native` (and `auto`
/// unless the library is identified as MKL) takes the tile; `library` keeps
/// `?syrk`. `syrkTileEligibleShape` is the shape half alone, so a site can
/// say in the plan that it skipped an eligible tile for the library.
let syrkTileEligibleShape (elemStr: string) (rival: int64 -> TriangleRival) (p: string) (k: string) : bool =
    let lit (s: string) = match System.Int64.TryParse s with | true, v -> Some v | _ -> None
    syrkTileEnabled ()
    && (match lit p, lit k with
        | Some p, Some k -> packedTriWorth elemStr (rival k) p k
        | _ -> false)

/// The antisym pair's tile schedule (`LinAlgPatterns.AntiPair`, driver
/// blade_pgemm::dantisym_tri), read from BLADE_ANTISYM_TILE per call:
/// unset / `1` / `on` / `6x8` = the SEQUENTIAL 6 x 8 tile (P pass, spill, Q
/// pass: 12 accumulators, 0.67 loads per FMA -- the reviewed default);
/// `4x4` / `paired` = the PAIRED 4 x 4 tile (P and Q in one pass: 8
/// accumulators, 1.25 loads per FMA, no spill -- the measured alternative,
/// bench/notes/microkernel-sketches-review.md (removed 2026-10-24; in git history at cf2028cc) S2); `0` / `off` = the plain
/// per-cell nest. Anything else is the default. Same bits in every schedule
/// (each cell's two chains and one subtraction are unchanged).
type AntisymTileSchedule =
    | AntiSeq6x8
    | AntiPaired4x4
    | AntiOff

let antisymTileSchedule () : AntisymTileSchedule =
    match Blade.Knobs.switch Blade.Knobs.antisymTile with
    | Blade.Knobs.Parse.Off -> AntiOff
    | Blade.Knobs.Parse.Other t when (match t.ToLowerInvariant() with "4x4" | "paired" -> true | _ -> false) -> AntiPaired4x4
    | _ -> AntiSeq6x8

/// BLADE_SIMPLEX_TILE: unset / `1` / `on` = the rank-3 simplex tile with the
/// hoisted W = X(i) * X(j) panel (`LinAlgPatterns.Sym3`, driver
/// blade_pgemm::dsym3_tri) is the emission of the same-array 3-way `comm`
/// prodsum nest (default); `0` / `off` keeps the plain per-cell nest, for A/B.
let simplexTileEnabled () : bool = Blade.Toolchain.envFlag Blade.Knobs.simplexTile true

// ---- The explicit K-lane vector fold form (BLADE_FOLD_LANES; review M9/M14) --

/// BLADE_FOLD_LANES, read per call:
///   unset / `1` / `on` / `auto` -> the explicit K-lane vector form
///                                  (blade_fold_lanes.hpp) for every licensed
///                                  DOT-CLASS fold, K by `foldVecLanes`; and
///                                  the simd form inside Path B chunks
///   `4` / `8`                   -> the same, with that K everywhere (A/B)
///   `0` / `off`                 -> the forms before M9/M14: ONE `omp simd
///                                  reduction` accumulator, and a serial chain
///                                  inside each Path B chunk
/// It changes the emission, so the exe cache keys on it for free. Inert under
/// BLADE_FP_REPRO=1, which never reaches a reassociated form.
type FoldLanesMode =
    | FoldLanesOff
    | FoldLanesAuto
    | FoldLanesFixed of int

let foldLanesMode () : FoldLanesMode =
    match Blade.Knobs.switch Blade.Knobs.foldLanes with
    | _ when Blade.Optimize.foldLanesSwitchedOff () -> FoldLanesOff
    | Blade.Knobs.Parse.Other "4" -> FoldLanesFixed 4
    | Blade.Knobs.Parse.Other "8" -> FoldLanesFixed 8
    | _ -> FoldLanesAuto

/// The vector forms blade_fold_lanes.hpp spells, by the kernel's factor list
/// (source order; a repeated array is a self-dot): `sum` (one stream),
/// `dot` (two), `sq` (one stream read once, squared), `dot3` (three, the
/// product left-nested `(a * b) * c`).
type FoldVecKind =
    | VecSum
    | VecDot
    | VecSq
    | VecDot3

/// The form for a factor list of 1..3 array names, with the DISTINCT operand
/// names in the call's order; None for anything else.
let foldVecKind (factors: string list) : (FoldVecKind * string list) option =
    match factors with
    | [ a ] -> Some (VecSum, [ a ])
    | [ a; b ] when a = b -> Some (VecSq, [ a ])
    | [ a; b ] -> Some (VecDot, [ a; b ])
    | [ a; b; c ] -> Some (VecDot3, [ a; b; c ])
    | _ -> None

let foldVecKindName (k: FoldVecKind) : string =
    match k with VecSum -> "sum" | VecDot -> "dot" | VecSq -> "sq" | VecDot3 -> "dot3"

/// The number of distinct memory streams a form reads per element.
let foldVecStreams (k: FoldVecKind) : int =
    match k with VecSum -> 1 | VecDot -> 2 | VecSq -> 1 | VecDot3 -> 3

/// K, the number of independent 32-byte vector accumulators. The rule is by
/// the form's load/FMA ratio on Zen 3 (2 loads + 2 FMAs per cycle, FMA latency
/// 4): a two-stream dot is load-bound at one vector FMA per cycle, which 4
/// chains cover; a self-dot or a plain sum issues one load per FMA and can
/// run both FMA units, which needs 8 chains. 8 is never worse than 4 at any
/// shape measured (bench/notes/gap-register.md, G26 entry), so 8 is the
/// default everywhere; `BLADE_FOLD_LANES=4|8` forces either for A/B.
let foldVecLanes (_k: FoldVecKind) : int =
    match foldLanesMode () with
    | FoldLanesFixed n -> n
    | _ -> 8

/// Is `elemStr` an element type blade_fold's vector forms are defined for?
let foldVecElem (elemStr: string) : bool =
    elemStr = "double" || elemStr = "float"

/// The C++ call: `blade_fold::<kind><T, K>(p0, p1, .., n)` over raw element
/// pointers (`.data` of a rank-1 Array, `+ lo` for a chunk) and an element
/// count. Sets nothing: the caller marks `foldLanesUsedCell` (the include).
let foldVecCall (elemStr: string) (k: int) (kind: FoldVecKind) (ptrs: string list) (nExpr: string) : string =
    let args = String.concat ", " (ptrs @ [ nExpr ])
    $"blade_fold::{(foldVecKindName kind)}<{elemStr}, {k}>({args})"

/// The census / `blade plan` spelling of the form: `simd K-lanes(8) dot`.
let foldVecLabel (kind: FoldVecKind) (k: int) : string =
    let word =
        match kind with VecSum -> "sum" | VecDot -> "dot" | VecSq -> "self-dot" | VecDot3 -> "dot3"
    $"simd K-lanes({k}) {word}"

// ---- The short form of the same fold (BLADE_SHORT_FOLDS; ledger G678) --------

/// The length from which the lane tree stops being the ascending chain: two
/// 32-byte vectors, 8 cells of double and 16 of float, whatever K. Below it
/// `blade_fold::<kind><T, K>` returns the bits of `+0 + e(0) + e(1) + ..`; the
/// argument is at `chain` in blade_fold_lanes.hpp.
let shortFoldLimit (elemStr: string) : int64 = if elemStr = "float" then 16L else 8L

/// May a dot-class fold over `nExpr` cells (the call's own count text) be
/// emitted as the inline chain? `Ok n` with the literal count, else the first
/// failed condition.
let shortFoldAdmission (elemStr: string) (nExpr: string) : Result<int64, string> =
    let digits = if nExpr.StartsWith "(size_t)" then nExpr.Substring 8 else nExpr
    let (known, n) = System.Int64.TryParse digits
    let limit = shortFoldLimit elemStr
    Blade.OptimizeGates.admission {
        do! Blade.OptimizeGates.require (Blade.OptimizeGates.shortFoldsEnabled ()) "disabled by BLADE_SHORT_FOLDS"
        do! Blade.OptimizeGates.require (foldVecElem elemStr) "the element type has no lane routine"
        do! Blade.OptimizeGates.require known "the length is known only at run time"
        do! Blade.OptimizeGates.require (n >= 1L) "the fold has no cell"
        do! Blade.OptimizeGates.require (n < limit) $"{n} cells: from {limit} cells of {elemStr} the lane tree adds in another order than the ascending chain"
        return n
    }

/// What a same-array `comm` nest runs per cell when the packed tile declines:
/// `prodsum`'s own form at k samples.
let commNestRival (elemStr: string) (k: int64) : TriangleRival =
    if Blade.CodeGenState.fpReassocEnabled ()
       && foldLanesMode () <> FoldLanesOff
       && Result.isError (shortFoldAdmission elemStr (string k))
    then RivalLaneFold
    else RivalChain

/// May the products of a short fold written here fuse with its additions (decision
/// G1156, BLADE_SHORT_FUSE)? Only where the licence holds: not in a reproducible build
/// and not in a `where repro` body. A sum has no product of its own: it keeps its rounding.
let private shortFoldFuses (kind: FoldVecKind) : bool =
    Blade.OptimizeGates.shortFuseEnabled () && fpReassocEnabled ()
    && (Blade.LinAlgPatterns.reproScopeDepth ()).Value = 0 && kind <> VecSum

/// The C++ of the inline chain: `blade_fold::chain<T, n>::<kind>(p0, p1, ..)`;
/// `chain<T, n, false>` leaves the products to the compiler (shortFoldFuses).
let shortFoldCall (elemStr: string) (n: int64) (kind: FoldVecKind) (ptrs: string list) : string =
    let args = String.concat ", " ptrs
    let rounding = if shortFoldFuses kind then ", false" else ""
    $"blade_fold::chain<{elemStr}, {n}{rounding}>::{(foldVecKindName kind)}({args})"

/// `blade plan`'s line for one dot-class fold (rule `short-fold`).
let recordShortFold (subject: string) (kind: FoldVecKind) (verdict: Result<int64, string>) (where: string) : unit =
    match verdict with
    | Ok n ->
        recordCodegenDecision "short-fold" subject Blade.Effects.Applied
            [ (if shortFoldFuses kind then $"{n} cells: the inline ascending chain; its products may fuse with the additions (BLADE_SHORT_FUSE=1), so last digits may differ"
               else $"{n} cells: the inline ascending chain, the same bits as the lane routine at this length")
              where ]
    | Error why ->
        recordCodegenDecision "short-fold" subject (Blade.Effects.Declined why) [ "the fold calls the K-lane routine"; where ]

/// The expression of a dot-class fold over `nExpr` cells from `ptrs`, with its
/// census label: the inline chain where the length admits it, else the K-lane
/// routine. Records the `short-fold` decision; the caller records `fold-form`
/// and marks `foldLanesUsedCell` (both forms live in blade_fold_lanes.hpp).
let foldVecExpr (subject: string) (where: string) (elemStr: string) (k: int) (kind: FoldVecKind) (ptrs: string list) (nExpr: string) : string * string =
    let verdict = shortFoldAdmission elemStr nExpr
    recordShortFold subject kind verdict where
    match verdict with
    | Ok n -> (shortFoldCall elemStr n kind ptrs, $"inline chain({n}) {(foldVecKindName kind)}")
    | Error _ -> (foldVecCall elemStr k kind ptrs nExpr, foldVecLabel kind k)

// ---- Folds in blade_fold::terms and blade_fold::pick -------------------------

/// The literal length in a C++ bound, when it is one.
let private literalLength (nExpr: string) : int64 option =
    let digits = if nExpr.StartsWith "(size_t)" then nExpr.Substring 8 else nExpr.TrimEnd('U', 'L')
    match System.Int64.TryParse digits with
    | true, n -> Some n
    | _ -> None

/// The kind of a fold that takes the picking form (`foldKernelPick`): the
/// kernel's, over an element the runtime has vectors for, unless the length is
/// known to be under 32, where the plain chain is as fast (31 cells: 11 ns
/// against 9, and 13 against 13 over cells written just before).
let pickFoldOf (callable: IRCallable) (elemStr: string) (nExpr: string) : int option =
    if not (Blade.OptimizeGates.pickFoldsEnabled ()) || not (simdReducibleElem elemStr) then None
    else
        match literalLength nExpr with
        | Some n when n < 32L -> None
        | _ -> foldKernelPick callable

/// THE ROWS A LOOP READS BY ITS OWN INDEX. In a body that says `m1[i][j] * v[j]`, j the loop's index, `m1[i]` is one
/// load of a row pointer that g++ does not take out of the loop: it then reads the contiguous row with gathers and keeps
/// the accumulator in memory (bench gap G1254). Answers the declarations `const auto* __rowk = m1[i];` to put ahead of
/// the loop and the body over them.
///
/// Works on the rendered text, whose reads are exact: only a read `NAME[lead]..[idx]` whose leading subscripts are
/// plain names is taken, so one that carries a check (rendered as a call or a conditional) stays where it is; a leading
/// name declared by the loop's own peels or inside the body stays too. The row table is written only where its array is
/// made, so reading it ahead of the loop is the same read.
///
/// `vectors`: the emitted names of stored rank-1 arrays the body reads. Their cells' address comes out of the loop too,
/// whatever the subscript: read through the wrapper it is loaded at every step (and gathered from, bench band).
let hoistRowReads (tag: string) (idxNames: string list) (vectors: string list) (peels: string list) (body: string) : string list * string =
    let ident = @"[A-Za-z_]\w*"
    let declared (name: string) =
        let decl = System.Text.RegularExpressions.Regex(@"(?:\bauto|\w>?)[&*\s]+(?:BLADE_RESTRICT\s+)?" + System.Text.RegularExpressions.Regex.Escape name + @"\s*(?:=|\{|\)|,)")
        decl.IsMatch body || (peels |> List.exists decl.IsMatch)
    if idxNames.IsEmpty && vectors.IsEmpty then ([], body)
    else
        // no index of the loop's own: `(?!)` matches nothing, so no row is taken
        let idx = if idxNames.IsEmpty then "(?!)" else idxNames |> List.map System.Text.RegularExpressions.Regex.Escape |> String.concat "|"
        let read = System.Text.RegularExpressions.Regex(@"(?<![\w.>\]])(" + ident + @"(?:\[" + ident + @"\])+)\[(" + idx + @")\](?!\s*(?:=[^=]|\[))")
        let names = System.Collections.Generic.Dictionary<string, string>()
        let body' =
            read.Replace(body, fun (m: System.Text.RegularExpressions.Match) ->
                let row = m.Groups[1].Value
                let parts = row.Split([| '['; ']' |], System.StringSplitOptions.RemoveEmptyEntries)
                if parts |> Array.exists (fun p -> List.contains p idxNames || declared p) then m.Value
                else
                    let local =
                        match names.TryGetValue row with
                        | true, l -> l
                        | _ ->
                            let l = $"__row{tag}{names.Count}"
                            names[row] <- l
                            l
                    $"{local}[{m.Groups[2].Value}]")
        let mutable text = body'
        let vectorDecls =
            [ for v in List.distinct vectors do
                let head = System.Text.RegularExpressions.Regex(@"(?<![\w.>\]])" + System.Text.RegularExpressions.Regex.Escape v + @"\[")
                if head.IsMatch text && not (declared v) then
                    let local = $"__row{tag}v{names.Count}"
                    names[v] <- local
                    text <- head.Replace(text, local + "[")
                    yield $"const auto* {local} = &{v}[0];" ]
        ([ for kv in names do if not (List.contains kv.Key vectors) then yield $"const auto* {kv.Value} = {kv.Key};" ] @ vectorDecls, text)

/// The emitted names of the plain dense rank-1 arrays `body` reads cells of.
let vectorsRead (names: Map<IRId, string>) (body: IRExpr) : string list =
    let found = ResizeArray<string>()
    body |> iterIRExpr (fun e ->
        match e with
        | IRIndex (IRVar (id, t), [ _ ], _) ->
            (match stripUnits t, Map.tryFind id names with
             | ArrayElem at, Some n when not at.IsVirtual && at.IndexTypes.Length = 1 && at.IndexTypes.Head.IxKind = IxKPlain
                                         && at.IndexTypes.Head.Symmetry = SymNone && at.IndexTypes.Head.Rank = 1 -> found.Add n
             | _ -> ())
        | _ -> ())
    List.ofSeq found |> List.distinct

/// Does a kind of `foldKernelPick` answer the largest cell (else the smallest)?
let picksLargest (kind: int) : bool = kind < 4 || kind = 8

/// The census name of a picking form.
let pickFoldLabel (kind: int) : string =
    let word = if picksLargest kind then "maximum" else "minimum"
    $"{word} in vectors, the serial chain's bits"

/// A length known to be short of 128 cells: 32-byte vectors (blade_fold::pick_short).
let private shortPick (nExpr: string) : bool =
    match literalLength nExpr with
    | Some n -> n < 128L
    | None -> false

/// `acc` after the stored cells p[0 .. n). The cell `acc` came from may be among them: picking it twice changes nothing,
/// and the vectors then start where the array does.
let pickFoldCells (elemStr: string) (kind: int) (acc: string) (ptr: string) (nExpr: string) : string =
    if shortPick nExpr then $"blade_fold::pick_short<{kind}, {elemStr}>(({elemStr})({acc}), (size_t)({nExpr}), [&](size_t __rk) -> {elemStr} {{ return ({ptr})[__rk]; }})"
    else $"blade_fold::pick<{kind}>::cells(({elemStr})({acc}), {ptr}, (size_t)({nExpr}))"

/// `acc` after the terms `prelude; return body;` of the index `idx` = 0 .. n - 1,
/// each evaluated once, in order.
let pickFoldTerms (elemStr: string) (kind: int) (acc: string) (nExpr: string) (idx: string) (prelude: string list) (body: string) : string =
    let pre = prelude |> List.map (fun p -> p + " ") |> String.concat ""
    let form = if shortPick nExpr then $"pick_short<{kind}, {elemStr}>" else $"pick<{kind}>::fold"
    $"blade_fold::{form}(({elemStr})({acc}), (size_t)({nExpr}), [&](size_t {idx}) -> {elemStr} {{ {pre}return {body}; }})"

/// An array that a plain copy of a few cells fills: a subset, a join, a copy, a map that answers its argument. g++ writes
/// such a copy in pieces that overlap at the end, and a vector load across two of them waits for both to reach the cache
/// (45 cells: 20 ns; a scalar load does not wait). A fold right behind it keeps its scalar lanes.
let filledByShortCopy (arr: IRExpr) (nExpr: string) : bool =
    let copies (v: IRExpr) =
        match v with
        | IRSubset _ | IRJoin _ | IRCompute (IRSubset _ | IRJoin _) -> true
        | IRVar (_, ty) -> (match stripUnits ty with ArrayElem _ -> true | _ -> false)
        | IRApplyCombinator info | IRCompute (IRApplyCombinator info) ->
            (match resolveCallable info.Kernel with
             | Some { Params = [ p ]; Body = IRVar (id, _) } -> id = p.VarId
             | _ -> false)
        | _ -> false
    shortPick nExpr
    && (match arr with
        | IRVar (id, _) -> (match Map.tryFind id (programLetValuesCell ()).Value with Some v -> copies v | None -> false)
        | IRSubset _ | IRJoin _ -> true
        | _ -> false)

/// Arithmetic on literals and scalar names, or a name itself: nothing here can fail, write or run a map, so it may be
/// evaluated fewer times, or later, than written.
// WALKER: whitelist -- the listed scalar arithmetic; default false = "may fail, call or write", so the caller keeps the written form
let rec cannotFail (e: IRExpr) : bool =
    match e with
    | IRLit _ -> true
    | IRVar (_, t) | IRParam (_, _, t) -> (match stripUnits t with IRTScalar _ | IRTIdxTagged _ -> true | _ -> false)
    | IRBinOp (_, (IRAdd | IRSub | IRMul), l, r, _) -> cannotFail l && cannotFail r
    | IRTupleProj (v, _, _) -> (match v with IRVar _ -> true | _ -> false)
    | _ -> false

/// `foldKernelPickBy` under the gate, with the C++ type of the compared component.
let pickByFoldOf (callable: IRCallable) : (PickBy * string) option =
    if not (Blade.OptimizeGates.pickFoldsEnabled ()) then None
    else
        foldKernelPickBy callable
        |> Option.bind (fun p ->
            match stripUnits callable.Params.Head.Type with
            | IRTTuple ts -> Some (p, irTypeToCpp (stripUnits ts[p.Component]))
            | _ -> None)

let pickByLabel (p: PickBy) : string =
    let word = if p.Kind < 4 then "largest" else "smallest"
    $"search for the {word} by component {p.Component} in vectors, the serial chain's cell"

/// The number of interleaved chains of a licensed fold in blade_fold::terms:
/// 32 (four 64-byte vectors of double, eight of 32 bytes), 16 under 128 terms
/// where the ends would cost more than the chains gain. None under 24, where one
/// simd accumulator is as fast, or with BLADE_FOLD_TERMS=0 / BLADE_FOLD_LANES=0.
/// Measured on Emerald Rapids at 251, 2003 and 100003 terms against 16 and 64
/// (bench/notes/perf-review-2026-12-26.md, section 13).
let termsFoldChains (nExpr: string) : int option =
    if not (Blade.OptimizeGates.foldTermsEnabled ()) || foldLanesMode () = FoldLanesOff then None
    else
        match literalLength nExpr with
        | Some n when n < 24L -> None
        | Some n when n < 128L -> Some 16
        | _ -> Some 32

let termsFoldLabel (chains: int) : string = $"chains({chains}) over terms"

/// The licensed fold of the terms, from the operator's identity. `narrowest` is the narrowest element the terms read:
/// a loop that widens Float32 cells runs one narrow vector at a time, two wide ones.
let termsFoldCall (elemStr: string) (narrowest: string) (op: string) (chains: int) (nExpr: string) (idx: string) (prelude: string list) (body: string) : string =
    let pre = prelude |> List.map (fun p -> p + " ") |> String.concat ""
    let types = if narrowest = elemStr then elemStr else $"{elemStr}, {narrowest}"
    $"blade_fold::terms<'{op}', {chains}>::fold<{types}>((size_t)({nExpr}), [&](size_t {idx}) -> {elemStr} {{ {pre}return {body}; }})"

/// The narrowest cell among a level's stored operands, when it is narrower than the accumulator.
let narrowestCell (elemStr: string) (lvl: LoopIndexBinding) : string =
    let wide = elemStr = "double" || elemStr = "int64_t"
    lvl.Elements
    |> List.tryPick (fun e -> match irTypeToCpp e.ArrayElemType with ("float" | "int32_t" as t) when wide && e.Virtual.IsRealArray -> Some t | _ -> None)
    |> Option.defaultValue elemStr

/// A fold with `||` or `&&` over truth values: `any`, `all`. The operator's kernel, over an element of `bool`.
let truthFoldOf (callable: IRCallable) (elemStr: string) : IRBinOp option =
    if elemStr <> "bool" || not (Blade.OptimizeGates.foldTermsEnabled ()) then None
    else match foldKernelBuiltinOp callable with Some (IRAnd | IROr as op) -> Some op | _ -> None

let truthFoldLabel = "search for the deciding truth value, block by block"

/// `any` / `all` over stored truth values, after the seed.
let truthFoldCells (op: IRBinOp) (seed: string option) (ptr: string) (nExpr: string) : string =
    let decided = if op = IROr then "blade_fold::seek<true>::cells" else "!blade_fold::seek<false>::cells"
    let search = $"{decided}({ptr}, (size_t)({nExpr}))"
    match seed with
    | Some s -> $"""({s}) {(if op = IROr then "||" else "&&")} {search}"""
    | None -> search

/// The flag type of such a search over a level's operands: as wide as the cells compared.
let truthFoldFlag (lvl: LoopIndexBinding) : string =
    let wide = lvl.Elements |> List.exists (fun e -> match irTypeToCpp e.ArrayElemType with "double" | "int64_t" -> true | _ -> false)
    if wide then "int64_t" else "int32_t"

/// The same over terms, which nothing in them must keep from being skipped.
let truthFoldTerms (op: IRBinOp) (flag: string) (acc: string) (nExpr: string) (idx: string) (prelude: string list) (body: string) : string =
    let pre = prelude |> List.map (fun p -> p + " ") |> String.concat ""
    let decided, join = if op = IROr then "blade_fold::seek<true>::fold", "||" else "!blade_fold::seek<false>::fold", "&&"
    $"{acc} {join} {decided}<{flag}>((size_t)({nExpr}), [&](size_t {idx}) -> bool {{ {pre}return {body}; }})"

/// Is `lvl` a plain rectangular sweep a fold may take a lane / simd / vector
/// form over -- no bound dependencies, no strict offset, not a fused joint
/// level, not a tabulated (compound / sparse) axis, no Reynolds body, no MPI
/// slab, no window over a compound axis? (A DENSE halo's level is a plain
/// sweep: the window's centre is the counter plus a constant.) ONE predicate
/// for the one-level licensed arm of `genReduceComputeBinding` and for the
/// Path B chunk plan (M14), so the serial and the threaded forms admit
/// exactly the same levels.
let laneableFoldLevel (cg: LoopNestCodeGen) (lvl: LoopIndexBinding) : bool =
    lvl.BoundDependencies.IsEmpty && lvl.StrictOffset = 0
    && lvl.FusedRank.IsNone
    && (match lvl.Extent with
        | IRCompoundMask _ | IRSparseKeys _ -> false
        | _ -> true)
    && not cg.HasReynolds && not cg.MpiSlab
    && (lvl.Elements
        |> List.forall (fun e ->
            match e.SlotTag with
            | Some t -> not (t.StartsWith Blade.Types.haloWinTagPrefix) || t.StartsWith (Blade.Types.haloWinTagPrefix + "d:")
            | None -> true))

/// The factor list of a DOT-CLASS kernel body over `lvl`'s peels: the body is
/// a left-nested elementwise product of 1..3 kernel parameters, each bound at
/// this level to a REAL rank-1 array (not a range / reverse / halo slot) whose
/// element type `elemOk` accepts, so the body at index i is `A[i] * B[i]
/// (* C[i])` and the whole fold is one of blade_fold's forms. Returns the
/// arrays in source factor order (a repeated array appears twice: `x * x`);
/// None for any other body -- a composed chain, a call, a cast, a scalar
/// capture in the product -- which keeps the simd form.
let dotClassFactors (elemOk: IRType -> bool) (body: IRExpr) (kernelParams: IRParam list) (lvl: LoopIndexBinding) : string list option =
    // A slot's tag is its index type's NAME for a named index (`Ix`); only the
    // halo-window payload marks a slot that is not a plain element read.
    let plainSlot (e: ElementBinding) =
        match e.SlotTag with
        | Some t -> not (t.StartsWith "__halowin")
        | None -> true
    let arrayOfParam (vid: IRId) =
        lvl.Elements
        |> List.tryPick (fun e ->
            if e.ParamVarId = vid && e.Virtual.IsRealArray && e.ArrayRank = 1
               && plainSlot e && elemOk e.ArrayElemType
            then Some e.ArrayName else None)
    let leaf (e: IRExpr) =
        match e with
        | IRVar (id, _) -> arrayOfParam id
        | IRParam (_, idx, _) ->
            kernelParams |> List.tryFind (fun p -> p.Index = idx) |> Option.bind (fun p -> arrayOfParam p.VarId)
        | _ -> None
    match body with
    | IRBinOp (IRElementwise, IRMul, IRBinOp (IRElementwise, IRMul, a, b, _), c, _) ->
        (match leaf a, leaf b, leaf c with
         | Some x, Some y, Some z -> Some [ x; y; z ]
         | _ -> None)
    | IRBinOp (IRElementwise, IRMul, a, b, _) ->
        (match leaf a, leaf b with
         | Some x, Some y -> Some [ x; y ]
         | _ -> None)
    | e -> leaf e |> Option.map (fun x -> [ x ])

/// Is the antisym pair's tile worth it over the per-cell double dot? The
/// review's routes: tile at p = 61 x n = 401 / 600, decline at 23 x 11 (a
/// strict 23-row triangle is a handful of 6 x 8 tiles, mostly padding). One
/// statement of the rule, decided on the literal extents.
let packedAntiWorth (p: int64) (n: int64) : bool =
    p >= 24L && n >= 8L

/// Is the rank-3 simplex tile worth it over the per-cell triple dot? The
/// review's routes: tile at (29, 67) (29, 201) (61, 11) (61, 201), decline at
/// (13, 11) (13, 201) -- a 13-wide simplex leaves most of every 6 x 8 tile
/// below its k >= j edge.
let packedSym3Worth (p: int64) (n: int64) : bool =
    p >= 24L && n >= 4L


/// Can `A(i1, ..., ik)` -- `consumed` positional subscripts, fewer than A's
/// records -- be emitted as the sub-view aggregate
/// `Array<T, R>{ A.data[i1]...[ik], A.extents + k }`? The ONE predicate both
/// twins ask (the let-binding arm in CodeGenLoopNest and the expression arm in
/// CodeGenExpr); they must answer identically or a let-bound slice and an
/// inline slice diverge in shape.
///
/// CONSUMED records (the subscripted-through leading ones) must be plain
/// rank-1 positions -- or group-outer, whose grid is a dense pool with the
/// group count in extents[0], or a `sequence` / `replicate` axis, whose value
/// is one dense pool with the member count in extents[0] -- so the subscript
/// count IS the coordinate count the data pointer steps through and the
/// extents shift past.
///
/// RESIDUAL records are plain rank-1 axes or WHOLE compact groups (SymIdx /
/// AntisymIdx / HermitianIdx, rank >= 2). The packed skeleton allocate<> builds
/// shrinks a row only INSIDE a group (`extents[d] - lastIndex`, the lastIndex
/// threaded from the group's previous coordinate), and a plain record before
/// the group threads nothing, so `A.data[i]` of `Idx<m>, SymIdx<2, n>` is
/// exactly the skeleton a standalone `Array<T like SymIdx<2, n>>` holds, at the
/// same coordinate extents: the view shares the pool and every compact read of
/// it (canon_fold / canon_left_justify / canon_transform) addresses it as it
/// would the stored group. A partially-read group, or a group completed with
/// slots after it, is refused at typecheck (TypeCheckSupport.compactCoordWalk);
/// ragged/dep-idx/compound/sparse/wreath residuals keep their own read paths.
///
/// An IRREPS axis (IrrepsIdx / point-group irreps, rank 1) counts as plain, READ
/// or left over: those spaces are dense by design (IR.placementClass), one flat
/// axis of the spec's total dimension, so a row of `Array<T like I, IrrepsIdx<S>>`
/// -- and a row `A(i)` of `Array<T like IrrepsIdx<S>, J>` -- is the same
/// `{ A.data[i], A.extents + 1 }` view a plain row is. It used to fall to the
/// bare `A[i]` (a `T*`), which g++ refused to pass as an `Array<T, 1>` and which
/// has no `.extents` for the print block to read (BL9002).
let internal subviewAxesOk (arrTy: IRArrayType) (consumed: int) : bool =
    let plainAxis (ix: IRIndexType) =
        (ix.IxKind = IxKPlain || ix.IxKind = IxKIrreps || ix.IxKind = IxKPgIrreps)
        && ix.Symmetry = SymNone && ix.Rank = 1
    let compactGroup (ix: IRIndexType) =
        ix.IxKind = IxKPlain && ix.Rank >= 2
        && (match ix.Symmetry with
            | SymSymmetric | SymAntisymmetric | SymHermitian -> true
            | SymNone | SymWreath -> false)
    consumed > 0
    && arrTy.IndexTypes.Length > consumed
    && arrTy.IndexTypes |> List.mapi (fun d ix -> (d, ix))
       |> List.forall (fun (d, ix) ->
            if d < consumed then
                plainAxis ix
                || ((ix.IxKind = IxKGroupOuter || ix.IxKind = IxKSeq) && ix.Symmetry = SymNone && ix.Rank = 1)
            else plainAxis ix || compactGroup ix)

/// THE COMPACTION PASS LOOP (Blade.Optimize.planCompactionFusion): the loop
/// over the source axis that both compaction-fusion passes run -- B4's
/// fill+gather pass at the compound and T4a's predicate+gather pass at the
/// mask -- in 256-cell BLOCKS: `block body lo hi` gives the lines of one
/// block [lo, hi) at indentation `body` (the block advances `cursor`, the
/// count of kept cells written so far).
///
/// With `feeds` (accumulator, kernel wrapper) -- the serial chains of the
/// planned `reduce(y * y, (+))` folds (B4c) -- after each block every chain
/// advances over the compact cells that block COMPLETED (index < cursor; the
/// slack cell the branchless store lands on is never read): the first kept
/// square peeled as the chain's start, then `acc = k(acc, v * v)` in kept
/// order, each product rounded before its add (BLADE_FOLD_ROUND), as a
/// stored product is. The same terms in the same order wherever the pass
/// runs, and whatever a block does inside.
///
/// `pre` names the loop's own scratch (`<pre>_b`, `<pre>_e`, `<pre>_f`).
let rec compactionBlockLoop (ind: string) (pre: string) (bound: string) (elemCpp: string) (compact: string) (cursor: string) (feeds: (string * string) list) (block: string -> string -> string -> string list) : string list =
    compactionBlockLoopMulti ind pre bound elemCpp cursor (feeds |> List.map (fun (acc, wname) -> (acc, wname, compact))) block

/// `compactionBlockLoop` whose chains may each read a DIFFERENT compact
/// buffer (the shared selection, T4c: every companion's buffer advances on
/// the one cursor `q`, so one completed-cell counter serves every chain).
/// `feeds` = (accumulator, kernel wrapper, the buffer it folds).
and compactionBlockLoopMulti (ind: string) (pre: string) (bound: string) (elemCpp: string) (cursor: string) (feeds: (string * string * string) list) (block: string -> string -> string -> string list) : string list =
    let i1 = ind + "    "
    let i2 = i1 + "    "
    let peel =
        feeds |> List.map (fun (acc, _, compact) ->
            $"{i2}    {{ {elemCpp} __t = {compact}[0] * {compact}[0]; BLADE_FOLD_ROUND(__t); {acc} = __t; }}")
    let step =
        feeds |> List.map (fun (acc, wname, compact) ->
            $"{i2}    {{ {elemCpp} __t = {compact}[{pre}_f] * {compact}[{pre}_f]; BLADE_FOLD_ROUND(__t); {acc} = {wname}({acc}, __t); }}")
    let chain =
        if feeds.IsEmpty then []
        else
            [ $"{i1}// the chain over the cells this block completed (index < q; the slack cell is never read)"
              $"{i1}if ({pre}_f < {cursor}) {{"
              $"{i2}if ({pre}_f == 0) {{" ]
            @ peel
            @ [ $"{i2}    {pre}_f = 1;"
                $"{i2}}}"
                $"{i2}for (; {pre}_f < {cursor}; {pre}_f++) {{" ]
            @ step
            @ [ $"{i2}}}"
                $"{i1}}}" ]
    (if feeds.IsEmpty then [] else [ $"{ind}size_t {pre}_f = 0;" ])
    @ [ $"{ind}for (size_t {pre}_b = 0; {pre}_b < {bound}; {pre}_b += 256) {{"
        $"{i1}const size_t {pre}_e = ({bound} - {pre}_b < 256) ? {bound} : {pre}_b + 256;" ]
    @ block i1 $"{pre}_b" $"{pre}_e"
    @ chain
    @ [ $"{ind}}}" ]

/// The per-CELL form of the pass (B4's compound-site fill+gather pass): one
/// unblocked loop when no chain is fed, else the block loop above with one
/// inner cell loop per block. `cell body` gives one source cell's lines.
let compactionPassLoop (ind: string) (pre: string) (iv: string) (bound: string) (elemCpp: string) (compact: string) (cursor: string) (feeds: (string * string) list) (cell: string -> string list) : string list =
    if feeds.IsEmpty then
        [ $"{ind}for (size_t {iv} = 0; {iv} < {bound}; {iv}++) {{" ]
        @ cell (ind + "    ")
        @ [ $"{ind}}}" ]
    else
        compactionBlockLoop ind pre bound elemCpp compact cursor feeds (fun body lo hi ->
            [ $"{body}for (size_t {iv} = {lo}; {iv} < {hi}; {iv}++) {{" ]
            @ cell (body + "    ")
            @ [ $"{body}}}" ])

/// The per-cell pass over several companion buffers (T4c's joint pass).
let compactionPassLoopMulti (ind: string) (pre: string) (iv: string) (bound: string) (cursor: string) (feeds: (string * string * string) list) (cell: string -> string list) : string list =
    if feeds.IsEmpty then
        [ $"{ind}for (size_t {iv} = 0; {iv} < {bound}; {iv}++) {{" ]
        @ cell (ind + "    ")
        @ [ $"{ind}}}" ]
    else
        compactionBlockLoopMulti ind pre bound "double" cursor feeds (fun body lo hi ->
            [ $"{body}for (size_t {iv} = {lo}; {iv} < {hi}; {iv}++) {{" ]
            @ cell (body + "    ")
            @ [ $"{body}}}" ])

/// G209 (round 4 wave 10 lane d; the lead ruling): A RANGE IS A VALUE whose
/// bounds are evaluated ONCE where the range expression is evaluated, before
/// any cell. `lo..hi` lowers to `IRRange([extent = hi - lo], Some lo)` -- lo
/// spelled twice, and C++ leaves the order of hi and lo in `hi - lo`
/// unspecified -- so every emitter that evaluates a run-time bound (the map
/// holder, the fold holder, the bare materializer) renders it through this:
/// lo ONCE, then hi ONCE (source order), the extent their wrapping Int64
/// difference, a negative one an EMPTY range; any other shape evaluates the
/// start first, then each extent. Returns the statements (prefixed names), the
/// per-slot extent text (`size_t`) and the start text (`int64_t`). Mirrored by
/// the interpreter's `Loops.evalRangeBounds`.
let rangeBoundLines (render: IRExpr -> string) (prefix: string) (ixs: IRIndexType list) (offset: IRExpr option)
        : string list * string list * string =
    let clampDecl (name: string) (diff: string) =
        $"const size_t {name} = [&]() {{ const int64_t __d = {diff}; return __d < 0 ? (size_t)0 : (size_t)__d; }}();"
    match ixs, offset with
    | [ ix ], Some lo when (tryEvalIntIR ix.Extent).IsNone
                           && (match ix.Extent with IRBinOp (_, IRSub, _, lo2, _) -> lo2 = lo | _ -> false) ->
        let hi = match ix.Extent with IRBinOp (_, IRSub, h, _, _) -> h | _ -> ix.Extent
        let loName = $"{prefix}_lo"
        let hiName = $"{prefix}_hi"
        let nName = $"{prefix}_n0"
        ([ $"const int64_t {loName} = (int64_t)({render lo});"
           $"const int64_t {hiName} = (int64_t)({render hi});"
           clampDecl nName $"(int64_t)((uint64_t){hiName} - (uint64_t){loName})" ],
         [ nName ], loName)
    | _ ->
        let (offDecls, offText) =
            match offset with
            | None -> ([], "0")
            | Some o ->
                match tryEvalIntIR o with
                | Some n -> ([], string n)
                | None -> ([ $"const int64_t {prefix}_lo = (int64_t)({render o});" ], $"{prefix}_lo")
        let extParts =
            ixs |> List.mapi (fun k ix ->
                match tryEvalIntIR ix.Extent with
                | Some n -> ([], $"(size_t){n}")
                | None -> ([ clampDecl $"{prefix}_n{k}" $"(int64_t)({render ix.Extent})" ], $"{prefix}_n{k}"))
        (offDecls @ (extParts |> List.collect fst), extParts |> List.map snd, offText)

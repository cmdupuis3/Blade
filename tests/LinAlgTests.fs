// Linear-algebra dispatch EMISSION tests — Phases 5 / 5b / 5c of
// docs/plan-cpp-perf-exploitation.md.
//
// The corpus proves the VALUES (and `blade test interp math` proves they are
// byte-identical to the interpreter). This block proves the ROUTING: that a
// recognised shape reaches the `blade_linalg.hpp` shim when BLAS is available,
// that it emits Blade's OWN loops when it is not, that the header is included
// exactly when a route fires, and — as much as anything here — that a program
// using no route at all carries no dependency surface.
//
// Why assert on emitted TEXT. The routing decision is very nearly invisible in
// the values (BLAS agrees with Blade's loops to within a ULP), so a regression
// that silently stopped dispatching — or, worse, silently started — would leave
// every value test green. Only the emitted text can tell the two apart. The
// negative assertions matter as much as the positive ones: `cblas_` must NOT
// appear in generated code (the call spelling lives in the header), and neither
// the include nor `blade_linalg::` may appear when the gate is off.
//
// THE GATE IS PER-CASE (Phase 5c). `LinAlgPatterns.blasAvailable` re-reads the
// environment at every consultation — deliberately a function, never a frozen
// module value — so a `use`-guard around one emit is enough to pin it. Every
// case therefore declares which side of the gate it exercises, and the SHAPE
// negatives run with the gate ON so that their decline is proven to be about
// the shape rather than about availability.
//
// Pure codegen — no g++, no toolchain, no BLAS runtime. Always runs: pinning
// BLADE_BLAS=1 makes codegen emit shim CALLS, which needs no OpenBLAS
// installation because nothing here is compiled. (Compiling them is the
// corpus's job, and the corpus stays default-off.)
//
// The SECOND block in this file (`runLinAlgProbeTests`, also under `blade test
// linalg`) is the one thing emitted text cannot show: what the shim's runtime
// contiguity probe DECIDES. It compiles and runs cpp/linalg_probe_tests.cpp, so
// it needs g++ and skips without it — but it needs no BLAS, because the probe
// and the staging views live in `blade_linalg_views.hpp`, the BLAS-free half of
// the layer (Phase 5d).
module Blade.Tests.LinAlgTests

open System
open System.IO
open System.Diagnostics
open System.Runtime.InteropServices
open Blade
open Blade.Build
open Blade.Types
open Blade.IR
open Blade.IRLoopStructure
open Blade.IRStorage
open Blade.IRLift
open Blade.IRMono
open Blade.IRPrint
open Blade.IRValidate
open Blade.Lowering
open Blade.Tests.TestHarness

/// Pin one environment variable for the duration of a scope, restoring the
/// prior value on exit. Same use-guard idiom as `DiffOracle.pinFpContractOff`,
/// and it works for the same reason: every gate here is read per-call, so a
/// mid-process set takes effect immediately.
let private pinEnv (name: string) (value: string | null) =
    let prior = System.Environment.GetEnvironmentVariable(name)
    System.Environment.SetEnvironmentVariable(name, value)
    { new System.IDisposable with
        member _.Dispose() = System.Environment.SetEnvironmentVariable(name, prior) }

/// The HOST BLAS availability gate.
let private pinBlas (on: bool) = pinEnv "BLADE_BLAS" (if on then "1" else "0")

/// The DEVICE cuBLAS availability gate (Round D). A SECOND, INDEPENDENT gate —
/// which is why every emit below pins BOTH. Leaving this one to the ambient
/// environment would make the host cases non-deterministic on a machine where
/// someone had exported `BLADE_CUBLAS`: `resolveNodeRoute` tries the device
/// first, so a stray export would silently turn every gram/matmul positive into
/// a device route and fail the suite for a reason that has nothing to do with
/// the code.
let private pinCublas (on: bool) = pinEnv "BLADE_CUBLAS" (if on then "1" else "0")

/// Lower + generate under pinned gates, returning the C++ source. No compiler
/// involved. (Same helper shape as OmpTests.cppOf.)
let private cppOfGates (blasOn: bool) (cublasOn: bool) (testName: string) (src: string) : Result<string, string> =
    use _blas = pinBlas blasOn
    use _cublas = pinCublas cublasOn
    try
        match lower src with
        | Error e -> Error ($"lower: {e}")
        | Ok ir -> Ok (withUncalled (fun () -> fst (CodeGen.genSelfContainedProgramFromIR ir testName)))
    with ex -> Error ($"codegen raised: {ex.Message}")

/// The host-only emit: BLAS as asked, cuBLAS explicitly OFF.
let private cppOf (blasOn: bool) (testName: string) (src: string) : Result<string, string> =
    cppOfGates blasOn false testName src

let private shimInclude = "#include \"blade_linalg.hpp\""
let private cudaShimInclude = "#include \"blade_linalg_cuda.hpp\""

/// (name, blasGateOn, source, mustContain, mustNotContain).
///
/// Every case asserts the absence of `cblas_` in the generated text: the
/// compiler NEVER writes a BLAS call itself, on any machine, with any
/// environment variable set. Which cblas routine runs is the header's business;
/// codegen's only decision is dispatch-or-not.
let private emissionCases : (string * bool * string * string list * string list) list =
    let realMat =
        "let A: Array<Float64 like Idx<3>, Idx<2>> = [[1.0, 2.0], [3.0, 4.0], [5.0, 6.0]]\n"
    let realMatB =
        "let B: Array<Float64 like Idx<4>, Idx<2>> = [[1.0, 2.0], [3.0, 4.0], [5.0, 6.0], [7.0, 8.0]]\n"
    // The unit-carrying twins of the two above, element for element: same
    // extents, same literals, same storage, one `Unit` annotation apart. The
    // pair is what makes the units cases an A/B rather than an assertion about
    // one program.
    let unitMat =
        "Unit meter\n"
        + "let A: Array<Float64<meter> like Idx<3>, Idx<2>> = [[1.0, 2.0], [3.0, 4.0], [5.0, 6.0]]\n"
    let unitMatB =
        "Unit second\n"
        + "let B: Array<Float64<second> like Idx<4>, Idx<2>> = [[1.0, 2.0], [3.0, 4.0], [5.0, 6.0], [7.0, 8.0]]\n"
    // ---- Phase 5b fixtures ----
    let vecX = "let x: Array<Float64 like Idx<5>> = [1.0, 2.0, 3.0, 4.0, 5.0]\n"
    let vecY = "let y: Array<Float64 like Idx<5>> = [2.0, 3.0, 4.0, 5.0, 6.0]\n"
    /// An UNFORCED zip whose kernel is the product of the two co-iterated
    /// leaves — the deferred computation `reduce` folds without materializing.
    let deferredProd =
        "let P = method_for(zip(x, y)) <@> lambda(a: Float64, b: Float64) -> a * b\n"
    let matA =
        "type M = Idx<3>\ntype N = Idx<4>\n"
        + "let A: Array<Float64 like M, N> = [[1.0, 2.0, 3.0, 4.0], [5.0, 6.0, 7.0, 8.0], [9.0, 10.0, 11.0, 12.0]]\n"
    let vecXv = "let xv: Array<Float64 like N> = [1.0, 2.0, 3.0, 4.0]\n"
    // ---- L3 syrk fixtures: the packed-covariance nest ----
    // 3 rows x 4 samples, so `m` (3) and `n` (4) are distinct in the emitted
    // call and a transposed argument order could not pass unnoticed.
    let covMat =
        "type T = Idx<4>\n"
        + "let CA: Array<Float64 like Idx<3>, T> = [[1.0, 2.0, 3.0, 4.0], [5.0, 6.0, 7.0, 8.0], [9.0, 10.0, 11.0, 12.0]]\n"
    /// The pair kernel, parameterised by its where-clause and its body, so the
    /// plain / scaled / omp cases differ ONLY in the part under test.
    let covKernel (whereClause: string) (body: string) =
        "lambda(x: Array<Float64 like T>, y: Array<Float64 like T>) where "
        + whereClause + " -> " + body + " |> compute\n"
    // 20 rows x 16 samples: above the syrk-tile crossover (packedTriWorth) of
    // the gram node and of the comm nest.
    let bigCov =
        "type BV = Idx<20>\ntype BT = Idx<16>\n"
        + "let CB: Array<Float64 like BV, BT> = method_for(range<BV>, range<BT>) <@> lambda(i, s) -> Float64(i * 16 + s) * 0.125 |> compute\n"
    let bigCovKernel (whereClause: string) (body: string) =
        "lambda(x: Array<Float64 like BT>, y: Array<Float64 like BT>) where "
        + whereClause + " -> " + body + " |> compute\n"
    /// The Float32 twin, 20 x 31.
    let bigCovF32 =
        "type FV = Idx<20>\ntype FT = Idx<31>\n"
        + "let CF: Array<Float32 like FV, FT> = method_for(range<FV>, range<FT>) <@> lambda(i, s) -> Float32(i * 7 + s) |> compute\n"
    // 20 x 31 by 24 x 31: above the packed-gram crossover (packedGramWorth).
    let gramPairSrc (elem: string) =
        "type GM = Idx<20>\ntype GP = Idx<24>\ntype GT = Idx<31>\n"
        + $"let GA: Array<{elem} like GM, GT> = method_for(range<GM>, range<GT>) <@> lambda(i, s) -> {elem}(i * 7 + s) |> compute\n"
        + $"let GB: Array<{elem} like GP, GT> = method_for(range<GP>, range<GT>) <@> lambda(i, s) -> {elem}(i + s * 3) |> compute\n"
        + "let H = gram(GA, GB)\n"
    [ // gram(A, A) — the symmetric rank-k update. Blade's result is PACKED
      // upper-triangular storage, which is why the route is its own adapter
      // rather than a bare `blade_syrk` call.
      //
      // Each positive case also pins the POOL CAPACITY argument that follows
      // every skeleton operand (Phase 5d). The shim's contiguity probe cannot
      // derive a pool's cell count from a row skeleton — row pointers give row
      // starts, not row lengths — so the emitter supplies it, and an emission
      // that dropped it would restore the n = 2 packed-symmetric false accept
      // with no runtime symptom. cpp/linalg_probe_tests.cpp proves what the
      // probe then does with it.
      ("gram_same_array_routes_to_syrk_adapter", true,
       realMat + "let G = gram(A, A)\n",
       [ shimInclude; "blade_linalg::blade_gram_same_d("; "linalg dispatch: gram(A, A)"
         "A.data, (A.extents[0] * A.extents[1])" ],
       [ "cblas_"; "#include <cblas.h>" ])
      // gram(A, B) — distinct operands, dense result: C = A * B^T, a gemm with
      // B transposed.
      // The dense OUTPUT's capacity is not inferred from a type — it is
      // allocated m x p a few lines above the call, so the emitter states it
      // directly as the extent product.
      ("gram_distinct_routes_to_gemm_adapter", true,
       realMat + realMatB + "let G = gram(A, B)\n",
       [ shimInclude; "blade_linalg::blade_gram_distinct_d("; "linalg dispatch: gram(A, B)"
         "A.data, (A.extents[0] * A.extents[1])"
         "B.data, (B.extents[0] * B.extents[1])"
         // Output capacity is BAKED from the fixture's literal Idx<3>/Idx<4>
         // extents (literalOrRuntimeExtentOfArray); operand cell counts keep
         // the runtime spelling (denseCellCountExpr, deliberately untouched).
         "G.data, (3 * 4)" ],
       [ "cblas_"; "#include <cblas.h>"; "blade_gram_same_" ])
      // gram_apply(A, A, v) -- the ACTION of the Gram matrix on a vector
      // (docs/plans/structural/05, 3.2): TWO L2 calls, the transposed gemv
      // adapter for t = A^T v and the plain one for y = A t, and no
      // `blade_gram_*` call because no Gram matrix is formed. Each call
      // carries the skeleton operand's pool capacity like every adapter.
      ("gram_apply_routes_to_two_gemv_adapters", true,
       realMat + "let v: Array<Float64 like Idx<3>> = [1.0, 2.0, 3.0]
let y = gram_apply(A, A, v)
",
       [ shimInclude; "blade_linalg::blade_gemv_t_d("; "blade_linalg::blade_gemv_d("
         "linalg dispatch: gram_apply(A, B, x), t = B^H x"; "linalg dispatch: gram_apply(A, B, x), y = A t"
         "A.data, (A.extents[0] * A.extents[1]), v.data, y__t.data"
         "A.data, (A.extents[0] * A.extents[1]), y__t.data, y.data" ],
       [ "cblas_"; "blade_gram_same_"; "blade_gram_distinct_"; "conj_scalar(__growj"; "Array<double, 2> y" ])
      // Gate off: the two rank-1 loops, nothing else -- the first half
      // accumulates into the t pool over A's rows, the second folds each row
      // of A against t. No Gram pool and no row-mode `decompact` nest.
      ("gram_apply_gate_off_keeps_two_vector_loops", false,
       realMat + "let v: Array<Float64 like Idx<3>> = [1.0, 2.0, 3.0]
let y = gram_apply(A, A, v)
",
       [ "y__t[__gk] += nested_array_utilities::conj_scalar(__growj[__gk]) * __gx;"
         "__gacc += __growi[__gk] * y__t[__gk];" ],
       [ "blade_gemv"; shimInclude; "blade_gram_"; "Array<double, 2> y"; "decompact" ])
      // matmul — the first-class intrinsic. `__math_matmul` must NOT survive
      // into the output (it is a pre-inference marker), and no synthesized
      // `__math_<n>` triple-loop function may be generated for it either.
      ("matmul_routes_to_gemm_adapter", true,
       "import math as m\n" +
       "let A: Array<Float64 like Idx<2>, Idx<3>> = [[1.0, 2.0, 3.0], [4.0, 5.0, 6.0]]\n" +
       "let B: Array<Float64 like Idx<3>, Idx<2>> = [[7.0, 8.0], [9.0, 10.0], [11.0, 12.0]]\n" +
       "let C = m.matmul(A, B)\n",
       [ shimInclude; "blade_linalg::blade_matmul_d("; "linalg dispatch: matmul(A, B)"
         "A.data, (A.extents[0] * A.extents[1])"
         "B.data, (B.extents[0] * B.extents[1])"
         // Baked output capacity: literal Idx<2> x Idx<2> from the fixture.
         "C.data, (2 * 2)" ],
       [ "cblas_"; "#include <cblas.h>"; "__math_matmul"; "double __math_1" ])
      // ================= TYPED DISPATCH (Round A) =================
      // Every entry point is `blade_<route>_<p>`, p ∈ {s,d,c,z}, and the letter
      // is appended by `shimEntryPoint` from the classified `Precision`. That
      // makes the ROUTINE FAMILY AND WIDTH assertable from generated text,
      // which is the only place a mis-dispatch would ever be visible: BLAS and
      // Blade's loops agree to a ULP, so no value test can tell them apart.
      //
      // Every case runs with the gate ON, so a wrong letter — or a decline —
      // is provably about the ELEMENT TYPE and not about availability.
      //
      // COMPLEX same-array gram is HERMITIAN: `_z` binds `cblas_zherk`, NOT
      // zsyrk. Blade's own complex scalar loop conjugates the second factor
      // (`conj_scalar`), i.e. it already computes A·A^H — so herk keeps the
      // semantics exactly and syrk would silently compute a different matrix.
      ("complex_gram_same_routes_to_zherk", true,
       "let A: Array<Complex128 like Idx<2>, Idx<2>> = [[complex(1.0, 0.0), complex(2.0, 1.0)], [complex(3.0, 0.0), complex(4.0, -1.0)]]\n" +
       "let G = gram(A, A)\n",
       [ shimInclude; "blade_linalg::blade_gram_same_z("; "linalg dispatch: gram(A, A)" ],
       [ "cblas_"; "blade_gram_same_d"; "conj_scalar" ])
      // COMPLEX distinct gram is A·B^H: `_z` binds `cblas_zgemm` with
      // **CblasConjTrans** on B, because the scalar loop conjugates B's element
      // exactly as in the same-array case. A different classifier arm, so
      // pinned separately.
      ("complex_gram_distinct_routes_to_zgemm", true,
       "let A: Array<Complex128 like Idx<2>, Idx<2>> = [[complex(1.0, 0.0), complex(2.0, 1.0)], [complex(3.0, 0.0), complex(4.0, -1.0)]]\n" +
       "let B: Array<Complex128 like Idx<3>, Idx<2>> = [[complex(1.0, 0.0), complex(0.0, 1.0)], [complex(2.0, 0.0), complex(0.0, 2.0)], [complex(3.0, 0.0), complex(0.0, 3.0)]]\n" +
       "let G = gram(A, B)\n",
       [ shimInclude; "blade_linalg::blade_gram_distinct_z("; "linalg dispatch: gram(A, B)" ],
       [ "cblas_"; "blade_gram_distinct_d"; "blade_gram_same_"; "conj_scalar" ])
      // FLOAT32 gram, both arms: `ssyrk` / `sgemm`.
      ("f32_gram_same_routes_to_ssyrk", true,
       "let A: Array<Float32 like Idx<3>, Idx<2>> = [[1.0, 2.0], [3.0, 4.0], [5.0, 6.0]]\n" +
       "let G = gram(A, A)\n",
       [ shimInclude; "blade_linalg::blade_gram_same_s(" ],
       [ "cblas_"; "blade_gram_same_d"; "__gacc" ])
      ("f32_gram_distinct_routes_to_sgemm", true,
       "let A: Array<Float32 like Idx<3>, Idx<2>> = [[1.0, 2.0], [3.0, 4.0], [5.0, 6.0]]\n" +
       "let B: Array<Float32 like Idx<4>, Idx<2>> = [[1.0, 2.0], [3.0, 4.0], [5.0, 6.0], [7.0, 8.0]]\n" +
       "let G = gram(A, B)\n",
       [ shimInclude; "blade_linalg::blade_gram_distinct_s(" ],
       [ "cblas_"; "blade_gram_distinct_d"; "__gacc" ])
      // INTEGER stays DECLINED everywhere: `precisionOf` answers None for an
      // int element type, so there is no letter and no routine family. Blade's
      // own loops are the only correct answer, and this is the shape of every
      // future non-BLAS element type.
      ("int_gram_same_stays_on_scalar_loops", true,
       "let A: Array<Int64 like Idx<3>, Idx<2>> = [[1, 2], [3, 4], [5, 6]]\n" +
       "let G = gram(A, A)\n",
       [ "__gacc" ],
       [ shimInclude; "blade_linalg::"; "cblas_" ])
      // MIXED precisions never reach the router at all: `gram` REFUSES
      // operands whose element types differ (rejectionCases below), because
      // Blade has explicit numeric casts and an implicit widening inside a
      // contraction would change the arithmetic without naming the
      // conversion. Once a cast has made the pair agree there is nothing
      // mixed left to decline, so this is a typecheck rule and not a routing
      // one. The earlier version of this case asserted that mixed precision
      // compiled and fell back to the native loops -- but the emitter
      // converted neither operand, so `complex<float> * double` and
      // double-products-into-a-float-accumulator went to g++ instead.
      // NO GRATUITOUS DEPENDENCY SURFACE. A program with no linalg route must
      // not name the header at all — the include is collector-driven, not
      // unconditional, even though the file itself is deployed unconditionally.
      ("no_linalg_program_excludes_the_header", true,
       "let A = Float64([1.0, 2.0, 3.0])\nlet s = reduce(A, (+))\n",
       [],
       [ shimInclude; "blade_linalg::"; "cblas_" ])

      // ================= Phase 5b: L1 dot =================
      // `reduce(<unforced zip under `*`>, (+))` over two rank-1 f64 arrays.
      // The whole fused accumulator loop disappears: no wrapper lambda, no
      // `for (size_t __i0 ...)`, one call carrying the SEED.
      ("dot_reduce_over_deferred_zip_routes_to_dot", true,
       vecX + vecY + deferredProd + "let s = reduce(P, (+))\n",
       [ shimInclude; "blade_linalg::blade_dot_d("; "linalg dispatch: dot(x, y)"
         // seed = (+)'s implicit identity, passed through to the shim so the
         // native fallback starts its accumulator exactly where the loop did.
         "x.data, y.data, 0.0)" ],
       [ "cblas_"; "for (size_t __i0" ])
      // The 3-arg form: the user's `init` is the seed, and it reaches the shim.
      ("dot_with_explicit_init_carries_the_seed", true,
       vecX + vecY + deferredProd + "let s = reduce(P, (+), 100.0)\n",
       [ "blade_linalg::blade_dot_d("; "x.data, y.data, 100.0)" ],
       [ "cblas_"; "for (size_t __i0" ])
      // PRECEDENCE (the load-bearing negative). An `omp`-licensed fold kernel
      // keeps Phase 2's chunked parallel fold. Firing the dot route here would
      // silently convert an EXPLICIT user reorder licence into serial code in
      // every build without BLAS, with nothing in the emitted text to show for
      // it — so the licence outranks the dispatch heuristic, always.
      ("dot_declines_when_the_fold_kernel_is_omp_licensed", true,
       vecX + vecY + deferredProd
       + "let s = reduce(P, lambda(p: Float64, q: Float64) where comm(p, q), omp -> p + q, 0.0)\n",
       [ "comm-licensed parallel fold"; "omp_get_num_threads()" ],
       [ "blade_linalg::"; shimInclude; "cblas_" ])
      // ELEMENT TYPE. The shim's v1 domain is real f64 (`ddot`). An integer
      // fold keeps its accumulator loop and names nothing.
      ("dot_declines_on_integer_elements", true,
       "let x: Array<Int64 like Idx<5>> = [1, 2, 3, 4, 5]\n"
       + "let y: Array<Int64 like Idx<5>> = [2, 3, 4, 5, 6]\n"
       + "let P = method_for(zip(x, y)) <@> lambda(a: Int64, b: Int64) -> a * b\n"
       + "let s = reduce(P, (+))\n",
       [ "for (size_t __i0" ],
       [ "blade_linalg::"; shimInclude; "cblas_" ])
      // The MATERIALIZED twin is deliberately NOT matched in v1: `x * y` is
      // synthesized WITH `|> compute`, so the reduce sees a real array (the
      // ordinary `IRReduce` path) and the intermediate is already paid for —
      // dispatching the second half alone saves far less than fusing the two.
      ("dot_declines_on_the_materialized_array_form", true,
       vecX + vecY + "let P = x * y\nlet s = reduce(P, (+))\n",
       [ "reduce: accumulator loop" ],
       [ "blade_linalg::"; shimInclude ])
      // FLOAT32 dot -> `sdot`.
      ("f32_dot_routes_to_sdot", true,
       "let x: Array<Float32 like Idx<5>> = [1.0, 2.0, 3.0, 4.0, 5.0]\n"
       + "let y: Array<Float32 like Idx<5>> = [2.0, 3.0, 4.0, 5.0, 6.0]\n"
       + "let P = method_for(zip(x, y)) <@> lambda(a: Float32, b: Float32) -> a * b\n"
       + "let s = reduce(P, (+))\n",
       [ shimInclude; "blade_linalg::blade_dot_s(" ],
       [ "cblas_"; "blade_dot_d"; "(x____i0 * y____i0)" ])
      // COMPLEX dot -> `zdotu`, and the `_z` name is the assertion that it is
      // dotU. Blade's zip product is `a * b` with NO conjugation anywhere, so
      // `zdotc` (Σ conj(x_i)·y_i) would silently return a different number —
      // most visibly for dot(x, x), where dotc gives the real squared norm and
      // Blade's fold gives the complex Σ x_i². A conjugating inner product is a
      // DIFFERENT operation and needs its own surface form; it is deliberately
      // not implemented, so nothing here should ever route to a `dotc`.
      ("complex_dot_routes_to_zdotu", true,
       "let x: Array<Complex128 like Idx<3>> = [complex(1.0, 1.0), complex(2.0, 0.0), complex(3.0, -1.0)]\n"
       + "let y: Array<Complex128 like Idx<3>> = [complex(2.0, 0.0), complex(1.0, 1.0), complex(0.0, 1.0)]\n"
       + "let P = method_for(zip(x, y)) <@> lambda(a: Complex128, b: Complex128) -> a * b\n"
       + "let s = reduce(P, (+))\n",
       [ shimInclude; "blade_linalg::blade_dot_z(" ],
       [ "cblas_"; "blade_dot_d"; "(x____i0 * y____i0)" ])
      // INTEGER dot stays DECLINED: no BLAS routine family for int elements.
      ("dot_declines_on_integer_elements_typed", true,
       "let x: Array<Int64 like Idx<5>> = [1, 2, 3, 4, 5]\n"
       + "let y: Array<Int64 like Idx<5>> = [2, 3, 4, 5, 6]\n"
       + "let P = method_for(zip(x, y)) <@> lambda(a: Int64, b: Int64) -> a * b\n"
       + "let s = reduce(P, (+))\n",
       // The licensed fold's default form since 2026-10-17: the vectorized
       // sweep over restrict aliases of x and y (plan-fp-default-fastest.md).
       [ "(__rsrc0____i0 * __rsrc1____i0)" ],
       [ "blade_linalg::"; shimInclude; "cblas_" ])

      // ================= Phase 5b: L2 gemv =================
      // A per-row apply whose kernel is `prodsum(row, x)`: rank-2 operand
      // peeled one level, shared rank-1 vector, rank-1 output. The whole nest
      // — row peel, prodsum IIFE and all — becomes one call.
      ("gemv_per_row_prodsum_fiber_routes_to_gemv", true,
       matA + vecXv
       + "let yv = method_for(A) <@> lambda(row: Array<Float64 like N>) -> prodsum(row, xv) |> compute\n",
       [ shimInclude; "blade_linalg::blade_gemv_d("; "linalg dispatch: gemv y = A * xv"
         // m from the row loop's own bound, n from A's TRAILING extent — both
         // literal after shape monomorphization, exactly as the nest would —
         // and A's pool capacity, because gemv stages A through the same
         // `in_view` the L3 adapters use (Phase 5d). `xv` and `yv` are rank-1
         // pools handed over directly: no skeleton, hence no probe, hence no
         // capacity argument.
         "blade_linalg::blade_gemv_d(3, 4, A.data, (A.extents[0] * A.extents[1]), xv.data, yv.data)" ],
       // The NEST is gone: no row peel, no per-row output write. (The lifted
       // kernel lambda itself is still emitted as a now-unused function — it
       // always was, since the nest inlined the body rather than calling it —
       // so its `prodsum` IIFE is not a usable negative here.)
       [ "cblas_"; "A____i0"; "yv[__i0]" ])
      // SELF-DOT PER ROW is not a matrix-vector product. `prodsum(er, er)` (the
      // row-norm idiom the math corpus uses) matches every structural gate;
      // only the "second operand comes from outside the kernel" guard separates
      // them, and routing it would pass the peeled row as `x` for every row.
      ("gemv_declines_on_per_row_self_dot", true,
       matA
       + "let rowsums = method_for(A) <@> lambda(er: Array<Float64 like N>) -> prodsum(er, er) |> compute\n",
       // The native per-row self-dot: four cells, so the inline chain (G678).
       [ "blade_fold::chain<double, 4>::sq(" ],
       [ "blade_linalg::"; shimInclude ])
      // ARGUMENT ORDER is not cosmetic: `IRProdSum` takes its loop bound from
      // its FIRST operand, so `prodsum(xv, row)` is bounded by the VECTOR's
      // extent, not by A's trailing extent. Blade's unify does not compare
      // extents, so the two can disagree — declining is the honest answer.
      ("gemv_declines_when_the_vector_comes_first", true,
       matA + vecXv
       + "let yv = method_for(A) <@> lambda(row: Array<Float64 like N>) -> prodsum(xv, row) |> compute\n",
       [ "xv.extents[0]" ],
       [ "blade_linalg::"; shimInclude ])
      // PRECEDENCE, same rule as dot: an `omp` request on the row kernel keeps
      // the nest, so the pragma the user asked for still lands on it.
      ("gemv_declines_when_the_row_kernel_requests_omp", true,
       matA + vecXv
       + "let yv = method_for(A) <@> lambda(row: Array<Float64 like N>) where omp -> prodsum(row, xv) |> compute\n",
       [ "#pragma omp parallel for" ],
       [ "blade_linalg::"; shimInclude ])
      // FLOAT32 gemv -> `sgemv`. The `_s` letter is exactly the width a `dgemv`
      // mis-dispatch would have got wrong.
      ("f32_gemv_routes_to_sgemv", true,
       "type M = Idx<3>\ntype N = Idx<4>\n"
       + "let A: Array<Float32 like M, N> = [[1.0, 2.0, 3.0, 4.0], [5.0, 6.0, 7.0, 8.0], [9.0, 10.0, 11.0, 12.0]]\n"
       + "let xv: Array<Float32 like N> = [1.0, 2.0, 3.0, 4.0]\n"
       + "let yv = method_for(A) <@> lambda(row: Array<Float32 like N>) -> prodsum(row, xv) |> compute\n",
       [ shimInclude; "blade_linalg::blade_gemv_s(" ],
       // The NEST is gone. (The lifted kernel lambda is still emitted as an
       // unused function carrying its own prodsum IIFE — it always was — so
       // `__ps` is not a usable negative; the row peel and the per-row write
       // are.)
       [ "cblas_"; "blade_gemv_d"; "A____i0"; "yv[__i0]" ])
      // COMPLEX gemv -> `zgemv`, CblasNoTrans. `prodsum(row, x)` conjugates
      // nothing, so there is nothing for the complex instance to do differently
      // from the real one beyond its width.
      ("complex_gemv_routes_to_zgemv", true,
       "type M = Idx<2>\ntype N = Idx<2>\n"
       + "let A: Array<Complex128 like M, N> = [[complex(1.0, 0.0), complex(2.0, 0.0)], [complex(3.0, 0.0), complex(4.0, 0.0)]]\n"
       + "let xv: Array<Complex128 like N> = [complex(1.0, 0.0), complex(1.0, 1.0)]\n"
       + "let yv = method_for(A) <@> lambda(row: Array<Complex128 like N>) -> prodsum(row, xv) |> compute\n",
       [ shimInclude; "blade_linalg::blade_gemv_z(" ],
       [ "cblas_"; "blade_gemv_d"; "A____i0"; "yv[__i0]" ])
      // INTEGER gemv stays DECLINED.
      ("int_gemv_stays_on_the_per_row_nest", true,
       "type M = Idx<2>\ntype N = Idx<2>\n"
       + "let A: Array<Int64 like M, N> = [[1, 2], [3, 4]]\n"
       + "let xv: Array<Int64 like N> = [1, 2]\n"
       + "let yv = method_for(A) <@> lambda(row: Array<Int64 like N>) -> prodsum(row, xv) |> compute\n",
       [ "__ps = 0" ],
       [ "blade_linalg::"; shimInclude; "cblas_" ])

      // ================= L3 syrk: the packed-covariance nest =================
      // `method_for(A, A) <@> lambda(ri, rj) where comm(ri, rj) -> prodsum(ri, rj)`
      // is a covariance / Gram matrix: a two-level nest, level 0 rectangular
      // and level 1 the INCLUSIVE triangle the `comm` licence created, two
      // peels of dim 0 of ONE array, output a rank-2 SymSymmetric packed pool.
      // That is `C = A·Aᵀ`, upper triangle, packed — i.e. `?syrk` — and the
      // whole nest (row peels, triangular bound, prodsum IIFE) becomes one call.
      //
      // The pool capacity rides along for A exactly as it does for gram/gemv
      // (the shim stages A through the same `in_view`); C carries NONE, because
      // `blade_gram_same_*` writes `Crows[i][jr]` with `jr < m - i`, which is
      // Blade's packed row footprint cell for cell — no view, no probe.
      ("syrk_comm_prodsum_nest_routes_to_syrk", true,
       covMat
       + "let m2 = method_for(CA, CA) <@> " + covKernel "comm(x, y)" "prodsum(x, y)",
       [ shimInclude; "blade_linalg::blade_gram_same_d("
         "linalg dispatch: syrk C = A * A^T (packed upper, from comm nest)"
         "blade_linalg::blade_gram_same_d(3, 4, CA.data, (CA.extents[0] * CA.extents[1]), m2.data, false);" ],
       // The NEST is gone: no row peel, no triangular inner bound, no scale
       // pass. (The lifted kernel lambda survives as a now-unused function
       // carrying its own prodsum IIFE — it always did — so `__ps` is not a
       // usable negative here; the peel and the inner bound are.)
       [ "cblas_"; "CA____i0"; "__i1 < 3 - __i0"; "__sy_i" ])
      // THE `/N` FORM, which is what a real centred covariance carries
      // (corpus: `sgs/005_filter_stress_comoment`, `ppl/065_staged_moment_tower`).
      // The kernel's scalar is applied AFTER the call over the same `[i][jr]`
      // footprint the shim just wrote — deliberately NOT folded into syrk's
      // `alpha`, since `alpha = 1/N` rounds a reciprocal and then multiplies
      // whereas the nest this replaces divides the finished sum.
      ("syrk_scaled_nest_applies_the_kernel_scalar_after_the_call", true,
       covMat
       + "let c2 = method_for(CA, CA) <@> " + covKernel "comm(x, y)" "prodsum(x, y) / 4.0",
       [ "blade_linalg::blade_gram_same_d(3, 4, CA.data, (CA.extents[0] * CA.extents[1]), c2.data, false);"
         "for (size_t __sy_i = 0; __sy_i < 3; __sy_i++) for (size_t __sy_j = 0; __sy_j < 3 - __sy_i; __sy_j++) c2[__sy_i][__sy_j] /= (4.0);" ],
       [ "cblas_"; "CA____i0"; "__i1 < 3 - __i0" ])
      // ***PRECEDENCE, AND IT IS THE OPPOSITE OF L1/L2's.*** An `omp` request
      // on the kernel does NOT decline this route. Copying L2's hardcoded
      // `ompRequested -> None` would have made the pattern fire on nothing:
      // the covariance kernels it exists for are precisely the ones written
      // with `omp`. The answer now comes from `LinAlgPatterns.ompPolicy`, whose
      // L3 row is `BlasWins` — OpenBLAS's `?syrk` is itself multithreaded AND
      // register-blocked AND packed, so honouring the pragma instead of the
      // route would cost the user the parallelism they asked for.
      ("syrk_still_routes_when_the_comm_kernel_requests_omp", true,
       covMat
       + "let o2 = method_for(CA, CA) <@> " + covKernel "comm(x, y), omp" "prodsum(x, y)",
       [ shimInclude; "blade_linalg::blade_gram_same_d("
         "linalg dispatch: syrk C = A * A^T (packed upper, from comm nest)" ],
       [ "cblas_"; "#pragma omp parallel for"; "CA____i0" ])
      // DISTINCT ARRAYS are `gram(A, B)` — a DENSE result, a different route
      // and a different adapter. Without `comm` the nest is also rectangular,
      // not triangular, so nothing about syrk's half-work applies.
      ("syrk_declines_on_two_distinct_arrays", true,
       covMat
       + "let CB: Array<Float64 like Idx<2>, T> = [[1.0, 0.0, 0.0, 1.0], [0.0, 1.0, 1.0, 0.0]]\n"
       + "let d1 = method_for(CA, CB) <@> lambda(x: Array<Float64 like T>, y: Array<Float64 like T>) -> prodsum(x, y) |> compute\n",
       [ "blade_fold::chain<double, 4>::dot("; "CB____i1" ],
       [ "blade_linalg::"; shimInclude; "cblas_" ])
      // SAME ARRAY BUT NO `comm`: a full rectangular sweep into a DENSE
      // rank-2 output. syrk computes a triangle into packed storage, so the
      // output storage class alone rules this out.
      ("syrk_declines_without_the_comm_licence", true,
       covMat
       + "let d2 = method_for(CA, CA) <@> lambda(x: Array<Float64 like T>, y: Array<Float64 like T>) -> prodsum(x, y) |> compute\n",
       [ "blade_fold::chain<double, 4>::dot("; "for (size_t __i1 = 0; __i1 < 3;" ],
       [ "blade_linalg::"; shimInclude; "cblas_" ])
      // INTEGER elements: `precisionOf` answers None, so there is no routine
      // family and no letter — the same decline every other route makes.
      ("syrk_declines_on_integer_elements", true,
       "type T = Idx<4>\n"
       + "let CI: Array<Int64 like Idx<3>, T> = [[1, 2, 3, 4], [5, 6, 7, 8], [9, 10, 11, 12]]\n"
       + "let d3 = method_for(CI, CI) <@> lambda(x: Array<Int64 like T>, y: Array<Int64 like T>) where comm(x, y) -> prodsum(x, y) |> compute\n",
       [ "__ps = 0" ],
       [ "blade_linalg::"; shimInclude; "cblas_" ])
      // ***COMPLEX DECLINES, and not for want of an entry point.***
      // `blade_gram_same_z` exists and binds `zherk` — A·A^H, conjugating the
      // second factor — because that is what Blade's complex GRAM NODE loop
      // computes. The matched kernel body here is `prodsum(ri, rj)`, which
      // conjugates NOTHING, so this nest is A·Aᵀ; routing it to the Hermitian
      // adapter would silently return a different matrix. A conjugating
      // surface form would be a different match, not a precision widening.
      ("syrk_declines_on_complex_elements", true,
       "let CZ: Array<Complex128 like Idx<2>, Idx<2>> = [[complex(1.0, 0.0), complex(2.0, 1.0)], [complex(3.0, 0.0), complex(4.0, -1.0)]]\n"
       + "let d4 = method_for(CZ, CZ) <@> lambda(x: Array<Complex128 like Idx<2>>, y: Array<Complex128 like Idx<2>>) where comm(x, y) -> prodsum(x, y) |> compute\n",
       [ "__ps = 0" ],
       [ "blade_linalg::blade_gram_same_"; shimInclude; "cblas_" ])
      // FLOAT32 routes like Float64, to the `s` entry; below the tile's
      // crossover the library has the shape.
      ("syrk_routes_on_float32", true,
       "type T = Idx<4>\n"
       + "let CF: Array<Float32 like Idx<3>, T> = [[1.0, 2.0, 3.0, 4.0], [5.0, 6.0, 7.0, 8.0], [9.0, 10.0, 11.0, 12.0]]\n"
       + "let d6 = method_for(CF, CF) <@> lambda(x: Array<Float32 like T>, y: Array<Float32 like T>) where comm(x, y) -> prodsum(x, y) |> compute\n",
       [ shimInclude; "blade_linalg::blade_gram_same_s(" ],
       [ "blade_gram_same_d("; "ssyrk_tri"; "cblas_" ])
      // REYNOLDS reads PERMUTED coordinates, so the cell value is a SUM over
      // the orbit and not the contraction at all (`2 * prodsum` here). The
      // shared `nestModeOk` gate refuses it for every nest route.
      ("syrk_declines_under_a_reynolds_wrapper", true,
       covMat
       + "let d5 = method_for(CA, CA) <@> reynolds(lambda(x: Array<Float64 like T>, y: Array<Float64 like T>) where comm(x, y) -> prodsum(x, y)) |> compute\n",
       [ "Reynolds:"; "blade_fold::chain<double, 4>::dot(" ],
       [ "blade_linalg::"; shimInclude; "cblas_" ])

      // ============ Phase 5c: the GATE-OFF side (the default build) ============
      // With BLAS unavailable, no route is emitted and the native math comes
      // from Blade's OWN pre-existing emission paths. These four cases are the
      // exact positives above with the gate flipped, so together each pair
      // isolates the gate as the only difference. The `blade_linalg` negatives
      // are the load-bearing half: since Phase 5c the header has NO native
      // fallbacks and `#error`s without the define, so emitting the include
      // here would produce a program that does not compile.
      //
      // gram(A, A): the packed upper-triangular write, row-shortened, one
      // accumulator per canonical cell. The row span is jammed R = 6 cells at
      // a time; at this fixture's m = 3 only the scalar remainder runs, but
      // both bodies are emitted.
      ("gate_off_gram_same_emits_packed_triangular_loops", false,
       realMat + "let G = gram(A, A)\n",
       // The triangular bound is baked from the fixture's literal Idx<3>.
       [ "for (size_t __gi"; "__gspan = 3 - __gi;"; "__gjr + 6 <= __gspan"
         "G[__gi][__gjr + 0] = __gacc0;"; "G[__gi][__gjr] = __gacc;" ],
       [ shimInclude; "blade_linalg::"; "cblas_" ])
      // gram(A, B): the dense scatter over all (i, j).
      // The `__gj` axis is UNROLL-AND-JAMMED (R = 4), so its induction variable
      // is hoisted and the loop is a bare `for (; ...)` -- the old
      // "for (size_t __gj" marker no longer appears even though the loop
      // plainly does. What this case asserts is "gate off emits the NATIVE
      // dense loops, not a shim call", so it now pins BOTH emitted bodies: the
      // jammed tile and the scalar remainder. That is strictly more than
      // before, since a jam that silently stopped firing would now fail here
      // rather than pass unnoticed.
      ("gate_off_gram_distinct_emits_dense_loops", false,
       realMat + realMatB + "let G = gram(A, B)\n",
       [ "for (size_t __gi"; "__gj + 4 <="
         "G[__gi][__gj + 0] = __gacc0;"; "G[__gi][__gj] = __gacc;" ],
       [ shimInclude; "blade_linalg::"; "cblas_" ])
      // matmul: the reordered i-t-j triple loop (unit-stride B, row-accumulator
      // in C). Per OUTPUT CELL the summands are still added in ascending t —
      // the same per-cell order Interp/ArrayOps.matmulArray uses, which is what
      // keeps `interp math` a byte-identity test of the code an ordinary build
      // actually runs (verified byte-identical under -ffp-contract=off).
      ("gate_off_matmul_emits_native_triple_loop", false,
       "import math as m\n" +
       "let A: Array<Float64 like Idx<2>, Idx<3>> = [[1.0, 2.0, 3.0], [4.0, 5.0, 6.0]]\n" +
       "let B: Array<Float64 like Idx<3>, Idx<2>> = [[7.0, 8.0], [9.0, 10.0], [11.0, 12.0]]\n" +
       "let C = m.matmul(A, B)\n",
       [ "for (size_t __mi"; "for (size_t __mj"; "for (size_t __mt"
         "const double __ma = A[__mi][__mt];"
         "__mcrow[__mj] += __ma * __mbrow[__mj];" ],
       [ shimInclude; "blade_linalg::"; "cblas_"; "__math_matmul"; "blade_pgemm"
         "blade_packed_gemm.hpp" ])
      // matmul above the packed kernel's crossover (packedGemmWorth;
      // here 18 x 16 x 114): one call into
      // cpp/blade_packed_gemm.hpp, its include, and no i-t-j loop. Same
      // per-cell ascending-t arithmetic -- see the header.
      ("gate_off_matmul_large_emits_packed_kernel", false,
       "import math as m\nimport rand as r\n" +
       "let ua = r.uniform(3, [18, 16])\nlet ub = r.uniform(4, [16, 114])\n" +
       "let A: Array<Float64 like Idx<18>, Idx<16>> = method_for(range<Idx<18>, Idx<16>>) <@> lambda(i, t) -> ua(i, t) |> compute\n" +
       "let B: Array<Float64 like Idx<16>, Idx<114>> = method_for(range<Idx<16>, Idx<114>>) <@> lambda(t, j) -> ub(t, j) |> compute\n" +
       "let C = m.matmul(A, B)\n",
       [ "blade_pgemm::dgemm_nn<18, 16, 114>((A).data, (B).data, C.data,"
         "#include \"blade_packed_gemm.hpp\"" ],
       [ shimInclude; "blade_linalg::"; "cblas_"; "__mcrow" ])
      // dot: the fused fold -- ONE fold expression over restrict aliases of x
      // and y (blade_fold_lanes.hpp); no loop is emitted at this site. Five
      // cells take the inline chain (G678), a long fold the K-lane routine.
      ("gate_off_dot_emits_the_fold_nest", false,
       vecX + vecY + deferredProd + "let s = reduce(P, (+))\n",
       [ "const double* BLADE_RESTRICT __rsrc0 = x.data;"; "blade_fold::chain<double, 5>::dot(__rsrc0, __rsrc1)" ],
       [ shimInclude; "blade_linalg::" ])
      // gemv: the per-row prodsum, emitted as the row-fold jam (all 3 rows in
      // one tile, one accumulator each) plus its scalar remainder.
      ("gate_off_gemv_emits_the_per_row_nest", false,
       matA + vecXv
       + "let yv = method_for(A) <@> lambda(row: Array<Float64 like N>) -> prodsum(row, xv) |> compute\n",
       [ "row-fold jam: prodsum"; "yv[__i0 + 0] = __ja0;"; "yv[__i0] = __ja0;" ],
       [ shimInclude; "blade_linalg::" ])
      // syrk: the comm-licensed triangular nest, row peels and prodsum IIFE
      // and all — the emission an ordinary (BLAS-free) build gets, which is
      // also the one `interp math` proves byte-identical to the interpreter.
      // The scale stays where the kernel put it: INSIDE the cell expression,
      // not in a second pass.
      ("gate_off_syrk_emits_the_triangular_comm_nest", false,
       covMat
       + "let c2 = method_for(CA, CA) <@> " + covKernel "comm(x, y)" "prodsum(x, y) / 4.0",
       [ "CA____i0"; "for (size_t __i1 = 0; __i1 < 3 - __i0"; "blade_fold::chain<double, 4>::dot("; "/ 4.0)" ],
       [ shimInclude; "blade_linalg::"; "__sy_i" ])
      // ...and with the gate off the `omp` request keeps its pragma, because
      // there is no route to hand the parallelism to. The gate is the ONLY
      // difference between this and `syrk_still_routes_when_the_comm_kernel_
      // requests_omp` above, which is what makes the pair isolate it.
      ("gate_off_syrk_omp_nest_keeps_its_pragma", false,
       covMat
       + "let o2 = method_for(CA, CA) <@> " + covKernel "comm(x, y), omp" "prodsum(x, y)",
       [ "#pragma omp parallel for schedule(dynamic)"; "CA____i0" ],
       [ shimInclude; "blade_linalg::" ])
      // ...and ABOVE the syrk-tile crossover (packedTriWorth; here 20 x 16)
      // the gate-off arm is the packed-triangle tile: ONE call into
      // blade_packed_gemm.hpp's dsyrk_tri (6 x 8 register tile over the packed
      // pool, per cell the serial prodsum), its include, the kernel's scalar
      // passed to the call and applied by the last K block's store (the BLAS
      // route keeps its post-pass; the tile has none), the default row group
      // of 4, and no per-cell nest.
      // `false` = no omp licence on the kernel: the call stays on one thread.
      // ============ gram(A, A) NODE, BLAS off, above the syrk-tile crossover ============
      // The node's triangular gram jam gives way to the SAME packed-triangle
      // tile the comm nest uses (one rule, packedTriWorth; one knob). Rows are
      // owned exclusively and no sum is split, so the team argument is the
      // emission knob alone (`true` here: BLADE_OMP_THREADS is pinned unset).
      ("gate_off_gram_same_above_crossover_emits_the_packed_tile", false,
       bigCov + "let G = gram(CB, CB)\n",
       [ "blade_pgemm::dsyrk_tri((size_t)(20), (size_t)(16), CB.data, G.data, 0, true, (size_t)336, 0, 0.0, (size_t)4, 1);"
         "gram(A, A): packed-triangle syrk tile"
         "#include \"blade_packed_gemm.hpp\"" ],
       [ shimInclude; "blade_linalg::"; "cblas_"; "__gacc" ])
      // Units erase at codegen: a `Float64<meter>` operand takes the same tile.
      ("gate_off_gram_same_with_units_takes_the_tile", false,
       "Unit meter\ntype BV = Idx<20>\ntype BT = Idx<16>\n"
       + "let m1: Float64<meter> = 1.0\n"
       + "let CU = method_for(range<BV>, range<BT>) <@> lambda(i, s) -> Float64(i * 8 + s) * m1 |> compute\n"
       + "let GU = gram(CU, CU)\n",
       [ "blade_pgemm::dsyrk_tri((size_t)(20), (size_t)(16), CU.data, GU.data, 0, true, (size_t)336, 0, 0.0, (size_t)4, 1);" ],
       [ shimInclude; "blade_linalg::"; "__gacc" ])
      // gram(A, B) over two arrays is the DENSE m x p product: never the syrk
      // tile. Below the packed-gram crossover its own dense jam, above it the
      // tile matmul runs (dgemm_nt; sgemm_nt for Float32).
      ("gate_off_gram_distinct_never_takes_the_syrk_tile", false,
       "type BV = Idx<20>\ntype BT = Idx<2>\n"
       + "let CB: Array<Float64 like BV, BT> = method_for(range<BV>, range<BT>) <@> lambda(i, s) -> Float64(i * 8 + s) |> compute\n"
       + "let CD: Array<Float64 like BV, BT> = method_for(range<BV>, range<BT>) <@> lambda(i, s) -> Float64(i + s) |> compute\n"
       + "let H = gram(CB, CD)\n",
       [ "__gacc" ],
       [ "dsyrk_tri"; "dgemm_nt"; "blade_packed_gemm.hpp"; shimInclude; "blade_linalg::" ])
      ("gate_off_gram_distinct_above_crossover_takes_the_packed_tile", false,
       gramPairSrc "Float64",
       [ "blade_pgemm::dgemm_nt<20, 31, 24>(GA.data, GB.data, H.data, true);"
         "#include \"blade_packed_gemm.hpp\"" ],
       [ "__gacc"; "dsyrk_tri"; shimInclude; "blade_linalg::" ])
      ("gate_off_gram_distinct_float32_takes_the_packed_tile", false,
       gramPairSrc "Float32",
       [ "blade_pgemm::sgemm_nt<20, 31, 24>(GA.data, GB.data, H.data, true);"
         "#include \"blade_packed_gemm.hpp\"" ],
       [ "__gacc"; "dgemm_nt"; shimInclude ])
      ("gate_off_gram_same_float32_takes_the_packed_tile", false,
       bigCovF32 + "let GF = gram(CF, CF)\n",
       [ "blade_pgemm::ssyrk_tri((size_t)(20), (size_t)(31), CF.data, GF.data, 0, true, (size_t)336, 0, 0.0, (size_t)4, 1);" ],
       [ "__gacc"; "dsyrk_tri"; shimInclude ])
      ("gate_off_syrk_float32_takes_the_packed_tile", false,
       bigCovF32
       + "let t5 = method_for(CF, CF) <@> lambda(x: Array<Float32 like FT>, y: Array<Float32 like FT>) where comm(x, y) -> prodsum(x, y) / 8.0 |> compute\n",
       [ "blade_pgemm::ssyrk_tri((size_t)(20), (size_t)(31), CF.data, t5.data, 0, false, (size_t)336, 1, (float)("; "packed-triangle syrk tile" ],
       [ "CF____i0"; "dsyrk_tri"; shimInclude ])
      // A Float32 lane fold over long rows runs as fast as the tile and packs
      // nothing: 20 rows of 201 samples keep it, and the gram node's jam does not.
      ("gate_off_syrk_float32_long_rows_keep_the_lane_fold", false,
       "type LV = Idx<20>\ntype LT = Idx<201>\n"
       + "let CL: Array<Float32 like LV, LT> = method_for(range<LV>, range<LT>) <@> lambda(i, s) -> Float32(i + s) |> compute\n"
       + "let t6 = method_for(CL, CL) <@> lambda(x: Array<Float32 like LT>, y: Array<Float32 like LT>) where comm(x, y) -> prodsum(x, y) |> compute\n"
       + "let GL = gram(CL, CL)\n",
       [ "blade_fold::dot<float, 8>("; "CL.data, GL.data, 0, true," ],
       [ "CL.data, t6.data"; "__gacc"; shimInclude ])
      ("gate_off_gram_same_below_crossover_keeps_the_jam", false,
       realMat + "let G = gram(A, A)\n",
       [ "__gacc" ],
       [ "dsyrk_tri"; shimInclude ])
      ("gate_off_syrk_above_crossover_emits_the_packed_tile", false,
       bigCov
       + "let t2 = method_for(CB, CB) <@> " + bigCovKernel "comm(x, y)" "prodsum(x, y) / 8.0",
       // The kernel's `/ 8.0` rides the call (mode 1, the divisor) and is
       // applied by the tile of the last K block as it stores: no post-pass
       // over the triangle (`__sy_i` is the BLAS arm's scaling loop).
       [ "blade_pgemm::dsyrk_tri((size_t)(20), (size_t)(16), CB.data, t2.data, 0, false, (size_t)336, 1, (double)(8.0), (size_t)4, 1);"
         "packed-triangle syrk tile (blade_packed_gemm.hpp dsyrk_tri, KC=16)"
         "#include \"blade_packed_gemm.hpp\"" ],
       [ shimInclude; "blade_linalg::"; "cblas_"; "CB____i0"; "__i1 < 20 - __i0"; "__sy_i" ])
      // The omp licence on the kernel threads the tile (cells split across the
      // team, sums never) -- `true`, and no per-cell pragma'd nest.
      ("gate_off_syrk_tile_takes_the_omp_licence", false,
       bigCov
       + "let t3 = method_for(CB, CB) <@> " + bigCovKernel "comm(x, y), omp" "prodsum(x, y)",
       [ "blade_pgemm::dsyrk_tri((size_t)(20), (size_t)(16), CB.data, t3.data, 0, true, (size_t)336, 0, (double)(0.0), (size_t)4, 1);" ],
       [ shimInclude; "blade_linalg::"; "CB____i0" ])

      // ============ BLAS ON: the tile PREEMPTS host ?syrk where eligible ============
      // (`syrkTileEligibleShape`, bench gap G28.) Above the crossover the
      // gate-on emission is the gate-off emission, byte for byte at the call:
      // no shim include, no dsyrk staging. The library keeps the rest.
      ("blas_on_syrk_above_crossover_prefers_the_tile", true,
       bigCov
       + "let t2 = method_for(CB, CB) <@> " + bigCovKernel "comm(x, y)" "prodsum(x, y) / 8.0",
       [ "blade_pgemm::dsyrk_tri((size_t)(20), (size_t)(16), CB.data, t2.data, 0, false, (size_t)336, 1, (double)(8.0), (size_t)4, 1);" ],
       [ shimInclude; "blade_linalg::"; "cblas_"; "CB____i0"; "__sy_i" ])
      ("blas_on_syrk_tile_takes_the_omp_licence", true,
       bigCov
       + "let t3 = method_for(CB, CB) <@> " + bigCovKernel "comm(x, y), omp" "prodsum(x, y)",
       [ "blade_pgemm::dsyrk_tri((size_t)(20), (size_t)(16), CB.data, t3.data, 0, true, (size_t)336, 0, (double)(0.0), (size_t)4, 1);" ],
       [ shimInclude; "blade_linalg::"; "CB____i0" ])
      ("blas_on_gram_same_above_crossover_prefers_the_tile", true,
       bigCov + "let G = gram(CB, CB)\n",
       [ "blade_pgemm::dsyrk_tri((size_t)(20), (size_t)(16), CB.data, G.data, 0, true, (size_t)336, 0, 0.0, (size_t)4, 1);"
         "gram(A, A): packed-triangle syrk tile" ],
       [ shimInclude; "blade_linalg::"; "cblas_"; "__gacc" ])
      // The library keeps what the tile does not cover: the distinct gram.
      ("blas_on_gram_distinct_keeps_the_library", true,
       bigCov
       + "let CD: Array<Float64 like BV, BT> = method_for(range<BV>, range<BT>) <@> lambda(i, s) -> Float64(i + s) |> compute\n"
       + "let H = gram(CB, CD)\n",
       [ shimInclude; "blade_linalg::blade_gram_distinct_d(" ],
       [ "dsyrk_tri" ])
      ("blas_on_gram_same_float32_prefers_the_tile", true,
       bigCovF32 + "let GF = gram(CF, CF)\n",
       [ "blade_pgemm::ssyrk_tri(" ],
       [ shimInclude; "blade_linalg::" ])

      // ============ UNITS ARE NOT A PRECISION ============
      // A unit annotation must not cost the route. `Float64<meter>` STORES as a
      // bare `double` -- the wrapper erases entirely at codegen, so the emitted
      // pool is `Array<double, 2>` with or without it -- and the output's units
      // are computed by the type system from the operand units, never read back
      // off the precision letter. So the dispatch is the unit-free one, letter
      // and all.
      //
      // `precisionOf` used to match bare `IRTScalar` only, which silently
      // declined EVERY route for EVERY unit-annotated array: dimensioned
      // physics code got scalar loops while its dimensionless twin got `dsyrk`,
      // with no diagnostic and no value difference to notice it by. These are
      // the positives that would have failed; `unit_gram_emits_the_unit_free_
      // text` below is the same claim stated as byte equality.
      ("gram_same_routes_through_a_unit_annotation", true,
       unitMat + "let G = gram(A, A)\n",
       [ shimInclude; "blade_linalg::blade_gram_same_d("; "linalg dispatch: gram(A, A)"
         "A.data, (A.extents[0] * A.extents[1])" ],
       [ "cblas_"; "__gacc" ])
      // DISAGREEING units on the two operands still route. `agreedPrecision`
      // asks for one PRECISION, not one type: meter and second are both `d`,
      // and `gram` multiplies the stored doubles either way. What the units
      // change is the RESULT type (meter * second), which the type system
      // derives on its own.
      ("gram_distinct_routes_with_disagreeing_units", true,
       unitMat + unitMatB + "let G = gram(A, B)\n",
       [ shimInclude; "blade_linalg::blade_gram_distinct_d("; "linalg dispatch: gram(A, B)"
         "G.data, (3 * 4)" ],
       [ "cblas_"; "blade_gram_same_"; "__gacc" ]) ]

let runLinAlgEmissionTests () : BlockResult =
    printHeader "LinAlg Dispatch Emission"
    // Several cases here pin `#pragma omp parallel for` -- the "the nest keeps
    // its pragma rather than being dispatched" half of the precedence rule.
    // `BLADE_OMP_THREADS=1|0|off` (CodeGen.ompThreadEmissionEnabled) is a BUILD
    // knob meant to be set globally on a serial deployment box, and it would
    // delete exactly those pragmas -- turning a precedence assertion into a
    // spurious red. Pinned unset for the block; same use-guard as `pinBlas`.
    use _ompThreads = pinEnv "BLADE_OMP_THREADS" null
    // The syrk-tile cases pin the DEFAULT (tile on); the knob case below sets
    // it off in its own scope.
    use _syrkTile = pinEnv "BLADE_SYRK_TILE" null
    // The case table pins today's default side explicitly (the suite pins it
    // too); the BLADE_BLAS_PREFER cases below set it per case.
    use _blasPrefer = pinEnv "BLADE_BLAS_PREFER" "native"
    use _blasFlavor = pinEnv "BLADE_BLAS_FLAVOR" null
    let mutable passed = 0
    let mutable failed = 0
    let mutable failedNames = []
    let fail name detail =
        failed <- failed + 1
        failedNames <- failedNames @ [name]
        resultLine Fail name detail
    for (name, blasOn, src, mustContain, mustNotContain) in emissionCases do
        match cppOf blasOn name src with
        | Error e -> fail name e
        | Ok cpp ->
            let missing = mustContain |> List.filter (fun s -> not (hasOmpPin cpp s))
            let present = mustNotContain |> List.filter (hasOmpPin cpp)
            if not missing.IsEmpty then
                fail name ($"""generated C++ lacks: {(String.concat " | " missing)}""")
            elif not present.IsEmpty then
                fail name ($"""generated C++ unexpectedly contains: {(String.concat " | " present)}""")
            else
                passed <- passed + 1
                resultLine Pass name (if blasOn then "routing as expected (gate on)"
                                      else "native emission as expected (gate off)")

    // ---- BLADE_SYRK_TILE=0 keeps the plain per-cell nest (the A/B knob) ----
    let knobName = "syrk_tile_knob_off_keeps_the_per_cell_nest"
    let knobSrc =
        "type BV = Idx<20>\ntype BT = Idx<16>\n"
        + "let CB: Array<Float64 like BV, BT> = method_for(range<BV>, range<BT>) <@> lambda(i, s) -> Float64(i * 8 + s) * 0.125 |> compute\n"
        + "let t4 = method_for(CB, CB) <@> lambda(x: Array<Float64 like BT>, y: Array<Float64 like BT>) where comm(x, y) -> prodsum(x, y) |> compute\n"
    (let knobCpp =
        use _tile = pinEnv "BLADE_SYRK_TILE" "0"
        cppOf false knobName knobSrc
     match knobCpp with
     | Error e -> fail knobName e
     | Ok cpp ->
        if cpp.Contains "dsyrk_tri" then fail knobName "BLADE_SYRK_TILE=0 still emitted the tile"
        elif not (cpp.Contains "CB____i0" && cpp.Contains "__i1 < 20 - __i0") then
            fail knobName "BLADE_SYRK_TILE=0 did not emit the triangular per-cell nest"
        else
            passed <- passed + 1
            resultLine Pass knobName "the per-cell nest, no tile call")
    // BLADE_GEMM_TILE=0: matmul keeps its loop and gram(A, B) its dense jam.
    let gemmKnobName = "gemm_tile_knob_off_keeps_the_loop_and_the_jam"
    let gemmKnobSrc =
        "import math as m\ntype GM = Idx<24>\ntype GT = Idx<64>\n"
        + "let GA: Array<Float64 like GM, GT> = method_for(range<GM>, range<GT>) <@> lambda(i, s) -> Float64(i * 7 + s) |> compute\n"
        + "let GB: Array<Float64 like GM, GT> = method_for(range<GM>, range<GT>) <@> lambda(i, s) -> Float64(i + s * 3) |> compute\n"
        + "let GC: Array<Float64 like GT, GM> = method_for(range<GT>, range<GM>) <@> lambda(s, i) -> Float64(i + s * 3) |> compute\n"
        + "let H = gram(GA, GB)\nlet P = m.matmul(GA, GC)\n"
    for knob in ([ null; "0" ]: (string | null) list) do
        use _tile = pinEnv "BLADE_GEMM_TILE" knob
        let calls (cpp: string) = cpp.Contains "blade_pgemm::dgemm_nt<", cpp.Contains "blade_pgemm::dgemm_nn<"
        let label = if isNull knob then gemmKnobName + "_control" else gemmKnobName
        match cppOf false label gemmKnobSrc with
        | Error e -> fail label e
        | Ok cpp ->
            let want = if isNull knob then (true, true) else (false, false)
            if calls cpp <> want then fail label ($"tile calls (gram, matmul) = {calls cpp}, wanted {want}")
            else
                passed <- passed + 1
                resultLine Pass label ($"tile calls (gram, matmul) = {calls cpp}")
    // ...and the gram(A, A) node keeps its triangular gram jam under the knob.
    let gramKnobName = "syrk_tile_knob_off_keeps_the_gram_jam"
    let gramKnobSrc =
        "type BV = Idx<20>\ntype BT = Idx<16>\n"
        + "let CB: Array<Float64 like BV, BT> = method_for(range<BV>, range<BT>) <@> lambda(i, s) -> Float64(i * 8 + s) * 0.125 |> compute\n"
        + "let G = gram(CB, CB)\n"
    (let gramKnobCpp =
        use _tile = pinEnv "BLADE_SYRK_TILE" "0"
        cppOf false gramKnobName gramKnobSrc
     match gramKnobCpp with
     | Error e -> fail gramKnobName e
     | Ok cpp ->
        if cpp.Contains "dsyrk_tri" then fail gramKnobName "BLADE_SYRK_TILE=0 still emitted the tile"
        elif not (cpp.Contains "__gacc0") then fail gramKnobName "BLADE_SYRK_TILE=0 did not emit the triangular gram jam"
        else
            passed <- passed + 1
            resultLine Pass gramKnobName "the triangular gram jam, no tile call")
    // ...and with the BLAS gate ON the knob hands the eligible shapes back to
    // the library: both the comm nest and the gram(A, A) node route to ?syrk.
    let blasKnobName = "syrk_tile_knob_off_with_blas_on_routes_to_the_library"
    (let blasKnobCpp =
        use _tile = pinEnv "BLADE_SYRK_TILE" "0"
        cppOf true blasKnobName (knobSrc + "let G = gram(CB, CB)\n")
     match blasKnobCpp with
     | Error e -> fail blasKnobName e
     | Ok cpp ->
        let calls = System.Text.RegularExpressions.Regex.Matches(cpp, @"blade_linalg::blade_gram_same_d\(").Count
        if cpp.Contains "dsyrk_tri" then fail blasKnobName "BLADE_SYRK_TILE=0 with BLAS on still emitted the tile"
        elif calls <> 2 then fail blasKnobName ($"expected 2 blade_gram_same_d calls (comm nest + gram node), got {calls}")
        else
            passed <- passed + 1
            resultLine Pass blasKnobName "both shapes route to ?syrk, no tile call")

    // ---- BLADE_BLAS_PREFER: who serves a shape BOTH the tile and ?syrk can ----
    //
    // `knobSrc` + a gram node: two eligible shapes (20 x 16, above the tile's
    // crossover), so every case counts TWO calls of one kind and none of the
    // other. Counted, not spelled: the tile's argument list is the tri-tiles
    // ABI's business (6016b4f7), and these cases are about the route.
    // The toolchain file is pointed at a path that does not exist (and the
    // flavor cleared) unless a case says otherwise, so "default" really is
    // the default whatever the machine's blade.toolchain.json holds.
    let prefSrc = knobSrc + "let G = gram(CB, CB)\n"
    let missingToolchain = System.IO.Path.Combine(System.IO.Path.GetTempPath(), $"blade-no-toolchain-{System.Guid.NewGuid():N}.json")
    let countOf (cpp: string) (pat: string) = System.Text.RegularExpressions.Regex.Matches(cpp, pat).Count
    let tiles (cpp: string) = countOf cpp @"blade_pgemm::dsyrk_tri\("
    let shims (cpp: string) = countOf cpp @"blade_linalg::blade_gram_same_d\("
    // Emit `prefSrc` under a preference setting (None = unset), a flavor, a
    // toolchain file and the BLAS gate; also return the decisions recorded.
    let emitPref (name: string) (pref: string option) (flavor: string option) (toolchainFile: string) (blasOn: bool) =
        use _pref = pinEnv "BLADE_BLAS_PREFER" (Option.toObj pref)
        use _flavor = pinEnv "BLADE_BLAS_FLAVOR" (Option.toObj flavor)
        use _file = pinEnv "BLADE_TOOLCHAIN_FILE" toolchainFile
        Blade.Toolchain.refresh ()
        Blade.Effects.Decisions.start ()
        let r = cppOf blasOn name prefSrc
        let ds = Blade.Effects.Decisions.drain ()
        Blade.Toolchain.refresh ()
        (r, ds)
    let expectRoute (name: string) (pref: string option) (flavor: string option) (toolchainFile: string) (blasOn: bool) (wantTiles: int) (wantShims: int) =
        match emitPref name pref flavor toolchainFile blasOn with
        | Error e, _ -> fail name e
        | Ok cpp, _ ->
            let t, s = tiles cpp, shims cpp
            if t = wantTiles && s = wantShims then
                passed <- passed + 1
                resultLine Pass name ($"{t} tile call(s), {s} ?syrk call(s)")
            else
                fail name ($"expected {wantTiles} tile / {wantShims} ?syrk calls, got {t} / {s}")
    // Every value, gate ON: native, auto (OpenBLAS / unidentified) and a
    // stray spelling take the tile; library keeps ?syrk.
    expectRoute "blas_prefer_native_blas_on_takes_the_tile" (Some "native") None missingToolchain true 2 0
    expectRoute "blas_prefer_auto_blas_on_takes_the_tile" (Some "auto") None missingToolchain true 2 0
    expectRoute "blas_prefer_unset_blas_on_takes_the_tile" None None missingToolchain true 2 0
    expectRoute "blas_prefer_stray_value_reads_as_auto" (Some "fastest") None missingToolchain true 2 0
    expectRoute "blas_prefer_library_blas_on_keeps_syrk" (Some "library") None missingToolchain true 0 2
    expectRoute "blas_prefer_blas_spelling_keeps_syrk" (Some "BLAS") None missingToolchain true 0 2
    // auto with the library IDENTIFIED as MKL prefers the library.
    expectRoute "blas_prefer_auto_with_mkl_flavor_keeps_syrk" (Some "auto") (Some "mkl") missingToolchain true 0 2
    // ...and an explicit `native` wins over that identity.
    expectRoute "blas_prefer_native_beats_mkl_identity" (Some "native") (Some "mkl") missingToolchain true 2 0
    // Every value, gate OFF: the preference is moot -- the tile is the only arm.
    for v in [ "native"; "auto"; "library" ] do
        expectRoute $"blas_prefer_{v}_blas_off_takes_the_tile" (Some v) None missingToolchain false 2 0
    // BLADE_SYRK_TILE=0 is a separate switch: under `native` it still hands
    // the eligible shapes to the library with the gate on.
    let tileOffCase () =
        use _tile = pinEnv "BLADE_SYRK_TILE" "0"
        expectRoute "blas_prefer_native_with_tile_off_keeps_syrk" (Some "native") None missingToolchain true 0 2
    tileOffCase ()

    // The plan names the preference and its SOURCE, one case per source.
    let planCase (name: string) (pref: string option) (toolchainFile: string) (wantRoute: string) (wantNeedle: string) (wantTileDecline: bool) =
        match emitPref name pref None toolchainFile true with
        | Error e, _ -> fail name e
        | Ok _, ds ->
            let lines = ds |> List.map Blade.Effects.Decisions.render
            let routeLines = lines |> List.filter (fun l -> l.Contains "blas-routing" && l.Contains wantNeedle)
            let tileDecline = lines |> List.exists (fun l -> l.Contains "microkernel" && l.Contains "packed syrk tile skipped for the library")
            if routeLines.Length = 2 && routeLines |> List.forall (fun l -> l.Contains wantRoute) && tileDecline = wantTileDecline then
                passed <- passed + 1
                resultLine Pass name ($"both syrk route lines name `{wantNeedle}`")
            else
                let shown = lines |> List.filter (fun l -> l.Contains "blas-routing" || l.Contains "microkernel") |> String.concat " | "
                fail name ($"wanted 2 blas-routing lines with `{wantRoute}` and `{wantNeedle}` (tile decline: {wantTileDecline}); saw: {shown}")
    planCase "blas_prefer_plan_names_the_default" None missingToolchain
        "declined" "BLADE_BLAS_PREFER=auto (default) -> native: the library is not identified as MKL" false
    planCase "blas_prefer_plan_names_the_env" (Some "library") missingToolchain
        "applied" "BLADE_BLAS_PREFER=library (env BLADE_BLAS_PREFER) -> library" true
    // The TOOLCHAIN FILE path: no env var, the key spelled the same in
    // blade.toolchain.json -- the per-machine setting `blade setup` persists.
    let toolchainFile = System.IO.Path.Combine(System.IO.Path.GetTempPath(), $"blade-prefer-{System.Guid.NewGuid():N}.json")
    try
        System.IO.File.WriteAllText(toolchainFile, "{ \"BLADE_BLAS_PREFER\": \"library\" }")
        planCase "blas_prefer_plan_names_the_toolchain_file" None toolchainFile
            "applied" "BLADE_BLAS_PREFER=library (blade.toolchain.json) -> library" true
        expectRoute "blas_prefer_toolchain_file_keeps_syrk" None None toolchainFile true 0 2
        // The env var outranks the file.
        expectRoute "blas_prefer_env_outranks_toolchain_file" (Some "native") None toolchainFile true 2 0
    finally
        try System.IO.File.Delete toolchainFile with _ -> ()
        Blade.Toolchain.refresh ()

    // ---- a unit annotation changes NO emitted byte ----
    //
    // The strongest form of the units claim, and the one that needs no pinned
    // substrings: compile `gram(A, A)` with and without `Unit meter` on the
    // element type and the two C++ programs must be IDENTICAL. That is the
    // whole soundness argument for stripping units in `precisionOf` stated as
    // a test -- units erase at codegen, so there is nothing left for the
    // precision letter to be wrong about -- and it is what a substring pin
    // cannot say: an equality catches a divergence ANYWHERE in the program,
    // including places no one thought to assert.
    //
    // Both sides are emitted under the same program NAME, since that string is
    // stamped into the timing line and is the one difference that is expected.
    let unitAbName = "unit_gram_emits_the_unit_free_text"
    let plainSrc =
        "let A: Array<Float64 like Idx<3>, Idx<2>> = [[1.0, 2.0], [3.0, 4.0], [5.0, 6.0]]\n"
        + "let G = gram(A, A)\n"
    let unitSrc =
        "Unit meter\n"
        + "let A: Array<Float64<meter> like Idx<3>, Idx<2>> = [[1.0, 2.0], [3.0, 4.0], [5.0, 6.0]]\n"
        + "let G = gram(A, A)\n"
    match cppOf true unitAbName plainSrc, cppOf true unitAbName unitSrc with
    | Error e, _ | _, Error e -> fail unitAbName e
    | Ok plainCpp, Ok unitCpp ->
        if plainCpp <> unitCpp then
            // Report the first differing line rather than two whole programs.
            let firstDiff =
                Seq.zip (plainCpp.Split '\n') (unitCpp.Split '\n')
                |> Seq.tryFind (fun (p, u) -> p <> u)
                |> Option.map (fun (p, u) -> $"plain: {p.Trim()} || unit: {u.Trim()}")
                |> Option.defaultValue "(programs differ only in length)"
            fail unitAbName $"unit-annotated emission diverged -- {firstDiff}"
        elif not (unitCpp.Contains "blade_linalg::blade_gram_same_d(") then
            // Guard against the pair agreeing because NEITHER routes, which
            // would make the equality vacuous.
            fail unitAbName "both sides declined the route -- equality is vacuous"
        else
            passed <- passed + 1
            resultLine Pass unitAbName "byte-identical to the unit-free twin, both routed"

    // ---- matmul: a complex / int operand, or two widths, is REJECTED, not silently routed ----
    //
    // matmul is the one route whose gate sits at TYPECHECK rather than at
    // classification: `TypeCheck.inferMatmul` (`linalgElemRule`) requires one
    // real width, Float32 or Float64 (the product computes at its operands'
    // width: `blade_matmul_s` / `_d`), so a complex/int operand or a mixed pair
    // never reaches codegen at all. Both layers are load-bearing
    // and neither is tested by the emission cases above, which only ever see
    // programs that typecheck — hence this block.
    //
    // WHY THIS IS THE RIGHT BEHAVIOUR, not a narrowing. The synthesized
    // `matmulDecl` this intrinsic replaced declared `Array<Float64 …>` params
    // (git show ffcecbc:src/math/compiler/MathDecls.fs:121), but Blade's
    // direct-application seam does not unify param types with argument types,
    // so a non-f64 call TYPECHECKED and then failed in g++ with a C++ template
    // error. Measured on the still-synthesized siblings that use the identical
    // machinery: `m.svd` / `m.unfold` with f32, complex128 or int64 operands
    // all report OK from `blade check` and then die at compile with
    // "could not convert 'A' from 'Array<long long int,[...]>' to
    // 'Array<double,[...]>'". So the set of BUILDABLE programs is unchanged;
    // only the diagnostic moved, from an unintelligible C++ error to a named
    // rule at the seam that owns it.
    let matmulHeader =
        "import math as m\n"
    let elemGateMsg = "matmul: both arguments must have Float32 or Float64 elements"
    let rejectionCases : (string * string * string) list =
        // Two Float32 operands are a Float32 product (an op works at its operands' width); two WIDTHS are refused.
        [ ("matmul_rejects_mixed_width_operands",
           matmulHeader
           + "let A: Array<Float32 like Idx<2>, Idx<3>> = [[1.0, 2.0, 3.0], [4.0, 5.0, 6.0]]\n"
           + "let B: Array<Float64 like Idx<3>, Idx<2>> = [[7.0, 8.0], [9.0, 10.0], [11.0, 12.0]]\n"
           + "let C = m.matmul(A, B)\n",
           "implicit numeric conversion: matmul")
          ("matmul_rejects_complex128_operands",
           matmulHeader
           + "let A: Array<Complex128 like Idx<2>, Idx<2>> = [[complex(1.0, 0.0), complex(2.0, 0.0)], [complex(3.0, 0.0), complex(4.0, 0.0)]]\n"
           + "let C = m.matmul(A, A)\n",
           elemGateMsg)
          ("matmul_rejects_int64_operands",
           matmulHeader
           + "let A: Array<Int64 like Idx<2>, Idx<2>> = [[1, 2], [3, 4]]\n"
           + "let C = m.matmul(A, A)\n",
           elemGateMsg)
          // gram's element-type rule, stated where matmul's lives. The old
          // rule chose a RESULT width ("the complex operand, else the left
          // one") and converted neither operand, so a mixed pair typechecked
          // and then died in g++. Refusing sends the user to the explicit
          // cast, which is the one pathway that names the conversion.
          ("gram_rejects_mixed_precision_operands",
           "let A: Array<Float64 like Idx<3>, Idx<2>> = [[1.0, 2.0], [3.0, 4.0], [5.0, 6.0]]\n"
           + "let B: Array<Float32 like Idx<4>, Idx<2>> = [[1.0, 2.0], [3.0, 4.0], [5.0, 6.0], [7.0, 8.0]]\n"
           + "let G = gram(A, B)\n",
           "must share one element type") ]
    for (name, src, expectedFragment) in rejectionCases do
        // Gate ON, so a decline can only be about the ELEMENT TYPE.
        match cppOf true name src with
        | Ok cpp ->
            fail name (sprintf "expected rejection %A, but the program compiled (names blade_linalg: %b)"
                           expectedFragment (cpp.Contains "blade_linalg::"))
        | Error e when e.Contains expectedFragment ->
            passed <- passed + 1
            resultLine Pass name "rejected at typecheck (gate on)"
        | Error e -> fail name ($"rejected, but not for the pinned reason: {e}")

    // ---- the availability gate itself ----
    // Pinned because it is now shared with Build.fs's flag injection: a change
    // in these semantics silently changes which g++ line a program gets. The
    // unset case reads OPENBLAS_DIR, so it is exercised with that pinned too.
    let gateCases =
        [ "gate_forced_on",   Some "1",   None,                  true
          "gate_forced_on_word", Some "on", None,                true
          "gate_forced_off",  Some "0",   Some "C:\\opt\\blas",  false
          "gate_forced_off_word", Some "off", Some "C:\\opt\\blas", false
          "gate_unset_follows_openblas_dir", None, Some "C:\\opt\\blas", true
          "gate_unset_without_openblas_dir", None, None,         false ]
    for (name, blasVar, openblasVar, expected) in gateCases do
        let priorB = System.Environment.GetEnvironmentVariable("BLADE_BLAS")
        let priorO = System.Environment.GetEnvironmentVariable("OPENBLAS_DIR")
        try
            System.Environment.SetEnvironmentVariable("BLADE_BLAS", Option.toObj blasVar)
            System.Environment.SetEnvironmentVariable("OPENBLAS_DIR", Option.toObj openblasVar)
            let actual = LinAlgPatterns.blasAvailable ()
            if actual = expected then
                passed <- passed + 1
                resultLine Pass name (sprintf "%b" actual)
            else fail name (sprintf "expected %b, got %b" expected actual)
        finally
            System.Environment.SetEnvironmentVariable("BLADE_BLAS", priorB)
            System.Environment.SetEnvironmentVariable("OPENBLAS_DIR", priorO)

    // ---- the policy table is the documented contract, so pin it ----
    // A row moving from Native to ViaShim (or vanishing) is a deliberate
    // decision that should require editing a test, not a silent drift.
    //
    // These need NO gate pin, and that is the point of keeping `routingOf`
    // free of the availability question (Phase 5c): the table states whether a
    // shape is WORTH a BLAS call, which is a property of the routine and must
    // read the same on a machine with OpenBLAS and one without. Availability
    // enters one level down, in `shimEntryPoint`.
    let policyCases =
        [ "host_gemm_via_shim", LinAlgPatterns.HostBlas, LinAlgPatterns.Gemm, LinAlgPatterns.ViaShim
          "host_syrk_via_shim", LinAlgPatterns.HostBlas, LinAlgPatterns.Syrk, LinAlgPatterns.ViaShim
          "host_dot_via_shim",  LinAlgPatterns.HostBlas, LinAlgPatterns.Dot,  LinAlgPatterns.ViaShim
          "host_gemv_via_shim", LinAlgPatterns.HostBlas, LinAlgPatterns.Gemv, LinAlgPatterns.ViaShim
          // The transposed sibling (gram_apply's first half): same L2 argument.
          "host_gemvt_via_shim", LinAlgPatterns.HostBlas, LinAlgPatterns.GemvT, LinAlgPatterns.ViaShim
          // Same paying-L1-reduction policy as dot, but NOT MATCHED (no
          // sqrt-shape case exists). The row is here so "routed via the shim
          // but never recognised" stays readable from the table rather than
          // being an undocumented gap.
          "host_nrm2_via_shim", LinAlgPatterns.HostBlas, LinAlgPatterns.Nrm2, LinAlgPatterns.ViaShim
          // The recorded "matched but routed native" decisions: L1-elementwise
          // is bandwidth-bound and the flat loop already vectorises it.
          "host_axpy_native",   LinAlgPatterns.HostBlas, LinAlgPatterns.Axpy, LinAlgPatterns.Native
          "host_scal_native",   LinAlgPatterns.HostBlas, LinAlgPatterns.Scal, LinAlgPatterns.Native
          // ---- CudaBlas (Round D) ----
          // The two L3 rows LANDED and are pinned ViaShim; the L1/L2 rows are
          // pinned Native. Both halves matter: these four pins existed
          // precisely so that landing (or losing) a device route is a
          // deliberate table edit rather than a silent flip, and the
          // Native/ViaShim split IS the policy — L3 amortises a PCIe round trip
          // (O(mnk) flops against O(mn + nk) bytes), L1/L2 cannot.
          "cuda_gemm_via_shim", LinAlgPatterns.CudaBlas, LinAlgPatterns.Gemm, LinAlgPatterns.ViaShim
          "cuda_syrk_via_shim", LinAlgPatterns.CudaBlas, LinAlgPatterns.Syrk, LinAlgPatterns.ViaShim
          "cuda_dot_native",    LinAlgPatterns.CudaBlas, LinAlgPatterns.Dot,  LinAlgPatterns.Native
          "cuda_gemv_native",   LinAlgPatterns.CudaBlas, LinAlgPatterns.Gemv, LinAlgPatterns.Native
          "cuda_gemvt_native",  LinAlgPatterns.CudaBlas, LinAlgPatterns.GemvT, LinAlgPatterns.Native
          "cuda_nrm2_native",   LinAlgPatterns.CudaBlas, LinAlgPatterns.Nrm2, LinAlgPatterns.Native
          "cuda_axpy_native",   LinAlgPatterns.CudaBlas, LinAlgPatterns.Axpy, LinAlgPatterns.Native
          "cuda_scal_native",   LinAlgPatterns.CudaBlas, LinAlgPatterns.Scal, LinAlgPatterns.Native ]
    for (name, backend, routine, expected) in policyCases do
        let actual = LinAlgPatterns.routingOf backend routine
        if actual = expected then
            passed <- passed + 1
            resultLine Pass name (sprintf "%A" actual)
        else fail name (sprintf "expected %A, got %A" expected actual)

    // ---- the OMP-vs-BLAS precedence table, pinned per LEVEL ----
    //
    // This used to be a hardcoded `ompRequested -> None` inside each matcher,
    // which read as a universal rule; it is not one. L1/L2 decline (the user's
    // explicit reorder licence outranks a dispatch heuristic, and the no-BLAS
    // fallback for dot/gemv is serial), L3 does NOT (OpenBLAS's `?syrk` is
    // itself multithreaded, register-blocked and packed, so the route honours
    // the licence better than the pragma does — and declining would have made
    // the L3 nest pattern fire on nothing, since covariance kernels carry
    // `omp`).
    //
    // Pinned for the same reason `routingOf` is: these are DECISIONS. Flipping
    // one silently changes which programs dispatch, with nothing in the values
    // to show for it.
    let precedenceCases =
        [ "omp_precedence_L1_omp_wins",  LinAlgPatterns.L1, LinAlgPatterns.OmpWins
          "omp_precedence_L2_omp_wins",  LinAlgPatterns.L2, LinAlgPatterns.OmpWins
          "omp_precedence_L3_blas_wins", LinAlgPatterns.L3, LinAlgPatterns.BlasWins ]
    for (name, lvl, expected) in precedenceCases do
        let actual = LinAlgPatterns.ompPrecedenceOf lvl
        let declines = LinAlgPatterns.ompRequestDeclines lvl
        if actual = expected && declines = (expected = LinAlgPatterns.OmpWins) then
            passed <- passed + 1
            resultLine Pass name (sprintf "%A (declines dispatch: %b)" actual declines)
        else fail name (sprintf "expected %A, got %A (declines %b)" expected actual declines)

    // ---- eigh: the (precision × SYMMETRY) route table (Round B) ----
    //
    // No surface form reaches these yet — `math.eigh` still elaborates to the
    // synthesized Jacobi source, and routing it is the next increment — so the
    // classifier is exercised DIRECTLY on operand types. That is the same
    // deliberate shape `blade_symv` has: a verified route waiting for a
    // surface. What it pins is the axis a precision-only widening gets wrong,
    // namely that SYMMETRY selects the routine family.
    let mkIx rank sym kind : IRIndexType =
        { Id = 0; Rank = rank; Extent = IRLit (IRLitInt 4L); Symmetry = sym
          Tag = None; Kind = SDimension; IxKind = kind; Dependencies = [] }
    let mkArr (elem: IRType) (ixs: IRIndexType list) : IRArrayType =
        { ElemType = elem; IndexTypes = ixs; IsVirtual = false; Identity = None }
    let packed sym elem = mkArr elem [ mkIx 2 sym IxKPlain ]
    let dense elem = mkArr elem [ mkIx 1 SymNone IxKPlain; mkIx 1 SymNone IxKPlain ]
    let eighCases =
        [ // PACKED, real symmetric -> ?spev, the zero-conversion route.
          "eigh_packed_sym_f64_is_dspev", packed SymSymmetric (IRTScalar ETFloat64),
            Some "blade_lapack::blade_eigh_packed_d"
          "eigh_packed_sym_f32_is_sspev", packed SymSymmetric (IRTScalar ETFloat32),
            Some "blade_lapack::blade_eigh_packed_s"
          // PACKED, Hermitian complex -> ?hpev.
          "eigh_packed_herm_c128_is_zhpev", packed SymHermitian (IRTScalar ETComplex128),
            Some "blade_lapack::blade_eigh_packed_z"
          "eigh_packed_herm_c64_is_chpev", packed SymHermitian (IRTScalar ETComplex64),
            Some "blade_lapack::blade_eigh_packed_c"
          // A REAL Hermitian matrix IS symmetric, so it takes the real packed
          // entry point. A theorem, not a convenience.
          "eigh_packed_herm_f64_is_dspev", packed SymHermitian (IRTScalar ETFloat64),
            Some "blade_lapack::blade_eigh_packed_d"
          // ***THE COMPLEX-SYMMETRIC TRAP.*** A complex array carrying
          // SymSymmetric is complex-SYMMETRIC (A = Aᵀ, no conjugation) — not
          // Hermitian, not normal, and LAPACK has NO eigensolver for it: there
          // is no zsyev and no zspev. Its spectrum is complex and its
          // eigenvectors are not orthogonal, so the right routine is the
          // general zgeev — a different operation with a different result type,
          // not a precision swap. It MUST decline to the native path.
          "eigh_complex_symmetric_DECLINES_c128", packed SymSymmetric (IRTScalar ETComplex128), None
          "eigh_complex_symmetric_DECLINES_c64", packed SymSymmetric (IRTScalar ETComplex64), None
          // Antisymmetric (skew) has no ?spev either: imaginary spectrum.
          "eigh_antisymmetric_declines", packed SymAntisymmetric (IRTScalar ETFloat64), None
          // DENSE (symmetry asserted by the caller, per the eigh surface's own
          // "symmetry is ASSUMED, not checked"): ?syev real, ?heev complex.
          "eigh_dense_f64_is_dsyev", dense (IRTScalar ETFloat64),
            Some "blade_lapack::blade_eigh_dense_d"
          "eigh_dense_f32_is_ssyev", dense (IRTScalar ETFloat32),
            Some "blade_lapack::blade_eigh_dense_s"
          "eigh_dense_c128_is_zheev", dense (IRTScalar ETComplex128),
            Some "blade_lapack::blade_eigh_dense_z"
          "eigh_dense_c64_is_cheev", dense (IRTScalar ETComplex64),
            Some "blade_lapack::blade_eigh_dense_c"
          // No BLAS/LAPACK routine family for integers, at any shape.
          "eigh_int_declines_packed", packed SymSymmetric (IRTScalar ETInt64), None
          "eigh_int_declines_dense", dense (IRTScalar ETInt64), None ]
    for (name, operand, expected) in eighCases do
        // Gate ON: a decline must be about the operand TYPE, not availability.
        use _gate = pinBlas true
        let actual =
            LinAlgPatterns.classifyEigh operand
            |> Option.bind (LinAlgPatterns.shimEntryPoint LinAlgPatterns.HostBlas)
        if actual = expected then
            passed <- passed + 1
            resultLine Pass name (match actual with Some e -> e | None -> "declined -> native")
        else fail name (sprintf "expected %A, got %A" expected actual)

    // The LAPACK gate is its OWN predicate and its own define, even though it
    // resolves through the same OpenBLAS install: a BLAS-only program must not
    // advertise a LAPACK dependency. With the gate off, every eigh route
    // declines — which is what keeps the synthesized Jacobi path the default
    // and the verification truth.
    for (name, operand) in
        [ "eigh_packed_declines_when_gate_off", packed SymSymmetric (IRTScalar ETFloat64)
          "eigh_dense_declines_when_gate_off", dense (IRTScalar ETFloat64) ] do
        use _gate = pinBlas false
        let actual =
            LinAlgPatterns.classifyEigh operand
            |> Option.bind (LinAlgPatterns.shimEntryPoint LinAlgPatterns.HostBlas)
        if actual = None then
            passed <- passed + 1
            resultLine Pass name "declined -> synthesized Jacobi"
        else fail name (sprintf "expected None, got %A" actual)

    // ---- the precision classifier, and the entry-point NAMES it selects ----
    // `precisionOf` is the S|D|C|Z generalisation of the old boolean
    // `isRealDouble`; the letter it yields is appended to every shim entry
    // point, so a wrong answer here is a mis-dispatch by construction. Integers
    // (and everything else with no BLAS routine family) must answer None.
    /// `T<meter>`: the element type a `Unit meter` declaration puts on an
    /// array, built directly so the classifier is tested without a parse.
    let unitOf (et: ElemType) =
        IRTUnitAnnotated (IRTScalar et,
                          { unitOfDims (Map.ofList [ ("meter", 1) ]) with Nominal = Some "meter" })
    let precisionCases =
        [ "prec_f32_is_s",        IRTScalar ETFloat32,    Some LinAlgPatterns.PrecS
          "prec_f64_is_d",        IRTScalar ETFloat64,    Some LinAlgPatterns.PrecD
          "prec_complex64_is_c",  IRTScalar ETComplex64,  Some LinAlgPatterns.PrecC
          "prec_complex128_is_z", IRTScalar ETComplex128, Some LinAlgPatterns.PrecZ
          "prec_int64_is_none",   IRTScalar ETInt64,      None
          "prec_int32_is_none",   IRTScalar ETInt32,      None
          "prec_bool_is_none",    IRTScalar ETBool,       None
          // A UNIT annotation is stripped: `Float64<meter>` is `d`, because it
          // stores as a bare `double` and the wrapper erases at codegen. This
          // used to answer None, which declined every route for every
          // dimensioned array -- silently, since the scalar loops compute the
          // same values. All four letters are pinned, not just `d`, so the
          // stripping cannot be re-narrowed to one width.
          "prec_unit_f64_is_d",   unitOf ETFloat64,       Some LinAlgPatterns.PrecD
          "prec_unit_f32_is_s",   unitOf ETFloat32,       Some LinAlgPatterns.PrecS
          "prec_unit_c64_is_c",   unitOf ETComplex64,     Some LinAlgPatterns.PrecC
          "prec_unit_c128_is_z",  unitOf ETComplex128,    Some LinAlgPatterns.PrecZ
          // Stripping the unit does NOT promote an element type that had no
          // routine family to begin with: a dimensioned integer is still None.
          "prec_unit_int64_is_none", unitOf ETInt64,      None ]
    for (name, ty, expected) in precisionCases do
        let actual = LinAlgPatterns.precisionOf ty
        if actual = expected then
            passed <- passed + 1
            resultLine Pass name (sprintf "%A" actual)
        else fail name (sprintf "expected %A, got %A" expected actual)

    // ====================================================================
    // ROUND D — the DEVICE (cuBLAS) backend
    // ====================================================================
    //
    // Emission-only, exactly like everything above: pinning BLADE_CUBLAS=1
    // makes codegen emit `blade_cuda_*` calls, which needs no CUDA toolkit and
    // no GPU because nothing here is compiled. What a real device then computes
    // is `cpp/cublas_swap_tests.cu`'s job (the swap table, verified against a
    // host reference on real hardware), and the corpus programs' job end to end.
    //
    // Emitted TEXT is the only place the backend choice is visible — host
    // cblas, device cuBLAS and Blade's own loops all agree to within rounding —
    // which is the same argument the precision letter rests on, one axis over.
    // So every case pins the ENTRY-POINT NAME, the dispatch MARKER (which names
    // the backend) and the INCLUDE (which is what Build.fs sniffs to decide
    // whether to run nvcc at all).
    let cudaEmissionCases : (string * bool * bool * string * string list * string list) list =
        let realMat =
            "let A: Array<Float64 like Idx<3>, Idx<2>> = [[1.0, 2.0], [3.0, 4.0], [5.0, 6.0]]\n"
        let realMatB =
            "let B: Array<Float64 like Idx<4>, Idx<2>> = [[1.0, 2.0], [3.0, 4.0], [5.0, 6.0], [7.0, 8.0]]\n"
        let vecX = "let x: Array<Float64 like Idx<5>> = [1.0, 2.0, 3.0, 4.0, 5.0]\n"
        let vecY = "let y: Array<Float64 like Idx<5>> = [2.0, 3.0, 4.0, 5.0, 6.0]\n"
        let deferredProd =
            "let P = method_for(zip(x, y)) <@> lambda(a: Float64, b: Float64) -> a * b\n"
        // (name, cublasOn, blasOn, source, mustContain, mustNotContain)
        [ // ---- the three L3 node routes, device ----
          // Note what is asserted absent: `blade_linalg.hpp` and
          // `blade_linalg::`. With the host gate OFF there is no host route to
          // fall back to, so naming either would mean the device arm had leaked
          // a dependency it does not have.
          ("cublas_gram_same_routes_to_device_syrk", true, false,
           realMat + "let G = gram(A, A)\n",
           [ cudaShimInclude; "blade_cuda_gram_same_d("; "cublas dispatch: gram(A, A)"
             "A.data, (A.extents[0] * A.extents[1])" ],
           [ shimInclude; "blade_linalg::"; "cblas_"; "__gacc" ])
          ("cublas_gram_distinct_routes_to_device_gemm", true, false,
           realMat + realMatB + "let G = gram(A, B)\n",
           [ cudaShimInclude; "blade_cuda_gram_distinct_d("; "cublas dispatch: gram(A, B)"
             "A.data, (A.extents[0] * A.extents[1])"
             "B.data, (B.extents[0] * B.extents[1])"
             // Baked output capacity, same rule as the host adapter pin above.
             "G.data, (3 * 4)" ],
           [ shimInclude; "blade_linalg::"; "cblas_"; "blade_cuda_gram_same_" ])
          ("cublas_matmul_routes_to_device_gemm", true, false,
           "import math as m\n" +
           "let A: Array<Float64 like Idx<2>, Idx<3>> = [[1.0, 2.0, 3.0], [4.0, 5.0, 6.0]]\n" +
           "let B: Array<Float64 like Idx<3>, Idx<2>> = [[7.0, 8.0], [9.0, 10.0], [11.0, 12.0]]\n" +
           "let C = m.matmul(A, B)\n",
           [ cudaShimInclude; "blade_cuda_matmul_d("; "cublas dispatch: matmul(A, B)"
             "C.data, (2 * 2)" ],
           [ shimInclude; "blade_linalg::"; "cblas_"; "__macc" ])
          // COMPLEX same-array gram is HERMITIAN on the device too: `_z` binds
          // cublasZherk, not Zsyrk. The letter is the only place that shows.
          ("cublas_complex_gram_same_routes_to_device_zherk", true, false,
           "let A: Array<Complex128 like Idx<2>, Idx<2>> = [[complex(1.0, 0.0), complex(2.0, 1.0)], [complex(3.0, 0.0), complex(4.0, -1.0)]]\n" +
           "let G = gram(A, A)\n",
           [ cudaShimInclude; "blade_cuda_gram_same_z(" ],
           [ "blade_cuda_gram_same_d"; "blade_linalg::"; "conj_scalar" ])
          // FLOAT32 rides the same table.
          ("cublas_f32_gram_same_routes_to_device_ssyrk", true, false,
           "let A: Array<Float32 like Idx<3>, Idx<2>> = [[1.0, 2.0], [3.0, 4.0], [5.0, 6.0]]\n" +
           "let G = gram(A, A)\n",
           [ cudaShimInclude; "blade_cuda_gram_same_s(" ],
           [ "blade_cuda_gram_same_d"; "blade_linalg::"; "__gacc" ])
          // INTEGER declines on the device exactly as on the host: `precisionOf`
          // answers None, so there is no letter and no routine family, and the
          // program carries NO device dependency at all.
          ("cublas_int_gram_declines_to_native_loops", true, false,
           "let A: Array<Int64 like Idx<3>, Idx<2>> = [[1, 2], [3, 4], [5, 6]]\n" +
           "let G = gram(A, A)\n",
           [ "__gacc" ],
           [ cudaShimInclude; "blade_cuda_"; shimInclude; "blade_linalg::" ])

          // ---- L1 / L2 DECLINE, which is the policy and not a gap ----
          // Both are PCIe-bound under per-call offload, so their CudaBlas rows
          // are Native. With the host gate off there is no other route either,
          // so what must appear is Blade's OWN emitted arithmetic.
          ("cublas_dot_declines_to_native_fold", true, false,
           vecX + vecY + deferredProd + "let s = reduce(P, (+))\n",
           [ "__wrap" ],
           [ cudaShimInclude; "blade_cuda_"; shimInclude; "blade_linalg::" ])
          ("cublas_gemv_declines_to_native_nest", true, false,
           "type M = Idx<3>\ntype N = Idx<4>\n"
           + "let A: Array<Float64 like M, N> = [[1.0, 2.0, 3.0, 4.0], [5.0, 6.0, 7.0, 8.0], [9.0, 10.0, 11.0, 12.0]]\n"
           + "let xv: Array<Float64 like N> = [1.0, 2.0, 3.0, 4.0]\n"
           + "let yv = method_for(A) <@> lambda(row: Array<Float64 like N>) -> prodsum(row, xv) |> compute\n",
           // Blade's own arithmetic: the row-fold jam's per-row chains plus the
           // lifted kernel's prodsum (four cells: the inline chain, G678).
           [ "blade_fold::chain<double, 4>::dot(" ],
           [ cudaShimInclude; "blade_cuda_"; shimInclude; "blade_linalg::" ])

          // ---- THE FALLBACK CHAIN, which is the reason `resolveNodeRoute`
          // exists. Device gate ON *and* host gate ON: the L3 node route takes
          // the device, the L1 route that the device declines still takes the
          // HOST — it is not stripped. A `shimEntryPoint CudaBlas` asked
          // unconditionally would have lost that dot route silently, turning
          // "BLADE_CUBLAS=1" into a regression for every shape the device does
          // not take. Both headers appear, which is also why the two "used"
          // collectors cannot be one cell.
          ("cublas_and_host_gates_compose_per_route", true, true,
           realMat + vecX + vecY + deferredProd
           + "let s = reduce(P, (+))\n"
           + "let G = gram(A, A)\n",
           [ cudaShimInclude; "blade_cuda_gram_same_d("; "cublas dispatch: gram(A, A)"
             shimInclude; "blade_linalg::blade_dot_d("; "linalg dispatch: dot(x, y)" ],
           [ "cblas_" ])

          // ---- GATE OFF: the device backend is INVISIBLE ----
          // Default-off is the whole point of an opt-in performance-model
          // change, so the negative is pinned as its own case rather than
          // inferred from the positives.
          ("cublas_gate_off_gram_keeps_host_route", false, true,
           realMat + "let G = gram(A, A)\n",
           [ shimInclude; "blade_linalg::blade_gram_same_d("; "linalg dispatch: gram(A, A)" ],
           [ cudaShimInclude; "blade_cuda_" ])
          ("cublas_gate_off_gram_keeps_native_loops", false, false,
           realMat + "let G = gram(A, A)\n",
           [ "__gacc" ],
           [ cudaShimInclude; "blade_cuda_"; shimInclude; "blade_linalg::" ]) ]
    for (name, cublasOn, blasOn, src, mustContain, mustNotContain) in cudaEmissionCases do
        match cppOfGates blasOn cublasOn name src with
        | Error e -> fail name e
        | Ok cpp ->
            let missing = mustContain |> List.filter (fun s -> not (hasOmpPin cpp s))
            let present = mustNotContain |> List.filter (hasOmpPin cpp)
            if not missing.IsEmpty then
                fail name ($"""generated C++ lacks: {(String.concat " | " missing)}""")
            elif not present.IsEmpty then
                fail name ($"""generated C++ unexpectedly contains: {(String.concat " | " present)}""")
            else
                passed <- passed + 1
                resultLine Pass name (sprintf "cublas=%b blas=%b" cublasOn blasOn)

    // ---- the cuBLAS availability gate itself ----
    //
    // Pinned because its DEFAULT is the deliberate part. Unlike its two
    // siblings, unset does NOT fall back to a "is the library installed" probe:
    // offloading changes a program's performance model (v1 pays a device
    // allocation and two transfers per call), so a machine that merely HAS a GPU
    // has not asked for it. The two cases that state this are
    // `cublas_gate_unset_does_not_follow_openblas_dir` — proving it does not
    // ride the sibling variable — and `cublas_gate_unset_is_off`.
    let cublasGateCases =
        [ "cublas_gate_forced_on",      Some "1",   None,                 true
          "cublas_gate_forced_on_word", Some "on",  None,                 true
          "cublas_gate_forced_off",     Some "0",   None,                 false
          "cublas_gate_forced_off_word", Some "off", None,                false
          "cublas_gate_unset_is_off",   None,       None,                 false
          "cublas_gate_unset_does_not_follow_openblas_dir", None, Some "C:\\opt\\blas", false
          // A value that is neither an on- nor an off-word is OFF, not an
          // error: the gate is a switch, and the safe reading of a typo is "do
          // not silently move the program to another machine".
          "cublas_gate_garbage_is_off", Some "yes", None,                 false ]
    for (name, cublasVar, openblasVar, expected) in cublasGateCases do
        let priorC = System.Environment.GetEnvironmentVariable("BLADE_CUBLAS")
        let priorO = System.Environment.GetEnvironmentVariable("OPENBLAS_DIR")
        try
            System.Environment.SetEnvironmentVariable("BLADE_CUBLAS", Option.toObj cublasVar)
            System.Environment.SetEnvironmentVariable("OPENBLAS_DIR", Option.toObj openblasVar)
            let actual = LinAlgPatterns.cublasAvailable ()
            if actual = expected then
                passed <- passed + 1
                resultLine Pass name (sprintf "%b" actual)
            else fail name (sprintf "expected %b, got %b" expected actual)
        finally
            System.Environment.SetEnvironmentVariable("BLADE_CUBLAS", priorC)
            System.Environment.SetEnvironmentVariable("OPENBLAS_DIR", priorO)

    printFooter "LinAlg Dispatch" [$"{passed} passed"; $"{failed} failed"]
    { Block = "LinAlg Dispatch"; Passed = passed; Failed = failed; Skipped = 0; FailedNames = failedNames }


/// Run the standalone C++ contiguity-probe tests (cpp/linalg_probe_tests.cpp).
///
/// The emission block above proves gram/matmul/dot/gemv REACH the shim. This one
/// proves what the shim's `row_major_base` then decides at runtime —
/// specifically that the degenerate n = 2 packed-symmetric skeleton, whose row
/// starts are identical to a dense 2x2's over a pool one cell shorter, is
/// REFUSED rather than handed to BLAS (docs/plan-cpp-perf-exploitation.md,
/// Phase 5d).
///
/// No value test can see this: the probe's accept and refuse arms are
/// value-identical by construction, so a false accept produces correct output
/// and an out-of-bounds read. The property is a C++ runtime invariant about
/// pointer arithmetic, so it is tested in C++ against the SHIPPED headers —
/// same category and same harness shape as `blade test alloc` (AllocTests.fs).
///
/// NEEDS g++, NOT BLAS. The probe test includes `blade_linalg_views.hpp`, the
/// BLAS-free half of the layer, so it compiles and runs on a machine with no
/// OpenBLAS — which is the whole point of that split. Returns Skipped = 1 when
/// g++ is absent; never fails for toolchain reasons.
let runLinAlgProbeTests () : BlockResult =
    let blockName = "LinAlg Probe"
    printHeader "LinAlg Contiguity Probe"
    let cppDir = Path.Combine(AppContext.BaseDirectory, "cpp")
    let testSrc = Path.Combine(cppDir, "linalg_probe_tests.cpp")
    let caps = capabilities.Value
    if not caps.HasGpp then
        printfn "Skipped: g++ not found (cannot compile C++ probe tests)."
        { Block = blockName; Passed = 0; Failed = 0; Skipped = 1; FailedNames = [] }
    elif not (File.Exists testSrc) then
        eprintfn "linalg_probe_tests.cpp not found at: %s" testSrc
        eprintfn "Check that Blade.fsproj copies cpp/linalg_probe_tests.cpp to the output dir."
        { Block = blockName; Passed = 0; Failed = 1; Skipped = 0
          FailedNames = ["linalg_probe_tests.cpp missing"] }
    else
        let exeExt = if RuntimeInformation.IsOSPlatform(OSPlatform.Windows) then ".exe" else ".out"
        use bin = new BinaryDir()
        let exePath = bin.File("linalg_probe_tests" + exeExt)
        // Compile IN cppDir so the `#include "blade_linalg_views.hpp"` resolves
        // to the shipped header the codegen path deploys — a stale copy would
        // defeat the point of running this at all. No -DBLADE_HAS_BLAS and no
        // -I/-l: the views header needs none.
        let args = $"-std=c++17 {(optFlags ())} -o \"{exePath}\" \"{testSrc}\""
        let psi = ProcessStartInfo("g++", args)
        psi.RedirectStandardOutput <- true
        psi.RedirectStandardError <- true
        psi.UseShellExecute <- false
        psi.CreateNoWindow <- true
        psi.WorkingDirectory <- cppDir
        use cproc = Blade.Nullness.startProcess psi
        let cOut = Blade.Runtime.readToEndOffPool cproc.StandardOutput
        let cErr = Blade.Runtime.readToEndOffPool cproc.StandardError
        let cExited = cproc.WaitForExit(60000)
        if not cExited then
            (try cproc.Kill(true) with _ -> ())
            printfn "C++ compilation TIMED OUT (60s)"
            printFooter blockName ["FAILED"]
            { Block = blockName; Passed = 0; Failed = 1; Skipped = 0; FailedNames = ["<compile timeout>"] }
        elif cproc.ExitCode <> 0 then
            printfn "C++ compilation FAILED:"
            printfn "%s" (cOut.Result + "\n" + cErr.Result)
            printFooter blockName ["FAILED"]
            { Block = blockName; Passed = 0; Failed = 1; Skipped = 0; FailedNames = ["<compile failed>"] }
        else
            let rpsi = ProcessStartInfo(exePath)
            rpsi.RedirectStandardOutput <- true
            rpsi.RedirectStandardError <- true
            rpsi.UseShellExecute <- false
            rpsi.CreateNoWindow <- true
            rpsi.WorkingDirectory <- cppDir
            use rproc = Blade.Nullness.startProcess rpsi
            let rOut = Blade.Runtime.readToEndOffPool rproc.StandardOutput
            let rErr = Blade.Runtime.readToEndOffPool rproc.StandardError
            let rExited = rproc.WaitForExit(30000)
            if not rExited then
                (try rproc.Kill(true) with _ -> ())
                rproc.WaitForExit(5000) |> ignore
                printfn "linalg probe test binary TIMED OUT (30s)"
            printf "%s" rOut.Result
            if not (String.IsNullOrWhiteSpace rErr.Result) then eprintf "%s" rErr.Result
            let outText = rOut.Result.Replace("\r\n", "\n")
            let m =
                System.Text.RegularExpressions.Regex.Match(
                    outText, @"LINALG PROBE TESTS:\s*(\d+)/(\d+)\s*passed")
            let pPassed = if m.Success then int (m.Groups[1].Value) else 0
            let pTotal = if m.Success then int (m.Groups[2].Value) else 0
            let failNames =
                outText.Split('\n')
                |> Array.choose (fun l ->
                    let fm = System.Text.RegularExpressions.Regex.Match(l, @"\[FAIL\]:\s*(.+)$")
                    if fm.Success then Some (fm.Groups[1].Value.Trim()) else None)
                |> Array.toList
            let pFailed = if pTotal >= pPassed then pTotal - pPassed else failNames.Length
            // Same doctrine as AllocTests: the summary line must be present
            // before an exit 0 is read as a pass, so a binary that aborted
            // before running any check cannot score a vacuous 0/0.
            if not rExited then
                printFooter blockName ["FAILED"]
                { Block = blockName; Passed = 0; Failed = 1; Skipped = 0; FailedNames = ["<run timeout>"] }
            elif not m.Success then
                printFooter blockName ["FAILED"]
                printfn "  no 'LINALG PROBE TESTS: p/n passed' summary in output -- cannot confirm any check ran"
                { Block = blockName; Passed = 0; Failed = 1; Skipped = 0
                  FailedNames = ["<no LINALG PROBE TESTS summary line>"] }
            elif rproc.ExitCode = 0 then
                printFooter blockName ["all passed"]
                { Block = blockName; Passed = pPassed; Failed = 0; Skipped = 0; FailedNames = [] }
            else
                printFooter blockName ["FAILED"]
                { Block = blockName; Passed = pPassed; Failed = max 1 pFailed; Skipped = 0
                  FailedNames = (if failNames.IsEmpty then [$"<exit {rproc.ExitCode}>"] else failNames) }


/// An OpenBLAS install for the checks that link the real library: the active
/// configuration, else the variable's persisted value (`blade test` clears
/// OPENBLAS_DIR from the process for its duration).
let private installedOpenBlas () : string option =
    let persisted (scope: EnvironmentVariableTarget) =
        Environment.GetEnvironmentVariable(Knobs.openblasDir.Name, scope) |> Option.ofObj
    [ (fun () -> Toolchain.get Knobs.openblasDir.Name)
      (fun () -> persisted EnvironmentVariableTarget.User)
      (fun () -> persisted EnvironmentVariableTarget.Machine) ]
    |> List.tryPick (fun read -> read ())
    |> Option.filter (fun dir -> (Platforms.findSharedLib dir "openblas").IsSome)

/// EMPTY EXTENTS ON THE BLAS ROUTE. `gram(A, A)` over zero columns known only
/// at run time printed an uninitialized staging buffer and exited 0: the
/// leading dimension is the trailing extent, BLAS refuses one of 0, and the
/// refused call writes nothing. Three checks:
///   1. the shipped adapters against RECORDING stubs (cpp/linalg_empty_tests.cpp):
///      no library call at an empty extent, zeros in the output, one call at a
///      non-empty one. Needs g++ only, so it runs on a machine without BLAS;
///   2. the same source against the installed OpenBLAS;
///   3. whole programs, all four element types, BLAS route on and off.
/// 2 and 3 are skipped without an OpenBLAS install.
let runLinAlgEmptyTests () : BlockResult =
    let blockName = "LinAlg Empty Extents"
    printHeader "LinAlg Empty Extents (zero rows / columns on the BLAS route)"
    let cppDir = Path.Combine(AppContext.BaseDirectory, "cpp")
    let testSrc = Path.Combine(cppDir, "linalg_empty_tests.cpp")
    if not capabilities.Value.HasGpp then
        printfn "Skipped: g++ not found (cannot compile the C++ adapter tests)."
        { Block = blockName; Passed = 0; Failed = 0; Skipped = 1; FailedNames = [] }
    elif not (File.Exists testSrc) then
        eprintfn "linalg_empty_tests.cpp not found at: %s" testSrc
        { Block = blockName; Passed = 0; Failed = 1; Skipped = 0
          FailedNames = ["linalg_empty_tests.cpp missing"] }
    else
    let work = Path.Combine(Path.GetTempPath(), "blade-linalg-empty-" + Guid.NewGuid().ToString("N"))
    let stubs = Path.Combine(work, "stubs")
    Directory.CreateDirectory stubs |> ignore
    let mutable passed = 0
    let mutable failed = 0
    let mutable skipped = 0
    let mutable names = []
    let pass (n: string) (detail: string) =
        passed <- passed + 1
        resultLine Pass n detail
    let fail (n: string) (detail: string) =
        failed <- failed + 1
        names <- names @ [ n ]
        resultLine Fail n detail
    let skip (n: string) (detail: string) =
        skipped <- skipped + 1
        resultLine Skip n detail
    // (exit code or None on timeout, stdout, stderr); `libDirs` go before PATH.
    let run (exe: string) (args: string) (libDirs: string list) : int option * string * string =
        let psi = ProcessStartInfo(exe, args)
        psi.RedirectStandardOutput <- true
        psi.RedirectStandardError <- true
        psi.UseShellExecute <- false
        psi.CreateNoWindow <- true
        psi.WorkingDirectory <- work
        if not libDirs.IsEmpty then
            let current = match Environment.GetEnvironmentVariable "PATH" with null -> [] | p -> [ p ]
            psi.Environment["PATH"] <- String.concat (string Path.PathSeparator) (libDirs @ current)
        use p = Blade.Nullness.startProcess psi
        let o = Blade.Runtime.readToEndOffPool p.StandardOutput
        let e = Blade.Runtime.readToEndOffPool p.StandardError
        if p.WaitForExit 120000 then (Some p.ExitCode, o.Result, e.Result)
        else
            (try p.Kill(true) with _ -> ())
            (None, "", "timed out (120s)")
    let exeExt = Platforms.exeExtension
    // Build and run the adapter tests with `flags` before the source and
    // `link` after it.
    let adapterTests (name: string) (flags: string) (link: string) (libDirs: string list) =
        let exe = Path.Combine(work, name + exeExt)
        match run "g++" $"-std=c++17 {optFlags ()} -fopenmp{flags} -o \"{exe}\" \"{testSrc}\"{link}" [] with
        | Some 0, _, _ ->
            let (code, out, err) = run exe "" libDirs
            let text = out.Replace("\r\n", "\n")
            let m = System.Text.RegularExpressions.Regex.Match(text, @"LINALG EMPTY TESTS:\s*(\d+)/(\d+)\s*passed")
            let failures =
                text.Split('\n') |> Array.filter (fun l -> l.Contains "[FAIL]") |> Array.truncate 8 |> String.concat " | "
            let complaint = (out + err).Contains("illegal value", StringComparison.OrdinalIgnoreCase)
            if code = Some 0 && m.Success && m.Groups[1].Value = m.Groups[2].Value && not complaint then
                pass name $"{m.Groups[1].Value} checks"
            elif complaint then fail name $"the library reported an illegal argument: {err.Trim()} {failures}"
            else fail name $"exit {code}: {failures} {err.Trim()}"
        | _, o, e -> fail name $"compile failed: {(o + e).Trim()}"

    // 1. The recording build: empty cblas.h / lapacke.h, the stubs are in the source.
    for header in [ "cblas.h"; "lapacke.h" ] do
        File.WriteAllText(Path.Combine(stubs, header), "// empty: linalg_empty_tests.cpp declares the stubs\n")
    adapterTests "adapters_against_recording_stubs" $" -DBLADE_HAS_BLAS -DBLADE_HAS_LAPACK -I\"{stubs}\"" "" []

    match installedOpenBlas () with
    | None ->
        skip "adapters_against_openblas" "no OpenBLAS install (OPENBLAS_DIR)"
        skip "programs_with_blas_on" "no OpenBLAS install (OPENBLAS_DIR)"
    | Some dir ->
        let libDirs = Platforms.sharedLibRuntimeDirs |> List.map (fun d -> Path.Combine(dir, d))
        use _dir = pinEnv "OPENBLAS_DIR" dir
        use _link = pinEnv "BLADE_BLAS_LINK" null
        use _flavor = pinEnv "BLADE_BLAS_FLAVOR" null
        use _prefer = pinEnv "BLADE_BLAS_PREFER" "native"
        use _cublas = pinEnv "BLADE_CUBLAS" "0"
        // 2. The installed library.
        (use _blas = pinBlas true
         let (compileHalf, linkHalf) = LinAlgPatterns.blasBuildFlags true true
         adapterTests "adapters_against_openblas" (" -DBLADE_TEST_REAL_BLAS" + compileHalf) linkHalf libDirs)
        // 3. Programs. `n0` is 0, known only at run time (a written `0..0` is BL3039).
        CodeGen.deployRuntimeHeaders work
        // The printed bindings of `src` with the gate at `blasOn`, and its C++.
        let runProgram (name: string) (blasOn: bool) (src: string) : Result<string list * string, string> =
            match cppOf blasOn name src with
            | Error e -> Error e
            | Ok cpp ->
                use _blas = pinBlas blasOn
                let cppFile = Path.Combine(work, (if blasOn then name + "_blas.cpp" else name + "_native.cpp"))
                File.WriteAllText(cppFile, cpp)
                match compileCpp cppFile work with
                | Error e -> Error (BuildFailure.text e)
                | Ok exe ->
                    match run exe "" libDirs with
                    | Some 0, out, err when not ((out + err).Contains("illegal value", StringComparison.OrdinalIgnoreCase)) ->
                        let lines =
                            out.Replace("\r\n", "\n").Split('\n')
                            |> Array.map _.Trim()
                            |> Array.filter (fun l -> l.Contains " = ")
                            |> Array.toList
                        Ok (lines, cpp)
                    | code, out, err -> Error $"exit {code}: {out} {err}"
        // (name, element expression over i and k, printed zero, precision letter)
        let elements =
            [ "f32", "Float32(i) + Float32(k)", "0.0", "s"
              "f64", "Float64(i) + Float64(k)", "0.0", "d"
              "c64", "complex(Float32(i), Float32(k))", "(0.0,0.0)", "c"
              "c128", "complex(Float64(i), Float64(k))", "(0.0,0.0)", "z" ]
        let matrix (name: string) (rows: string) (cols: string) (cell: string) =
            $"let {name} = method_for(0..{rows}, 0..{cols}) <@> lambda(i, k) -> {cell} |> compute\n"
        let cases =
            [ for (ty, cell, zero, letter) in elements do
                  // Zero columns: 3 x 3 packed (rows of 3, 2, 1) and dense 3 x 2, all zero.
                  // Zero rows: the 0 x 0 result prints as the native route prints it.
                  let src =
                      "let n0 = Int64(floor(0.5))\n"
                      + matrix "A" "3" "n0" cell + matrix "B" "2" "n0" cell + matrix "E" "n0" "3" cell
                      + "let G = gram(A, A)\nlet H = gram(A, B)\nlet R = gram(E, E)\n"
                  let row (n: int) = "[" + String.concat ", " (List.replicate n zero) + "]"
                  let packed = [ 3; 2; 1 ] |> List.map row |> String.concat ", "
                  let dense = List.replicate 3 (row 2) |> String.concat ", "
                  yield ($"empty_gram_{ty}", src, [ $"G = [{packed}]"; $"H = [{dense}]" ],
                         [ $"blade_linalg::blade_gram_same_{letter}("; $"blade_linalg::blade_gram_distinct_{letter}(" ])
              // gram_apply: y = A (B^T x) through gemv_t then gemv. `p` has zero
              // columns; in `q` B has zero rows, so t = B^T x is a sum over nothing.
              yield ("empty_gram_apply_f64",
                     "let n0 = Int64(floor(0.5))\n"
                     + matrix "A" "3" "n0" "Float64(i) + Float64(k)" + matrix "B" "2" "n0" "Float64(i) + Float64(k)"
                     + matrix "C" "3" "2" "Float64(i) + Float64(k)" + matrix "E" "n0" "2" "Float64(i) + Float64(k)"
                     + "let v = Float64([1.0, 2.0])\nlet w = Float64(0..n0) |> compute\n"
                     + "let p = gram_apply(A, B, v)\nlet q = gram_apply(C, E, w)\n",
                     [ "p = [0.0, 0.0, 0.0]"; "q = [0.0, 0.0, 0.0]" ],
                     [ "blade_linalg::blade_gemv_t_d("; "blade_linalg::blade_gemv_d(" ]) ]
        for (name, src, expected, entries) in cases do
            match runProgram name false src, runProgram name true src with
            | Error e, _ -> fail name $"BLAS off: {e}"
            | _, Error e -> fail name $"BLAS on: {e}"
            | Ok (native, _), Ok (routed, cpp) ->
                let unrouted = entries |> List.filter (fun e -> not (cpp.Contains e))
                let absent = expected |> List.filter (fun l -> not (List.contains l routed))
                if not unrouted.IsEmpty then fail name $"""not routed: {String.concat ", " unrouted}"""
                elif not absent.IsEmpty then
                    fail name $"""BLAS on does not print {String.concat " | " absent}; it prints {String.concat " | " routed}"""
                elif native <> routed then
                    fail name $"""BLAS off prints {String.concat " | " native}; BLAS on prints {String.concat " | " routed}"""
                else pass name $"{routed.Length} bindings equal with BLAS on and off"

    (try Directory.Delete(work, true) with _ -> ())
    printFooter blockName [ $"{passed} passed"; $"{failed} failed"; $"{skipped} skipped" ]
    { Block = blockName; Passed = passed; Failed = failed; Skipped = skipped; FailedNames = names }


/// What the raw-bit tests' assembly censuses count, by instruction set: x86
/// (AVX and FMA names) or AArch64 (Advanced SIMD and scalar names).
module private AsmCensus =
    let private arm64 = RuntimeInformation.ProcessArchitecture = Architecture.Arm64
    let private any (names: string list) (line: string) = names |> List.exists line.Contains
    /// A fused multiply-add or -subtract, scalar or packed.
    let fused : string -> bool =
        if arm64 then any [ "fmla"; "fmls"; "fmadd"; "fmsub"; "fnmadd"; "fnmsub" ] else any [ "vfmadd"; "vfmsub"; "vfnmadd" ]
    let packedFusedF64 (line: string) =
        if arm64 then line.Contains "fmla" && line.Contains ".2d" else any [ "vfmadd231pd"; "vfmadd132pd"; "vfmadd213pd" ] line
    let packedAddF64 (line: string) = if arm64 then line.Contains "fadd" && line.Contains ".2d" else line.Contains "vaddpd"
    let packedAddF32 (line: string) = if arm64 then line.Contains "fadd" && line.Contains ".4s" else line.Contains "vaddps"

/// The builds the raw-bit tile tests run: both contraction modes, and on a host
/// with AVX-512 both shapes of the register tile (blade_tiles.h: 8 x 24, and
/// 6 x 8 under -DBLADE_TILE_32BYTE). A host without it has the 6 x 8 alone.
let private tileBuilds (testSrc: string) : (string * string) list =
    let psi = ProcessStartInfo("g++", $"-std=c++17 -march=native -fopenmp -dM -E \"{testSrc}\"")
    psi.RedirectStandardOutput <- true
    psi.RedirectStandardError <- true
    psi.UseShellExecute <- false
    psi.CreateNoWindow <- true
    use p = Blade.Nullness.startProcess psi
    let macros = Blade.Runtime.readToEndOffPool p.StandardOutput
    Blade.Runtime.readToEndOffPool p.StandardError |> ignore
    p.WaitForExit()
    let wide = macros.Result.Contains "#define __AVX512F__"
    [ for (shape, define) in (if wide then [ (", 8x24", ""); (", 6x8", " -DBLADE_TILE_32BYTE") ] else [ (", 6x8", "") ]) do
        yield "off" + shape, "-ffp-contract=off" + define
        yield "fast" + shape, "-ffp-contract=fast -DBLADE_TEST_FMA_REF" + define ]

let private fileTag (mode: string) : string = mode.Replace(", ", "_")


/// RAW-BIT tests of the packed-triangle SYRK tile (cpp/syrk_tile_tests.cpp over
/// the SHIPPED blade_tiles.h + blade_packed_gemm.hpp): the BLAS-off arm of the
/// same-array `comm` row contraction must reproduce the per-cell prodsum it
/// replaces BIT FOR BIT -- no value pin can see a last-ulp drift, and the
/// differential gates see only the shapes the corpus happens to have.
///
/// Builds of ONE source (`tileBuilds`), because the claim is per contraction mode:
///   -ffp-contract=off  (the differential gates' mode): the tile vs the emitted
///                      serial loop, bitwise by construction;
///   -ffp-contract=fast (the user default, -DBLADE_TEST_FMA_REF): the tile vs
///                      the one-std::fma-per-step chain -- every step fused.
/// plus an assembly census of each build: =off must contain NO vfmadd at all,
/// =fast must contain the tile's packed vfmadd231pd (12 per s step, per
/// variant). Needs g++; reports Skipped without it.
let runSyrkTileTests () : BlockResult =
    let blockName = "Syrk Tile"
    printHeader "Packed-Triangle SYRK Tile (raw-bit, both contraction modes)"
    let cppDir = Path.Combine(AppContext.BaseDirectory, "cpp")
    let testSrc = Path.Combine(cppDir, "syrk_tile_tests.cpp")
    let caps = capabilities.Value
    if not caps.HasGpp then
        printfn "Skipped: g++ not found (cannot compile the C++ tile tests)."
        { Block = blockName; Passed = 0; Failed = 0; Skipped = 1; FailedNames = [] }
    elif not (File.Exists testSrc) then
        eprintfn "syrk_tile_tests.cpp not found at: %s" testSrc
        { Block = blockName; Passed = 0; Failed = 1; Skipped = 0
          FailedNames = ["syrk_tile_tests.cpp missing"] }
    else
        let exeExt = if RuntimeInformation.IsOSPlatform(OSPlatform.Windows) then ".exe" else ".out"
        // A private scratch directory: two concurrent suites (other worktrees
        // share nothing, but two runs from one checkout share cppDir) must not
        // race on one output path.
        let work = Path.Combine(Path.GetTempPath(), "blade-syrk-tile-" + Guid.NewGuid().ToString("N"))
        Directory.CreateDirectory(work) |> ignore
        let runProc (exe: string) (args: string) (timeoutMs: int) =
            let psi = ProcessStartInfo(exe, args)
            psi.RedirectStandardOutput <- true
            psi.RedirectStandardError <- true
            psi.UseShellExecute <- false
            psi.CreateNoWindow <- true
            psi.WorkingDirectory <- cppDir
            // threads that wait at a barrier sleep: spinning ones take the cores from the thread
            // they wait for, and 5 s of work took 100 s on a busy machine
            psi.Environment["OMP_WAIT_POLICY"] <- "passive"
            use p = Blade.Nullness.startProcess psi
            let o = Blade.Runtime.readToEndOffPool p.StandardOutput
            let e = Blade.Runtime.readToEndOffPool p.StandardError
            if p.WaitForExit(timeoutMs) then (Some p.ExitCode, o.Result, e.Result)
            else
                (try p.Kill(true) with _ -> ())
                (None, o.Result, e.Result)
        let mutable passed = 0
        let mutable failed = 0
        let mutable names = []
        let fail (n: string) (detail: string) =
            failed <- failed + 1
            names <- names @ [ n ]
            resultLine Fail n detail
        let pass (n: string) (detail: string) =
            passed <- passed + 1
            resultLine Pass n detail
        // -march=native and the same -fno-math-errno -fwrapv the program
        // builds use; -fopenmp so the threaded arm is exercised too.
        let baseFlags = "-std=c++17 -O3 -march=native -fno-math-errno -fwrapv -fopenmp"
        for (mode, extra) in tileBuilds testSrc do
            let exe = Path.Combine(work, $"syrk_tile_{fileTag mode}{exeExt}")
            let asm = Path.Combine(work, $"syrk_tile_{fileTag mode}.s")
            let flags = $"{baseFlags} {extra}"
            match runProc "g++" $"{flags} -o \"{exe}\" \"{testSrc}\"" 120000 with
            | Some 0, _, _ ->
                match runProc exe "" 120000 with
                | None, _, _ -> fail $"raw-bit contract={mode}" "test binary TIMED OUT (120s)"
                | Some code, out, err ->
                    let outText = out.Replace("\r\n", "\n")
                    let m = System.Text.RegularExpressions.Regex.Match(outText, @"SYRK TILE TESTS:\s*(\d+)/(\d+)\s*passed")
                    let firstFails =
                        outText.Split('\n') |> Array.filter (fun l -> l.StartsWith "[FAIL]") |> Array.truncate 5
                        |> String.concat " | "
                    if m.Success && code = 0 && m.Groups[1].Value = m.Groups[2].Value then
                        let census =
                            outText.Split('\n') |> Array.tryFind (fun l -> l.StartsWith "tile vs the plain")
                            |> Option.defaultValue ""
                        let gramCensus =
                            outText.Split('\n') |> Array.tryFind (fun l -> l.StartsWith "gram node:")
                            |> Option.defaultValue ""
                        pass $"raw-bit contract={mode}" ($"{m.Groups[1].Value}/{m.Groups[2].Value} shapes bitwise; {census.Trim()}; {gramCensus.Trim()}")
                    elif m.Success then
                        fail $"raw-bit contract={mode}" ($"{m.Groups[1].Value}/{m.Groups[2].Value} passed: {firstFails} {err.Trim()}")
                    else
                        fail $"raw-bit contract={mode}" ($"no summary line (exit {code}): {err.Trim()}")
            | _, o, e -> fail $"raw-bit contract={mode}" ($"compile failed: {(o + e).Trim()}")
            // The assembly census: contraction is PERMISSION, so confirm what
            // g++ actually did in this mode.
            match runProc "g++" $"{flags} -S -o \"{asm}\" \"{testSrc}\"" 120000 with
            | Some 0, _, _ ->
                let lines = File.ReadAllLines asm
                let anyFma = lines |> Array.filter AsmCensus.fused |> Array.length
                let packedFma = lines |> Array.filter AsmCensus.packedFusedF64 |> Array.length
                if mode.StartsWith "off" then
                    if anyFma = 0 then pass "fused census contract=off" "0 fused instructions in the TU (mul + add, as the serial loop)"
                    else fail "fused census contract=off" ($"{anyFma} fused instruction(s) under -ffp-contract=off")
                else
                    if packedFma >= 12 then pass "fused census contract=fast" ($"{packedFma} packed vfmadd (tile s loop: 12 per step per variant)")
                    else fail "fused census contract=fast" ($"only {packedFma} packed vfmadd: the tile did not contract")
            | _, o, e -> fail $"fused census contract={mode}" ($"-S failed: {(o + e).Trim()}")
        (try Directory.Delete(work, true) with _ -> ())
        printFooter blockName [ $"{passed} passed"; $"{failed} failed" ]
        { Block = blockName; Passed = passed; Failed = failed; Skipped = 0; FailedNames = names }


/// RAW-BIT tests of the explicit K-lane vector fold forms (cpp/fold_lanes_tests.cpp
/// over the SHIPPED blade_fold_lanes.hpp; review items M9 / M14): every form
/// (sum / dot / sq / dot3, K = 4 and 8, double and float) against the scalar
/// model of the lane tree the header documents, at n = 0..35 / 777 / 20011,
/// unaligned starts, same-pointer operands, and the Path B partition threaded
/// against its serial-within-chunk twin.
///
/// Two builds of ONE source, -ffp-contract=off (the differential gates' mode)
/// and =fast (the user default): the forms round every product before its add
/// in BOTH, so both builds are bitwise the model. Plus an assembly census of
/// each: no vfmadd in any blade_fold function (the barrier held), and packed
/// vaddpd / vaddps present there (the forms vectorized). Needs g++; reports
/// Skipped without it.
let runFoldLanesTests () : BlockResult =
    let blockName = "Fold Lanes"
    printHeader "Explicit K-Lane Vector Folds (raw-bit vs the lane-tree model, both contraction modes)"
    let cppDir = Path.Combine(AppContext.BaseDirectory, "cpp")
    let testSrc = Path.Combine(cppDir, "fold_lanes_tests.cpp")
    let caps = capabilities.Value
    if not caps.HasGpp then
        printfn "Skipped: g++ not found (cannot compile the C++ fold tests)."
        { Block = blockName; Passed = 0; Failed = 0; Skipped = 1; FailedNames = [] }
    elif not (File.Exists testSrc) then
        eprintfn "fold_lanes_tests.cpp not found at: %s" testSrc
        { Block = blockName; Passed = 0; Failed = 1; Skipped = 0
          FailedNames = ["fold_lanes_tests.cpp missing"] }
    else
        let exeExt = if RuntimeInformation.IsOSPlatform(OSPlatform.Windows) then ".exe" else ".out"
        let work = Path.Combine(Path.GetTempPath(), "blade-fold-lanes-" + Guid.NewGuid().ToString("N"))
        Directory.CreateDirectory(work) |> ignore
        let runProc (exe: string) (args: string) (timeoutMs: int) =
            let psi = ProcessStartInfo(exe, args)
            psi.RedirectStandardOutput <- true
            psi.RedirectStandardError <- true
            psi.UseShellExecute <- false
            psi.CreateNoWindow <- true
            psi.WorkingDirectory <- cppDir
            use p = Blade.Nullness.startProcess psi
            let o = Blade.Runtime.readToEndOffPool p.StandardOutput
            let e = Blade.Runtime.readToEndOffPool p.StandardError
            if p.WaitForExit(timeoutMs) then (Some p.ExitCode, o.Result, e.Result)
            else
                (try p.Kill(true) with _ -> ())
                (None, o.Result, e.Result)
        let mutable passed = 0
        let mutable failed = 0
        let mutable names = []
        let fail (n: string) (detail: string) =
            failed <- failed + 1
            names <- names @ [ n ]
            resultLine Fail n detail
        let pass (n: string) (detail: string) =
            passed <- passed + 1
            resultLine Pass n detail
        // ---- G51 (round 3, A2): the licensed ROW-VIEW arm's emission. A
        // `where omp` fold whose rows are `reduce(u(i), (+)[, s])` over a stored
        // dense rank-2 array folds each row with ONE blade_fold::sum call over
        // the row's contiguous cells inside the Path B team (no omp simd on the
        // row loop), the seed combined once; BLADE_FOLD_LANES=4 sets K, =0 keeps
        // the previous form, and the repro build never takes it. Pure codegen.
        (let rowSrc (inner: string) =
            "type Y = Idx<521>\ntype X = Idx<509>\n"
            + "let u = method_for(range<Y, X>) <@> lambda(i, j) -> Float64((i * 7 + j * 3) % 11) * 0.25 - 1.0 |> compute\n"
            + $"let s = reduce(method_for(range<Y>) <@> lambda(i) -> {inner}, lambda(p, q) where omp -> p + q, 0.5)\n"
         let rowCases : (string * (string * string) list * string * string list * string list) list =
             [ ("row_view_sum_helper_unseeded", [], rowSrc "reduce(u(i), (+))",
                [ "const double __rv = __rrow[0] + blade_fold::sum<double, 8>((__rrow + 1), (size_t)508);"
                  "#include \"blade_fold_lanes.hpp\"" ],
                [ "BLADE_OMP_SIMD_REDUCTION" ])
               ("row_view_sum_helper_seed_once", [], rowSrc "reduce(u(i), (+), 7.0)",
                [ "const double __rv = (7.0) + blade_fold::sum<double, 8>(__rrow, (size_t)509);" ],
                [ "BLADE_OMP_SIMD_REDUCTION" ])
               ("row_view_sum_helper_k4", [ ("BLADE_FOLD_LANES", "4") ], rowSrc "reduce(u(i), (+))",
                [ "blade_fold::sum<double, 4>((__rrow + 1), (size_t)508)" ], [ "blade_fold::sum<double, 8>" ])
               ("row_view_sum_helper_knob_off", [ ("BLADE_FOLD_LANES", "0") ], rowSrc "reduce(u(i), (+))",
                [], [ "blade_fold::sum<" ])
               ("row_view_sum_helper_not_in_repro", [ ("BLADE_FP_REPRO", "1") ], rowSrc "reduce(u(i), (+))",
                [ "__rslot_s[__i0] = " ], [ "blade_fold::sum<" ]) ]
         for (name, env, src, must, mustNot) in rowCases do
             let pins =
                 ([ "BLADE_FP_REPRO"; "BLADE_FOLD_LANES"; "BLADE_OMP_THREADS"; "BLADE_FOLD_ROW_SLOTS"; "BLADE_TILE_TUNE" ]
                  |> List.filter (fun k -> not (env |> List.exists (fun (p, _) -> p = k)))
                  |> List.map (fun k -> pinEnv k null))
                 @ (env |> List.map (fun (k, v) -> pinEnv k v))
             let r = cppOf false name src
             pins |> List.rev |> List.iter _.Dispose()
             match r with
             | Error e -> fail name e
             | Ok cpp ->
                 let missing = must |> List.filter (fun s -> not (cpp.Contains s))
                 let present = mustNot |> List.filter (fun s -> cpp.Contains s)
                 if not missing.IsEmpty then fail name ($"""generated C++ lacks: {(String.concat " | " missing)}""")
                 elif not present.IsEmpty then fail name ($"""generated C++ unexpectedly contains: {(String.concat " | " present)}""")
                 else pass name "emission as expected")
        let baseFlags = "-std=c++17 -O3 -march=native -fno-math-errno -fwrapv -fopenmp"
        for (mode, extra) in [ ("off", ""); ("fast", "") ] do
            let exe = Path.Combine(work, $"fold_lanes_{mode}{exeExt}")
            let asm = Path.Combine(work, $"fold_lanes_{mode}.s")
            let flags = $"{baseFlags} -ffp-contract={mode}{extra}"
            match runProc "g++" $"{flags} -o \"{exe}\" \"{testSrc}\"" 180000 with
            | Some 0, _, _ ->
                match runProc exe "" 180000 with
                | None, _, _ -> fail $"raw-bit contract={mode}" "test binary TIMED OUT (180s)"
                | Some code, out, err ->
                    let outText = out.Replace("\r\n", "\n")
                    let m = System.Text.RegularExpressions.Regex.Match(outText, @"FOLD LANES TESTS:\s*(\d+)/(\d+)\s*passed")
                    let firstFails =
                        outText.Split('\n') |> Array.filter (fun l -> l.StartsWith "[FAIL]") |> Array.truncate 5
                        |> String.concat " | "
                    if m.Success && code = 0 && m.Groups[1].Value = m.Groups[2].Value then
                        let step =
                            outText.Split('\n') |> Array.tryFind (fun l -> l.StartsWith "vector extensions")
                            |> Option.defaultValue ""
                        pass $"raw-bit contract={mode}" ($"{m.Groups[1].Value}/{m.Groups[2].Value} cases bitwise; {step.Trim()}")
                    elif m.Success then
                        fail $"raw-bit contract={mode}" ($"{m.Groups[1].Value}/{m.Groups[2].Value} passed: {firstFails} {err.Trim()}")
                    else
                        fail $"raw-bit contract={mode}" ($"no summary line (exit {code}): {err.Trim()}")
            | _, o, e -> fail $"raw-bit contract={mode}" ($"compile failed: {(o + e).Trim()}")
            // The assembly census, PER FUNCTION: only the blade_fold:: bodies
            // (mangled `10blade_fold`) are under contract -- the harness's own
            // generator code may fuse freely under =fast.
            match runProc "g++" $"{flags} -S -o \"{asm}\" \"{testSrc}\"" 180000 with
            | Some 0, _, _ ->
                let lines = File.ReadAllLines asm
                let labelRx = System.Text.RegularExpressions.Regex(@"^([A-Za-z_][\w.$]*):")
                let mutable current = ""
                let mutable fmaIn = 0
                let mutable addPd = 0
                let mutable addPs = 0
                for l in lines do
                    let m = labelRx.Match l
                    if m.Success && not (m.Groups[1].Value.StartsWith ".L") then current <- m.Groups[1].Value
                    elif current.Contains "10blade_fold" then
                        if AsmCensus.fused l then fmaIn <- fmaIn + 1
                        if AsmCensus.packedAddF64 l then addPd <- addPd + 1
                        if AsmCensus.packedAddF32 l then addPs <- addPs + 1
                if fmaIn <> 0 then
                    fail $"fused census contract={mode}" ($"{fmaIn} fused instruction(s) inside blade_fold functions (a product was fused into its add)")
                elif addPd < 8 || addPs < 8 then
                    fail $"fused census contract={mode}" ($"only {addPd} packed double / {addPs} packed float adds inside blade_fold functions: the forms did not vectorize")
                else
                    pass $"fused census contract={mode}" ($"0 fused instructions in blade_fold functions; {addPd} packed double, {addPs} packed float adds (rounded product, then add)")
            | _, o, e -> fail $"fused census contract={mode}" ($"-S failed: {(o + e).Trim()}")
        (try Directory.Delete(work, true) with _ -> ())
        printFooter blockName [ $"{passed} passed"; $"{failed} failed" ]
        { Block = blockName; Passed = passed; Failed = failed; Skipped = 0; FailedNames = names }


/// RAW-BIT tests of the vector bodies of eleven math functions (cpp/vecmath_tests.c over the SHIPPED
/// blade_vecmath.h; rule `vector-math`): every entry against the scalar libm, in both contraction modes, as the machine
/// is and with libm's FMA variants taken away (GLIBC_TUNABLES), where the check at start has to refuse the bodies; then
/// what the generator includes, and for which program. The bit tests need g++; without it they are Skipped.
let runVectorMathTests () : BlockResult =
    let blockName = "Vector Math"
    printHeader "Vector Math Functions (raw bits vs the scalar libm)"
    let mutable passed = 0
    let mutable failed = 0
    let mutable skipped = 0
    let mutable names = []
    let pass (n: string) (detail: string) =
        passed <- passed + 1
        resultLine Pass n detail
    let fail (n: string) (detail: string) =
        failed <- failed + 1
        names <- names @ [ n ]
        resultLine Fail n detail
    // ---- the generator: which programs include the header
    (let mapOf (body: string) =
        "type X = Idx<509>\nlet x: Array<Float64 like X> = method_for(range<X>) <@> lambda(i) -> Float64(i) * 0.01 + 0.5 |> compute\n"
        + $"let y = method_for(x) <@> lambda(u) -> {body} |> compute\n"
     let inc = "#include \"blade_vecmath.h\""
     let cases : (string * string option * string * string list * string list) list =
         [ ("vecmath_exp_only", None, mapOf "exp(u)", [ "#define BLADE_VEC_EXP"; inc ], [ "#define BLADE_VEC_LOG"; "#define BLADE_VEC_POW" ])
           ("vecmath_pow_and_sin", None, mapOf "u ^ 1.5 + sin(u)", [ "#define BLADE_VEC_POW"; "#define BLADE_VEC_SIN"; inc ], [ "#define BLADE_VEC_EXP" ])
           ("vecmath_no_call", None, mapOf "sqrt(u) + tan(u)", [], [ inc; "#define BLADE_VEC" ])
           ("vecmath_knob_off", Some "0", mapOf "exp(u)", [ "blade_libm::exp(" ], [ inc; "#define BLADE_VEC" ]) ]
     // Blade's own functions: the default regime (the cases above are the platform libm's, BLADE_MATH=libm)
     let own = "#include \"blade_math.h\""
     let ownCases =
         [ ("math_own_exp", None, mapOf "exp(u)", [ "#define BLADE_MATH_EXP"; own; "blade_own::exp(" ], [ inc; "#define BLADE_MATH_LOG"; "blade_libm::exp(" ])
           ("math_own_pow_beside_tanh", None, mapOf "u ^ 1.5 + tanh(u)", [ "#define BLADE_MATH_POW"; own; "blade_own::fpow("; "#define BLADE_VEC_TANH"; inc ], [ "#define BLADE_VEC_POW" ])
           ("math_own_no_vectors", Some "0", mapOf "exp(u)", [ "#define BLADE_MATH_SCALAR_ONLY"; "#define BLADE_MATH_EXP"; own ], [ inc ])
           ("math_repro_function", None, mapOf "exp(u)" + "function keep(u: Float64) where repro -> Float64 = log(u) + u ^ 1.5\nlet z = method_for(x) <@> keep |> compute\n",
            [ "blade_own::exp("; "blade_libm::log("; "blade_arith::fpow("; "#define BLADE_VEC_LOG" ], [ "blade_own::log("; "blade_own::fpow(" ]) ]
     for (regime, (name, knob, src, must, mustNot)) in (cases |> List.map (fun c -> "libm", c)) @ (ownCases |> List.map (fun c -> "own", c)) do
         let pin = pinEnv "BLADE_VECTOR_MATH" (match knob with Some v -> v | None -> null)
         let pinRegime = pinEnv "BLADE_MATH" regime
         let r = cppOf false name src
         pinRegime.Dispose()
         pin.Dispose()
         match r with
         | Error e -> fail name e
         | Ok cpp ->
             let missing = must |> List.filter (fun s -> not (cpp.Contains s))
             let present = mustNot |> List.filter (fun s -> cpp.Contains s)
             if not missing.IsEmpty then fail name ($"""generated C++ lacks: {(String.concat " | " missing)}""")
             elif not present.IsEmpty then fail name ($"""generated C++ unexpectedly contains: {(String.concat " | " present)}""")
             else pass name "includes as expected")
    // ---- the bits
    let cppDir = Path.Combine(AppContext.BaseDirectory, "cpp")
    let testSrc = Path.Combine(cppDir, "vecmath_tests.c")
    if not capabilities.Value.HasGpp then
        printfn "Skipped: g++ not found (cannot compile the vector math bit tests)."
        skipped <- 1
    else
        let exeExt = if RuntimeInformation.IsOSPlatform(OSPlatform.Windows) then ".exe" else ".out"
        let work = Path.Combine(Path.GetTempPath(), "blade-vecmath-" + Guid.NewGuid().ToString("N"))
        Directory.CreateDirectory(work) |> ignore
        let runProc (exe: string) (args: string) (tunables: string option) =
            let psi = ProcessStartInfo(exe, args)
            psi.RedirectStandardOutput <- true
            psi.RedirectStandardError <- true
            psi.UseShellExecute <- false
            psi.CreateNoWindow <- true
            psi.WorkingDirectory <- cppDir
            (match tunables with Some t -> psi.Environment["GLIBC_TUNABLES"] <- t | None -> ())
            use p = Blade.Nullness.startProcess psi
            let o = Blade.Runtime.readToEndOffPool p.StandardOutput
            let e = Blade.Runtime.readToEndOffPool p.StandardError
            if p.WaitForExit 180000 then (Some p.ExitCode, o.Result, e.Result)
            else
                (try p.Kill(true) with _ -> ())
                (None, o.Result, e.Result)
        for mode in [ "off"; "fast" ] do
            let exe = Path.Combine(work, $"vecmath_{mode}{exeExt}")
            match runProc "g++" $"-x c -std=gnu11 -O3 -march=native -ffp-contract={mode} -fno-math-errno -fno-trapping-math -o \"{exe}\" \"{testSrc}\" -lm" None with
            | Some 0, _, _ ->
                for (what, tunables) in [ ("the machine's libm", None); ("libm without FMA", Some "glibc.cpu.hwcaps=-FMA,-AVX2") ] do
                    let name = $"raw-bit contract={mode}, {what}"
                    match runProc exe "200000" tunables with
                    | Some 0, out, _ when out.Contains "VECTOR MATH TESTS: no vector bodies" -> pass name "no vector bodies on this target: every call is scalar"
                    | Some 0, out, _ when out.Contains "VECTOR MATH TESTS: 0 differing cells" ->
                        let accepted = out.Split('\n') |> Array.tryFind (fun l -> l.StartsWith "accepted:") |> Option.defaultValue ""
                        if tunables.IsSome && accepted.Contains " 1" then
                            fail name $"the check accepted a libm whose bits are others ({accepted.Trim()})"
                        else pass name $"every cell has the scalar bits; {accepted.Trim()}"
                    | code, out, err -> fail name $"exit {code}: {out.Trim()} {err.Trim()}"
            | _, o, e -> fail $"raw-bit contract={mode}" $"compile failed: {(o + e).Trim()}"
        // ---- Blade's own functions (blade_math.h): the lanes against each other, the error against libquadmath, the
        // exact cases; and the F# twin's hash of the same results. One process a function.
        let ownSrc = Path.Combine(cppDir, "blade_math_tests.c")
        let ownDefines = Blade.IR.ownMathNames |> List.map (fun fn -> $" -DBLADE_MATH_{fn.ToUpperInvariant ()}") |> String.concat ""
        let quad = if RuntimeInformation.ProcessArchitecture = Architecture.Arm64 then "" else " -lquadmath"
        let twinHash (fn: string) (seed: uint64) (lo: float) (hi: float) (exponents: float) (n: int) : uint64 =
            let mutable state = seed
            let next () =
                state <- state + 0x9e3779b97f4a7c15UL
                let z = (state ^^^ (state >>> 30)) * 0xbf58476d1ce4e5b9UL
                let z = (z ^^^ (z >>> 27)) * 0x94d049bb133111ebUL
                z ^^^ (z >>> 31)
            let argument (lo: float) (hi: float) =
                let z = next ()
                if lo > hi then BitConverter.UInt64BitsToDouble z
                else
                    let t = (hi - lo) * (float (z >>> 11) * (1.0 / 9007199254740992.0))
                    lo + t
            let mutable h = 0xcbf29ce484222325UL
            for _ in 1 .. n do
                let x = argument lo hi
                let y =
                    match Blade.BladeMath.tryFind fn with
                    | Some f -> f x
                    | None -> Blade.BladeMath.pow x (argument -exponents exponents)
                h <- (h ^^^ (if Double.IsNaN y then 0x7ff8000000000000UL else BitConverter.DoubleToUInt64Bits y)) * 0x100000001b3UL
            h
        // the F# fused multiply-add in integers against the instruction, where this processor has it
        (let mutable state = 80UL
         let next () =
            state <- state + 0x9e3779b97f4a7c15UL
            let z = (state ^^^ (state >>> 30)) * 0xbf58476d1ce4e5b9UL
            let z = (z ^^^ (z >>> 27)) * 0x94d049bb133111ebUL
            z ^^^ (z >>> 31)
         let any () = BitConverter.UInt64BitsToDouble (next ())
         let near (e: int) = Math.ScaleB (1.0 + float (next () >>> 12) / 4503599627370496.0, e) * (if next () &&& 1UL = 0UL then 1.0 else -1.0)
         let mutable other = 0
         for i in 1 .. 1000000 do
            let struct (a, b, c) =
                match i % 3 with
                | 0 -> struct (any (), any (), any ())
                | 1 -> (let a, b = near 0, near 0 in struct (a, b, -a * b * (1.0 + near -50)))
                | _ -> struct (near -500, near (-520 - int (next () % 40UL)), near (-1015 - int (next () % 60UL)))
            let x, y = Blade.BladeMath.softFma a b c, Math.FusedMultiplyAdd (a, b, c)
            if not (x.Equals y) || (x = 0.0 && Double.IsNegative x <> Double.IsNegative y) then other <- other + 1
         if other = 0 then pass "fused multiply-add in integers (F#)" "1000000 triples, the bits of Math.FusedMultiplyAdd"
         else fail "fused multiply-add in integers (F#)" $"{other} of 1000000 triples differ")
        let arguments = 4000000
        for (what, flags) in [ ("this machine", "-march=native -ffp-contract=fast"); ("no fused multiply-add", "-march=x86-64 -ffp-contract=off") ] do
            // (the second build is for the bits alone: fewer arguments, and the C library's fma is slow)
            if what = "this machine" || RuntimeInformation.ProcessArchitecture = Architecture.X64 then
                let n = if what = "this machine" then arguments else arguments / 40
                let exe = Path.Combine(work, "own_" + (if what = "this machine" then "native" else "plain") + exeExt)
                match runProc "g++" $"-x c -std=gnu11 -O2 {flags}{ownDefines} -o \"{exe}\" \"{ownSrc}\"{quad} -lm" None with
                | Some 0, _, _ ->
                    let results =
                        Blade.IR.ownMathNames @ [ "special" ] |> List.toArray
                        |> Array.Parallel.map (fun fn -> fn, runProc exe $"{n} {fn}" None)
                    for (fn, r) in results do
                        let name = $"own {fn}, {what}"
                        match r with
                        | Some 0, out, _ when out.Contains "BLADE MATH TESTS: all as stated" ->
                            let rows = out.Split('\n') |> Array.filter (fun l -> l.Contains " hash ")
                            let after (key: string) (l: string) = ((l.Substring (l.IndexOf (" " + key + " ") + key.Length + 2)).Split(' ')[0]).Trim()
                            let ofHex (t: string) = UInt64.Parse (t, Globalization.NumberStyles.HexNumber)
                            let other =
                                rows |> Array.filter (fun l ->
                                    let d (k: string) = BitConverter.UInt64BitsToDouble (ofHex (after k l))
                                    let e = Double.Parse ((after "exponents" l), Globalization.CultureInfo.InvariantCulture)
                                    twinHash fn (UInt64.Parse ((after "seed" l))) (d "lo") (d "hi") e n <> ofHex (after "hash" l))
                            if other.Length > 0 then fail name $"the F# twin (src/BladeMath.fs) has other bits: {other[0]}"
                            else
                                for l in rows do printfn "      %s" ((l.Split('|')[0]).Trim())
                                pass name $"the bounds hold over {n} arguments a range, every lane has the same bits, and the F# twin's"
                        | code, out, err -> fail name $"exit {code}: {out.Trim()} {err.Trim()}"
                | _, o, e -> fail $"own functions, {what}" $"compile failed: {(o + e).Trim()}"
        // ---- the names: g++ picks a variant by the vector mode of a loop, a remainder a narrower one than its
        // loop. A name the header does not define would come from libmvec, whose values differ, without a word from the
        // linker. So: every vector name the program calls is defined in its own unit, at every width.
        let abiName = System.Text.RegularExpressions.Regex @"_ZGV[bcde][NM]\d+v+_(\w+)"
        let abiLabel = System.Text.RegularExpressions.Regex @"^(_ZGV[bcde][NM]\d+v+_\w+):"
        let anyLabel = System.Text.RegularExpressions.Regex @"^([A-Za-z_][\w.$]*):"
        let program =
            let whole = "exp(u) + log(u) + sin(u) + cos(u) + tanh(u) + sinh(u) + cosh(u) + log10(u) + atan(u) + atan2(u, 0.7) + u ^ 1.7"
            let arms =
                [ "exp(u)", "log(u)"; "sin(u)", "cos(u)"; "tanh(u)", "sinh(u)"; "cosh(u)", "log10(u)"; "atan(u)", "atan2(u, 0.7)"; "u ^ 1.7", "u" ]
                |> List.map (fun (t, f) -> $"(if u > 0.6 then {t} else {f})") |> String.concat " + "
            // remainders 3, 2 and 1 at four lanes, and a loop that is all remainder
            [ for n in [ 1003; 1002; 1001; 7 ] do
                yield $"type X{n} = Idx<{n}>"
                yield $"let x{n}: Array<Float64 like X{n}> = method_for(range<X{n}>) <@> lambda(i) -> 0.2 + Float64(i) * 0.001 |> compute"
                yield $"let w{n} = method_for(x{n}) <@> lambda(u) -> {whole} |> compute"
                yield $"let a{n} = method_for(x{n}) <@> lambda(u) -> {arms} |> compute" ]
            @ [ "let f = method_for(Float32(x1002)) <@> lambda(u) -> exp(u) + sin(u) |> compute"
                "let s = reduce(method_for(x1001) <@> lambda(u) -> log(u) + exp(u), (+))" ]
            |> String.concat "\n"
        for regime in [ "own"; "libm" ] do
            let pin = pinEnv "BLADE_VECTOR_MATH" null
            let pinRegime = pinEnv "BLADE_MATH" regime
            let emitted = cppOf false "vecmath_names" (program + "\n")
            pinRegime.Dispose()
            pin.Dispose()
            match emitted with
            | Error e -> fail "vector names" e
            | Ok cpp ->
                let src = Path.Combine(work, "names.cpp")
                let asm = Path.Combine(work, "names.s")
                File.WriteAllText(src, cpp)
                for flags in [ "-march=native"; "-march=native -mprefer-vector-width=512"; "-march=native -mprefer-vector-width=128"
                               "-march=x86-64-v3"; "-march=x86-64-v4 -mprefer-vector-width=512"; "-march=x86-64-v2" ] do
                    let name = $"vector names, BLADE_MATH={regime}, {flags}"
                    match runProc "g++" $"-std=c++17 -O3 {flags} -ffp-contract=fast -fno-math-errno -fno-trapping-math -fwrapv -fopenmp -I\"{cppDir}\" -S -o \"{asm}\" \"{src}\"" None with
                    | Some 0, _, _ ->
                        let lines = File.ReadAllLines asm
                        let mutable defined = Set.empty
                        let mutable named = Set.empty
                        let mutable called = Set.empty
                        let mutable current = ""
                        for l in lines do
                            let label = anyLabel.Match l
                            if label.Success then
                                current <- label.Groups[1].Value
                                if (abiLabel.Match l).Success then defined <- Set.add current defined
                            elif not (l.TrimStart().StartsWith '.') then
                                for m in abiName.Matches l |> Seq.cast<System.Text.RegularExpressions.Match> do
                                    named <- Set.add m.Value named
                                    if not ((abiName.Match current).Success) then called <- Set.add (m.Groups[1].Value) called
                        let missing = Set.difference named defined
                        let expected =
                            if defined.IsEmpty then Set.empty
                            else
                                Blade.CodeGenExprSupport.vectorMathFunctions
                                |> List.map (fun fn -> if regime = "own" && List.contains fn Blade.IR.ownMathNames then "blade_own_" + fn else fn)
                                |> Set.ofList
                        let list (names: Set<string>) = String.concat ", " names
                        if not missing.IsEmpty then fail name $"called, and left for libmvec to define: {list missing}"
                        elif called <> expected then fail name $"the loops call the vector forms of [{list called}], expected [{list expected}]"
                        elif defined.IsEmpty then pass name "no vector bodies on this target: every call is scalar"
                        else pass name $"{named.Count} vector names called, each defined in the unit ({defined.Count} definitions); all {called.Count} functions reached from the program's loops"
                    | _, o, e -> fail name $"-S failed: {(o + e).Trim()}"
        (try Directory.Delete(work, true) with _ -> ())
    printFooter blockName [ $"{passed} passed"; $"{failed} failed" ]
    { Block = blockName; Passed = passed; Failed = failed; Skipped = skipped; FailedNames = names }


/// The antisym-pair tile (review item M7) and the rank-3 simplex tile (M8):
/// ROUTING pins on the emitted text (pure codegen: the tile call, its schedule
/// knob, the crossovers, the spellings that must decline), then the RAW-BIT
/// gate -- cpp/row_contraction_tile_tests.cpp built twice, -ffp-contract=off
/// (bitwise the emitted serial forms by construction) and =fast (bitwise the
/// one-fma-per-step chains), plus the vfmadd census of each build.
/// `blade test row-tile`; also part of `blade test linalg` and the default
/// suite (beside `syrk-tile`).
let runRowContractionTileTests () : BlockResult =
    let blockName = "Row Contraction Tiles"
    printHeader "Antisym-Pair and Simplex Tiles (routes + raw-bit, both contraction modes)"
    use _ompThreads = pinEnv "BLADE_OMP_THREADS" null
    use _anti = pinEnv "BLADE_ANTISYM_TILE" null
    use _simplex = pinEnv "BLADE_SIMPLEX_TILE" null
    let mutable passed = 0
    let mutable failed = 0
    let mutable names = []
    let fail (n: string) (detail: string) =
        failed <- failed + 1
        names <- names @ [ n ]
        resultLine Fail n detail
    let pass (n: string) (detail: string) =
        passed <- passed + 1
        resultLine Pass n detail
    // ---- routes ----
    let antiSrc (p: int) (n: int) (licence: string) (body: string) =
        $"type P = Idx<{p}>\ntype C = Idx<2>\ntype S = Idx<{n}>\n"
        + "let z = method_for(range<P>, range<C>, range<S>) <@> lambda(i, c, s) -> Float64((i * 5 + c * 3 + s) % 7) - 3.0 |> compute\n"
        + $"let l = method_for(z, z) <@> lambda(a: Array<Float64 like C, S>, b: Array<Float64 like C, S>) where {licence} -> {body} |> compute\n"
    let antiBody = "prodsum(a((0 : C)), b((1 : C))) - prodsum(b((0 : C)), a((1 : C)))"
    let sym3Src (p: int) (n: int) (licence: string) (body: string) =
        $"type V = Idx<{p}>\ntype S = Idx<{n}>\nlet static nn: Int64 = {n}\n"
        + "let x = method_for(range<V>, range<S>) <@> lambda(i, s) -> Float64((i * 7 + s * 3) % 5) - 2.0 |> compute\n"
        + $"let t = method_for(x, x, x) <@> lambda(a: Array<Float64 like S>, b: Array<Float64 like S>, c: Array<Float64 like S>) where {licence} -> {body} |> compute\n"
    let cases : (string * (string * string) list * string * string list * string list) list =
        [ ("antisym_tile_blocked_by_default", [],
           antiSrc 29 11 "anticomm(a, b)" antiBody,
           [ "blade_pgemm::dantisym_tri((size_t)(29), (size_t)(11), z.data, (size_t)0, (size_t)1, nested_array_utilities::pool_base(l.data), 0, (double)(0.0), false, 2, 0, (size_t)0, (size_t)1);"
             "#include \"blade_packed_gemm.hpp\"" ],
           [ "z____i0" ])
          ("antisym_tile_paired_4x4_under_the_knob", [ ("BLADE_ANTISYM_TILE", "4x4") ],
           antiSrc 29 11 "anticomm(a, b)" antiBody,
           [ "dantisym_tri((size_t)(29), (size_t)(11), z.data, (size_t)0, (size_t)1, nested_array_utilities::pool_base(l.data), 0, (double)(0.0), false, 1, 0, (size_t)0, (size_t)1);" ],
           [ "z____i0" ])
          ("antisym_tile_knob_off_keeps_the_nest", [ ("BLADE_ANTISYM_TILE", "0") ],
           antiSrc 29 11 "anticomm(a, b)" antiBody,
           [ "z____i0"; "__i1 < 29 - __i0 - 1" ], [ "dantisym_tri" ])
          // The licence makes the driver call `threaded` (the argument is the
          // request, unchanged). The blocked schedule is the default; anti_g and
          // anti_kc select the whole-chain visit.
          ("antisym_tile_takes_the_omp_licence", [],
           antiSrc 29 11 "anticomm(a, b), omp(a: 1)" antiBody,
           [ "nested_array_utilities::pool_base(l.data), 0, (double)(0.0), true, 2, 0, (size_t)0, (size_t)1);" ], [ "z____i0" ])
          ("antisym_tile_census_under_serial_emission", [ ("BLADE_OMP_THREADS", "1") ],
           antiSrc 29 11 "anticomm(a, b), omp(a: 1)" antiBody,
           [ "[omp] requested but emitted serial"; "(double)(0.0), false, 2, 0, (size_t)0, (size_t)1);" ], [ "z____i0" ])
          ("antisym_tile_under_the_licence_is_blocked_at_any_size", [],
           antiSrc 193 401 "anticomm(a, b), omp(a: 1)" antiBody,
           [ "blade_pgemm::dantisym_tri((size_t)(193), (size_t)(401), z.data, (size_t)0, (size_t)1, nested_array_utilities::pool_base(l.data), 0, (double)(0.0), true, 2, 0, (size_t)0, (size_t)1);" ], [ "z____i0" ])
          ("antisym_tile_team_eligible_row_groups_forced_to_one", [ ("BLADE_TILE_TUNE", "anti_g=1") ],
           antiSrc 193 401 "anticomm(a, b), omp(a: 1)" antiBody,
           [ "(double)(0.0), true, 0, 0, (size_t)0, (size_t)1);" ], [ "z____i0" ])
          ("antisym_tile_scale_divides_the_finished_cell", [],
           antiSrc 29 11 "anticomm(a, b)" ("(" + antiBody + ") / 4.0"),
           [ "pool_base(l.data), 1, (double)(4.0), false, 2, 0, (size_t)0, (size_t)1);" ], [ "z____i0" ])
          // BLADE_TILE_TUNE anti_kc: the sample-block cap rides the call
          // (speed only; the bits are pinned by `blade test row-tile`).
          ("antisym_tile_sample_blocks_under_the_tune_knob", [ ("BLADE_TILE_TUNE", "anti_kc=100") ],
           antiSrc 29 11 "anticomm(a, b)" antiBody,
           [ "pool_base(l.data), 0, (double)(0.0), false, 0, 0, (size_t)100, (size_t)1);" ], [ "z____i0" ])
          // Row-panel groups (BLADE_TILE_TUNE anti_g; unset = 1 for these
          // serial tiles; 0 = the compile-time cache budget: n = 11 -> 4,
          // n = 1001 -> 1) ride
          // the call as its last argument (speed only; the bits are pinned by
          // `blade test row-tile`).
          ("antisym_tile_row_groups_cache_budget_policy", [ ("BLADE_TILE_TUNE", "anti_g=0") ],
           antiSrc 29 11 "anticomm(a, b)" antiBody,
           [ "pool_base(l.data), 0, (double)(0.0), false, 0, 0, (size_t)0, (size_t)4);"; "row groups of 4, per cell" ], [ "z____i0" ])
          ("antisym_tile_row_groups_under_the_tune_knob", [ ("BLADE_TILE_TUNE", "anti_g=2") ],
           antiSrc 29 11 "anticomm(a, b)" antiBody,
           [ "pool_base(l.data), 0, (double)(0.0), false, 0, 0, (size_t)0, (size_t)2);"; "row groups of 2, per cell" ], [ "z____i0" ])
          ("antisym_tile_row_groups_fall_to_one_on_a_long_chain", [ ("BLADE_TILE_TUNE", "anti_g=0") ],
           antiSrc 29 1001 "anticomm(a, b)" antiBody,
           [ "pool_base(l.data), 0, (double)(0.0), false, 0, 0, (size_t)0, (size_t)1);" ], [ "z____i0" ])
          ("antisym_tile_paired_row_groups", [ ("BLADE_ANTISYM_TILE", "4x4"); ("BLADE_TILE_TUNE", "anti_g=8") ],
           antiSrc 29 11 "anticomm(a, b)" antiBody,
           [ "false, 1, 0, (size_t)0, (size_t)8);" ], [ "z____i0" ])
          ("antisym_below_crossover_keeps_the_nest", [],
           antiSrc 23 11 "anticomm(a, b)" antiBody, [ "z____i0" ], [ "dantisym_tri" ])
          ("antisym_reversed_q_operands_decline", [],
           antiSrc 29 11 "anticomm(a, b)" "prodsum(a((0 : C)), b((1 : C))) - prodsum(a((1 : C)), b((0 : C)))",
           [ "z____i0" ], [ "dantisym_tri" ])
          ("antisym_p_plus_negated_q_declines", [],
           antiSrc 29 11 "anticomm(a, b)" "prodsum(a((0 : C)), b((1 : C))) + (-prodsum(b((0 : C)), a((1 : C))))",
           [ "z____i0" ], [ "dantisym_tri" ])
          ("simplex_tile_with_the_cast_divisor", [],
           sym3Src 29 67 "comm(a, b, c)" "prodsum(a, b, c) / Float64(nn)",
           [ "blade_pgemm::dsym3_tri((size_t)(29), (size_t)(67), x.data, nested_array_utilities::pool_base(t.data), 1, (double)("
             "false, (size_t)336, 1);"; "#include \"blade_packed_gemm.hpp\"" ],
           [ "x____i0" ])
          ("simplex_tile_takes_the_omp_licence", [],
           sym3Src 61 11 "comm(a, b, c), omp(a: 1)" "prodsum(a, b, c)",
           [ "dsym3_tri((size_t)(61), (size_t)(11), x.data, nested_array_utilities::pool_base(t.data), 0, (double)(0.0), true, (size_t)336, 1);" ],
           [ "x____i0" ])
          // The edge tiles' kloop (BLADE_TILE_TUNE tri_edge: 1 = live
          // accumulators, the default; 0 = the full 6 x 8) rides the call.
          ("simplex_tile_full_kloop_edges_under_the_tune_knob", [ ("BLADE_TILE_TUNE", "tri_edge=0") ],
           sym3Src 29 67 "comm(a, b, c)" "prodsum(a, b, c)",
           [ "false, (size_t)336, 0);" ], [ "x____i0" ])
          ("simplex_tile_knob_off_keeps_the_nest", [ ("BLADE_SIMPLEX_TILE", "0") ],
           sym3Src 29 67 "comm(a, b, c)" "prodsum(a, b, c)", [ "x____i0" ], [ "dsym3_tri" ])
          ("simplex_below_crossover_keeps_the_nest", [],
           sym3Src 13 201 "comm(a, b, c)" "prodsum(a, b, c)", [ "x____i0" ], [ "dsym3_tri" ])
          ("simplex_inner_level_first_declines", [],
           sym3Src 29 67 "comm(a, b, c)" "prodsum(c, a, b)", [ "x____i0" ], [ "dsym3_tri" ]) ]
    for (name, env, src, must, mustNot) in cases do
        let pins = env |> List.map (fun (k, v) -> pinEnv k v)
        let r = cppOf false name src
        pins |> List.rev |> List.iter _.Dispose()
        match r with
        | Error e -> fail name e
        | Ok cpp ->
            let missing = must |> List.filter (fun s -> not (cpp.Contains s))
            let present = mustNot |> List.filter (fun s -> cpp.Contains s)
            if not missing.IsEmpty then fail name ($"""generated C++ lacks: {(String.concat " | " missing)}""")
            elif not present.IsEmpty then fail name ($"""generated C++ unexpectedly contains: {(String.concat " | " present)}""")
            else pass name "emission as expected"
    // ---- raw bits ----
    let cppDir = Path.Combine(AppContext.BaseDirectory, "cpp")
    let testSrc = Path.Combine(cppDir, "row_contraction_tile_tests.cpp")
    let caps = capabilities.Value
    let mutable skipped = 0
    if not caps.HasGpp then
        printfn "Skipped: g++ not found (cannot compile the C++ tile tests)."
        skipped <- 1
    elif not (File.Exists testSrc) then
        fail "row_contraction_tile_tests.cpp missing" testSrc
    else
        let exeExt = if RuntimeInformation.IsOSPlatform(OSPlatform.Windows) then ".exe" else ".out"
        let work = Path.Combine(Path.GetTempPath(), "blade-row-tile-" + Guid.NewGuid().ToString("N"))
        Directory.CreateDirectory(work) |> ignore
        let runProc (exe: string) (args: string) (timeoutMs: int) =
            let psi = ProcessStartInfo(exe, args)
            psi.RedirectStandardOutput <- true
            psi.RedirectStandardError <- true
            psi.UseShellExecute <- false
            psi.CreateNoWindow <- true
            psi.WorkingDirectory <- cppDir
            // threads that wait at a barrier sleep: spinning ones take the cores from the thread
            // they wait for, and 5 s of work took 100 s on a busy machine
            psi.Environment["OMP_WAIT_POLICY"] <- "passive"
            use p = Blade.Nullness.startProcess psi
            let o = Blade.Runtime.readToEndOffPool p.StandardOutput
            let e = Blade.Runtime.readToEndOffPool p.StandardError
            if p.WaitForExit(timeoutMs) then (Some p.ExitCode, o.Result, e.Result)
            else
                (try p.Kill(true) with _ -> ())
                (None, o.Result, e.Result)
        let baseFlags = "-std=c++17 -O3 -march=native -fno-math-errno -fwrapv -fopenmp"
        for (mode, extra) in tileBuilds testSrc do
            let exe = Path.Combine(work, $"row_tile_{fileTag mode}{exeExt}")
            let asm = Path.Combine(work, $"row_tile_{fileTag mode}.s")
            let flags = $"{baseFlags} {extra}"
            match runProc "g++" $"{flags} -o \"{exe}\" \"{testSrc}\"" 180000 with
            | Some 0, _, _ ->
                match runProc exe "" 300000 with
                | None, _, _ -> fail $"raw-bit contract={mode}" "test binary TIMED OUT (300s)"
                | Some code, out, err ->
                    let outText = out.Replace("\r\n", "\n")
                    let m = System.Text.RegularExpressions.Regex.Match(outText, @"ROW TILE TESTS:\s*(\d+)/(\d+)\s*passed")
                    let firstFails =
                        outText.Split('\n') |> Array.filter (fun l -> l.StartsWith "[FAIL]") |> Array.truncate 5
                        |> String.concat " | "
                    if m.Success && code = 0 && m.Groups[1].Value = m.Groups[2].Value then
                        pass $"raw-bit contract={mode}" ($"{m.Groups[1].Value}/{m.Groups[2].Value} shapes bitwise (antisym 6x8 + 4x4, simplex)")
                    elif m.Success then
                        fail $"raw-bit contract={mode}" ($"{m.Groups[1].Value}/{m.Groups[2].Value} passed: {firstFails} {err.Trim()}")
                    else
                        fail $"raw-bit contract={mode}" ($"no summary line (exit {code}): {err.Trim()}")
            | _, o, e -> fail $"raw-bit contract={mode}" ($"compile failed: {(o + e).Trim()}")
            match runProc "g++" $"{flags} -S -o \"{asm}\" \"{testSrc}\"" 180000 with
            | Some 0, _, _ ->
                let lines = File.ReadAllLines asm
                let anyFma = lines |> Array.filter AsmCensus.fused |> Array.length
                let packedFma = lines |> Array.filter AsmCensus.packedFusedF64 |> Array.length
                if mode.StartsWith "off" then
                    if anyFma = 0 then pass "fused census contract=off" "0 fused instructions in the TU (mul + add, as the serial loops)"
                    else fail "fused census contract=off" ($"{anyFma} fused instruction(s) under -ffp-contract=off")
                else
                    // 12 per step per 6x8 kloop (P, Q, simplex) + 8 per paired 4x4 step
                    if packedFma >= 20 then pass "fused census contract=fast" ($"{packedFma} packed vfmadd (6x8 kloops: 12 per step; paired 4x4: 8)")
                    else fail "fused census contract=fast" ($"only {packedFma} packed vfmadd: the tiles did not contract")
            | _, o, e -> fail $"fused census contract={mode}" ($"-S failed: {(o + e).Trim()}")
        (try Directory.Delete(work, true) with _ -> ())
    printFooter blockName [ $"{passed} passed"; $"{failed} failed" ]
    { Block = blockName; Passed = passed; Failed = failed; Skipped = skipped; FailedNames = names }


/// The four-tier BLAS/LAPACK resolution (docs/plans/plan-toolchain-packaging.md):
/// pure in-process unit checks of `resolveBlasTier` / `blasAvailable` /
/// `lapackAvailable` / `blasFlavor` / `blasBuildFlags`, plus `Toolchain.get`'s
/// env-over-file precedence. No g++, no BLAS runtime, no filesystem beyond a
/// temp prefix -- always runs.
///
/// Every case pins the WHOLE configuration surface (the six variables plus
/// BLADE_TOOLCHAIN_FILE), because the ambient environment on a dev box
/// legitimately carries OPENBLAS_DIR -- one unpinned variable would make
/// these outcomes machine-dependent. BLADE_TOOLCHAIN_FILE is pinned to a
/// NONEXISTENT path rather than null: null would fall back to a
/// blade.toolchain.json beside the test binary, which a configured machine
/// may genuinely have.
let runBlasTierTests () : BlockResult =
    printHeader "BLAS Tier Resolution"
    let mutable passed = 0
    let mutable failed = 0
    let mutable failedNames = []
    let check name cond detail =
        if cond then
            passed <- passed + 1
            resultLine Pass name detail
        else
            failed <- failed + 1
            failedNames <- failedNames @ [name]
            resultLine Fail name detail
    use _a = pinEnv "BLADE_BLAS" null
    use _b = pinEnv "BLADE_BLAS_LINK" null
    use _c = pinEnv "OPENBLAS_DIR" null
    use _d = pinEnv "BLADE_LAPACK_LINK" null
    use _e = pinEnv "BLADE_BLAS_FLAVOR" null
    use _f = pinEnv "BLADE_BLAS_INCLUDE" null
    use _g = pinEnv "BLADE_LAPACK_INCLUDE" null
    use _h = pinEnv "BLADE_TOOLCHAIN_FILE" (Path.Combine(Path.GetTempPath(), "blade_no_such_toolchain.json"))

    // ---- tier selection ----
    check "unconfigured -> TierOff, both gates off"
        (LinAlgPatterns.resolveBlasTier () = LinAlgPatterns.TierOff
         && not (LinAlgPatterns.blasAvailable ())
         && not (LinAlgPatterns.lapackAvailable ()))
        "default-off preserved"
    do
        use _t = pinEnv "OPENBLAS_DIR" "/nonexistent/openblas-prefix"
        check "OPENBLAS_DIR -> TierOpenBlasDir, both gates on"
            (LinAlgPatterns.resolveBlasTier () = LinAlgPatterns.TierOpenBlasDir
             && LinAlgPatterns.blasAvailable ()
             && LinAlgPatterns.lapackAvailable ())
            "prefix shorthand"
    do
        use _t = pinEnv "OPENBLAS_DIR" "/nonexistent/openblas-prefix"
        use _u = pinEnv "BLADE_BLAS" "0"
        check "BLADE_BLAS=0 beats OPENBLAS_DIR -> TierOff"
            (LinAlgPatterns.resolveBlasTier () = LinAlgPatterns.TierOff
             && not (LinAlgPatterns.blasAvailable ()))
            "explicit off wins"
    do
        use _t = pinEnv "BLADE_BLAS" "1"
        check "BLADE_BLAS=1 alone -> TierSystem"
            (LinAlgPatterns.resolveBlasTier () = LinAlgPatterns.TierSystem
             && LinAlgPatterns.lapackAvailable ())
            "bare -lopenblas tier"
        check "TierSystem expansion is bare -lopenblas"
            (LinAlgPatterns.blasBuildFlags true false = (" -DBLADE_HAS_BLAS", " -lopenblas"))
            "exact compile/link halves"
    do
        use _t = pinEnv "BLADE_BLAS_LINK" "-lmkl_rt"
        check "BLADE_BLAS_LINK -> TierExplicit, BLAS on"
            (LinAlgPatterns.resolveBlasTier () = LinAlgPatterns.TierExplicit
             && LinAlgPatterns.blasAvailable ())
            "vendor-neutral tier"
        check "TierExplicit without BLADE_LAPACK_LINK -> LAPACK off"
            (not (LinAlgPatterns.lapackAvailable ()))
            "decoupled: BLIS-style BLAS-only install"
        do
            use _u = pinEnv "BLADE_BLAS" "1"
            check "explicit link beats BLADE_BLAS=1 -> TierExplicit"
                (LinAlgPatterns.resolveBlasTier () = LinAlgPatterns.TierExplicit)
                "tier order"
        do
            use _u = pinEnv "BLADE_LAPACK_LINK" "-llapacke_custom"
            check "TierExplicit with BLADE_LAPACK_LINK -> LAPACK on"
                (LinAlgPatterns.lapackAvailable ())
                "lapack gate follows its own link var"
            let (compileHalf, linkHalf) = LinAlgPatterns.blasBuildFlags true true
            check "explicit expansion: defines + verbatim link, BLAS first"
                (compileHalf.Contains "-DBLADE_HAS_BLAS"
                 && compileHalf.Contains "-DBLADE_HAS_LAPACK"
                 && linkHalf = " -lmkl_rt -llapacke_custom")
                "linker order preserved"
    // ---- flavor define ----
    do
        use _t = pinEnv "BLADE_BLAS_LINK" "-lmkl_rt"
        use _u = pinEnv "BLADE_BLAS_FLAVOR" "MKL"
        let (compileHalf, _) = LinAlgPatterns.blasBuildFlags true false
        check "BLADE_BLAS_FLAVOR=MKL (case-insensitive) -> -DBLADE_BLAS_MKL"
            (LinAlgPatterns.blasFlavor () = LinAlgPatterns.FlavorMkl
             && compileHalf.Contains " -DBLADE_BLAS_MKL")
            "header indirection define"
    do
        use _t = pinEnv "BLADE_BLAS_LINK" "-lopenblas"
        let (compileHalf, _) = LinAlgPatterns.blasBuildFlags true false
        check "flavor unset -> no MKL define"
            (LinAlgPatterns.blasFlavor () = LinAlgPatterns.FlavorOpenBlas
             && not (compileHalf.Contains "BLADE_BLAS_MKL"))
            "default flavor is openblas"
    // ---- include-dir lists (PathSeparator-delimited) ----
    do
        use _t = pinEnv "BLADE_BLAS_LINK" "-lmkl_rt"
        use _u = pinEnv "BLADE_BLAS_INCLUDE" ($"/inc/one{Path.PathSeparator}/inc/two")
        let (compileHalf, _) = LinAlgPatterns.blasBuildFlags true false
        check "BLADE_BLAS_INCLUDE list -> one -I per dir"
            (compileHalf.Contains " -I\"/inc/one\"" && compileHalf.Contains " -I\"/inc/two\"")
            "path-separator split"
    // ---- OPENBLAS_DIR expansion against a real prefix ----
    let tmpPrefix = Path.Combine(Path.GetTempPath(), $"blade_tier_prefix_{(System.Diagnostics.Process.GetCurrentProcess().Id)}")
    do
        try
            // Empty prefix: no library file anywhere -> the -L/-l fallback.
            Directory.CreateDirectory(tmpPrefix) |> ignore
            use _t = pinEnv "OPENBLAS_DIR" tmpPrefix
            let (compileHalf, linkHalf) = LinAlgPatterns.blasBuildFlags true false
            check "OpenBlasDir expansion, no lib present -> -L fallback"
                (compileHalf.Contains (sprintf " -I\"%s\"" (Path.Combine(tmpPrefix, "include")))
                 && linkHalf = sprintf " -L\"%s\" -lopenblas" (Path.Combine(tmpPrefix, "lib")))
                "include + -L/-lopenblas"
            // Now materialize the OS-conventional shared library and expect
            // the DIRECT path link (MinGW links a DLL's export table; ld
            // accepts a .so path verbatim).
            let libDir =
                Path.Combine(tmpPrefix, (if Platforms.os = Platforms.Windows then "bin" else "lib"))
            Directory.CreateDirectory(libDir) |> ignore
            let libPath = Path.Combine(libDir, "libopenblas" + Platforms.sharedLibExtension)
            File.WriteAllText(libPath, "")
            let (_, linkHalf2) = LinAlgPatterns.blasBuildFlags true false
            check "OpenBlasDir expansion, lib present -> direct path link"
                (linkHalf2 = $" \"{libPath}\"" + Platforms.runtimePathArg libPath)
                "Platforms.findSharedLib hit"
        finally
            try Directory.Delete(tmpPrefix, true) with _ -> ()
    // ---- toolchain file: env-over-file precedence ----
    let tmpFile suffix (content: string) =
        let p = Path.Combine(Path.GetTempPath(), $"blade_tier_{suffix}_{(System.Diagnostics.Process.GetCurrentProcess().Id)}.json")
        File.WriteAllText(p, content)
        p
    do
        let fileA = tmpFile "gate_on" "{\"BLADE_BLAS\": \"1\"}"
        try
            use _t = pinEnv "BLADE_TOOLCHAIN_FILE" fileA
            check "toolchain file alone configures the gate"
                (LinAlgPatterns.resolveBlasTier () = LinAlgPatterns.TierSystem)
                "file supplies BLADE_BLAS=1"
            do
                use _u = pinEnv "BLADE_BLAS" "0"
                check "env var beats the toolchain file"
                    (LinAlgPatterns.resolveBlasTier () = LinAlgPatterns.TierOff)
                    "env is live, file is fallback"
        finally
            try File.Delete fileA with _ -> ()
    do
        // Non-string members are skipped and malformed JSON degrades to
        // unconfigured -- a broken toolchain file must never crash a check.
        let fileB = tmpFile "nonstring" "{\"BLADE_BLAS\": 1}"
        let fileC = tmpFile "malformed" "not json at all {"
        try
            do
                use _t = pinEnv "BLADE_TOOLCHAIN_FILE" fileB
                check "non-string JSON member is ignored"
                    (LinAlgPatterns.resolveBlasTier () = LinAlgPatterns.TierOff)
                    "number-valued BLADE_BLAS skipped"
            do
                use _t = pinEnv "BLADE_TOOLCHAIN_FILE" fileC
                check "malformed toolchain file degrades to unconfigured"
                    (LinAlgPatterns.resolveBlasTier () = LinAlgPatterns.TierOff)
                    "no crash, empty map"
        finally
            try File.Delete fileB with _ -> ()
            try File.Delete fileC with _ -> ()

    printFooter "BLAS Tier Resolution" [$"{passed} passed"; $"{failed} failed"]
    { Block = "BLAS Tier Resolution"; Passed = passed; Failed = failed; Skipped = 0; FailedNames = failedNames }

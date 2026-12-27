// blade_portability.hpp
//
// Compiler-portable spellings for the optimization annotations codegen emits
// into generated programs. This header is the ONLY place either spelling is
// chosen; CodeGen.fs emits `BLADE_RESTRICT` / `BLADE_IVDEP` and never the bare
// GCC keyword or pragma.
//
// THE PATTERN (see docs/plan-cpp-perf-exploitation.md, "Round D completion"):
// all compiler-specific syntax in EMITTED code goes through a macro defined
// here. Codegen emits only macro spellings; a new toolchain is a new `#elif`
// branch in this file and zero codegen changes.
//
// WHY THIS EXISTS: Phases 1 and 3 were written against g++ and emitted
// `__restrict__` on peeled row/pool pointers plus `#pragma GCC ivdep` on the
// innermost header. `__restrict__` is not an MSVC keyword, so cl.exe parses
//     double* __restrict__ __fp_R = pool_base(R.data);
// as a declaration of a POINTER VARIABLE NAMED `__restrict__`, then chokes on
// the identifier that follows:
//     error C2373: '__restrict__': redefinition; different type modifiers
//     error C2146: syntax error: missing ';' before identifier '__fp_R'
// and `#pragma GCC ivdep` is `warning C4068: unknown pragma`. Every generated
// program was therefore uncompilable by MSVC, which is what the Windows CUDA
// path uses: Build.compileCudaSplit drives cl.exe through nvcc for BOTH halves
// (one ABI across the two objects), so the host `.cpp` -- the oracle half of
// every cuda differential -- never built and `blade test cuda`'s kernel block
// failed wholesale on Windows. g++ paths were unaffected, which is why this
// survived: nothing on Linux, and no CPU test on Windows (they use g++ too),
// ever compiled a generated `.cpp` with cl.
#pragma once

// ---------------------------------------------------------------------------
// THE g++ 15 / 16 PERMUTATION FAULT (gap G780). The `forwprop` pass of g++ 15.3,
// 16.1 and 16.2 merges the permutations of two butterflies (`x + y, x - y`, twice)
// and can put the merged one ahead of the load it reads: the program computes with
// an undefined register, without a message (`sp.ifft2` at 2 x 3 was the witness).
// The merge is new in GCC 15; 14.2 is right. Its test, can_blend_vec_perm_simplify_seqs_p,
// compares the second input's definition with the first of the two permutations it
// will reuse (v_1_stmt) and not with the other (v_2_stmt).
//
// So the pass is off for every function from here on. A pragma, so that a program
// written by `blade emit` and compiled by hand has it; Build.optFlags passes the
// same option, which also covers the standard headers above this line. Turning off
// the SLP vectorizer instead is not enough (measured: 6 of 30 builds stay wrong with
// 16.2), and a pragma cannot name one instance of the pass.
//
// NO UPPER BOUND: no fixed release is known (2026-12-24). GCC's trunk tests both
// permutations (vec_perm_simplify_seq_v_in_before_p, commit 69a4682, 2026-12-08);
// give the condition an end here and in Build.permutationGuardFlagsFor when a
// release carries that. `-DBLADE_KEEP_FORWPROP` leaves this pragma out: Blade's own
// command line defines it beside the option (gap G1154), and by itself it leaves the
// pass on.
#if defined(__GNUC__) && !defined(__clang__) && __GNUC__ >= 15 && !defined(BLADE_KEEP_FORWPROP)
  #pragma GCC optimize ("no-tree-forwprop")
#endif

// ---------------------------------------------------------------------------
// THE g++ 15.0 to 15.2 ALTERNATING-FMA FAULT (gap G1066, GCC PR 124802, fixed in
// 15.3). With an FMA -march and -ffp-contract=fast (g++'s default), the vector
// form of `a * b - c, a * b + c` took a permuted product for a multiplication and
// computed `(a*b) * (a*b) -+ c`: `sp.fft` at n = 4096 was off by 2000, without a
// message. The pattern is tried under `fast` only, so contraction is `on` here
// (inside one expression, not across statements). Blade's own command line passes
// the same option (Build.contractGuardFlagsFor) or another mode, and defines
// BLADE_KEEP_FP_CONTRACT either way; define it by hand when you compile with
// -ffp-contract=off.
#if defined(__GNUC__) && !defined(__clang__) && __GNUC__ == 15 && __GNUC_MINOR__ < 3 && !defined(BLADE_KEEP_FP_CONTRACT)
  #pragma GCC optimize ("-ffp-contract=on")
#endif

// ---------------------------------------------------------------------------
// BLADE_RESTRICT -- restrict qualifier on a pointer declaration.
//
//  * nvcc's DEVICE pass accepts `__restrict__` regardless of host compiler, and
//    on Windows it also has _MSC_VER defined -- so __CUDA_ARCH__ is tested
//    FIRST, otherwise device code would get MSVC's spelling. (No emitted `.cu`
//    includes this header today; the ordering is the rule, not a live fix.)
//  * MSVC spells it `__restrict` and defines neither __GNUC__ nor __clang__
//    (clang-cl defines both, and takes the GCC spelling below).
//  * An unknown compiler gets nothing. restrict is a pure optimization hint;
//    dropping it costs speed, never correctness.
//
// `#ifndef`-guarded so an explicit `-DBLADE_RESTRICT=...` on a build line wins
// silently rather than colliding; `#pragma once` already makes the header
// itself idempotent.
#ifndef BLADE_RESTRICT
  #if defined(__CUDA_ARCH__)
    #define BLADE_RESTRICT __restrict__
  #elif defined(_MSC_VER) && !defined(__clang__)
    #define BLADE_RESTRICT __restrict
  #elif defined(__GNUC__) || defined(__clang__)
    #define BLADE_RESTRICT __restrict__
  #else
    #define BLADE_RESTRICT
  #endif
#endif

// ---------------------------------------------------------------------------
// BLADE_UNLIKELY(x) -- a branch condition the hot path does not take (the
// private memo's slot flag: true once, at the first executed use, then never).
// A hint only: the value is `x` on every compiler.
#ifndef BLADE_UNLIKELY
  #if defined(__GNUC__) || defined(__clang__)
    #define BLADE_UNLIKELY(x) __builtin_expect(!!(x), 0)
  #else
    #define BLADE_UNLIKELY(x) (x)
  #endif
#endif

// BLADE_COLD_LAMBDA -- written between a lambda's parameter list and its body:
// the lambda runs at most once on a path the hot code does not take (the
// private memo's fill), so it is kept out of line and its caller stays small
// enough to inline. Empty where the attribute has no lambda spelling.
#ifndef BLADE_COLD_LAMBDA
  #if defined(__GNUC__) || defined(__clang__)
    #define BLADE_COLD_LAMBDA __attribute__((noinline, cold))
  #else
    #define BLADE_COLD_LAMBDA
  #endif
#endif

// ---------------------------------------------------------------------------
// BLADE_IVDEP -- "this loop has no loop-carried dependence", emitted on the
// line immediately before a `for` header and nowhere else (an OpenMP construct
// rejects any intervening line between itself and its loop, so at most one of
// the two ever lands on a given header).
//
// It MUST carry `_Pragma` rather than be `#ifdef`'d at the emission site: a
// `#pragma` line cannot be produced by a macro, and `_Pragma` is the only form
// that can. Under GCC it destringizes to exactly the `#pragma GCC ivdep` that
// was emitted before, so preprocessed g++ output is token-identical.
//
// GCC-only on purpose. clang does not implement `GCC ivdep` (its spelling is
// `#pragma clang loop vectorize(assume_safety)`) and MSVC does not either
// (C4068); both already ignored the raw emission, so an empty expansion
// preserves exactly the behaviour they had, minus the warning. Wiring up the
// clang spelling would be a behaviour change, not a port, so it is left to
// whoever measures it -- which is why the two guards differ.
//
// The proof obligation that licenses the assertion is discharged at the
// emission site (CodeGen.fs `ivdepEligible` and the flat-elementwise fast
// path), not here -- this header only picks the spelling.
#ifndef BLADE_IVDEP
  #if defined(__GNUC__) && !defined(__clang__)
    #define BLADE_IVDEP _Pragma("GCC ivdep")
  #else
    #define BLADE_IVDEP
  #endif
#endif

// ---------------------------------------------------------------------------
// BLADE_OMP_PARALLEL_FOR / BLADE_OMP_PARALLEL_FOR_DYNAMIC -- "thread the loop
// that immediately follows", for the INTRINSIC emitters (gram / matmul).
//
// WHY A MACRO AND NOT `#pragma omp parallel for`. The loop-nest emitter can
// write a real `#pragma` line because its output is always statement text on
// its own line. The intrinsic materializers cannot: `materializeInlineForm`
// SPACE-JOINS a form's lines into a single-line IIFE at expression positions
// (the same hazard that forces `/* */` over `//` in those emitters, see
// CodeGen.fs materializeGramForm). A `#pragma` line cannot survive that join,
// and a `#pragma` cannot come out of a macro either -- `_Pragma` is the only
// spelling that is both an expression-position-safe single token sequence and
// a pragma. Same argument as BLADE_IVDEP above.
//
// GATED ON `_OPENMP`, not on a compiler. Build.compileCppWithExtra always
// passes `-fopenmp`, and `#pragma omp` needs no header (only the omp_* RUNTIME
// API does, which is why CodeGen appends `#include <omp.h>` on its own separate
// gate and why these two macros need no include at all). But a generated `.cpp`
// compiled BY HAND without `-fopenmp` must still build, and an unrecognized
// `omp` pragma is a warning (or an error under -Werror) rather than silence --
// so the guard is the standard `_OPENMP` feature macro the compiler defines
// exactly when OpenMP is enabled. Off => empty expansion => serial, correct.
//
// The DYNAMIC variant is for a loop whose per-iteration work shrinks with the
// index (gram's same-array triangular arm); the plain variant is for a balanced
// one. Which is which is decided at the emission site, as with ivdep.
//
// SOUNDNESS is discharged at the emission site, never here: threading the outer
// loop of gram/matmul partitions OUTPUT ROWS, which are disjoint, and leaves
// every output cell's summation order untouched -- it is not a reassociation,
// so the interpreter byte-identity differentials are unaffected.
#ifndef BLADE_OMP_PARALLEL_FOR
  #if defined(_OPENMP)
    #define BLADE_OMP_PARALLEL_FOR _Pragma("omp parallel for")
  #else
    #define BLADE_OMP_PARALLEL_FOR
  #endif
#endif

#ifndef BLADE_OMP_PARALLEL_FOR_DYNAMIC
  #if defined(_OPENMP)
    #define BLADE_OMP_PARALLEL_FOR_DYNAMIC _Pragma("omp parallel for schedule(dynamic)")
  #else
    #define BLADE_OMP_PARALLEL_FOR_DYNAMIC
  #endif
#endif

// ---------------------------------------------------------------------------
// BLADE_OMP_SIMD_REDUCTION(spec) -- "vectorize the loop that immediately
// follows, accumulating into `acc` through `op`", where `spec` is an OpenMP
// reduction-spec such as `+:__ps`. This is the BLADE_FP_REASSOC accumulation
// form (CodeGen.fs `fpReassocSimdStmts`): the knob's licence to reassociate a
// serial floating-point accumulation chain, spent by handing the chain to the
// vectorizer instead of by hand-interleaving named lane accumulators.
//
// NO THREADS. `omp simd` is a SIMD construct, not a worksharing one: it creates
// no team, so it is legal inside an already-parallel region (where the emitters
// routinely land -- the comm-triangular covariance loop) and adds nothing to a
// serial one but vector width.
//
// PARAMETERIZED, so unlike the two macros above it cannot be a fixed _Pragma:
// the operator and the accumulator's name are both emission-site facts. The
// two-step stringize is the standard idiom (`_Pragma` takes a string literal;
// `#__VA_ARGS__` makes one out of the argument's tokens). VARIADIC, because a
// fused fold / reduction join names SEVERAL accumulators in one list
// (`+:s_0, s_1, s_2`) and the commas would otherwise split the argument; one
// operator per clause, which the emitter guarantees (`fusedFoldSimdPlan`).
//
// THE DEFAULT FORM since 2026-10-17: every licensed fold takes it (or the
// K-lane form) unless the build is BLADE_FP_REPRO=1.
//
// GATED ON OpenMP 4.0 (`_OPENMP >= 201307`), not merely on `_OPENMP`: `simd`
// entered the standard in 4.0, and MSVC's `/openmp` is still 2.0 (`_OPENMP` =
// 200203), where `#pragma omp simd` is an unknown-pragma diagnostic. Under a
// pre-4.0 OpenMP -- or none -- the expansion is EMPTY and the loop below runs
// as the ordinary serial accumulation, which is correct, just unvectorized.
// Same argument as BLADE_IVDEP: the header picks the spelling, the emission
// site discharges the licence (`foldReorderLicensed` + the knob).
#ifndef BLADE_OMP_SIMD_REDUCTION
  #if defined(_OPENMP) && (_OPENMP >= 201307)
    #define BLADE_OMP_SIMD_PRAGMA_(...) _Pragma(#__VA_ARGS__)
    #define BLADE_OMP_SIMD_REDUCTION(...) BLADE_OMP_SIMD_PRAGMA_(omp simd reduction(__VA_ARGS__))
  #else
    #define BLADE_OMP_SIMD_REDUCTION(...)
  #endif
#endif

// ---------------------------------------------------------------------------
// The LOOP-NEST constructs whose clauses postdate OpenMP 2.0:
//
//   BLADE_OMP_PARALLEL_FOR_COLLAPSE(n)        omp parallel for collapse(n)
//   BLADE_OMP_PARALLEL_FOR_SIMD               omp parallel for simd
//   BLADE_OMP_SIMD                            omp simd
//   BLADE_OMP_PARALLEL_FOR_SIMD_REDUCTION(s)  omp parallel for simd reduction(s)
//
// Emitted on the line before a `for` header, exactly where the raw `#pragma`
// lines used to go (the pragma spelling is the header's choice, never the
// emitter's -- the rule this file exists for). `collapse` and unsigned
// (`size_t`) loop variables are OpenMP 3.0 (`_OPENMP >= 200805`); `simd` is
// 4.0 (`201307`). Each form DEGRADES to the strongest construct the
// implementation has, and every degradation is sound because the emission
// site's licence covers the stronger form:
//
//   * collapse(n) -> no expansion below 3.0. The collapsed levels are a
//     rectangular, fully licensed prefix; without collapse the nest simply
//     runs serially, which is the pre-3.0 reading of a size_t loop anyway.
//   * parallel for simd / ... reduction(s) -> the same without `simd` on a
//     3.0 implementation (one team over disjoint iterations, the reduction
//     keeping its licensed reassociation), nothing below it.
//   * simd -> nothing below 4.0 (the loop runs as the ordinary serial loop).
//
// No OpenMP at all (a generated `.cpp` compiled by hand without -fopenmp, or
// cl.exe's host half of the CUDA path) is the empty expansion throughout:
// serial and correct, instead of an unknown-pragma diagnostic per loop.
#if defined(_OPENMP) && (_OPENMP >= 200805)
  #define BLADE_OMP_PRAGMA_(x) _Pragma(#x)
#endif

// BLADE_OMP_PARALLEL_FOR_DYNAMIC_ROWS(rows) / _IF(rows, condition) -- "thread
// the loop over `rows` rows of unequal work". The same dynamic schedule as
// BLADE_OMP_PARALLEL_FOR_DYNAMIC, but a thread claims a run of neighbouring rows
// (blade_omp_row_chunk, below) and not one row: with short rows the claims, one
// atomic operation each, and the cache lines that neighbouring results share cost
// more than the work. A million rows of 4 cells took 2.5 times the serial time at
// one thread and got slower with every further one.
// G503: _IF is the metadata-priced ragged/grouped traversal, no active worker
// team below the cutoff. Keep the macros empty in builds without OpenMP.
#ifndef BLADE_OMP_PARALLEL_FOR_DYNAMIC_ROWS
  #if defined(_OPENMP) && (_OPENMP >= 200805)
    #define BLADE_OMP_PARALLEL_FOR_DYNAMIC_ROWS(rows) BLADE_OMP_PRAGMA_(omp parallel for schedule(dynamic, blade_omp_row_chunk(rows)))
  #else
    #define BLADE_OMP_PARALLEL_FOR_DYNAMIC_ROWS(rows)
  #endif
#endif
#ifndef BLADE_OMP_PARALLEL_FOR_DYNAMIC_IF
  #if defined(_OPENMP) && (_OPENMP >= 200805)
    #define BLADE_OMP_PARALLEL_FOR_DYNAMIC_IF(rows, condition) BLADE_OMP_PRAGMA_(omp parallel for schedule(dynamic, blade_omp_row_chunk(rows)) if(condition))
  #else
    #define BLADE_OMP_PARALLEL_FOR_DYNAMIC_IF(rows, condition)
  #endif
#endif

#ifndef BLADE_OMP_PARALLEL_FOR_COLLAPSE
  #if defined(_OPENMP) && (_OPENMP >= 200805)
    #define BLADE_OMP_PARALLEL_FOR_COLLAPSE(n) BLADE_OMP_PRAGMA_(omp parallel for collapse(n))
  #else
    #define BLADE_OMP_PARALLEL_FOR_COLLAPSE(n)
  #endif
#endif

#ifndef BLADE_OMP_PARALLEL_FOR_SIMD
  #if defined(_OPENMP) && (_OPENMP >= 201307)
    #define BLADE_OMP_PARALLEL_FOR_SIMD _Pragma("omp parallel for simd")
  #elif defined(_OPENMP) && (_OPENMP >= 200805)
    #define BLADE_OMP_PARALLEL_FOR_SIMD _Pragma("omp parallel for")
  #else
    #define BLADE_OMP_PARALLEL_FOR_SIMD
  #endif
#endif

#ifndef BLADE_OMP_SIMD
  #if defined(_OPENMP) && (_OPENMP >= 201307)
    #define BLADE_OMP_SIMD _Pragma("omp simd")
  #else
    #define BLADE_OMP_SIMD
  #endif
#endif

// ---------------------------------------------------------------------------
// BLADE_IVDEP_WIDE(n) / BLADE_OMP_SIMD_WIDE(n) / BLADE_OMP_PARALLEL_FOR_SIMD_WIDE(n) /
// BLADE_OMP_PARALLEL_FOR_WIDE(n) -- the four annotations of a map's loop, with 512-bit vectors asked for
// (`n` cells, 64 bytes). Under -march=native g++ prefers 256-bit vectors on
// every Intel CPU; `simdlen` is the one spelling it honours for a single loop.
// The emitter picks the loops (CodeGenLoopNest.fs: long, unit stride); this
// header picks the targets: AVX512-BF16 stands for the CPUs without the large
// clock drop of the first AVX-512 generations (Sapphire Rapids, Zen 4 and
// later). Only Emerald Rapids is measured. Everywhere else, and with
// BLADE_VECTOR_WIDTH=256 (which emits the plain forms), nothing changes.
// `omp simd` claims what `ivdep` claims here: one write an iteration, to a
// pool the loop does not read. The cell loops of recurrences claim it by the
// planner's proof (OptimizePlans: SliceCells, FrontInteriors): they read the
// buffer they write, but never a cell another iteration of the loop writes.
// The values do not depend on the width: a map has no accumulator.
#if defined(__GNUC__) && !defined(__clang__) && defined(__AVX512BF16__) && defined(_OPENMP) && (_OPENMP >= 201307)
  #define BLADE_IVDEP_WIDE(n) BLADE_OMP_PRAGMA_(omp simd simdlen(n))
  #define BLADE_OMP_SIMD_WIDE(n) BLADE_OMP_PRAGMA_(omp simd simdlen(n))
  #define BLADE_OMP_PARALLEL_FOR_SIMD_WIDE(n) BLADE_OMP_PRAGMA_(omp parallel for simd simdlen(n))
  #define BLADE_OMP_PARALLEL_FOR_WIDE(n) BLADE_OMP_PRAGMA_(omp parallel for simd simdlen(n))
#else
  #define BLADE_IVDEP_WIDE(n) BLADE_IVDEP
  #define BLADE_OMP_SIMD_WIDE(n) BLADE_OMP_SIMD
  #define BLADE_OMP_PARALLEL_FOR_SIMD_WIDE(n) BLADE_OMP_PARALLEL_FOR_SIMD
  #define BLADE_OMP_PARALLEL_FOR_WIDE(n) BLADE_OMP_PARALLEL_FOR
#endif

// The vector pass of a replayed block (check-replay v1): independent cells and
// one flag, `__bad`, or-ed over them. The second form asks for `n` cells of 512 bits.
#if defined(_OPENMP) && (_OPENMP >= 201307)
  #define BLADE_OMP_SIMD_QUIET BLADE_OMP_PRAGMA_(omp simd reduction(|:__bad))
#else
  #define BLADE_OMP_SIMD_QUIET
#endif
#if defined(__GNUC__) && !defined(__clang__) && defined(__AVX512BF16__) && defined(_OPENMP) && (_OPENMP >= 201307)
  #define BLADE_OMP_SIMD_QUIET_WIDE(n) BLADE_OMP_PRAGMA_(omp simd simdlen(n) reduction(|:__bad))
#else
  #define BLADE_OMP_SIMD_QUIET_WIDE(n) BLADE_OMP_SIMD_QUIET
#endif

#ifndef BLADE_OMP_PARALLEL_FOR_SIMD_REDUCTION
  #if defined(_OPENMP) && (_OPENMP >= 201307)
    #define BLADE_OMP_PARALLEL_FOR_SIMD_REDUCTION(spec) BLADE_OMP_PRAGMA_(omp parallel for simd reduction(spec))
  #elif defined(_OPENMP) && (_OPENMP >= 200805)
    #define BLADE_OMP_PARALLEL_FOR_SIMD_REDUCTION(spec) BLADE_OMP_PRAGMA_(omp parallel for reduction(spec))
  #else
    #define BLADE_OMP_PARALLEL_FOR_SIMD_REDUCTION(spec)
  #endif
#endif

// ---------------------------------------------------------------------------
// BLADE_OMP_PARALLEL_NUM_THREADS(n) and blade_omp_get_{max_threads,
// num_threads, thread_num}() -- the explicit TEAM the comm-licensed Path-B
// folds open (CodeGenBinding's contiguous per-thread partials, the loop
// nest's fold-combine region): request `n` threads, read back the team the
// region actually got and each thread's id.
//
// These were the last raw `#pragma omp parallel` lines and unguarded omp_*
// calls in emitted code. A generated `.cpp` compiled without OpenMP (by
// hand, or cl.exe's host half of a CUDA build) then met an unknown pragma
// and an omp_get_max_threads it could not link. Under no OpenMP the region
// is the empty expansion and the queries answer the serial team -- one
// thread, id 0 -- so the same code runs as ONE chunk covering the whole
// range, combined exactly as the threaded form combines a one-thread team.
// `parallel num_threads` is OpenMP 2.0, so `_OPENMP` alone gates it.
#ifndef BLADE_OMP_PARALLEL_NUM_THREADS
  #if defined(_OPENMP)
    #define BLADE_OMP_NT_PRAGMA_(x) _Pragma(#x)
    #define BLADE_OMP_PARALLEL_NUM_THREADS(n) BLADE_OMP_NT_PRAGMA_(omp parallel num_threads(n))
  #else
    #define BLADE_OMP_PARALLEL_NUM_THREADS(n)
  #endif
#endif
#if defined(_OPENMP)
  #include <omp.h>
  inline int blade_omp_get_max_threads() { return omp_get_max_threads(); }
  inline int blade_omp_get_num_threads() { return omp_get_num_threads(); }
  inline int blade_omp_get_thread_num() { return omp_get_thread_num(); }
#else
  inline int blade_omp_get_max_threads() { return 1; }
  inline int blade_omp_get_num_threads() { return 1; }
  inline int blade_omp_get_thread_num() { return 0; }
#endif
#include <cstddef>
// The rows a thread claims at once under a dynamic schedule: 64 claims a thread
// over the loop, so a run is at most 1/64 of a thread's even share of the rows,
// and single rows below 64 a thread.
inline size_t blade_omp_row_chunk(size_t rows) {
    const size_t run = rows / (64 * (size_t)blade_omp_get_max_threads());
    return run > 1 ? run : 1;
}

// ---------------------------------------------------------------------------
// BLADE_REPRO_FN -- the `where repro` discharge on an emitted function
// definition: the body's floating-point operation sequence is the source's
// (no FMA contraction), and the function is never re-inlined into a caller
// compiled under the contraction licence (`-ffp-contract=fast` on the
// shipping flag line), where the caller's licence would re-fuse it.
//
// GCC carries per-function optimization overrides through the `optimize`
// attribute; measured on ucrt64 g++ at -O3 -march=native -ffp-contract=fast:
// the attributed twin of `a + b * c` emits mul+add where the bare one emits
// vfmadd. Clang ignores `optimize` (noinline still holds; the memcheck
// profile compiles Debug, where contraction is off anyway) and MSVC gets
// `__declspec(noinline)` (the MSVC lane exists for CUDA hosts; repro x cuda
// is refused upstream). The emission site is genFuncDef/genForwardDecls; the
// licence-side vetoes (fold reorder, BLAS routing) are the compiler's.
// BLADE_ONE_BODY -- the attribute of a lambda that must be ONE compiled body
// at every call site (provider-sink-stream v1: the validation pass and the
// write pass call the same block filler, so -ffp-contract=fast cannot contract
// the kernel differently per call context). noinline keeps it out of each
// caller; noclone keeps GCC's IPA-CP from specializing a copy per site.
#ifndef BLADE_ONE_BODY
  #if defined(__clang__)
    #define BLADE_ONE_BODY __attribute__((noinline))
  #elif defined(__GNUC__)
    #define BLADE_ONE_BODY __attribute__((noinline, noclone))
  #else
    #define BLADE_ONE_BODY
  #endif
#endif

#ifndef BLADE_REPRO_FN
  #if defined(__clang__)
    #define BLADE_REPRO_FN __attribute__((noinline))
  #elif defined(__GNUC__)
    #define BLADE_REPRO_FN __attribute__((noinline, optimize("-ffp-contract=off")))
  #elif defined(_MSC_VER)
    #define BLADE_REPRO_FN __declspec(noinline)
  #else
    #define BLADE_REPRO_FN
  #endif
#endif

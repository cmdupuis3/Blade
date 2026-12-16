// Blade `rand` module runtime -- deterministic, cross-compiler-stable RNG.
//
// The `rand` module cannot be expressed in Blade source (the language has no
// unsigned integers and no bitwise operators), so the compiler emits calls into
// this header. std::mt19937_64 supplies the raw 64-bit stream (bit-exact per the
// C++ standard, identical across libstdc++/libc++/MSVC); the [0,1) mapping and
// the normal transform are implemented HERE rather than via std::uniform_real_
// distribution / std::normal_distribution (both implementation-defined), so a
// corpus EXPECT pinned once stays valid on any toolchain.
//
// API surface (called from generated main()):
//   blade_rand::uniform    (double* out, size_t n, int64_t key)                  -- U[0,1)
//   blade_rand::normal     (double* out, size_t n, int64_t key)                  -- N(0,1)
//   blade_rand::exponential(double* out, size_t n, int64_t key, double rate)     -- Exp(rate)
//   blade_rand::gamma      (double* out, size_t n, int64_t key, double sh, double rt)
//   blade_rand::poisson    (double* out, size_t n, int64_t key, double lam)
//   blade_rand::bernoulli  (double* out, size_t n, int64_t key, double p)
//   blade_rand::beta       (double* out, size_t n, int64_t key, double a, double b)
//   blade_rand::categorical(int64_t* out, size_t n, int64_t key, const double* w, size_t k)
//
// INDEXED (`_at`) FAMILIES -- the same eight transforms addressed per SAMPLE
// instead of sequenced per fill (docs/plans/plan-fortran-killer-2.md section 5):
//   blade_rand::uniform_at    (double* out, size_t n, int64_t key, int64_t stream, int64_t offset)
//   blade_rand::normal_at     (..., int64_t key, int64_t stream, int64_t offset)
//   blade_rand::exponential_at(..., key, stream, offset, double rate)   and so on for gamma / poisson /
//   bernoulli / beta, and categorical_at(int64_t* out, n, key, stream, offset, const double* w, size_t k).
// Cell i of the fill is sample `offset + i`, and its value is a pure function of the ADDRESS
// (algorithm philox4x32-10 v1, key, stream, sample, draw counter): the same sample drawn whole, in
// uneven chunks, in any chunk order or as a subrange is the same bits. See `philox_stream`.
//
// ELEMENT TYPE. Every fill EXCEPT `categorical` writes `double`, including the
// two integer-valued families (poisson counts, bernoulli 0/1). That is
// deliberate: one `double*` out-pointer contract keeps the codegen seam
// (genRandGenBinding allocates a dense Float64 pool and hands over pool_base)
// and the interpreter mirror (RandMirror's `float[]`) uniform across those
// families, at the cost of an exactly-representable integer round-trip. Counts
// below 2^53 are exact, so nothing is lost numerically there.
//
// `categorical` is the exception, and writes `int64_t`. Its output is not a
// measurement that happens to be integral -- it is a SUBSCRIPT, and the whole
// point of drawing it is to index the array the weights came from. A Float64
// index would need a coercion the rand surface does not have, so this family
// carries its own out-pointer type. The seam that made this cheap is that
// codegen was already element-type-generic: genRandGenBinding allocates
// `Array<elemTypeToCpp(ElemType), rank>`, so the checker choosing
// `IRTScalar ETInt64` for this one family is what selects an `int64_t` pool,
// and the fill signature follows. The interpreter mirror correspondingly
// returns `int64[]` into an SInt store rather than `float[]`/SFloat.
//
// PARAMETERS are runtime doubles: the Blade surface accepts any Float64-typed
// expression for rate/shape/lam/p/a/b (only the SHAPE must be static). They are
// passed after the key so the (out, n, key) prefix stays identical everywhere.
// `categorical` instead takes an ARRAY parameter -- a pointer to the rank-1
// Float64 weights pool plus its (static, checker-pinned) length -- passed in
// the same position, after the key.
//
// `key` is the stream key: same key => same sequence; nearby keys decorrelate
// (SplitMix64 finalizer). The key-first signature is the seam for a future
// counter-based (Philox-style) backend -- only these function bodies change.
//
// EVERY transform below is hand-rolled and consumes the per-call mt19937_64
// stream STRICTLY SEQUENTIALLY, one `next_uniform`/`next_normal` at a time, with
// no buffering, no caching and no std::*_distribution anywhere. That is what
// lets src/Interp/RandMirror.fs replicate each draw operation-for-operation and
// keeps interpreter output byte-identical to the compiled binary's. Rejection
// loops are legal (and used by `gamma`) precisely because the accept/reject
// decision is itself a deterministic function of the stream.
#pragma once
#include <cstdint>
#include <cstddef>
#include <cmath>
#include <limits>
#include <random>
#include <vector>
// The transcendentals below go through blade_runtime.hpp's no-fold
// barrier (blade_libm_log & co.), like every user-visible intrinsic: a
// sampler inlined with a literal parameter (`r.poisson(k, n, 4.0)`) would
// otherwise let g++ fold `std::exp(-lam)` through MPFR at compile time,
// while the interpreter mirror (RandMirror.fs) calls the run-time libm.
// sqrt stays std:: (correctly rounded, so a fold IS the run-time value).
#include "blade_runtime.hpp"

namespace blade_rand {

// SplitMix64 finalizer: decorrelates nearby keys before seeding the engine.
inline uint64_t mix64(uint64_t z) {
    z += 0x9E3779B97F4A7C15ULL;
    z = (z ^ (z >> 30)) * 0xBF58476D1CE4E5B9ULL;
    z = (z ^ (z >> 27)) * 0x94D049BB133111EBULL;
    return z ^ (z >> 31);
}

// Top 53 bits of a 64-bit word, scaled to [0, 1). Explicit casts keep the
// int->double conversion clear of -Werror=narrowing / -Werror=float-conversion.
inline double bits_to_unit(uint64_t x) {
    return static_cast<double>(x >> 11) * (1.0 / 9007199254740992.0); // 2^-53
}

template <class G> inline double next_uniform(G& g) {
    return bits_to_unit(g());
}

// Box-Muller (our own; NOT std::normal_distribution). Two uniforms -> one
// standard normal. u1 is floored away from 0 so log(u1) stays finite.
template <class G> inline double next_normal(G& g) {
    const double two_pi = 6.283185307179586476925286766559;
    double u1 = next_uniform(g);
    double u2 = next_uniform(g);
    if (u1 < (1.0 / 9007199254740992.0)) u1 = (1.0 / 9007199254740992.0);
    return std::sqrt(-2.0 * blade_libm_log(u1)) * blade_libm_cos(two_pi * u2);
}

// Exp(rate) by inverse CDF: -log(1-u)/rate. ONE uniform per draw. u in [0,1)
// => 1-u in (0,1], so log() is finite without a floor (the u==0 endpoint that
// would be the singular one is unreachable from the OPEN end of the interval).
template <class G> inline double next_exponential(G& g, double rate) {
    double u = next_uniform(g);
    return -blade_libm_log(1.0 - u) / rate;
}

// Gamma(shape, 1) for shape >= 1 -- Marsaglia-Tsang (2000) squeeze. Each
// iteration consumes one normal (= two uniforms) and, when v > 0, one further
// uniform; a v <= 0 rejection consumes ONLY the normal and retries. The cheap
// polynomial squeeze is tried first and the log test is the fallback, exactly
// as published. This ordering is part of the mirror contract: RandMirror.fs
// must branch on the same conditions in the same sequence or the two streams
// desynchronize after the first rejection.
template <class G> inline double next_gamma_ge1(G& g, double shape) {
    const double d = shape - (1.0 / 3.0);
    const double c = 1.0 / std::sqrt(9.0 * d);
    for (;;) {
        double x = next_normal(g);
        double v = 1.0 + c * x;
        if (v <= 0.0) continue;
        v = v * v * v;
        double u = next_uniform(g);
        double x2 = x * x;
        if (u < 1.0 - 0.0331 * x2 * x2) return d * v;
        if (blade_libm_log(u) < 0.5 * x2 + d * (1.0 - v + blade_libm_log(v))) return d * v;
    }
}

// Gamma(shape, rate) for any shape > 0, rate > 0. shape < 1 uses the standard
// Marsaglia-Tsang BOOST: draw Gamma(shape+1, 1) and scale by u^(1/shape). Draw
// order is gamma-THEN-uniform (the mirror replicates it verbatim). `rate` is an
// inverse-scale, applied last by division.
template <class G> inline double next_gamma(G& g, double shape, double rate) {
    if (shape < 1.0) {
        double gg = next_gamma_ge1(g, shape + 1.0);
        double u = next_uniform(g);
        return gg * blade_libm_pow(u, 1.0 / shape) / rate;
    }
    return next_gamma_ge1(g, shape) / rate;
}

// Poisson(lam): two routes, split at kPoissonKnuthMaxLam.
//
//   lam <  kPoissonKnuthMaxLam  Knuth's product-of-uniforms (next_poisson_knuth):
//                               multiply U[0,1) draws until the running product
//                               drops to or below e^-lam; the number of
//                               multiplications after the first is the variate.
//   lam >= kPoissonKnuthMaxLam  Hormann's PTRS transformed rejection
//                               (next_poisson_ptrs).
//
// WHY TWO ROUTES. Knuth's comparison `p <= L` is exact-in-distribution only
// while p and L = e^-lam are NORMAL doubles. e^-lam is subnormal past lam ~708
// and exactly +0 past ~745, and the running product reaches +0 after ~745
// multiplications whatever lam is -- so for lam = 1000 and lam = 10000 the old
// single route returned the SAME draws (~740-780, the underflow step count), a
// confirmed wrong answer (plan-fortran-killer-2.md appendix B). The product
// route is kept for the lam it serves correctly and the rejection route
// covers the rest.
//
// WHY THE SPLIT SITS AT 10. Hormann derived the PTRS constants for mu >= 10
// (the paper's stated domain), and numpy switches at exactly that bound. Below
// it Knuth costs at most ~11 uniforms per draw with no libm call, so it is the
// cheaper route AND exact; above it PTRS costs ~2.2 uniforms plus a sqrt and
// two logs of setup per fill, independent of lam, where Knuth's O(lam) product
// would already be paying more. The split was first placed at 500 to keep
// every then-pinned draw; the pins were re-evaluated instead (2026-09-06) so
// the cost crossover wins. The constant is the one place to move it, in
// lockstep with the mirror.
//
// TERMINATION of the product route: for lam < 10, L is a normal double and
// `p <= L` fires after finitely many steps with probability 1. lam == 0
// gives L == 1.0 and terminates on the first draw with k == 0, which is
// correct. The route is never entered for the lam where its product would
// underflow (that needs lam in the hundreds).
constexpr double kPoissonKnuthMaxLam = 10.0;

template <class G> inline double next_poisson_knuth(G& g, double lam) {
    const double L = blade_libm_exp(-lam);
    double p = 1.0;
    double k = 0.0;
    for (;;) {
        p *= next_uniform(g);
        if (p <= L) return k;
        k += 1.0;
    }
}

// The PTRS route's arithmetic has `a * b + c` shapes (the k formula, the
// loggam series) that g++ would contract into FMAs under the shipping
// `-ffp-contract=fast`. RyuJIT never contracts, so a fused multiply-add here
// would desynchronize the interpreter mirror at a floor()/comparison knife
// edge -- rare, but the contract is byte identity, not "usually". GCC carries
// the override as a function attribute (blade_portability.hpp's BLADE_REPRO_FN
// uses the same mechanism; noinline because GCC will not inline across
// differing optimize options anyway). Clang honours the standard pragma
// inside the bodies below; MSVC's default is no contraction.
#if defined(__GNUC__) && !defined(__clang__)
  #define BLADE_RAND_NO_CONTRACT __attribute__((noinline, optimize("-ffp-contract=off")))
#else
  #define BLADE_RAND_NO_CONTRACT
#endif
#if defined(__clang__)
  #define BLADE_RAND_FP_CONTRACT_OFF_BODY _Pragma("STDC FP_CONTRACT OFF")
#else
  #define BLADE_RAND_FP_CONTRACT_OFF_BODY
#endif

// log(Gamma(x)) for the PTRS acceptance test, x >= 1. numpy's `loggam`
// (Zhang & Jin, Computation of Special Functions, section 3.1.2): shift x up
// to >= 7, Stirling series with ten Bernoulli terms, shift back down.
// Written out in plain sequential arithmetic -- NOT std::lgamma, whose mingw
// and ucrt implementations are different functions (see blade_runtime.hpp's
// lgamma note) -- so RandMirror.fs can run the identical statements.
// 0.9189385332046727 = log(2*pi) / 2, a literal on both sides.
BLADE_RAND_NO_CONTRACT inline double poisson_loggam(double x) {
    BLADE_RAND_FP_CONTRACT_OFF_BODY
    static const double a[10] = {
        8.333333333333333e-02, -2.777777777777778e-03,
        7.936507936507937e-04, -5.952380952380952e-04,
        8.417508417508418e-04, -1.917526917526918e-03,
        6.410256410256410e-03, -2.955065359477124e-02,
        1.796443723688307e-01, -1.39243221690590e+00 };
    if (x == 1.0 || x == 2.0) return 0.0;
    double x0 = x;
    int n = 0;
    if (x <= 7.0) {
        n = static_cast<int>(7.0 - x);
        x0 = x + static_cast<double>(n);
    }
    const double x2 = 1.0 / (x0 * x0);
    double gl0 = a[9];
    for (int k = 8; k >= 0; --k) gl0 = gl0 * x2 + a[k];
    double gl = gl0 / x0 + 0.9189385332046727 + (x0 - 0.5) * blade_libm_log(x0) - x0;
    for (int k = 1; k <= n; ++k) {
        gl -= blade_libm_log(x0 - 1.0);
        x0 -= 1.0;
    }
    return gl;
}

// Poisson(lam) for lam >= kPoissonKnuthMaxLam by PTRS -- Hormann, "The
// transformed rejection method for generating Poisson random variables",
// Insurance: Mathematics and Economics 12 (1993) 39-45; constants and test
// order as in numpy's random_poisson_ptrs. Each iteration consumes exactly
// TWO uniforms (U then V) and decides accept / reject / continue in the order
// written: the cheap squeeze accepts most candidates, the k < 0 and tiny-us
// tests reject without a log, and the exact test runs last. Acceptance is
// high across the domain (lowest near lam = 10, where the squeeze still
// accepts most candidates), so a draw costs ~2.2 uniforms whatever lam is. Draw
// order and branch order are the mirror contract; RandMirror.fs reproduces
// them statement for statement. `us` can be exactly 0 when U == -0.5 (a
// zero uniform): 2a/us is then +inf, k is -inf, and the k < 0 branch
// rejects -- no trap, same on both sides.
template <class G> BLADE_RAND_NO_CONTRACT inline double next_poisson_ptrs(G& g, double lam) {
    BLADE_RAND_FP_CONTRACT_OFF_BODY
    const double slam = std::sqrt(lam);
    const double loglam = blade_libm_log(lam);
    const double b = 0.931 + 2.53 * slam;
    const double a = -0.059 + 0.02483 * b;
    const double invalpha = 1.1239 + 1.1328 / (b - 3.4);
    const double vr = 0.9277 - 3.6224 / (b - 2.0);
    for (;;) {
        const double U = next_uniform(g) - 0.5;
        const double V = next_uniform(g);
        const double us = 0.5 - std::fabs(U);
        const double k = std::floor((2.0 * a / us + b) * U + lam + 0.43);
        if (us >= 0.07 && V <= vr) return k;
        if (k < 0.0 || (us < 0.013 && V > us)) continue;
        if (blade_libm_log(V) + blade_libm_log(invalpha) - blade_libm_log(a / (us * us) + b)
                <= -lam + k * loglam - poisson_loggam(k + 1.0))
            return k;
    }
}

// The dispatcher every `poisson` fill calls: the split above, nothing else.
template <class G> inline double next_poisson(G& g, double lam) {
    if (lam >= kPoissonKnuthMaxLam) return next_poisson_ptrs(g, lam);
    return next_poisson_knuth(g, lam);
}

// Bernoulli(p): ONE uniform, 1.0 iff u < p. Returned as a double (see the
// element-type note in the header comment). Note this transform involves no
// libm call at all -- only a comparison -- so it is the one family whose draws
// are bit-identical between mirror and binary by construction.
template <class G> inline double next_bernoulli(G& g, double p) {
    return next_uniform(g) < p ? 1.0 : 0.0;
}

// Beta(a, b) = g1 / (g1 + g2) with g1 ~ Gamma(a,1), g2 ~ Gamma(b,1), drawn in
// that order. The s <= 0 guard catches the degenerate case where both gammas
// underflow to 0 (only reachable for very small a and b); 0.0 is returned
// rather than a NaN so the fill stays printable.
template <class G> inline double next_beta(G& g, double a, double b) {
    double g1 = next_gamma(g, a, 1.0);
    double g2 = next_gamma(g, b, 1.0);
    double s = g1 + g2;
    if (s <= 0.0) return 0.0;
    return g1 / s;
}

inline void uniform(double* out, size_t n, int64_t key) {
    std::mt19937_64 g(mix64(static_cast<uint64_t>(key)));
    for (size_t i = 0; i < n; ++i) out[i] = next_uniform(g);
}

inline void normal(double* out, size_t n, int64_t key) {
    std::mt19937_64 g(mix64(static_cast<uint64_t>(key)));
    for (size_t i = 0; i < n; ++i) out[i] = next_normal(g);
}

inline void exponential(double* out, size_t n, int64_t key, double rate) {
    std::mt19937_64 g(mix64(static_cast<uint64_t>(key)));
    for (size_t i = 0; i < n; ++i) out[i] = next_exponential(g, rate);
}

inline void gamma(double* out, size_t n, int64_t key, double shape, double rate) {
    std::mt19937_64 g(mix64(static_cast<uint64_t>(key)));
    for (size_t i = 0; i < n; ++i) out[i] = next_gamma(g, shape, rate);
}

inline void poisson(double* out, size_t n, int64_t key, double lam) {
    std::mt19937_64 g(mix64(static_cast<uint64_t>(key)));
    for (size_t i = 0; i < n; ++i) out[i] = next_poisson(g, lam);
}

inline void bernoulli(double* out, size_t n, int64_t key, double p) {
    std::mt19937_64 g(mix64(static_cast<uint64_t>(key)));
    for (size_t i = 0; i < n; ++i) out[i] = next_bernoulli(g, p);
}

inline void beta(double* out, size_t n, int64_t key, double a, double b) {
    std::mt19937_64 g(mix64(static_cast<uint64_t>(key)));
    for (size_t i = 0; i < n; ++i) out[i] = next_beta(g, a, b);
}

// Categorical(w): an INDEX in [0, k) with P(i) = w_i / sum(w). The weights need
// not be normalized. Unlike every other family this one has no `next_*` helper:
// the normalized cumulative scan is loop-invariant, so it is computed ONCE per
// fill and shared by all `n` draws, and a per-draw helper would either recompute
// it or need the scan threaded through it.
//
// DRAW BUDGET: exactly ONE uniform per element, unconditionally -- including the
// degenerate branch below, which still draws before returning. That keeps the
// stream position a function of `n` alone, so the mirror stays in step no matter
// what the weights are.
//
// WEIGHT VALIDATION: this header never panics (a runtime header must not reach
// the runtime panic -- see `stream_word`). The SCALAR parameters of the other
// families are validated by checks codegen EMITS before the fill (BL8001:
// rate/shape/a/b finite and > 0, lam finite and >= 0, p in [0, 1] --
// Rand.Elaborate.paramGuards, mirrored by the interpreter), because a NaN lam
// used to hang the Knuth loop and a non-positive shape returned NaN silently.
// The weights keep the clamp convention instead, and beta's `s <= 0` -> 0.0
// guard is there to keep the output PRINTABLE rather than to report an error.
// Two guards here are of that same kind:
//   * A negative or NaN weight contributes 0 to the scan (`w[i] > 0.0` is false
//     for both). This is not error reporting; a non-monotone cumulative array
//     would make the inverse-CDF walk meaningless, so clamping is what gives the
//     walk a defined answer at all. A negative weight is therefore silently read
//     as zero probability.
//   * If the total is not positive (all weights zero/negative/NaN), every draw
//     returns index 0. Like beta's guard this keeps the fill printable and
//     in-range instead of producing a NaN or an out-of-bounds subscript.
// Neither case is diagnosed. Callers wanting rejection must check the weights in
// Blade before the call.
//
// SCALE INVARIANCE: scaling every weight by a power of two leaves the draws
// BIT-identical (the scan and the division by the total scale exactly), which is
// what the corpus scale-invariance test pins. For a general scale factor the
// draws agree up to the rounding of the scan, as with any float reduction.
// The inverse-CDF step both categorical fills share: the SMALLEST j in
// [0, k-1) with u < cum[j], else k-1 -- exactly what the linear walk
// `while (j + 1 < k && u >= cum[j]) ++j;` returns, found by binary search
// (O(log k) per sample instead of O(k)). cum is nondecreasing (a running sum
// of clamped nonnegative weights, then each divided by one positive total --
// IEEE division is monotone), so the predicate `u < cum[j]` is monotone in j
// and the two searches agree index for index: no pinned sample moves.
inline size_t categorical_index(const std::vector<double>& cum, size_t k, double u) {
    size_t lo = 0, hi = k - 1;   // answer in [lo, hi]; hi = k-1 is the clamp
    while (lo < hi) {
        const size_t mid = lo + (hi - lo) / 2;
        if (u < cum[mid]) hi = mid; else lo = mid + 1;
    }
    return lo;
}

inline void categorical(int64_t* out, size_t n, int64_t key, const double* w, size_t k) {
    std::mt19937_64 g(mix64(static_cast<uint64_t>(key)));
    // One-time cumulative scan, running sum left to right (the mirror sums in
    // this same order -- a different association would round differently).
    std::vector<double> cum(k);
    double acc = 0.0;
    for (size_t i = 0; i < k; ++i) {
        acc += (w[i] > 0.0) ? w[i] : 0.0;
        cum[i] = acc;
    }
    const double total = acc;
    const bool degenerate = !(total > 0.0);
    if (!degenerate) {
        for (size_t i = 0; i < k; ++i) cum[i] /= total;
    }
    // After normalization cum[k-1] == 1.0 exactly and every u is < 1.0, so the
    // walk always finds a j; the `j + 1 < k` bound is a belt-and-braces clamp.
    // Zero-weight indices are unreachable: they leave cum flat, and the strict
    // `u >= cum[j]` step walks past every flat run.
    for (size_t i = 0; i < n; ++i) {
        double u = next_uniform(g);
        if (degenerate) { out[i] = 0; continue; }
        out[i] = static_cast<int64_t>(categorical_index(cum, k, u));
    }
}

// ---------------------------------------------------------------------------
// INDEXED families: Philox4x32-10 (Salmon, Moraes, Dror, Shaw, "Parallel random
// numbers: as easy as 1, 2, 3", SC 2011). A counter-based generator: the block
// for counter c under key k is a bijection of c, so sample number s can be
// produced without producing samples 0 .. s-1. That is what makes a draw a
// function of its ADDRESS rather than of the fill it happened to be in.
//
// ADDRESS (algorithm "philox4x32-10 v1"; changing any line of it is a NEW
// family name, never a silent change of pinned streams):
//   key     = (uint32)key, (uint32)(key >> 32)          -- the 64-bit experiment key, unmixed
//   counter = [ (uint32)sample, (uint32)(sample >> 32),  -- the 64-bit logical sample id
//               stream,                                   -- a 32-bit stream key ([0, 2^32); refused outside)
//               draw ]                                    -- per-sample block counter, from 0
// One block yields four 32-bit words = TWO raw 64-bit values, (w0 << 32 | w1)
// then (w2 << 32 | w3), each mapped to [0, 1) by `bits_to_unit` exactly as an
// mt19937_64 word is. A transform that needs more uniforms (Box-Muller: 2;
// gamma / poisson: data-dependent) advances `draw` per block; the per-sample
// stream is what every `next_*` above consumes, so the `_at` families and the
// sequenced ones share ONE copy of each transform (they are templates on the
// engine). Known-answer vectors from Random123's `kat_vectors` are pinned in
// tests/RandMirrorTests.fs against the F# twin, and the interpreter
// differential ties this header to that twin.
//
// FAMILIES SHARE UNIFORMS AT ONE ADDRESS -- BY DESIGN. The address names no
// family: (key, stream, sample, draw) is the whole counter, so every `_at`
// family at one address reads the SAME uniforms, and `exponential_at(k, s, o,
// rate)` is the inverse-CDF transform of the `uniform_at(k, s, o)` uniform
// (likewise normal_at's Box-Muller pair, categorical_at's one uniform).
// Draws from two families at one address are COUPLED, intentionally: a caller
// that wants them independent gives them different `stream` ids, which is
// what the stream key is for. Folding a per-family constant into the key
// (domain separation) was considered and declined (P3-23): it would change
// every pinned `_at` sample, which the contract above forbids -- a separated
// variant could only ship as NEW family names. rand/030 pins the coupling.
constexpr uint32_t kPhiloxM0 = 0xD2511F53u;
constexpr uint32_t kPhiloxM1 = 0xCD9E8D57u;
constexpr uint32_t kPhiloxW0 = 0x9E3779B9u;
constexpr uint32_t kPhiloxW1 = 0xBB67AE85u;

inline void philox4x32_10(const uint32_t ctr[4], const uint32_t key[2], uint32_t out[4]) {
    uint32_t c0 = ctr[0], c1 = ctr[1], c2 = ctr[2], c3 = ctr[3];
    uint32_t k0 = key[0], k1 = key[1];
    for (int r = 0; r < 10; ++r) {
        const uint64_t p0 = static_cast<uint64_t>(kPhiloxM0) * c0;
        const uint64_t p1 = static_cast<uint64_t>(kPhiloxM1) * c2;
        const uint32_t hi0 = static_cast<uint32_t>(p0 >> 32), lo0 = static_cast<uint32_t>(p0);
        const uint32_t hi1 = static_cast<uint32_t>(p1 >> 32), lo1 = static_cast<uint32_t>(p1);
        const uint32_t n0 = hi1 ^ c1 ^ k0;
        const uint32_t n2 = hi0 ^ c3 ^ k1;
        c0 = n0; c1 = lo1; c2 = n2; c3 = lo0;
        k0 += kPhiloxW0; k1 += kPhiloxW1;
    }
    out[0] = c0; out[1] = c1; out[2] = c2; out[3] = c3;
}

// The per-sample raw stream: `operator()` hands out the two raw words of a
// block, then the next block (draw counter + 1). Drop-in for std::mt19937_64
// in every `next_*` template above.
struct philox_stream {
    uint32_t key[2];
    uint32_t ctr[4];
    uint32_t buf[4];
    int left;
    philox_stream(int64_t k, uint32_t stream, uint64_t sample) {
        const uint64_t uk = static_cast<uint64_t>(k);
        key[0] = static_cast<uint32_t>(uk);
        key[1] = static_cast<uint32_t>(uk >> 32);
        ctr[0] = static_cast<uint32_t>(sample);
        ctr[1] = static_cast<uint32_t>(sample >> 32);
        ctr[2] = stream;
        ctr[3] = 0u;
        buf[0] = buf[1] = buf[2] = buf[3] = 0u;
        left = 0;
    }
    uint64_t operator()() {
        if (left == 0) {
            philox4x32_10(ctr, key, buf);
            ctr[3] += 1u;
            left = 2;
        }
        left -= 1;
        const int b = (left == 1) ? 0 : 2;
        return (static_cast<uint64_t>(buf[b]) << 32) | static_cast<uint64_t>(buf[b + 1]);
    }
};

// The stream key occupies ONE counter word and the offset is an unsigned
// sample id. Their range guards (stream in [0, 2^32), offset >= 0; BL8001)
// are EMITTED by codegen right before the fill call, not written here: a
// runtime header must never reach the runtime panic itself, because codegen
// elides a body's shadow frame when no call in the body's own text can
// panic (tests/Test_Diagnostics.fs pins that rule). So this is a plain cast
// of an already-checked value.
inline uint32_t stream_word(int64_t stream) {
    return static_cast<uint32_t>(stream);
}

template <class F>
inline void fill_at(double* out, size_t n, int64_t key, int64_t stream, int64_t offset, F&& draw) {
    const uint32_t s = stream_word(stream);
    for (size_t i = 0; i < n; ++i) {
        philox_stream g(key, s, static_cast<uint64_t>(offset) + static_cast<uint64_t>(i));
        out[i] = draw(g);
    }
}

inline void uniform_at(double* out, size_t n, int64_t key, int64_t stream, int64_t offset) {
    fill_at(out, n, key, stream, offset, [](philox_stream& g) { return next_uniform(g); });
}
inline void normal_at(double* out, size_t n, int64_t key, int64_t stream, int64_t offset) {
    fill_at(out, n, key, stream, offset, [](philox_stream& g) { return next_normal(g); });
}
inline void exponential_at(double* out, size_t n, int64_t key, int64_t stream, int64_t offset, double rate) {
    fill_at(out, n, key, stream, offset, [rate](philox_stream& g) { return next_exponential(g, rate); });
}
inline void gamma_at(double* out, size_t n, int64_t key, int64_t stream, int64_t offset, double shape, double rate) {
    fill_at(out, n, key, stream, offset, [shape, rate](philox_stream& g) { return next_gamma(g, shape, rate); });
}
inline void poisson_at(double* out, size_t n, int64_t key, int64_t stream, int64_t offset, double lam) {
    fill_at(out, n, key, stream, offset, [lam](philox_stream& g) { return next_poisson(g, lam); });
}
inline void bernoulli_at(double* out, size_t n, int64_t key, int64_t stream, int64_t offset, double p) {
    fill_at(out, n, key, stream, offset, [p](philox_stream& g) { return next_bernoulli(g, p); });
}
inline void beta_at(double* out, size_t n, int64_t key, int64_t stream, int64_t offset, double a, double b) {
    fill_at(out, n, key, stream, offset, [a, b](philox_stream& g) { return next_beta(g, a, b); });
}
// ONE SAMPLE of an `_at` family at sample index `index` (D13): the fill above
// at n = 1, so a draw spelled as an expression (inside a function, a map whose
// cell is its own address) is bit-identical to the same sample of a fill. No
// new address contract: these ARE the families' fills. The range guards are
// emitted beside the call, as for the fills.
inline double uniform_at_one(int64_t key, int64_t stream, int64_t index) {
    double v; uniform_at(&v, 1, key, stream, index); return v;
}
inline double normal_at_one(int64_t key, int64_t stream, int64_t index) {
    double v; normal_at(&v, 1, key, stream, index); return v;
}
inline double exponential_at_one(int64_t key, int64_t stream, int64_t index, double rate) {
    double v; exponential_at(&v, 1, key, stream, index, rate); return v;
}
inline double gamma_at_one(int64_t key, int64_t stream, int64_t index, double shape, double rate) {
    double v; gamma_at(&v, 1, key, stream, index, shape, rate); return v;
}
inline double poisson_at_one(int64_t key, int64_t stream, int64_t index, double lam) {
    double v; poisson_at(&v, 1, key, stream, index, lam); return v;
}
inline double bernoulli_at_one(int64_t key, int64_t stream, int64_t index, double p) {
    double v; bernoulli_at(&v, 1, key, stream, index, p); return v;
}
inline double beta_at_one(int64_t key, int64_t stream, int64_t index, double a, double b) {
    double v; beta_at(&v, 1, key, stream, index, a, b); return v;
}
// categorical_at: the sequenced body's scan, then ONE uniform per sample from
// that sample's own stream (draw budget 1, unconditionally, as above).
inline void categorical_at(int64_t* out, size_t n, int64_t key, int64_t stream, int64_t offset, const double* w, size_t k) {
    const uint32_t s = stream_word(stream);
    std::vector<double> cum(k);
    double acc = 0.0;
    for (size_t i = 0; i < k; ++i) {
        acc += (w[i] > 0.0) ? w[i] : 0.0;
        cum[i] = acc;
    }
    const double total = acc;
    const bool degenerate = !(total > 0.0);
    if (!degenerate) {
        for (size_t i = 0; i < k; ++i) cum[i] /= total;
    }
    for (size_t i = 0; i < n; ++i) {
        philox_stream g(key, s, static_cast<uint64_t>(offset) + static_cast<uint64_t>(i));
        double u = next_uniform(g);
        if (degenerate) { out[i] = 0; continue; }
        out[i] = static_cast<int64_t>(categorical_index(cum, k, u));
    }
}
inline int64_t categorical_at_one(int64_t key, int64_t stream, int64_t index, const double* w, size_t k) {
    int64_t v; categorical_at(&v, 1, key, stream, index, w, k); return v;
}

// FLOAT32 DRAWS (D4, formalism 2.4: a draw takes its context's width). The Float32 draw of an address is DEFINED
// from the Float64 draw of the same address (same key, stream, sample index, the parameters widened exactly), so the
// Float64 draws -- and every pin on them -- are untouched, and a Float32 fill is the same sample at a lower width:
//   * uniform: the TOP 24 of its 53 bits (the double truncated to 24 bits), so it stays in [0, 1) -- rounding to
//     nearest would turn every draw above 1 - 2^-25 into 1.0;
//   * every other family: the Float64 draw rounded once to nearest, except where that rounding would land on an end
//     the draw never takes: a positive draw does not round to 0 (it takes the smallest positive Float32), a beta draw
//     below 1 does not round to 1 (it takes 1 - 2^-24), and a finite draw does not round to an infinity (it takes
//     +-FLT_MAX). Integer-valued families (poisson, bernoulli) are exact below 2^24.
inline float f32_uniform(double u) {
    return static_cast<float>(std::floor(u * 16777216.0) * (1.0 / 16777216.0));
}
inline float f32_draw(double d, bool unit_interval) {
    float f = static_cast<float>(d);
    if (d > 0.0 && f == 0.0f) return std::nextafter(0.0f, 1.0f);
    if (unit_interval && d < 1.0 && f == 1.0f) return std::nextafter(1.0f, 0.0f);
    if (std::isfinite(d) && std::isinf(f)) return d > 0.0 ? std::numeric_limits<float>::max() : -std::numeric_limits<float>::max();
    return f;
}
// The Float32 fills: the Float64 fill into a scratch, then the conversion above, cell by cell.
#define BLADE_RAND_F32(NAME, CONV, PARAMS, ARGS)                                         \
    inline void NAME##_f32(float* out, size_t n, int64_t key PARAMS) {                   \
        std::vector<double> t(n ? n : 1);                                                \
        NAME(t.data(), n, key ARGS);                                                     \
        for (size_t i = 0; i < n; ++i) out[i] = CONV;                                    \
    }
#define BLADE_RAND_COMMA ,
BLADE_RAND_F32(uniform, f32_uniform(t[i]), , )
BLADE_RAND_F32(normal, f32_draw(t[i], false), , )
BLADE_RAND_F32(exponential, f32_draw(t[i], false), BLADE_RAND_COMMA double rate, BLADE_RAND_COMMA rate)
BLADE_RAND_F32(gamma, f32_draw(t[i], false), BLADE_RAND_COMMA double shape BLADE_RAND_COMMA double rate, BLADE_RAND_COMMA shape BLADE_RAND_COMMA rate)
BLADE_RAND_F32(poisson, f32_draw(t[i], false), BLADE_RAND_COMMA double lam, BLADE_RAND_COMMA lam)
BLADE_RAND_F32(bernoulli, f32_draw(t[i], false), BLADE_RAND_COMMA double p, BLADE_RAND_COMMA p)
BLADE_RAND_F32(beta, f32_draw(t[i], true), BLADE_RAND_COMMA double a BLADE_RAND_COMMA double b, BLADE_RAND_COMMA a BLADE_RAND_COMMA b)
#define BLADE_RAND_AT_ADDR BLADE_RAND_COMMA int64_t stream BLADE_RAND_COMMA int64_t offset
#define BLADE_RAND_AT_ARGS BLADE_RAND_COMMA stream BLADE_RAND_COMMA offset
BLADE_RAND_F32(uniform_at, f32_uniform(t[i]), BLADE_RAND_AT_ADDR, BLADE_RAND_AT_ARGS)
BLADE_RAND_F32(normal_at, f32_draw(t[i], false), BLADE_RAND_AT_ADDR, BLADE_RAND_AT_ARGS)
BLADE_RAND_F32(exponential_at, f32_draw(t[i], false), BLADE_RAND_AT_ADDR BLADE_RAND_COMMA double rate, BLADE_RAND_AT_ARGS BLADE_RAND_COMMA rate)
BLADE_RAND_F32(gamma_at, f32_draw(t[i], false), BLADE_RAND_AT_ADDR BLADE_RAND_COMMA double shape BLADE_RAND_COMMA double rate, BLADE_RAND_AT_ARGS BLADE_RAND_COMMA shape BLADE_RAND_COMMA rate)
BLADE_RAND_F32(poisson_at, f32_draw(t[i], false), BLADE_RAND_AT_ADDR BLADE_RAND_COMMA double lam, BLADE_RAND_AT_ARGS BLADE_RAND_COMMA lam)
BLADE_RAND_F32(bernoulli_at, f32_draw(t[i], false), BLADE_RAND_AT_ADDR BLADE_RAND_COMMA double p, BLADE_RAND_AT_ARGS BLADE_RAND_COMMA p)
BLADE_RAND_F32(beta_at, f32_draw(t[i], true), BLADE_RAND_AT_ADDR BLADE_RAND_COMMA double a BLADE_RAND_COMMA double b, BLADE_RAND_AT_ARGS BLADE_RAND_COMMA a BLADE_RAND_COMMA b)
#undef BLADE_RAND_AT_ADDR
#undef BLADE_RAND_AT_ARGS
#undef BLADE_RAND_COMMA
#undef BLADE_RAND_F32
// ONE Float32 sample of an `_at` family: the Float32 fill at n = 1.
inline float uniform_at_f32_one(int64_t key, int64_t stream, int64_t index) { float v; uniform_at_f32(&v, 1, key, stream, index); return v; }
inline float normal_at_f32_one(int64_t key, int64_t stream, int64_t index) { float v; normal_at_f32(&v, 1, key, stream, index); return v; }
inline float exponential_at_f32_one(int64_t key, int64_t stream, int64_t index, double rate) { float v; exponential_at_f32(&v, 1, key, stream, index, rate); return v; }
inline float gamma_at_f32_one(int64_t key, int64_t stream, int64_t index, double shape, double rate) { float v; gamma_at_f32(&v, 1, key, stream, index, shape, rate); return v; }
inline float poisson_at_f32_one(int64_t key, int64_t stream, int64_t index, double lam) { float v; poisson_at_f32(&v, 1, key, stream, index, lam); return v; }
inline float bernoulli_at_f32_one(int64_t key, int64_t stream, int64_t index, double p) { float v; bernoulli_at_f32(&v, 1, key, stream, index, p); return v; }
inline float beta_at_f32_one(int64_t key, int64_t stream, int64_t index, double a, double b) { float v; beta_at_f32(&v, 1, key, stream, index, a, b); return v; }

} // namespace blade_rand

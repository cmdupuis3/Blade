// blade_fold_lanes.hpp -- the EXPLICIT K-lane VECTOR form of a licensed
// dot-class fold (bench/notes/microkernel-sketches-review.md items M9 and M14;
// gap register G25 / G26), and the ONE chunk-partition function the threaded
// (Path B) fold and its serial-within-chunk twin both spell.
//
// WHAT IT REPLACES. The C++ lane used to spend a dot-class fold's reorder
// licence as `#pragma omp simd reduction(+:acc)` over ONE accumulator. GCC
// vectorizes that to one ymm accumulator and no interleave, so the loop-carried
// `vaddpd` (3-4 cycles) caps the fold at 4 lanes per 3 cycles whatever the
// FMA units could do -- the 1.33 lanes/cycle of G26. The forms below carry K
// independent vector accumulators (K = 4 or 8, 32-byte vectors), which is the
// shape the LLVM lane's vectorizer already picks for the same fold.
//
// THE ARITHMETIC CONTRACT (fixed; the value is a function of the data, the
// element type, K, n and the build's contraction mode ALONE -- never of the
// compiler's own fusion choices, the vector ISA, or the thread count):
//
//   W = 32 / sizeof(T) lanes per vector (4 for double, 8 for float); B = K * W.
//   Chain c (0 <= c < B) starts at +0 and owns elements c, c + B, c + 2B, ...
//   while a WHOLE block of B elements remains:        acc[c] = acc[c] + e(i)
//   Then while a whole VECTOR of W elements remains, lanes 0..W-1 (chains
//   0..W-1, accumulator 0) take the next W elements the same way.
//   Then the accumulators fold into accumulator 0 in ASCENDING order, lane by
//   lane:   v0 = v0 + v1; v0 = v0 + v2; ... v0 = v0 + v(K-1)
//   Then the lanes of accumulator 0 fold ascending into a scalar:
//           r = v0[0]; r = r + v0[1]; ... r = r + v0[W-1]
//   Then the remaining (< W) elements extend that scalar chain ascending:
//           r = r + e(i)
//   where e(i) is the element term: a[i] * b[i] (dot), a[i] * a[i] (self-dot,
//   ONE load per element), (a[i] * b[i]) * c[i] (three streams, source factor
//   order), or a[i] (a plain sum).
//   NO PRODUCT IS EVER FUSED INTO ITS ADD, in any build: each step is
//   `p = e(i)` ROUNDED, then `acc + p` (BLADE_FOLD_ROUND, an empty asm barrier
//   on p -- no instruction, it only makes p opaque so no FMA can absorb it).
//   That is exactly the arithmetic of the same fold over a MATERIALIZED
//   product (`reduce(a * b, (+))` once `a * b` is stored, the shape a generic
//   function instance lowers to) and of the repro chain under
//   -ffp-contract=off, so the tree's bits are one function of (data, T, K, n)
//   under every BLADE_FP_CONTRACT mode. Two earlier spellings failed that:
//   the bare `acc + x * y` (g++ 16 fused the block loop but not the vector
//   remainder or the scalar tail, and inlined copies differently per call
//   site), and an explicit fma per step under the contracting build (a
//   generic instance folding its stored `a * b` then disagreed with the same
//   spelling at top level: corpus functions/168, Float32 n = 3).
//   For n < W there is no vector at all and the result IS the serial chain
//   from +0 of rounded products -- for n >= 1 the plain left fold
//   ((p0 + p1) + p2) ..., bit for bit. The same holds for W <= n < 2W: the one
//   vector goes to accumulator 0, whose lanes then fold ascending (`chain`,
//   below, says why no bit differs), so a fold of a KNOWN length n < 2W is
//   emitted as `chain<T, n>`, that serial chain inline (BLADE_SHORT_FOLDS).
//
// The scalar model of that tree is `blade_fold::model::` (B scalar chains, the
// same combine order, the same step rule); the vector forms are
// `blade_fold::`. On a compiler without GCC vector extensions `blade_fold::` IS
// the model. The raw-bit tests (cpp/fold_lanes_tests.cpp, `blade test
// fold-lanes`) compare the two under both contraction modes.
//
// LICENCE. These forms REASSOCIATE the fold: the emitter calls them only on a
// licensed fold (`foldReorderLicensed`, i.e. a builtin `+` body or declared
// comm) and never under BLADE_FP_REPRO=1, which keeps the serial ascending
// chain at every site.
//
// THREADS. `chunk_lo` is the Path B partition: thread t of nt owns
// [chunk_lo(cnt, t, nt), chunk_lo(cnt, t + 1, nt)) of a cnt-element sweep. Both
// the threaded fold and its serial twin (the raw-bit test's model of the
// threaded fold) call this one function, so the chunk boundaries -- and with
// them the per-chunk lane trees and the fixed job-order combine -- are
// identical by construction. No OpenMP in this header: the team is the
// emitter's.
#ifndef BLADE_FOLD_LANES_HPP
#define BLADE_FOLD_LANES_HPP

#include <cstddef>
#include <cstring>
#include <cmath>
#include "blade_select_fold.h"

// BLADE_FOLD_ROUND(v): force `v` (a scalar or a 32-byte vector) to be a
// finished, rounded value, so no FMA can absorb the multiply that produced it.
// GCC and clang only (MSVC does not contract by default), by target:
//   x86      only with `__FMA__` (which also implies the AVX registers the "x"
//            constraint names for a 32-byte vector); without it nothing can
//            fuse and the barrier is a no-op.
//   AArch64  always: fused multiply-add is in the base instruction set, and no
//            macro says so. Its registers hold 16 bytes, so `v` is a scalar or
//            one half of a vector (detail::halves).
//   others   through memory ("m"): slower, but right on a target nobody has
//            listed here, where a no-op would silently let products fuse.
#if (defined(__GNUC__) || defined(__clang__)) && (defined(__x86_64__) || defined(__i386__))
#if defined(__FMA__)
#define BLADE_FOLD_ROUND(v) __asm__("" : "+x"(v))
#else
#define BLADE_FOLD_ROUND(v) ((void)0)
#endif
#elif (defined(__GNUC__) || defined(__clang__)) && defined(__aarch64__)
namespace blade_fold {
struct rounded {
    template <typename V>
    __attribute__((always_inline)) static inline void in_place(V& v) {
        static_assert(sizeof(V) <= 16, "BLADE_FOLD_ROUND: one register");
        __asm__("" : "+w"(v));
    }
};
} // namespace blade_fold
#define BLADE_FOLD_ROUND(v) (::blade_fold::rounded::in_place(v))
#elif defined(__GNUC__) || defined(__clang__)
#define BLADE_FOLD_ROUND(v) __asm__("" : "+m"(v))
#else
#define BLADE_FOLD_ROUND(v) ((void)0)
#endif

// One step `acc + x * y` with the product rounded first (see the contract).
#define BLADE_FOLD_MADD(x, y, acc) (::blade_fold::rmadd((x), (y), (acc)))

namespace blade_fold {

template <typename T>
__attribute__((always_inline)) inline T rmadd(T x, T y, T acc) {
    T p = x * y;
    BLADE_FOLD_ROUND(p);
    return acc + p;
}

/// Thread t's chunk start in a cnt-element sweep split over nt threads:
/// (cnt * t) / nt. Thread t's chunk is [chunk_lo(cnt, t, nt), chunk_lo(cnt,
/// t + 1, nt)); the chunks tile [0, cnt) exactly, differ in size by at most
/// one, and depend on (cnt, nt) alone.
inline size_t chunk_lo(size_t cnt, size_t t, size_t nt) {
    return (cnt * t) / nt;
}

// ---------------------------------------------------------------------------
// The scalar model: B = K * W named chains, as the contract above spells them.
// Always compiled (it is the reference the raw-bit tests compare against, and
// the implementation where no vector extension exists).
// ---------------------------------------------------------------------------
namespace model {

template <typename T> struct width { static constexpr int value = (int)(32 / sizeof(T)); };

// `step(acc, i)` returns the chain's next value from its current one
// (BLADE_FOLD_MADD: the rounded product, then the add); the skeleton itself
// never multiplies.
template <typename T, int K, typename Step>
inline T fold(size_t n, const Step& step) {
    constexpr int W = width<T>::value;
    constexpr int B = K * W;
    T acc[B];
    for (int c = 0; c < B; c++) acc[c] = T(0);
    size_t i = 0;
    for (; n - i >= (size_t)B; i += B) {
        for (int c = 0; c < B; c++) acc[c] = step(acc[c], i + c);
    }
    for (; n - i >= (size_t)W; i += W) {
        for (int w = 0; w < W; w++) acc[w] = step(acc[w], i + w);
    }
    for (int k = 1; k < K; k++) {
        for (int w = 0; w < W; w++) acc[w] = acc[w] + acc[k * W + w];
    }
    T r = acc[0];
    for (int w = 1; w < W; w++) r = r + acc[w];
    for (; i < n; i++) r = step(r, i);
    return r;
}

template <typename T, int K>
inline T sum(const T* a, size_t n) {
    return fold<T, K>(n, [&](T acc, size_t i) { return acc + a[i]; });
}
template <typename T, int K>
inline T dot(const T* a, const T* b, size_t n) {
    return fold<T, K>(n, [&](T acc, size_t i) { return BLADE_FOLD_MADD(a[i], b[i], acc); });
}
template <typename T, int K>
inline T sq(const T* a, size_t n) {
    return fold<T, K>(n, [&](T acc, size_t i) { const T x = a[i]; return BLADE_FOLD_MADD(x, x, acc); });
}
template <typename T, int K>
inline T dot3(const T* a, const T* b, const T* c, size_t n) {
    return fold<T, K>(n, [&](T acc, size_t i) { return BLADE_FOLD_MADD(a[i] * b[i], c[i], acc); });
}

// The STREAMING form of the same tree (P1; see "STREAMING STATE" below): the
// B chains live in a state that whole blocks are fed into, then one finish.
template <typename T, int K> struct lane_state { T acc[K * width<T>::value]; };

template <typename T, int K>
inline lane_state<T, K> lane_init() {
    lane_state<T, K> s;
    for (int c = 0; c < K * width<T>::value; c++) s.acc[c] = T(0);
    return s;
}

template <typename T, int K, typename Step>
inline void feed(lane_state<T, K>& s, size_t nblocks, const Step& step) {
    constexpr int B = K * width<T>::value;
    for (size_t b = 0; b < nblocks; b++)
        for (int c = 0; c < B; c++) s.acc[c] = step(s.acc[c], b * (size_t)B + c);
}

template <typename T, int K, typename Step>
inline T finish(const lane_state<T, K>& s0, size_t rem, const Step& step) {
    constexpr int W = width<T>::value;
    constexpr int B = K * W;
    lane_state<T, K> s = s0;
    size_t i = 0;
    for (; rem - i >= (size_t)B; i += B)
        for (int c = 0; c < B; c++) s.acc[c] = step(s.acc[c], i + c);
    for (; rem - i >= (size_t)W; i += W)
        for (int w = 0; w < W; w++) s.acc[w] = step(s.acc[w], i + w);
    for (int k = 1; k < K; k++)
        for (int w = 0; w < W; w++) s.acc[w] = s.acc[w] + s.acc[k * W + w];
    T r = s.acc[0];
    for (int w = 1; w < W; w++) r = r + s.acc[w];
    for (; i < rem; i++) r = step(r, i);
    return r;
}

template <typename T, int K>
inline void feed_sq(lane_state<T, K>& s, const T* p, size_t nblocks) {
    feed<T, K>(s, nblocks, [&](T acc, size_t i) { const T x = p[i]; return BLADE_FOLD_MADD(x, x, acc); });
}
template <typename T, int K>
inline T finish_sq(const lane_state<T, K>& s, const T* tail, size_t rem) {
    return finish<T, K>(s, rem, [&](T acc, size_t i) { const T x = tail[i]; return BLADE_FOLD_MADD(x, x, acc); });
}
template <typename T, int K>
inline void feed_sum(lane_state<T, K>& s, const T* p, size_t nblocks) {
    feed<T, K>(s, nblocks, [&](T acc, size_t i) { return acc + p[i]; });
}
template <typename T, int K>
inline T finish_sum(const lane_state<T, K>& s, const T* tail, size_t rem) {
    return finish<T, K>(s, rem, [&](T acc, size_t i) { return acc + tail[i]; });
}

} // namespace model

// ---------------------------------------------------------------------------
// STREAMING STATE (P1, round-2 cell epilogues). The SAME tree as `sq` / `sum`,
// split so a producer can feed it right behind its own stores:
//
//   lane_state<T, K> s = lane_init<T, K>();
//   feed_sq(s, p, nb);              // consumes nb WHOLE blocks of B = K * W
//   ...                             // (any number of feeds, ascending, contiguous)
//   T r = finish_sq(s, tail, rem);  // the last rem (ANY size) elements
//
// INVARIANT (raw-bit tested in cpp/fold_lanes_tests.cpp against `model::` and
// against the one-shot form): for a contiguous sweep a[0 .. n) with
// n = nb * B + rem,
//      finish_sq(feed_sq(s0, a, nb), a + nb * B, rem) == sq<T, K>(a, n)
// bit for bit, for ANY rem (not only rem < B), under every contraction mode.
// Why: the one-shot tree hands every WHOLE block of B to the K accumulators in
// order, then every remaining whole VECTOR to v0, then combines. A feed is
// exactly some prefix of those whole-block steps; finish FIRST runs the
// residual floor(rem / B) whole blocks (n = 289 after a 256-element feed: 33
// remain = one 32-block + 1, and the block must go to all K accumulators, not
// to v0 as vectors), then the whole-vector remainder through v0, then the
// ascending accumulator combine, the ascending lane combine and the < W scalar
// tail -- the same steps in the same order. Products are rounded
// (BLADE_FOLD_ROUND) exactly as in `sq`, so no step can fuse.
//
// B is ELEMENT-WIDTH DEPENDENT: 32 for double with K = 8, 64 for float with
// K = 8 (16 / 32 with K = 4). A producer that feeds in blocks of E elements
// must have E % lane_block<T, K>::value == 0 (the emitter checks it; feeding a
// partial block is a contract violation the API cannot express: nblocks counts
// whole blocks).
// ---------------------------------------------------------------------------
template <typename T, int K> struct lane_block { static constexpr size_t value = (size_t)K * (32 / sizeof(T)); };

// ---------------------------------------------------------------------------
// The vector forms (GCC / clang vector extensions). Unaligned loads through
// memcpy (the portable spelling; it compiles to one vmovupd), 32-byte vectors
// whatever -march says, so the association is fixed across ISAs.
// ---------------------------------------------------------------------------
#if defined(__GNUC__) || defined(__clang__)
#define BLADE_FOLD_LANES_VECTOR 1
// NOT inlined into the call site, on purpose: out of line, the tree is
// compiled once per (T, K) and its arithmetic cannot be reshaped by the
// code around a call (the optimizer SLP-packs an inlined tail's products
// away from their adds when a sibling loop invites it), so the bits are a
// function of (data, T, K, n, build mode) alone -- which is what lets the
// raw-bit test compare it with a model at all. One call per fold is noise
// against a 100+-element sweep.
#define BLADE_FOLD_NOINLINE __attribute__((noinline))

namespace detail {

#if defined(__aarch64__)
// The 32-byte vector as two 16-byte registers, spelled out: g++ keeps a
// 32-byte vector_size value in memory on a 16-byte target, so every step of
// every accumulator would go through the stack. Same lanes, same arithmetic.
template <typename T>
struct halves {
    typedef T half __attribute__((vector_size(16)));
    half lo, hi;
    __attribute__((always_inline)) friend inline halves operator+(halves x, halves y) { return { x.lo + y.lo, x.hi + y.hi }; }
    __attribute__((always_inline)) friend inline halves operator*(halves x, halves y) { return { x.lo * y.lo, x.hi * y.hi }; }
};
template <typename T> struct vec { typedef halves<T> type; };

template <typename T>
__attribute__((always_inline)) inline halves<T> load(const T* p) {
    halves<T> v;
    std::memcpy(&v.lo, p, 16);
    std::memcpy(&v.hi, p + 16 / sizeof(T), 16);
    return v;
}

template <typename T>
__attribute__((always_inline)) inline halves<T> zero() {
    return { typename halves<T>::half{}, typename halves<T>::half{} };
}

template <typename T>
__attribute__((always_inline)) inline halves<T> madd(halves<T> x, halves<T> y, halves<T> acc) {
    halves<T> p = x * y;
    BLADE_FOLD_ROUND(p.lo);
    BLADE_FOLD_ROUND(p.hi);
    return acc + p;
}
#else
template <typename T> struct vec;
template <> struct vec<double> { typedef double type __attribute__((vector_size(32))); };
template <> struct vec<float>  { typedef float  type __attribute__((vector_size(32))); };

template <typename T>
__attribute__((always_inline)) inline typename vec<T>::type load(const T* p) {
    typename vec<T>::type v;
    std::memcpy(&v, p, 32);
    return v;
}

template <typename T>
__attribute__((always_inline)) inline typename vec<T>::type zero() {
    typename vec<T>::type v;
    const T z[32 / sizeof(T)] = {};
    std::memcpy(&v, z, 32);
    return v;
}

/// One lane-wise step `acc + x * y`, the product rounded first (the contract):
/// vmulp* then vaddp*, never a vfmadd, whatever -ffp-contract says.
template <typename V>
__attribute__((always_inline)) inline V madd(V x, V y, V acc) {
    V p = x * y;
    BLADE_FOLD_ROUND(p);
    return acc + p;
}
#endif

/// The lane-tree skeleton. `vstep(acc, i)` is one vector step (acc + e(i ..
/// i + W - 1) as the build contracts it), `sstep(acc, i)` the scalar step for
/// the tail. K NAMED vector accumulators, never an array indexed in the hot
/// loop: an indexed array can defeat register allocation and land every
/// update in memory.
template <typename T, int K, typename VStep, typename SStep>
__attribute__((always_inline)) inline T fold(size_t n, const VStep& vstep, const SStep& sstep) {
    typedef typename vec<T>::type V;
    constexpr size_t W = 32 / sizeof(T);
    constexpr size_t B = (size_t)K * W;
    static_assert(K == 4 || K == 8, "blade_fold: K is 4 or 8");
    V v0 = zero<T>(), v1 = v0, v2 = v0, v3 = v0;
    V v4 = v0, v5 = v0, v6 = v0, v7 = v0;
    size_t i = 0;
    if (K == 8) {
        for (; n - i >= B; i += B) {
            v0 = vstep(v0, i);
            v1 = vstep(v1, i + W);
            v2 = vstep(v2, i + 2 * W);
            v3 = vstep(v3, i + 3 * W);
            v4 = vstep(v4, i + 4 * W);
            v5 = vstep(v5, i + 5 * W);
            v6 = vstep(v6, i + 6 * W);
            v7 = vstep(v7, i + 7 * W);
        }
    } else {
        for (; n - i >= B; i += B) {
            v0 = vstep(v0, i);
            v1 = vstep(v1, i + W);
            v2 = vstep(v2, i + 2 * W);
            v3 = vstep(v3, i + 3 * W);
        }
    }
    for (; n - i >= W; i += W) v0 = vstep(v0, i);
    v0 = v0 + v1;
    v0 = v0 + v2;
    v0 = v0 + v3;
    if (K == 8) {
        v0 = v0 + v4;
        v0 = v0 + v5;
        v0 = v0 + v6;
        v0 = v0 + v7;
    }
    T lanes[W];
    std::memcpy(lanes, &v0, 32);
    T r = lanes[0];
    for (size_t w = 1; w < W; w++) r = r + lanes[w];
    for (; i < n; i++) r = sstep(r, i);
    return r;
}

} // namespace detail

/// sum_t a[t]
template <typename T, int K>
BLADE_FOLD_NOINLINE T sum(const T* a, size_t n) {
    typedef typename detail::vec<T>::type V;
    return detail::fold<T, K>(n,
        [&](V acc, size_t i) { return acc + detail::load<T>(a + i); },
        [&](T acc, size_t i) { return acc + a[i]; });
}

/// sum_t a[t] * b[t] (two streams; `a == b` is legal and reads twice -- the
/// emitter calls `sq` for a self-dot it can see)
template <typename T, int K>
BLADE_FOLD_NOINLINE T dot(const T* a, const T* b, size_t n) {
    typedef typename detail::vec<T>::type V;
    return detail::fold<T, K>(n,
        [&](V acc, size_t i) { return detail::madd(detail::load<T>(a + i), detail::load<T>(b + i), acc); },
        [&](T acc, size_t i) { return BLADE_FOLD_MADD(a[i], b[i], acc); });
}

/// sum_t a[t] * a[t], one load per element
template <typename T, int K>
BLADE_FOLD_NOINLINE T sq(const T* a, size_t n) {
    typedef typename detail::vec<T>::type V;
    return detail::fold<T, K>(n,
        [&](V acc, size_t i) { const V x = detail::load<T>(a + i); return detail::madd(x, x, acc); },
        [&](T acc, size_t i) { const T x = a[i]; return BLADE_FOLD_MADD(x, x, acc); });
}

/// sum_t (a[t] * b[t]) * c[t], source factor order: both products rounded,
/// the second by madd before its add, under every contraction mode
template <typename T, int K>
BLADE_FOLD_NOINLINE T dot3(const T* a, const T* b, const T* c, size_t n) {
    typedef typename detail::vec<T>::type V;
    return detail::fold<T, K>(n,
        [&](V acc, size_t i) { return detail::madd(detail::load<T>(a + i) * detail::load<T>(b + i), detail::load<T>(c + i), acc); },
        [&](T acc, size_t i) { return BLADE_FOLD_MADD(a[i] * b[i], c[i], acc); });
}

// --- streaming state (P1; contract in the STREAMING STATE block above) ------
// K NAMED vector accumulators (v4..v7 stay zero and unused when K = 4). The
// feeds are always_inline (they sit in the producer's block loop); finish is
// out of line like the one-shot forms.
template <typename T, int K>
struct lane_state {
    typedef typename detail::vec<T>::type V;
    V v0, v1, v2, v3, v4, v5, v6, v7;
};

template <typename T, int K>
__attribute__((always_inline)) inline lane_state<T, K> lane_init() {
    static_assert(K == 4 || K == 8, "blade_fold: K is 4 or 8");
    lane_state<T, K> s;
    s.v0 = detail::zero<T>();
    s.v1 = s.v0; s.v2 = s.v0; s.v3 = s.v0; s.v4 = s.v0; s.v5 = s.v0; s.v6 = s.v0; s.v7 = s.v0;
    return s;
}

namespace detail {

/// nb whole blocks of B = K * W into the K accumulators, in order -- the
/// one-shot skeleton's block loop, verbatim.
template <typename T, int K, typename VStep>
__attribute__((always_inline)) inline void feed_blocks(lane_state<T, K>& s, size_t nb, const VStep& vstep) {
    typedef typename vec<T>::type V;
    constexpr size_t W = 32 / sizeof(T);
    constexpr size_t B = (size_t)K * W;
    V v0 = s.v0, v1 = s.v1, v2 = s.v2, v3 = s.v3;
    V v4 = s.v4, v5 = s.v5, v6 = s.v6, v7 = s.v7;
    size_t i = 0;
    if (K == 8) {
        for (size_t b = 0; b < nb; b++, i += B) {
            v0 = vstep(v0, i);
            v1 = vstep(v1, i + W);
            v2 = vstep(v2, i + 2 * W);
            v3 = vstep(v3, i + 3 * W);
            v4 = vstep(v4, i + 4 * W);
            v5 = vstep(v5, i + 5 * W);
            v6 = vstep(v6, i + 6 * W);
            v7 = vstep(v7, i + 7 * W);
        }
    } else {
        for (size_t b = 0; b < nb; b++, i += B) {
            v0 = vstep(v0, i);
            v1 = vstep(v1, i + W);
            v2 = vstep(v2, i + 2 * W);
            v3 = vstep(v3, i + 3 * W);
        }
    }
    s.v0 = v0; s.v1 = v1; s.v2 = v2; s.v3 = v3;
    s.v4 = v4; s.v5 = v5; s.v6 = v6; s.v7 = v7;
}

/// The last rem elements (ANY rem): residual whole blocks first, then whole
/// vectors through v0, the ascending combines, the scalar tail -- the rest of
/// the one-shot skeleton, verbatim.
template <typename T, int K, typename VStep, typename SStep>
__attribute__((always_inline)) inline T finish_blocks(const lane_state<T, K>& s0, size_t rem, const VStep& vstep, const SStep& sstep) {
    typedef typename vec<T>::type V;
    constexpr size_t W = 32 / sizeof(T);
    constexpr size_t B = (size_t)K * W;
    lane_state<T, K> s = s0;
    feed_blocks<T, K>(s, rem / B, vstep);
    size_t i = (rem / B) * B;
    V v0 = s.v0;
    for (; rem - i >= W; i += W) v0 = vstep(v0, i);
    v0 = v0 + s.v1;
    v0 = v0 + s.v2;
    v0 = v0 + s.v3;
    if (K == 8) {
        v0 = v0 + s.v4;
        v0 = v0 + s.v5;
        v0 = v0 + s.v6;
        v0 = v0 + s.v7;
    }
    T lanes[W];
    std::memcpy(lanes, &v0, 32);
    T r = lanes[0];
    for (size_t w = 1; w < W; w++) r = r + lanes[w];
    for (; i < rem; i++) r = sstep(r, i);
    return r;
}

} // namespace detail

/// Feed nb whole blocks (nb * lane_block<T, K>::value elements from p) of a
/// self-dot into s.
template <typename T, int K>
__attribute__((always_inline)) inline void feed_sq(lane_state<T, K>& s, const T* p, size_t nblocks) {
    typedef typename detail::vec<T>::type V;
    detail::feed_blocks<T, K>(s, nblocks,
        [&](V acc, size_t i) { const V x = detail::load<T>(p + i); return detail::madd(x, x, acc); });
}

/// The self-dot's value after the last rem elements (from tail).
template <typename T, int K>
BLADE_FOLD_NOINLINE T finish_sq(const lane_state<T, K>& s, const T* tail, size_t rem) {
    typedef typename detail::vec<T>::type V;
    return detail::finish_blocks<T, K>(s, rem,
        [&](V acc, size_t i) { const V x = detail::load<T>(tail + i); return detail::madd(x, x, acc); },
        [&](T acc, size_t i) { const T x = tail[i]; return BLADE_FOLD_MADD(x, x, acc); });
}

/// Feed nb whole blocks of a plain sum into s.
template <typename T, int K>
__attribute__((always_inline)) inline void feed_sum(lane_state<T, K>& s, const T* p, size_t nblocks) {
    typedef typename detail::vec<T>::type V;
    detail::feed_blocks<T, K>(s, nblocks,
        [&](V acc, size_t i) { return acc + detail::load<T>(p + i); });
}

/// The plain sum's value after the last rem elements (from tail).
template <typename T, int K>
BLADE_FOLD_NOINLINE T finish_sum(const lane_state<T, K>& s, const T* tail, size_t rem) {
    typedef typename detail::vec<T>::type V;
    return detail::finish_blocks<T, K>(s, rem,
        [&](V acc, size_t i) { return acc + detail::load<T>(tail + i); },
        [&](T acc, size_t i) { return acc + tail[i]; });
}

#else  // no vector extensions (MSVC): the model IS the implementation

template <typename T, int K> inline T sum(const T* a, size_t n) { return model::sum<T, K>(a, n); }
template <typename T, int K> inline T dot(const T* a, const T* b, size_t n) { return model::dot<T, K>(a, b, n); }
template <typename T, int K> inline T sq(const T* a, size_t n) { return model::sq<T, K>(a, n); }
template <typename T, int K> inline T dot3(const T* a, const T* b, const T* c, size_t n) { return model::dot3<T, K>(a, b, c, n); }
template <typename T, int K> using lane_state = model::lane_state<T, K>;
template <typename T, int K> inline lane_state<T, K> lane_init() { return model::lane_init<T, K>(); }
template <typename T, int K> inline void feed_sq(lane_state<T, K>& s, const T* p, size_t nb) { model::feed_sq<T, K>(s, p, nb); }
template <typename T, int K> inline T finish_sq(const lane_state<T, K>& s, const T* t, size_t rem) { return model::finish_sq<T, K>(s, t, rem); }
template <typename T, int K> inline void feed_sum(lane_state<T, K>& s, const T* p, size_t nb) { model::feed_sum<T, K>(s, p, nb); }
template <typename T, int K> inline T finish_sum(const lane_state<T, K>& s, const T* t, size_t rem) { return model::finish_sum<T, K>(s, t, rem); }

#endif

// ---------------------------------------------------------------------------
// THE SHORT FORM (ledger G678): the fold of a length N known at compile time,
// 1 <= N < 2W (8 cells of double, 16 of float), as the ascending chain from +0,
// inlined at the call site: no call, no vector accumulator to clear or merge.
//
// SAME BITS as `sum` / `dot` / `sq` / `dot3` <T, K>(.., N), for K = 4 and 8:
//   * N < W: the routine runs its scalar tail alone, r = +0 then r = r + e(i),
//     which is this loop.
//   * W <= N < 2W: no whole block of B = K * W remains, and exactly ONE vector:
//     v0[w] = +0 + e(w); accumulators 1..K-1 are +0. Adding those +0 changes
//     no bit, because +0 + e(w) is never -0. The lane fold is then
//     r = v0[0]; r = r + (+0 + e(w)), and the tail r = r + e(i). This chain adds
//     e(w) where the tree adds +0 + e(w): they differ only when e(w) is -0, and
//     r (never -0, having started at +0) plus either zero is r.
//   * From 2W cells a lane holds two terms (e(0) + e(W)): another association.
//   * Every product is rounded before its add by the same BLADE_FOLD_ROUND.
//
// THE PLAIN SUM IS ROUNDED TOO, which the routine does not need: its cells come
// from memory. Inlined, g++ can forward a cell the caller has just stored as
// `u * v` into this add and fuse the two under -ffp-contract=fast.
//
// `exact` says that argument holds on the target: arithmetic in the type itself
// (no excess precision) whose only fused multiply-add is the one
// BLADE_FOLD_ROUND stops -- x86-64 (SSE) and AArch64. Elsewhere the form calls
// the routine.
//
// `ROUNDED = false` (BLADE_SHORT_FUSE=1, off by default; decision G1156): the
// products are left to the compiler, which may fuse each with its addition and
// pack the sums of neighbouring rows. Not the routine's bits, and not the same
// bits at two places of one program. The emitter writes it for a licensed fold
// only, never in a `where repro` body or a reproducible build.
//
// Members of a struct, not functions of the namespace: src/CppReservedNames.txt
// lists the functions of every namespace, and this adds none.
// ---------------------------------------------------------------------------
template <typename T, int N, bool ROUNDED = true>
struct chain {
    static_assert(N >= 1 && N < (int)(2 * (32 / sizeof(T))), "blade_fold::chain: 1 <= N < 2W");
#if ((defined(__x86_64__) || defined(_M_X64)) && !defined(__FMA4__)) || defined(__aarch64__)
    static constexpr bool exact = true;
#else
    static constexpr bool exact = false;
#endif

    /// acc + x * y
    __attribute__((always_inline)) static inline T step(T x, T y, T acc) {
        if constexpr (ROUNDED) return BLADE_FOLD_MADD(x, y, acc);
        else return acc + x * y;
    }

    /// sum_t a[t]
    __attribute__((always_inline)) static inline T sum(const T* a) {
        if constexpr (!exact) return ::blade_fold::sum<T, 8>(a, (size_t)N);
        else {
            T r = T(0);
            for (int i = 0; i < N; i++) { T x = a[i]; BLADE_FOLD_ROUND(x); r = r + x; }
            return r;
        }
    }
    /// sum_t a[t] * b[t]
    __attribute__((always_inline)) static inline T dot(const T* a, const T* b) {
        if constexpr (!exact) return ::blade_fold::dot<T, 8>(a, b, (size_t)N);
        else {
            T r = T(0);
            for (int i = 0; i < N; i++) r = step(a[i], b[i], r);
            return r;
        }
    }
    /// sum_t a[t] * a[t]
    __attribute__((always_inline)) static inline T sq(const T* a) {
        if constexpr (!exact) return ::blade_fold::sq<T, 8>(a, (size_t)N);
        else {
            T r = T(0);
            for (int i = 0; i < N; i++) { const T x = a[i]; r = step(x, x, r); }
            return r;
        }
    }
    /// sum_t (a[t] * b[t]) * c[t]
    __attribute__((always_inline)) static inline T dot3(const T* a, const T* b, const T* c) {
        if constexpr (!exact) return ::blade_fold::dot3<T, 8>(a, b, c, (size_t)N);
        else {
            T r = T(0);
            for (int i = 0; i < N; i++) r = step(a[i] * b[i], c[i], r);
            return r;
        }
    }
};

// ---------------------------------------------------------------------------
// FOLDS OVER TERMS THAT ARE NOT STORED. `e(i)` is the i-th term as the emitter
// writes it (the map kernel's body over its peeled operands); a functor, so the
// same text serves every form.
//
// `terms<OP, B>::fold(n, e)`: a licensed `+` or `*` fold in B interleaved chains
// (chain c owns the terms c, c + B, ...), where `omp simd reduction` gives g++
// one vector accumulator and so one vector of terms per add latency. The value
// is a function of the terms, B and n alone: whole blocks of B, then groups of 8
// into the first 8 chains, the chains folded pairwise by halves, the last < 8
// terms one by one. (As in the simd form, a product inside a term may fuse with
// the chain's add under -ffp-contract=fast.) B is a multiple of 8.
//
// `pick<KIND>`: a fold whose kernel picks one of its arguments by a comparison
// (blade_select_fold.h, the serial chain's bits in every build). `cells` folds
// stored cells; `fold` evaluates the terms, which write nothing, each once into a
// block of 512 on the stack, and folds the block. Kinds 8 and 9 are the language's
// `max` and `min` (blade_arith::maximum / minimum): a NaN is kept and -0.0 is below
// 0.0, so every order gives one value, and both run in 32 interleaved chains.
//
// Structs with static members, for the reason given at `chain`.
// ---------------------------------------------------------------------------
// a loop over terms of T, one 64-byte vector at a time where there are such; SHORT: 32 bytes (`terms::BYTES`)
#if defined(__AVX512F__) && defined(__GNUC__) && !defined(__clang__)
#define BLADE_FOLD_JOIN_SIMD(T) BLADE_FOLD_JOIN_PRAGMA(omp simd simdlen(64 / sizeof(T)))
#define BLADE_FOLD_SHORT_SIMD(T) BLADE_FOLD_JOIN_PRAGMA(omp simd simdlen(32 / sizeof(T)))
#else
#define BLADE_FOLD_JOIN_SIMD(T) BLADE_FOLD_JOIN_PRAGMA(omp simd)
#define BLADE_FOLD_SHORT_SIMD(T) BLADE_FOLD_JOIN_PRAGMA(omp simd)
#endif
#define BLADE_FOLD_JOIN_PRAGMA(x) _Pragma(#x)

// TERMS THAT MAY THROW. In a library build a failure is a C++ exception (blade_library.hpp), and no exception may
// leave an `omp simd` loop. The emitter of a library wraps a term functor that may fail in `throwing(...)`
// (CodeGenLibrary.captureWorkerFailures), and the folds below give such terms their loops without the pragma. The
// chains are written out, so the value is the same. A program wraps nothing.
template <typename F> struct throwing_terms {
    F f;
    template <typename... A> __attribute__((always_inline)) inline auto operator()(A... a) const -> decltype(f(a...)) { return f(a...); }
};
template <typename F> inline throwing_terms<F> throwing(F f) { return throwing_terms<F>{ f }; }
template <typename E> struct terms_throw { static constexpr bool value = false; };
template <typename F> struct terms_throw<throwing_terms<F>> { static constexpr bool value = true; };

template <char OP, int B>
struct terms {
    static_assert(B >= 8 && B % 8 == 0 && (OP == '+' || OP == '*'), "blade_fold::terms");
    template <typename T>
    __attribute__((always_inline)) static inline T step(T a, T b) {
        if constexpr (OP == '+') return a + b; else return a * b;
    }
    // Bytes of a vector. A long fold takes 64 whatever the compiler would prefer. A short one (16 chains and fewer) takes
    // 32: it often reads cells written just before it by a short map, which stores 32 bytes at a time, and a load that
    // spans two stores still under way waits for both to reach the cache (45 cells: 24 ns, 6 with 32 bytes).
    static constexpr int BYTES = B > 16 ? 64 : 32;
#if defined(__AVX512F__) && defined(__GNUC__) && !defined(__clang__)
#define BLADE_FOLD_WIDTH_SIMD(bytes, N) BLADE_FOLD_JOIN_PRAGMA(omp simd simdlen((bytes) / sizeof(N)))
#else
#define BLADE_FOLD_WIDTH_SIMD(bytes, N) BLADE_FOLD_JOIN_PRAGMA(omp simd)
#endif
    template <typename T, typename N = T, typename E>
    __attribute__((always_inline)) static inline T fold(size_t n, const E& e) {
        // a short fold of a length the compiler does not know: the ends of 32 chains would cost more than they gain
        if constexpr (B == 32)
            if (n < 128) return terms<OP, 16>::template fold<T, N>(n, e);
        alignas(64) T acc[B];
        // -0 is the sum's identity: a fold of nothing but -0 stays -0, as the serial chain's
        for (int c = 0; c < B; c++) acc[c] = OP == '+' ? -T(0) : T(1);
        size_t i = 0;
        if constexpr (terms_throw<E>::value) {
            for (; n - i >= (size_t)B; i += B)
                for (int c = 0; c < B; c++) acc[c] = step<T>(acc[c], e(i + c));
            if constexpr (B > 8)
                for (; n - i >= 8; i += 8)
                    for (int c = 0; c < 8; c++) acc[c] = step<T>(acc[c], e(i + c));
            if constexpr (BYTES == 32)
                for (; n - i >= 4; i += 4)
                    for (int c = 0; c < 4; c++) acc[c] = step<T>(acc[c], e(i + c));
        } else {
            for (; n - i >= (size_t)B; i += B) {
                BLADE_FOLD_WIDTH_SIMD(BYTES, N)
                for (int c = 0; c < B; c++) acc[c] = step<T>(acc[c], e(i + c));
            }
            if constexpr (B > 8)
                for (; n - i >= 8; i += 8) {
                    _Pragma("omp simd")
                    for (int c = 0; c < 8; c++) acc[c] = step<T>(acc[c], e(i + c));
                }
            if constexpr (BYTES == 32)
                for (; n - i >= 4; i += 4) {
                    _Pragma("omp simd")
                    for (int c = 0; c < 4; c++) acc[c] = step<T>(acc[c], e(i + c));
                }
        }
        _Pragma("GCC unroll 8")
        for (int h = B / 2; h > 0; h /= 2)
            for (int c = 0; c < h; c++) acc[c] = step<T>(acc[c], acc[c + h]);
        T r = acc[0];
        for (; i < n; i++) r = step<T>(r, e(i));
        return r;
    }
};

/// A licensed + or * fold of every row of a matrix, R rows at once, each in one vector's worth of chains: the R
/// accumulators keep both add units busy where one row's fold waits for its own adds, and a vector the rows share (the x
/// of A x) is read once for all. Each row's value is `terms<OP, W>`'s, whatever R.
template <char OP, typename T>
struct rows {
#if defined(__AVX512F__)
    static constexpr int W = 64 / (int)sizeof(T), R = 8;
#else
    static constexpr int W = 32 / (int)sizeof(T) < 8 ? 8 : 32 / (int)sizeof(T), R = 32 / (int)sizeof(T) < 8 ? 4 : 8;
#endif
    /// `e(r, j)`: term j of row r.
    template <int M, typename E>
    __attribute__((always_inline)) static inline void fold(T (&out)[M], size_t n, const E& e) {
        T acc[M][W];
        for (int r = 0; r < M; r++)
            for (int c = 0; c < W; c++) acc[r][c] = OP == '+' ? -T(0) : T(1);
        size_t j = 0;
        for (; n - j >= (size_t)W; j += W) {
            _Pragma("GCC unroll 8")
            for (int r = 0; r < M; r++) {
                if constexpr (terms_throw<E>::value) {
                    for (int c = 0; c < W; c++) acc[r][c] = terms<OP, 8>::template step<T>(acc[r][c], e(r, j + c));
                } else {
                    BLADE_FOLD_JOIN_SIMD(T)
                    for (int c = 0; c < W; c++) acc[r][c] = terms<OP, 8>::template step<T>(acc[r][c], e(r, j + c));
                }
            }
        }
        _Pragma("GCC unroll 8")
        for (int r = 0; r < M; r++) {
            for (int h = W / 2; h > 0; h /= 2)
                for (int c = 0; c < h; c++) acc[r][c] = terms<OP, 8>::template step<T>(acc[r][c], acc[r][c + h]);
            out[r] = acc[r][0];
        }
        for (; j < n; j++)
            for (int r = 0; r < M; r++) out[r] = terms<OP, 8>::template step<T>(out[r], e(r, j));
    }
};

template <int KIND>
struct pick {
    template <typename T>
    __attribute__((always_inline)) static inline T step(T a, T x) {
        if constexpr (KIND == 0) return a > x ? a : x;
        else if constexpr (KIND == 1) return a >= x ? a : x;
        else if constexpr (KIND == 2) return x > a ? x : a;
        else if constexpr (KIND == 3) return x >= a ? x : a;
        else if constexpr (KIND == 4) return a < x ? a : x;
        else if constexpr (KIND == 5) return a <= x ? a : x;
        else if constexpr (KIND == 6) return x < a ? x : a;
        else if constexpr (KIND == 7) return x <= a ? x : a;
        else {
            // equal numbers other than zeros are one; of two zeros the sum is +0 unless both are -0
            const T far = KIND == 8 ? (a > x ? a : x) : (a < x ? a : x);
            const T zero = KIND == 8 ? a + x : -(-a - x);
            return a != a || x != x || (a == T(0) && x == T(0)) ? zero : far;
        }
    }
    /// Kinds 8 and 9: whole blocks of 32 terms, then one by one.
    template <typename T, typename E>
    __attribute__((always_inline)) static inline T chains(T s, size_t n, const E& e) {
        constexpr int B = 32;
        alignas(64) T c[B];
        for (int k = 0; k < B; k++) c[k] = s;
        size_t i = 0;
        for (; n - i >= (size_t)B; i += B) {
            if constexpr (terms_throw<E>::value) {
                for (int k = 0; k < B; k++) c[k] = step<T>(c[k], e(i + k));
            } else {
                BLADE_FOLD_JOIN_SIMD(T)
                for (int k = 0; k < B; k++) c[k] = step<T>(c[k], e(i + k));
            }
        }
        for (int h = B / 2; h > 0; h /= 2)
            for (int k = 0; k < h; k++) c[k] = step<T>(c[k], c[k + h]);
        T r = c[0];
        for (; i < n; i++) r = step<T>(r, e(i));
        return r;
    }
#if defined(BLADE_FOLD_LANES_VECTOR)
    static inline double cells(double s, const double* p, size_t n) {
        if constexpr (KIND >= 8) return chains<double>(s, n, [p](size_t i) { return p[i]; });
        else if constexpr (KIND == 0) return bsf_fold_f64_0(s, p, n);
        else if constexpr (KIND == 1) return bsf_fold_f64_1(s, p, n);
        else if constexpr (KIND == 2) return bsf_fold_f64_2(s, p, n);
        else if constexpr (KIND == 3) return bsf_fold_f64_3(s, p, n);
        else if constexpr (KIND == 4) return bsf_fold_f64_4(s, p, n);
        else if constexpr (KIND == 5) return bsf_fold_f64_5(s, p, n);
        else if constexpr (KIND == 6) return bsf_fold_f64_6(s, p, n);
        else return bsf_fold_f64_7(s, p, n);
    }
    static inline float cells(float s, const float* p, size_t n) {
        if constexpr (KIND >= 8) return chains<float>(s, n, [p](size_t i) { return p[i]; });
        else if constexpr (KIND == 0) return bsf_fold_f32_0(s, p, n);
        else if constexpr (KIND == 1) return bsf_fold_f32_1(s, p, n);
        else if constexpr (KIND == 2) return bsf_fold_f32_2(s, p, n);
        else if constexpr (KIND == 3) return bsf_fold_f32_3(s, p, n);
        else if constexpr (KIND == 4) return bsf_fold_f32_4(s, p, n);
        else if constexpr (KIND == 5) return bsf_fold_f32_5(s, p, n);
        else if constexpr (KIND == 6) return bsf_fold_f32_6(s, p, n);
        else return bsf_fold_f32_7(s, p, n);
    }
    // an integer has no NaN and one zero: which of two equal cells is taken cannot be seen
    static inline int64_t cells(int64_t s, const int64_t* p, size_t n) {
        if constexpr (KIND < 4) return bsf_fold_i64_0(s, p, n); else return bsf_fold_i64_4(s, p, n);
    }
    static inline int32_t cells(int32_t s, const int32_t* p, size_t n) {
        if constexpr (KIND < 4) return bsf_fold_i32_0(s, p, n); else return bsf_fold_i32_4(s, p, n);
    }
#else
    template <typename T>
    static inline T cells(T s, const T* p, size_t n) {
        for (size_t i = 0; i < n; i++) s = step<T>(s, p[i]);
        return s;
    }
#endif
    template <typename T, typename E>
    __attribute__((always_inline)) static inline T fold(T s, size_t n, const E& e) {
        if constexpr (KIND >= 8) return chains<T>(s, n, e);
        constexpr size_t L = 512;
        if (n < 16) {
            for (size_t i = 0; i < n; i++) s = step<T>(s, e(i));
            return s;
        }
        alignas(64) T b[L];
        size_t i = 0;
        for (; n - i >= L; i += L) {
            if constexpr (terms_throw<E>::value) {
                for (size_t c = 0; c < L; c++) b[c] = e(i + c);
            } else {
                BLADE_FOLD_JOIN_SIMD(T)
                for (size_t c = 0; c < L; c++) b[c] = e(i + c);
            }
            s = cells(s, b, L);
        }
        const size_t m = n - i;
        if constexpr (terms_throw<E>::value) {
            for (size_t c = 0; c < m; c++) b[c] = e(i + c);
        } else {
            BLADE_FOLD_JOIN_SIMD(T)
            for (size_t c = 0; c < m; c++) b[c] = e(i + c);
        }
        return i < n ? cells(s, b, n - i) : s;
    }
};

/// Folds with `||` and `&&` over truth values, stopped at the block that decides them (the terms write nothing, so
/// what is not evaluated is not missed). `cells`: stored; `fold`: terms, 1024 at a time.
template <bool SEEK>
struct seek {
    /// Is some cell SEEK?
    static inline bool cells(const bool* p, size_t n) { return n > 0 && std::memchr(p, SEEK ? 1 : 0, n) != nullptr; }
    /// F: a flag as wide as the narrowest cells the terms read, so a comparison and its flag share a vector.
    template <typename F, typename E>
    __attribute__((always_inline)) static inline bool fold(size_t n, const E& e) {
        for (size_t i = 0; i < n; i += 1024) {
            const size_t m = n - i < 1024 ? n - i : 1024;
            F hit[32] = {};
            F any = 0;
            size_t c = 0;
            for (; m - c >= 32; c += 32) {
                if constexpr (terms_throw<E>::value) {
                    for (int k = 0; k < 32; k++) hit[k] |= (F)(e(i + c + k) == SEEK);
                } else {
                    BLADE_FOLD_JOIN_SIMD(F)
                    for (int k = 0; k < 32; k++) hit[k] |= (F)(e(i + c + k) == SEEK);
                }
            }
            for (; c < m; c++) any |= (F)(e(i + c) == SEEK);
            for (int k = 0; k < 32; k++) any |= hit[k];
            if (any) return true;
        }
        return false;
    }
};

/// `pick_at<KIND, NAN_FIRST>`: the place of the cell a picking fold over tuples ends with (blade_select_fold.h's
/// bsf_arg), -1 for the seed. `cells` searches stored keys, `terms` keys given by a functor, evaluated in order, each
/// once, a block at a time.
template <int KIND, bool NAN_FIRST>
struct pick_at {
#if defined(BLADE_FOLD_LANES_VECTOR)
    static inline int64_t cells(double s, const double* p, size_t n) { return bsf_arg_f64(KIND, NAN_FIRST, s, p, n); }
    static inline int64_t cells(float s, const float* p, size_t n) { return bsf_arg_f32(KIND, NAN_FIRST, s, p, n); }
    static inline int64_t cells(int64_t s, const int64_t* p, size_t n) { return bsf_arg_i64(KIND, NAN_FIRST, s, p, n); }
    static inline int64_t cells(int32_t s, const int32_t* p, size_t n) { return bsf_arg_i32(KIND, NAN_FIRST, s, p, n); }
#else
    template <typename T>
    static inline int64_t cells(T s, const T* p, size_t n) {
        int64_t at = -1;
        for (size_t i = 0; i < n; i++) {
            const T x = p[i];
            const bool take = KIND == 0 ? !(s > x) : KIND == 1 ? !(s >= x) : KIND == 3 ? x >= s
                            : KIND == 4 ? !(s < x) : KIND == 5 ? !(s <= x) : KIND == 7 ? x <= s
                            : (KIND == 2 ? x > s : x < s) || (NAN_FIRST && x != x && s == s);
            if (take) { s = x; at = (int64_t)i; }
        }
        return at;
    }
#endif
    template <typename T, typename E>
    static inline int64_t terms(T s, size_t n, const E& e) {
        constexpr size_t L = 1024;
        alignas(64) T b[L];
        int64_t at = -1;
        for (size_t i = 0; i < n; i += L) {
            const size_t m = n - i < L ? n - i : L;
            for (size_t c = 0; c < m; c++) b[c] = e(i + c);
            const int64_t j = cells(s, b, m);
            if (j >= 0) { at = (int64_t)i + j; s = b[j]; }
        }
        return at;
    }
};

// ---------------------------------------------------------------------------
// SEVERAL FOLDS IN ONE PASS (a reduction join): every leg keeps B interleaved chains and the emitted loop computes the
// legs' terms once per index and puts them. `sum_leg` is a licensed + or * (terms' rule); `pick_leg` a maximum or
// minimum with the serial chain's bits: it notes a NaN, where the kind forgets what precedes one, and `finish` then
// folds the leg again on its own, exactly; a zero is looked up for its sign.
// ---------------------------------------------------------------------------

template <char OP, int B, typename T>
struct sum_leg {
    alignas(64) T c[B];
    __attribute__((always_inline)) sum_leg() { for (int k = 0; k < B; k++) c[k] = OP == '+' ? -T(0) : T(1); }
    __attribute__((always_inline)) void put(int k, T v) { c[k] = terms<OP, B>::template step<T>(c[k], v); }
    __attribute__((always_inline)) T total() {
        for (int h = B / 2; h > 0; h /= 2)
            for (int k = 0; k < h; k++) c[k] = terms<OP, B>::template step<T>(c[k], c[k + h]);
        return c[0];
    }
};

template <int KIND, int B, typename T>
struct pick_leg {
    static constexpr bool real = T(0.5) != T(0);
    static constexpr bool forgets = real && KIND < 8 && KIND % 4 < 2;
    T seed;
    alignas(64) T c[B];
    alignas(64) T nan[B];
    bool met = false;
    __attribute__((always_inline)) explicit pick_leg(T s) : seed(s) { for (int k = 0; k < B; k++) { c[k] = s; nan[k] = T(0); } }
    __attribute__((always_inline)) void put(int k, T v) {
        c[k] = pick<KIND>::template step<T>(c[k], v);
        // v * 0 is a zero for every number and a NaN for a NaN (and an infinity, which then only costs a second fold):
        // one fused step, where a comparison and a choice take two
        if constexpr (forgets) nan[k] = nan[k] + v * T(0);
    }
    /// One more cell after the chains: r is their total, or a later value.
    __attribute__((always_inline)) T step(T r, T v) {
        if constexpr (forgets) met |= v != v;
        return pick<KIND>::template step<T>(r, v);
    }
    __attribute__((always_inline)) T total() {
        for (int h = B / 2; h > 0; h /= 2)
            for (int k = 0; k < h; k++) {
                c[k] = pick<KIND>::template step<T>(c[k], c[k + h]);
                if constexpr (forgets) nan[k] = nan[k] + nan[k + h];
            }
        if constexpr (forgets) met = nan[0] != nan[0];
        return c[0];
    }
    template <typename E>
    __attribute__((always_inline)) T finish(T r, size_t n, const E& e) {
        // (kinds 8 and 9: the chains are exact)
        if constexpr (real && KIND < 8) {
            if (!forgets && seed != seed) return seed;
            if (met) return again(seed, n, e);
            if (r == T(0)) return zero(seed, n, e);
        }
        return r;
    }
    // static: a call that took `this` would keep the chains in memory
    template <typename E> __attribute__((noinline)) static T again(T seed, size_t n, const E& e) { return pick<KIND>::template fold<T>(seed, n, e); }
    template <typename E> __attribute__((noinline)) static T zero(T seed, size_t n, const E& e) {
        if constexpr (KIND == 0 || KIND == 3 || KIND == 4 || KIND == 7) {
            while (n > 0) { const T x = e(--n); if (x == T(0)) return x; }
            return seed;
        } else {
            if (seed == T(0)) return seed;
            for (size_t i = 0; i < n; i++) { const T x = e(i); if (x == T(0)) return x; }
            return seed;
        }
    }
};

/// The same fold alone, of a length known to be short: 16 chains in 32-byte vectors, which read cells written just before
/// without a wait (`terms::BYTES`); bsf_fold's 64-byte vectors begin to gain at about 128 cells.
template <int KIND, typename T, typename E>
__attribute__((always_inline)) static inline T pick_short(T seed, size_t n, const E& e) {
    pick_leg<KIND, 16, T> leg(seed);
    size_t i = 0;
    for (; n - i >= 16; i += 16) {
        if constexpr (terms_throw<E>::value) {
            for (int k = 0; k < 16; k++) leg.put(k, e(i + k));
        } else {
            BLADE_FOLD_SHORT_SIMD(T)
            for (int k = 0; k < 16; k++) leg.put(k, e(i + k));
        }
    }
    for (; n - i >= 4; i += 4) {
        if constexpr (terms_throw<E>::value) {
            for (int k = 0; k < 4; k++) leg.put(k, e(i + k));
        } else {
            BLADE_FOLD_SHORT_SIMD(T)
            for (int k = 0; k < 4; k++) leg.put(k, e(i + k));
        }
    }
    T r = leg.total();
    for (; i < n; i++) r = leg.step(r, e(i));
    return leg.finish(r, n, e);
}

} // namespace blade_fold

#endif // BLADE_FOLD_LANES_HPP

// syrk_tile_tests.cpp -- RAW-BIT tests of the packed-triangle SYRK tile
// (blade_tiles.h core + blade_pgemm::?syrk_tri driver) and of the rectangular
// drivers (?gemm_nn, ?gemm_nt), Float64 and Float32, against the serial
// per-cell prodsum it replaces, compiled in the SAME translation unit and the
// SAME -ffp-contract mode (the runner, tests/SyrkTileTests.fs, builds this file
// twice: -ffp-contract=off -- bitwise by construction -- and =fast, the user
// default, where both sides must contract alike).
//
// The reference is the emitted serial form verbatim:
//     double __ps = 0; for (t ascending) __ps += X[i][t] * X[j][t];
// Every packed cell is compared by memcmp (bits, not values), the pool's guard
// cells before/after and the slack never touched, for:
//   p = 0..30 and every p mod 24 up to 72, plus 97, 101, 193 and an NC edge
//     (2049, 2057: a second column block);
//   k = 0..17, KC-1 / KC / KC+1 around both the default cap and small caps that
//     force several K blocks (the stored-partial reload path);
//   S = 0 (inclusive SymIdx) and S = 1 (strict);
//   serial and threaded (every team size gives the same bits);
//   data: random signed, heavy cancellation, signed zeros, subnormals, Inf/NaN.
// Output: one `[FAIL]: <name>` line per failure, then
//   SYRK TILE TESTS: <passed>/<total> passed
#include "blade_packed_gemm.hpp"
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <cmath>
#include <vector>
#include <string>
#include <limits>

namespace {

int g_total = 0, g_passed = 0;

void check(bool ok, const std::string& name) {
    g_total++;
    if (ok) g_passed++;
    else std::printf("[FAIL]: %s\n", name.c_str());
}

// Deterministic generator (splitmix64).
struct Rng {
    unsigned long long s;
    explicit Rng(unsigned long long seed) : s(seed) {}
    unsigned long long next() {
        unsigned long long z = (s += 0x9E3779B97F4A7C15ULL);
        z = (z ^ (z >> 30)) * 0xBF58476D1CE4E5B9ULL;
        z = (z ^ (z >> 27)) * 0x94D049BB133111EBULL;
        return z ^ (z >> 31);
    }
    double unit() { return (double)(next() >> 11) * (1.0 / 9007199254740992.0); }
};

enum Data { Random, Cancel, Zeros, Subnormal, NonFinite, Positive };

const char* dataName(Data d) {
    switch (d) {
    case Random: return "random"; case Cancel: return "cancel"; case Zeros: return "zeros";
    case Subnormal: return "subnormal"; case NonFinite: return "nonfinite"; case Positive: return "positive";
    }
    return "?";
}

inline void syrk(size_t p, size_t k, double* const* X, double* const* C, size_t S, bool th, size_t kc, int sk, double sc, size_t G, int edge) {
    blade_pgemm::dsyrk_tri(p, k, X, C, S, th, kc, sk, sc, G, edge);
}
inline void syrk(size_t p, size_t k, float* const* X, float* const* C, size_t S, bool th, size_t kc, int sk, float sc, size_t G, int edge) {
    blade_pgemm::ssyrk_tri(p, k, X, C, S, th, kc, sk, sc, G, edge);
}
inline void gemm(bool transB, size_t m, size_t k, size_t n, double* const* A, double* const* B, double* const* C, bool th) {
    if (transB) blade_pgemm::dgemm_nt(m, k, n, A, B, C, th); else blade_pgemm::dgemm_nn(m, k, n, A, B, C, th);
}
inline void gemm(bool transB, size_t m, size_t k, size_t n, float* const* A, float* const* B, float* const* C, bool th) {
    if (transB) blade_pgemm::sgemm_nt(m, k, n, A, B, C, th); else blade_pgemm::sgemm_nn(m, k, n, A, B, C, th);
}

long long g_plain_cells = 0, g_plain_diff = 0;
double g_plain_maxrel = 0.0;
long long g_jam_cells = 0, g_jam_diff = 0;

template <typename T>
struct Suite {

static constexpr bool F32 = sizeof(T) == 4;
static constexpr size_t VL = blade_pgemm::Tile<T>::VL;
static constexpr size_t NR = blade_pgemm::Tile<T>::NR;

static T gen(Rng& r, Data d) {
    const double tiny = F32 ? 1e-30 : 1e-300, sub = F32 ? 1e-20 : 1e-160;
    return (T)gen64(r, d, tiny, sub);
}

static double gen64(Rng& r, Data d, double tiny, double sub) {
    switch (d) {
    case Random: return r.unit() * 2.0 - 1.0;
    case Positive: return r.unit();
    case Cancel: {
        // large terms of both signs plus small ones: the order of the chain
        // decides the low bits.
        const double big = (r.next() & 1) ? 1e8 : -1e8;
        return (r.next() % 3 == 0) ? big * (1.0 + r.unit()) : r.unit() * 1e-3;
    }
    case Zeros: {
        const unsigned long long u = r.next() % 4;
        return u == 0 ? 0.0 : u == 1 ? -0.0 : (r.unit() - 0.5) * tiny;
    }
    case Subnormal: return (r.unit() - 0.5) * sub;   // products land subnormal
    case NonFinite: {
        const unsigned long long u = r.next() % 50;
        if (u == 0) return std::numeric_limits<double>::infinity();
        if (u == 1) return -std::numeric_limits<double>::infinity();
        return r.unit() * 2.0 - 1.0;
    }
    }
    return 0.0;
}

// The serial references.
//
// -ffp-contract=off (the differential gates' mode): Blade's emitted repro
// prodsum, verbatim -- every step is round(round(a*b) + acc) -- and the tile
// must equal it bit for bit.
//
// -ffp-contract=fast (the runner defines BLADE_TEST_FMA_REF): the reference is
// the FULLY CONTRACTED ascending chain, one fma per step, spelled with std::fma
// so no compiler decision can move it. NOT the plain loop: under =fast g++
// vectorizes `__ps += a[t] * b[t]` as an in-order reduction (vmulpd products,
// then four scalar vaddsd in order) and fuses only the scalar tail, so the
// loop's bits under =fast are a per-loop vectorizer artifact, not one chain.
// The tile's vector-extension `c += a * b` contracts every step (vfmadd231pd),
// so under =fast it IS the one-fma-per-step chain. `plain_dot` is kept to
// MEASURE how far the old per-cell loop sits from the tile (reported, not
// gated).
__attribute__((noinline))
static T plain_dot(const T* a, const T* b, size_t k) {
    T __ps = 0;
    for (size_t __pt = 0; __pt < k; __pt++) { __ps += a[__pt] * b[__pt]; }
    return __ps;
}

#ifdef BLADE_TEST_FMA_REF
__attribute__((noinline))
static T serial_dot(const T* a, const T* b, size_t k) {
    T __ps = 0;
    for (size_t __pt = 0; __pt < k; __pt++) __ps = std::fma(a[__pt], b[__pt], __ps);
    return __ps;
}
#else
static T serial_dot(const T* a, const T* b, size_t k) { return plain_dot(a, b, k); }
#endif

// A signalling-NaN pattern of the element's width.
static void put_guard(T& v) {
    if (F32) { const unsigned g = 0x7FA1BEEFU; std::memcpy(&v, &g, sizeof(T)); }
    else { const unsigned long long g = 0x7FF4DEADBEEF1234ULL; std::memcpy(&v, &g, sizeof(T)); }
}
static bool is_guard(const T& v) {
    T g;
    put_guard(g);
    return std::memcmp(&v, &g, sizeof(T)) == 0;
}

__attribute__((noinline)) static T scaled(T v, int sk, T sc) {
    return sk == 1 ? v / sc : sk == 2 ? v * sc : v;
}

// G = row panels per group (dsyrk_tri's rowGroup: the driver's visiting
// order, never a bit); sk / sc = the kernel's scalar tail fused into the
// last K block's store (the reference applies the same one operation to the
// finished serial chain).
static bool run_case(size_t p, size_t k, size_t S, Data d, bool threaded, size_t kcMax,
              unsigned long long seed, size_t G = 1, int sk = 0, T sc = 0.0) {
    Rng r(seed * 1000003ULL + p * 131 + k * 7 + S);
    // X: p rows, each k samples, separately allocated (a row skeleton, as Blade's).
    std::vector<std::vector<T>> rows(p, std::vector<T>(k + 1));
    std::vector<T*> X(p + 1, nullptr);
    for (size_t i = 0; i < p; i++) {
        for (size_t t = 0; t < k; t++) rows[i][t] = gen(r, d);
        X[i] = rows[i].data();
    }
    // C: the packed triangle, left-justified rows, guard cells on both sides.
    const size_t cells = (p > S) ? (S ? p * (p - 1) / 2 : p * (p + 1) / 2) : 0;
    const size_t pad = 16;
    std::vector<T> pool(cells + 2 * pad);
    for (auto& v : pool) put_guard(v);
    std::vector<T*> C(p + 1, nullptr);
    size_t off = 0;
    for (size_t i = 0; i + S < p; i++) { C[i] = pool.data() + pad + off; off += p - i - S; }
    syrk(p, k, X.data(), C.data(), S, threaded, kcMax, sk, sc, G, 0);
    bool ok = true;
    // The LIVE-ACCUMULATOR edge kloops (edge = 1): the same stored bytes as
    // the full kloop's, guards included.
    {
        std::vector<T> pool1(cells + 2 * pad);
        for (auto& v : pool1) put_guard(v);
        std::vector<T*> C1(p + 1, nullptr);
        size_t off1 = 0;
        for (size_t i = 0; i + S < p; i++) { C1[i] = pool1.data() + pad + off1; off1 += p - i - S; }
        syrk(p, k, X.data(), C1.data(), S, threaded, kcMax, sk, sc, G, 1);
        if (std::memcmp(pool.data(), pool1.data(), pool.size() * sizeof(T)) != 0) {
            std::printf("  edge=1: the pool differs from edge=0's\n");
            ok = false;
        }
    }
    for (size_t i = 0; i + S < p && ok; i++)
        for (size_t j = i + S; j < p; j++) {
            const T want = scaled(serial_dot(X[i], X[j], k), sk, sc);
            const T got = C[i][j - i - S];
            const T plain = scaled(plain_dot(X[i], X[j], k), sk, sc);
            if (std::isfinite(plain) && std::isfinite(got)) {
                g_plain_cells++;
                if (std::memcmp(&plain, &got, sizeof(T)) != 0) {
                    g_plain_diff++;
                    const double den = std::fabs(plain) > 0 ? std::fabs(plain) : 1.0;
                    const double rel = std::fabs(plain - got) / den;
                    if (d != Cancel && rel > g_plain_maxrel) g_plain_maxrel = rel;
                }
            }
            if (std::memcmp(&want, &got, sizeof(T)) != 0) {
                std::printf("  cell (%zu, %zu): want %a got %a\n", i, j, want, got);
                ok = false;
                break;
            }
        }
    for (size_t g = 0; g < pad; g++) {
        if (!is_guard(pool[g]) || !is_guard(pool[pad + cells + g])) {
            std::printf("  guard cell %zu overwritten\n", g);
            ok = false;
            break;
        }
    }
    return ok;
}

// ---- the gram(A, A) NODE route ----------------------------------------------
// The BLAS-off gram node used to emit the triangular gram jam (CodeGenExpr
// materializeGramForm): per row i, cells j = i.. in tiles of R = 6 named
// accumulators, `__gacc_r += A[i][k] * conj_scalar(A[j][k])` for k ascending,
// then a one-cell remainder. That is reproduced here VERBATIM in arithmetic
// (conj_scalar is the identity on a real element, as in
// nested_array_utilities.hpp) so the tile is checked against the exact code it
// replaced: gated under =off, measured under =fast (where g++ may fuse the
// jam's and the tile's steps differently, exactly as for the plain loop).
static inline T conj_scalar(T x) { return x; }

__attribute__((noinline))
static void gram_jam_ref(size_t m, size_t n, T* const* A, T* const* G) {
    const size_t triR = 6;
    for (size_t gi = 0; gi < m; gi++) {
        const T* growi = &A[gi][0];
        const size_t gspan = m - gi;
        size_t gjr = 0;
        for (; gjr + triR <= gspan; gjr += triR) {
            const T* gj[6];
            for (size_t r = 0; r < 6; r++) gj[r] = &A[gi + gjr + r][0];
            T a0 = T(), a1 = T(), a2 = T(), a3 = T(), a4 = T(), a5 = T();
            for (size_t gk = 0; gk < n; gk++) {
                a0 += growi[gk] * conj_scalar(gj[0][gk]);
                a1 += growi[gk] * conj_scalar(gj[1][gk]);
                a2 += growi[gk] * conj_scalar(gj[2][gk]);
                a3 += growi[gk] * conj_scalar(gj[3][gk]);
                a4 += growi[gk] * conj_scalar(gj[4][gk]);
                a5 += growi[gk] * conj_scalar(gj[5][gk]);
            }
            G[gi][gjr + 0] = a0; G[gi][gjr + 1] = a1; G[gi][gjr + 2] = a2;
            G[gi][gjr + 3] = a3; G[gi][gjr + 4] = a4; G[gi][gjr + 5] = a5;
        }
        for (; gjr < gspan; gjr++) {
            const T* growj = &A[gi + gjr][0];
            T gacc = T();
            for (size_t gk = 0; gk < n; gk++) gacc += growi[gk] * conj_scalar(growj[gk]);
            G[gi][gjr] = gacc;
        }
    }
}

// One gram(A, A) node shape: the call exactly as the node emits it
// (`dsyrk_tri(m, n, A.data, G.data, 0, threaded, 336)`), every packed cell
// against the serial chain (gated) and against the jam it replaced (gated
// under =off).
static bool run_gram_case(size_t m, size_t n, Data d, bool threaded, unsigned long long seed, size_t G = 1) {
    Rng r(seed * 7919ULL + m * 31 + n);
    std::vector<T> pool(m * n + 1);                  // a dense, contiguous pool, as allocate<> builds
    std::vector<T*> A(m + 1, nullptr);
    for (size_t i = 0; i < m; i++) {
        A[i] = pool.data() + i * n;
        for (size_t t = 0; t < n; t++) A[i][t] = gen(r, d);
    }
    const size_t cells = m * (m + 1) / 2;
    std::vector<T> gt(cells + 1), gj(cells + 1);
    std::vector<T*> Gt(m + 1, nullptr), Gj(m + 1, nullptr);
    size_t off = 0;
    for (size_t i = 0; i < m; i++) { Gt[i] = gt.data() + off; Gj[i] = gj.data() + off; off += m - i; }
    syrk(m, n, A.data(), Gt.data(), 0, threaded, 336, 0, 0.0, G, 1);   // the node's default edge
    gram_jam_ref(m, n, A.data(), Gj.data());
    bool ok = true;
    {
        std::vector<T> g0(cells + 1);
        std::vector<T*> G0(m + 1, nullptr);
        size_t o0 = 0;
        for (size_t i = 0; i < m; i++) { G0[i] = g0.data() + o0; o0 += m - i; }
        syrk(m, n, A.data(), G0.data(), 0, threaded, 336, 0, 0.0, G, 0);
        if (std::memcmp(g0.data(), gt.data(), cells * sizeof(T)) != 0) {
            std::printf("  gram node: edge=1 differs from edge=0\n");
            ok = false;
        }
    }
    for (size_t i = 0; i < m && ok; i++)
        for (size_t jr = 0; jr < m - i; jr++) {
            const T got = Gt[i][jr];
            const T want = serial_dot(A[i], A[i + jr], n);
            const T jam = Gj[i][jr];
            g_jam_cells++;
            const bool jamSame = std::memcmp(&jam, &got, sizeof(T)) == 0;
            if (!jamSame) g_jam_diff++;
            if (std::memcmp(&want, &got, sizeof(T)) != 0) {
                std::printf("  gram cell (%zu, %zu): chain %a tile %a\n", i, i + jr, want, got);
                ok = false;
                break;
            }
#ifndef BLADE_TEST_FMA_REF
            if (!jamSame) {
                std::printf("  gram cell (%zu, %zu): jam %a tile %a\n", i, i + jr, jam, got);
                ok = false;
                break;
            }
#endif
        }
    return ok;
}

// ---- the EDGE TILE directly (blade_tiles.h blade_tri_tile_edge) -------------
// Every (mr = 1..MR, nr = 1..NR, S) of this build's tile shape explicitly --
// nr <= VL is the LEFT-ONLY family the live kloop must not drop (review D3b
// objection 6) -- at every diagonal offset d = j0 - i0 in [-NR - 1, NR + 1]
// (wholly below, straddling, wholly above), first block and reloaded partial, with and without the tail:
//   - blade_tri_live_rows must equal the brute-force count of leading rows
//     with a real lane in each vector (and those rows must be a prefix);
//   - edge = 1 must store exactly edge = 0's bytes, and touch nothing else;
//   - every real lane must be the serial chain from its seed (+0.0, or the
//     reloaded partial) in this build's contraction mode, then the tail.
static T chain_step(T acc, T a, T b) {
#ifdef BLADE_TEST_FMA_REF
    return std::fma(a, b, acc);
#else
    return acc + a * b;
#endif
}

static bool run_edge_core(size_t mr, size_t nr, size_t S, unsigned long long seed) {
    const size_t W = 128, i0 = 64;
    Rng r(seed * 7919ULL + mr * 131 + nr * 17 + S);
    bool ok = true;
    const long D = (long)NR + 1;
    for (long d = -D; d <= D && ok; d++)
        for (int first : {1, 0})
            for (int sk : {0, 1})
                for (size_t kc : {1u, 7u}) {
                    const size_t j0 = (size_t)((long)i0 + d);
                    // brute-force live rows per vector vs the header's count
                    for (size_t h = 0; h < BLADE_TILE_NV; h++) {
                        size_t L = 0;
                        bool prefix = true;
                        for (size_t rr = 0; rr < mr; rr++) {
                            bool live = false;
                            for (size_t q = VL * h; q < VL * (h + 1) && q < nr; q++)
                                if (j0 + q >= i0 + rr + S) live = true;
                            if (live) { if (L != rr) prefix = false; L = rr + 1; }
                        }
                        const size_t got = blade_tri_live_rows(i0, j0, mr, nr, S, h, VL);
                        if (!prefix || got != L) {
                            std::printf("  live rows mr=%zu nr=%zu S=%zu d=%ld h=%zu: header %zu, brute force %zu%s\n",
                                        mr, nr, S, d, h, got, L, prefix ? "" : " (not a prefix)");
                            ok = false;
                        }
                    }
                    std::vector<T> ap(kc * BLADE_TILE_MR + 1), bp(kc * NR + 1);
                    for (size_t s = 0; s < kc; s++) {
                        for (size_t q = 0; q < BLADE_TILE_MR; q++) ap[s * BLADE_TILE_MR + q] = q < mr ? gen(r, Cancel) : 0.0;
                        for (size_t q = 0; q < NR; q++) bp[s * NR + q] = q < nr ? gen(r, Cancel) : 0.0;
                    }
                    std::vector<T> init(BLADE_TILE_MR * W);
                    for (auto& v : init) v = gen(r, Random);
                    std::vector<T> rows0 = init, rows1 = init;
                    T* c0[BLADE_TILE_MR];
                    T* c1[BLADE_TILE_MR];
                    for (size_t rr = 0; rr < BLADE_TILE_MR; rr++) {
                        c0[rr] = rr < mr ? rows0.data() + rr * W : nullptr;
                        c1[rr] = rr < mr ? rows1.data() + rr * W : nullptr;
                    }
                    blade_tri_tile_edge(kc, ap.data(), bp.data(), c0, i0, j0, mr, nr, S, first, sk, 3.0, 0);
                    blade_tri_tile_edge(kc, ap.data(), bp.data(), c1, i0, j0, mr, nr, S, first, sk, 3.0, 1);
                    if (std::memcmp(rows0.data(), rows1.data(), rows0.size() * sizeof(T)) != 0) {
                        std::printf("  edge core mr=%zu nr=%zu S=%zu d=%ld first=%d sk=%d kc=%zu: edge=1 differs from edge=0\n",
                                    mr, nr, S, d, first, sk, kc);
                        ok = false;
                    }
                    for (size_t rr = 0; rr < mr && ok; rr++)
                        for (size_t q = 0; q < nr; q++) {
                            if (j0 + q < i0 + rr + S) continue;     // not a real lane
                            const size_t at = rr * W + (j0 + q - (i0 + rr) - S);
                            T acc = first ? 0.0 : init[at];
                            for (size_t s = 0; s < kc; s++)
                                acc = chain_step(acc, ap[s * BLADE_TILE_MR + rr], bp[s * NR + q]);
                            const T want = scaled(acc, sk, 3.0);
                            if (std::memcmp(&want, &rows1[at], sizeof(T)) != 0) {
                                std::printf("  edge core mr=%zu nr=%zu S=%zu d=%ld first=%d sk=%d kc=%zu lane (%zu, %zu): want %a got %a\n",
                                            mr, nr, S, d, first, sk, kc, rr, q, want, rows1[at]);
                                ok = false;
                                break;
                            }
                        }
                }
    return ok;
}

// ---- the RECTANGULAR products (?gemm_nn: matmul; ?gemm_nt: gram(A, B)) ------
// One driver, two ways to pack B. Every cell against the serial chain in this
// build's contraction mode, guard cells around the output untouched.
static bool run_gemm_case(size_t m, size_t k, size_t n, bool transB, Data d, bool threaded, unsigned long long seed) {
    Rng r(seed * 6151ULL + m * 257 + k * 31 + n);
    const size_t br = transB ? n : k, bc = transB ? k : n, pad = 32;
    std::vector<T> ap(m * k + 1), bp(br * bc + 1), cp(m * n + 2 * pad);
    for (size_t i = 0; i < m * k; i++) ap[i] = gen(r, d);
    for (size_t i = 0; i < br * bc; i++) bp[i] = gen(r, d);
    for (auto& v : cp) put_guard(v);
    std::vector<T*> A(m + 1, nullptr), B(br + 1, nullptr), C(m + 1, nullptr);
    for (size_t i = 0; i < m; i++) { A[i] = ap.data() + i * k; C[i] = cp.data() + pad + i * n; }
    for (size_t i = 0; i < br; i++) B[i] = bp.data() + i * bc;
    gemm(transB, m, k, n, A.data(), B.data(), C.data(), threaded);
    std::vector<T> col(k + 1);
    for (size_t j = 0; j < n; j++) {
        for (size_t t = 0; t < k; t++) col[t] = transB ? B[j][t] : B[t][j];
        for (size_t i = 0; i < m; i++) {
            const T want = serial_dot(A[i], col.data(), k), got = C[i][j];
            if (std::memcmp(&want, &got, sizeof(T)) != 0) {
                std::printf("  %s cell (%zu, %zu): want %a got %a\n", transB ? "gram" : "matmul", i, j, want, got);
                return false;
            }
        }
    }
    for (size_t g = 0; g < pad; g++)
        if (!is_guard(cp[g]) || !is_guard(cp[pad + m * n + g])) {
            std::printf("  guard cell %zu overwritten\n", g);
            return false;
        }
    return true;
}

// ---- the same products with the extents in the type (blade_pgemm::contract) ---
// u[batch, m, k] (or [batch, k, m]: its summed axis not the last) times
// v[k, batch, n] (or v[n, k], shared by the batches), then / 3.
template <size_t M, size_t K, size_t N, bool TRANS_V, bool NEG, bool SEP = false>
static void contraction(size_t batches, bool stridedU, Data d, bool threaded, unsigned long long seed) {
    Rng r(seed * 7919ULL + M * 257 + K * 31 + N);
    const size_t pad = 32, vb = TRANS_V ? 1 : batches;
    std::vector<T> u(batches * M * K), v(vb * N * K), c(batches * M * N + 2 * pad), x(K), y(K);
    for (T& e : u) e = gen(r, d);
    for (T& e : v) e = gen(r, d);
    for (T& e : c) put_guard(e);
    const blade_pgemm::ContractAxis rows[1] = { { M, stridedU ? 1 : K, 0, N } };
    const blade_pgemm::ContractAxis batch[1] = { { batches, M * K, TRANS_V ? 0 : N, M * N } };
    blade_pgemm::contract<M, K, N, TRANS_V, NEG, SEP, T>(u.data(), v.data(), c.data() + pad, stridedU ? M : 1, TRANS_V ? K : batches * N,
                                                    rows, batch, 1, T(3), threaded);
    bool ok = true;
    for (size_t b = 0; b < batches && ok; b++)
        for (size_t i = 0; i < M && ok; i++)
            for (size_t j = 0; j < N && ok; j++) {
                T acc = NEG ? -T(0) : T(0);
                for (size_t t = 0; t < K; t++) {
                    const T uu = stridedU ? u[(b * K + t) * M + i] : u[(b * M + i) * K + t];
                    const T vv = TRANS_V ? v[j * K + t] : v[(t * batches + b) * N + j];
                    if (SEP) { volatile T q = uu * vv; acc = acc + q; }   // rounded, then added
                    else acc = chain_step(acc, uu, vv);
                }
                const T want = acc / T(3), got = c[pad + (b * M + i) * N + j];
                if (std::memcmp(&want, &got, sizeof(T)) != 0) {
                    std::printf("  cell (%zu, %zu, %zu): want %a got %a\n", b, i, j, (double)want, (double)got);
                    ok = false;
                }
            }
    for (size_t g = 0; g < pad; g++) ok = ok && is_guard(c[g]) && is_guard(c[pad + batches * M * N + g]);
    char buf[160];
    std::snprintf(buf, sizeof buf, "%s contraction m=%zu k=%zu n=%zu batches=%zu%s%s%s %s %s", F32 ? "f32" : "f64", M, K, N, batches,
                  TRANS_V ? " by rows" : SEP ? " rounded products" : "", stridedU ? " strided" : "", NEG ? " from the first term" : "", dataName(d),
                  threaded ? "threaded" : "serial");
    check(ok, buf);
}
static std::string caseName(size_t p, size_t k, size_t S, Data d, bool th, size_t kcMax, size_t G, int sk, T sc) {
    char buf[200];
    std::snprintf(buf, sizeof buf, "%s p=%zu k=%zu S=%zu %s %s kc<=%zu G=%zu scale=%d/%g", F32 ? "f32" : "f64", p, k, S, dataName(d),
                  th ? "threaded" : "serial", kcMax, G, sk, (double)sc);
    return buf;
}

static void sweep(size_t p, size_t k, size_t S, Data d, bool th, size_t kcMax, unsigned long long seed) {
    check(run_case(p, k, S, d, th, kcMax, seed), caseName(p, k, S, d, th, kcMax, 1, 0, 0.0));
}

static void sweepG(size_t p, size_t k, size_t S, Data d, bool th, size_t kcMax, unsigned long long seed, size_t G,
            int sk, T sc) {
    check(run_case(p, k, S, d, th, kcMax, seed, G, sk, sc), caseName(p, k, S, d, th, kcMax, G, sk, sc));
}

static void run() {
    const size_t KC = blade_pgemm::TRI_KC_MAX;
    // E. The edge tile directly, every (mr, nr, S) -- nr <= VL pinned
    //    explicitly (the left-only family) -- edge kloop 1 vs 0 vs the chain.
    for (size_t S = 0; S <= 1; S++)
        for (size_t mr = 1; mr <= BLADE_TILE_MR; mr++)
            for (size_t nr = 1; nr <= NR; nr++) {
                char buf[96];
                std::snprintf(buf, sizeof buf, "%s edge core mr=%zu nr=%zu S=%zu (live kloop vs full vs chain)", F32 ? "f32" : "f64", mr, nr, S);
                check(run_edge_core(mr, nr, S, 50 + mr * 32 + nr), buf);
            }
    // E2. The driver over every p mod 8 / p mod 6 at small p with K blocks
    //     (every run_case also compares edge 1 against edge 0).
    for (size_t S = 0; S <= 1; S++)
        for (size_t p = 13; p <= 30; p++)
            for (size_t G : {1u, 4u})
                sweepG(p, 9, S, Random, false, 4, 51, G, 2, 0.5);
    // 0. Row-panel GROUPS (rowGroup = 2, 4, 5, 8) and the FUSED scalar tail:
    //    the driver's visiting order and the last block's store, against the
    //    scaled serial chain. Every p mod 24 (a group straddles the ragged last
    //    row panel and the top-aligned ragged first column panel), p below one
    //    group, several K blocks (the tail must wait for the last), both S,
    //    divide / multiply / divide by zero, threaded groups, the NC edge.
    for (size_t S = 0; S <= 1; S++) {
        for (size_t G : {2u, 4u, 5u, 8u})
            for (size_t p = 0; p <= 30; p++)
                for (size_t k : {0u, 3u, 17u})
                    sweepG(p, k, S, Cancel, false, KC, 20, G, 0, 0.0);
        for (size_t p = 24; p < 72; p++) {
            sweepG(p, 19, S, Cancel, false, 7, 21, 4, 1, 3.0);     // 3 K blocks, divide once at the end
            sweepG(p, 33, S, Random, false, 16, 22, 2, 2, 0.25);   // 3 blocks, multiply
            sweepG(p, 11, S, Zeros, false, KC, 23, 8, 1, 0.0);     // divide by zero (must still divide)
        }
        for (size_t p : {16u, 29u, 61u, 97u}) {
            sweepG(p, 701, S, Cancel, false, KC, 24, 4, 1, 401.0);
            sweepG(p, 4, S, Random, false, KC, 24, 4, 2, 0.5);
            sweepG(p, 0, S, Random, false, KC, 24, 4, 1, 0.0);     // the empty sum: +0 / 0
        }
        for (size_t p : {101u, 193u, 200u})
            sweepG(p, 257, S, Random, false, KC, 25, 8, 0, 0.0);
        for (size_t p : {61u, 193u, 401u}) {
            sweepG(p, 300, S, Cancel, true, KC, 26, 4, 1, 7.0);
            sweepG(p, 41, S, Random, true, 16, 27, 3, 0, 0.0);
        }
        sweepG(2057, 3, S, Random, false, KC, 28, 4, 0, 0.0);
        sweepG(2057, 21, S, Cancel, true, 8, 29, 4, 2, 0.125);
    }
    // 1. Small p, small k, both S, every data class, serial: every edge shape
    //    of a 6 x 8 tile against a ragged triangle.
    for (size_t S = 0; S <= 1; S++)
        for (size_t p = 0; p <= 30; p++)
            for (size_t k : {0u, 1u, 2u, 3u, 5u, 8u, 13u, 17u})
                for (Data d : {Random, Cancel})
                    sweep(p, k, S, d, false, KC, 1);
    for (size_t S = 0; S <= 1; S++)
        for (size_t k = 0; k <= 17; k++)
            for (Data d : {Random, Zeros, Subnormal, NonFinite})
                sweep(9 + k, k, S, d, false, KC, 2);
    // 2. Every p mod 24 (lcm of MR and NR) over two periods, with a K block split
    //    (small caps force the stored-partial reload).
    for (size_t S = 0; S <= 1; S++)
        for (size_t p = 24; p < 72; p++) {
            sweep(p, 19, S, Cancel, false, 7, 3);      // 3 K blocks of 7/6/6
            sweep(p, 33, S, Random, false, 16, 4);     // 3 blocks of 11
        }
    // 3. KC - 1 / KC / KC + 1 around the default cap, and the balanced split.
    for (size_t S = 0; S <= 1; S++)
        for (size_t k : {KC - 1, KC, KC + 1, 2 * KC, 2 * KC + 1, (size_t)1001})
            for (size_t p : {29u, 61u, 97u})
                sweep(p, k, S, Cancel, false, KC, 5);
    // 4. Larger p: many row panels, ragged last tiles.
    for (size_t S = 0; S <= 1; S++)
        for (size_t p : {101u, 193u, 200u})
            sweep(p, 257, S, Random, false, KC, 6);
    // 5. Threaded: the same bits for every team (cells split, sums never).
    for (size_t S = 0; S <= 1; S++)
        for (size_t p : {61u, 193u, 401u}) {
            sweep(p, 300, S, Cancel, true, KC, 7);
            sweep(p, 41, S, Random, true, 16, 8);
        }
    // 6. A second column block (TRI_NC = 2048): rows above the block meet it.
    for (size_t S = 0; S <= 1; S++)
        for (size_t p : {2049u, 2057u})
            sweep(p, 3, S, Random, false, KC, 9);
    sweep(2057, 21, 0, Cancel, true, 8, 10);
    // 7. The gram(A, A) NODE route: the shapes the jam was measured on
    //    (301 x 257, 61 x 2003, 1003 x 61), the crossover edge (16 x 4, 16 x 5,
    //    24 x 8), ragged panels and multi-K-block chains, every data class.
    {
        struct G { size_t m, n; };
        const G shapes[] = { {16, 4}, {16, 5}, {17, 7}, {24, 8}, {29, 1001}, {61, 31}, {61, 2003},
                             {97, 513}, {101, 337}, {301, 257}, {1003, 61} };
        unsigned long long seed = 100;
        for (const G& g : shapes)
            for (Data d : {Random, Cancel, Zeros, Subnormal, NonFinite, Positive}) {
                if (g.m * g.n > 200000 && d != Random && d != Cancel) continue;
                // A step on subnormal numbers takes a slow path in the CPU, some 60 times a normal
                // one: at most a million multiply-adds of them (29 x 1001 has the split K blocks).
                if (d == Subnormal && g.m * g.m * g.n > 1000000) continue;
                for (bool th : {false, true})
                    for (size_t G : {1u, 4u}) {
                        char buf[128];
                        std::snprintf(buf, sizeof buf, "%s gram node m=%zu n=%zu %s %s G=%zu", F32 ? "f32" : "f64", g.m, g.n, dataName(d),
                                      th ? "threaded" : "serial", G);
                        check(run_gram_case(g.m, g.n, d, th, seed++, G), buf);
                    }
            }
    }
    // 8. The rectangular products: every m mod MR and n mod NR, K blocks past
    //    the cap, a second column block, the empty sum, every data class.
    {
        const size_t KG = blade_pgemm::Tile<T>::KC, NG = blade_pgemm::Tile<T>::NC;
        unsigned long long seed = 500;
        auto go = [&](size_t m, size_t k, size_t n, Data d, bool th) {
            for (bool transB : {false, true}) {
                char buf[128];
                std::snprintf(buf, sizeof buf, "%s %s m=%zu k=%zu n=%zu %s %s", F32 ? "f32" : "f64", transB ? "gram(A, B)" : "matmul",
                              m, k, n, dataName(d), th ? "threaded" : "serial");
                check(run_gemm_case(m, k, n, transB, d, th, seed++), buf);
            }
        };
        for (size_t m = 1; m <= 17; m++) for (size_t n = 1; n <= 2 * NR + 1; n++) go(m, 5, n, Cancel, false);
        for (size_t k : {(size_t)0, (size_t)1, KG - 1, KG, KG + 1, 2 * KG + 3}) go(13, k, NR + 3, Cancel, false);
        for (Data d : {Random, Zeros, Subnormal, NonFinite, Positive}) { go(19, 23, 29, d, false); go(7, KG + 9, 30, d, false); }
        go(97, 31, 61, Random, false);
        go(9, 3, NG + 5, Random, false);
        for (size_t m : {7u, 101u, 211u}) go(m, 300, 97, Cancel, true);
    }
    // 9. The extents in the type: a row remainder and a ragged last vector, two K blocks,
    //    a second column block, a table too long for the stack. Each shape is one form of
    //    the product: every instance costs g++ a third of a second.
    //    From the first term: a compiler that knows the length and -0.0 + a * b = a * b may
    //    fuse either product of the first sum, so contract=fast has no one reference there.
#ifdef BLADE_TEST_FMA_REF
    constexpr bool FIRST = false;
#else
    constexpr bool FIRST = true;
#endif
    contraction<13, 300, 31, false, false>(2, true, Cancel, true, 903);
    contraction<15, 9, 47, true, FIRST>(3, true, Subnormal, false, 904);
    contraction<33, 17, 250, true, false>(1, false, Random, true, 905);
    contraction<8, 8, 8, false, FIRST>(1, false, NonFinite, false, 902);
    contraction<1100, 3, 5, false, false>(2, false, Random, false, 906);
    //    The tile of a `where repro` body: separate rounding in either contraction mode.
    contraction<3, 2, 9, false, true, true>(1, false, Cancel, false, 901);
    contraction<15, 9, 47, true, false, true>(1, false, Random, false, 907);
}

};  // struct Suite

}  // namespace

int main() {
    Suite<double>::run();
    Suite<float>::run();
    std::printf("gram node: tile vs the triangular gram jam it replaced: %lld of %lld cells differ in bits%s\n",
                g_jam_diff, g_jam_cells,
#ifdef BLADE_TEST_FMA_REF
                " (contract=fast: measured, not gated)"
#else
                " (contract=off: gated, must be 0)"
#endif
    );
#ifdef BLADE_TEST_FMA_REF
    std::printf("reference: one std::fma per step (contract=fast)\n");
#else
    std::printf("reference: the emitted serial prodsum loop (contract=off)\n");
#endif
    std::printf("tile vs the plain per-cell loop in this build: %lld of %lld finite cells differ in bits, max relative %.3g (cancellation data excluded)\n",
                g_plain_diff, g_plain_cells, g_plain_maxrel);
    std::printf("SYRK TILE TESTS: %d/%d passed\n", g_passed, g_total);
    return g_passed == g_total ? 0 : 1;
}

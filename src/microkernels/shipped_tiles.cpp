// shipped_tiles.cpp -- the register tiles Blade programs really run
// (src/cpp/blade_packed_gemm.hpp, blade_tiles.h), included read-only, against
// (a) the loop nest each one replaces and (b) single-threaded OpenBLAS.
//
//   shipped_tiles kernel                       clock, FMA peak, L1-resident tiles
//   shipped_tiles gemm  MxKxN ...  [opts]      dgemm_nn, the i-t-j loop, OpenBLAS dgemm
//   shipped_tiles syrk  PxK ...    [opts]      dsyrk_tri at G = 1 2 4 8, the per-cell dot, the K-lane fold, the gram jam, OpenBLAS dsyrk
//   shipped_tiles anti  PxN ...    [opts]      dantisym_tri, the two per-cell dots, OpenBLAS dgemm + one subtraction
//   shipped_tiles sym3  PxN ...    [opts]      dsym3_tri, the per-cell triple dot
// -DBENCH_FLOAT runs gemm and syrk on the Float32 kernels (sgemm_nn, ssyrk_tri) and OpenBLAS's s routines.
//   opts: rounds=5  ms=2 (least time per arm and round)  sweep=1 (also vary KC)  arms=a,b,c
//
// One line per arm:  ROW arm=.. sub=.. per=mac ns=.. bits=.. note=..
// ns is the median over the rounds; the arms take turns inside a round. An arm that needs
// more than 25 ms per run gets one round: repeat the process instead.
//   gemm  mac = one a * b + c (M K N of them)       syrk  P (P + 1) / 2 * K
//   anti  P (P - 1) * N (two chains per cell)       sym3  cells * N (one triple-product term)
// bits: yes / NO against the reference named in REF. For gemm it is the emitted
// loop itself. For the triangles it is the one-fma-per-step chain (cpp/syrk_tile_tests.cpp
// says why); the note counts the cells where the per-cell nest differs from it.
// Every checked output is poisoned first. LIVE proves that the operands can round.
//
// The nests take their sample or row length as a template argument, because Blade
// emits literal extents. Operands and results come from new double[], as Blade's
// pools do, so large ones start 16 bytes past a page.
#include "blade_packed_gemm.hpp"
#include "blade_fold_lanes.hpp"
#include "mk_port.h"
#include <cmath>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <functional>
#include <limits>
#include <string>
#include <vector>
#if !defined(_WIN32)
#include <dlfcn.h>
#endif

#define NOINLINE __attribute__((noinline))
#ifdef BENCH_FLOAT                          // gemm and syrk only
typedef float Real;
#else
#define BENCH_F64 1
typedef double Real;
#endif
static constexpr bool F64 = sizeof(Real) == 8;
#define FENCE() __asm__ __volatile__("" ::: "memory")

static double g_sum = 0;                    // printed: every timed result ends here
static int g_rounds = 5, g_sweep = 0;
static double g_ms = 2.0;
static std::string g_arms;

// ---- operands ---------------------------------------------------------------
static unsigned long long g_seed = 0x5EED;
static double rnd() {                       // splitmix64: 53 random bits in (-1, 1)
    unsigned long long z = (g_seed += 0x9E3779B97F4A7C15ULL);
    z = (z ^ (z >> 30)) * 0xBF58476D1CE4E5B9ULL;
    z = (z ^ (z >> 27)) * 0x94D049BB133111EBULL;
    return (double)((z ^ (z >> 31)) >> 11) * (2.0 / 9007199254740992.0) - 1.0;
}
struct Mat {                                // a row skeleton over one pool, as Blade's dense rank 2
    size_t cells; Real* pool; std::vector<Real*> row;
    Mat(size_t r, size_t c, bool fill) : cells(r * c), pool(new Real[r * c + 1]), row(r) {
        for (size_t i = 0; i < r; i++) row[i] = pool + i * c;
        for (size_t i = 0; i < cells; i++) pool[i] = fill ? (Real)rnd() : Real();
    }
    Mat(const Mat&) = delete;
    ~Mat() { delete[] pool; }
};
static void poison(Real* p, size_t n) { for (size_t i = 0; i < n; i++) p[i] = std::numeric_limits<Real>::quiet_NaN(); }

// ---- OpenBLAS, by dlopen: no link flag, the same library for every build ------
typedef void (*gemm_t)(int, int, int, int, int, int, Real, const Real*, int, const Real*, int, Real, Real*, int);
typedef void (*syrk_t)(int, int, int, int, int, Real, const Real*, int, Real, Real*, int);
static gemm_t ob_gemm = nullptr;
static syrk_t ob_syrk = nullptr;
static std::string ob_core = "none";
static void ob_open() {
#if !defined(_WIN32)
    void* h = dlopen("libopenblas.so.0", RTLD_NOW);
    if (!h) return;
    ob_gemm = (gemm_t)dlsym(h, F64 ? "cblas_dgemm" : "cblas_sgemm");
    ob_syrk = (syrk_t)dlsym(h, F64 ? "cblas_dsyrk" : "cblas_ssyrk");
    ob_core = ((char* (*)(void))dlsym(h, "openblas_get_corename"))();
    std::printf("OPENBLAS %s threads=%d\n", ((char* (*)(void))dlsym(h, "openblas_get_config"))(),
                ((int (*)(void))dlsym(h, "openblas_get_num_threads"))());
#endif
}
enum { RowMajor = 101, NoTrans = 111, Trans = 112, Upper = 121 };

// ---- timing -------------------------------------------------------------------
struct Arm { std::string name; std::function<void()> f; std::string bits, note; double first; };
static bool wanted(const std::string& a) { return g_arms.empty() || ("," + g_arms + ",").find("," + a + ",") != std::string::npos; }
static void add(std::vector<Arm>& v, const std::string& n, std::function<void()> f) { if (wanted(n)) v.push_back({n, f, "-", "", 0}); }
static double once(const std::function<void()>& f, long reps) {
    FENCE();
    const double t0 = mk_now();
    for (long r = 0; r < reps; r++) { f(); FENCE(); }
    return (mk_now() - t0) / (double)reps;
}
static void time_arms(std::vector<Arm>& arms, const std::string& sub, double units, const Real* out) {
    std::vector<std::vector<double>> t(arms.size());
    std::vector<long> reps(arms.size());
    for (size_t a = 0; a < arms.size(); a++) {      // a slow run is its own warm-up (check)
        const double e = arms[a].first > g_ms * 1e-3 ? arms[a].first : std::min(once(arms[a].f, 1), once(arms[a].f, 1));
        reps[a] = e > g_ms * 1e-3 ? 1 : (long)(g_ms * 1e-3 / e) + 1;
    }
    for (int r = 0; r < g_rounds; r++)
        for (size_t i = 0; i < arms.size(); i++) {
            const size_t a = (i + (size_t)r) % arms.size();
            if (r > 0 && arms[a].first > 25e-3) continue;
            t[a].push_back(once(arms[a].f, reps[a]));
            g_sum += out[0];
        }
    for (size_t a = 0; a < arms.size(); a++) {
        std::sort(t[a].begin(), t[a].end());
        std::printf("ROW arm=%s sub=%s per=mac ns=%.6g bits=%s note=%s\n", arms[a].name.c_str(), sub.c_str(),
                    t[a][t[a].size() / 2] * 1e9 / units, arms[a].bits.c_str(), arms[a].note.c_str());
    }
}

// ---- references -----------------------------------------------------------------
NOINLINE static Real fma_dot(const Real* a, const Real* b, size_t n) {
    Real s = 0;
    for (size_t t = 0; t < n; t++) s = std::fma(a[t], b[t], s);
    return s;
}
/// out[j] = fma_dot(a, X[j], n) for lo <= j < hi: the same chains, eight side by side.
NOINLINE static void fma_dots(const Real* a, Real* const* X, size_t lo, size_t hi, size_t n, Real* out) {
    size_t j = lo;
    for (; j + 8 <= hi; j += 8, out += 8) {
        Real s[8] = {};
        for (size_t t = 0; t < n; t++) for (int q = 0; q < 8; q++) s[q] = std::fma(a[t], X[j + q][t], s[q]);
        std::memcpy(out, s, sizeof s);
    }
    for (; j < hi; j++) *out++ = fma_dot(a, X[j], n);
}
NOINLINE static Real round_dot(const Real* a, const Real* b, size_t n) {
    Real s = 0;
    for (size_t t = 0; t < n; t++) { Real p = a[t] * b[t]; __asm__("" : "+x"(p)); s += p; }
    return s;
}
/// The operands must tell one fma per step from mul-then-add, or "bitwise" says nothing.
static void live(Real* const* X, size_t rows, size_t n) {
    size_t c = 0, d = 0;
    for (size_t i = 0; i < std::min<size_t>(rows, 24); i++)
        for (size_t j = i; j < std::min<size_t>(rows, 24); j++, c++) d += fma_dot(X[i], X[j], n) != round_dot(X[i], X[j], n);
    std::printf("LIVE %s: fused and unfused chains differ on %zu of %zu cells\n", d ? "ok" : "DEAD", d, c);
}
static size_t diff_cells(const Real* a, const Real* b, size_t n) {
    size_t d = 0;
    for (size_t i = 0; i < n; i++) d += std::memcmp(a + i, b + i, sizeof(Real)) != 0;
    return d;
}
static bool close_to(const Real* a, const Real* b, size_t n, double scale) {
    for (size_t i = 0; i < n; i++) if (!(std::fabs(a[i] - b[i]) <= (F64 ? 1e-13 : 5e-5) * scale)) return false;
    return true;
}
/// Run each arm once on a poisoned output and compare with ref. exact: a difference is a MISMATCH.
static void check(std::vector<Arm>& arms, Real* out, const Real* ref, size_t cells, double scale) {
    for (auto& a : arms) {
        poison(out, cells);
        a.first = once(a.f, 1);
        const size_t d = diff_cells(out, ref, cells);
        const bool must = a.name.compare(0, 4, "tile") == 0 || a.name.compare(0, 6, "packed") == 0;
        a.bits = d ? "NO" : "yes";
        a.note += (a.note.empty() ? "" : ";") + std::string("cells-off=") + std::to_string(d) + "/" + std::to_string(cells);
        if (must && d) std::printf("MISMATCH %s: %zu of %zu cells\n", a.name.c_str(), d, cells);
        if (!close_to(out, ref, cells, scale)) std::printf("MISMATCH %s: wrong values\n", a.name.c_str());
    }
}

// ---- the shipped tile and packing, under a free KC / MC ------------------------------
// The tile's shape is the build's: 6 x 8, or 8 x 24 on an AVX-512 target
// (-DBLADE_TILE_32BYTE keeps 6 x 8 there).
struct Shipped {
    static constexpr size_t MR = blade_pgemm::MR, NR = blade_pgemm::Tile<Real>::NR;
    static void packA(Real* const* A, size_t ic, size_t mc, size_t pc, size_t kc, Real* ap) { blade_pgemm::pack_a(A, ic, mc, pc, kc, ap); }
    static void packB(Real* const* B, size_t pc, size_t kc, size_t j0, size_t nr, Real* bp) { blade_pgemm::pack_b_panel(B, pc, kc, j0, nr, bp); }
    NOINLINE static void tile(size_t kc, const Real* ap, const Real* bp, Real* const* C, size_t i0, size_t j0, size_t mr, size_t nr, bool first) {
        blade_pgemm::tile(kc, ap, bp, C, i0, j0, mr, nr, first);
    }
};
/// dgemm_nn's serial blocking, with the tile and the block sizes free.
template <class K>
static void drive(size_t m, size_t k, size_t n, Real* const* A, Real* const* B, Real* const* C, size_t KC, size_t MC) {
    static blade_pgemm::Scratch bs, as;
    const size_t NC = blade_pgemm::Tile<Real>::NC / K::NR * K::NR;
    Real* bp = bs.of<Real>(std::min(KC, k) * ((std::min(NC, n) + K::NR - 1) / K::NR * K::NR));
    const size_t nblk = (m + MC - 1) / MC;
    const size_t mcEff = std::max(K::MR, ((m + nblk - 1) / nblk + K::MR - 1) / K::MR * K::MR);
    Real* ap = as.of<Real>((mcEff + K::MR) * std::min(KC, k));
    for (size_t jc = 0; jc < n; jc += NC) {
        const size_t nc = std::min(NC, n - jc);
        for (size_t pc = 0; pc < k; pc += KC) {
            const size_t kc = std::min(KC, k - pc);
            for (size_t jr = 0; jr < nc; jr += K::NR) K::packB(B, pc, kc, jc + jr, std::min(K::NR, nc - jr), bp + jr * kc);
            for (size_t ic = 0; ic < m; ic += mcEff) {
                const size_t mc = std::min(mcEff, m - ic);
                K::packA(A, ic, mc, pc, kc, ap);
                for (size_t jr = 0; jr < nc; jr += K::NR)
                    for (size_t ir = 0; ir < mc; ir += K::MR)
                        K::tile(kc, ap + ir * kc, bp + jr * kc, C, ic + ir, jc + jr, std::min(K::MR, mc - ir), std::min(K::NR, nc - jr), pc == 0);
            }
        }
    }
}

// ---- gemm --------------------------------------------------------------------------
/// CodeGenExpr.materializeMatmulForm's itjLoop. N = 0: a run-time row length.
template <size_t N>
NOINLINE static void itj(size_t m, size_t k, size_t nr, Real* const* A, Real* const* B, Real* const* C) {
    const size_t n = N ? N : nr;
    for (size_t i = 0; i < m; i++) {
        Real* __restrict__ c = &C[i][0];
        for (size_t j = 0; j < n; j++) c[j] = Real();
        for (size_t t = 0; t < k; t++) {
            const Real a = A[i][t];
            const Real* __restrict__ b = &B[t][0];
#pragma GCC ivdep
            for (size_t j = 0; j < n; j++) c[j] += a * b[j];
        }
    }
}
typedef void (*itj_t)(size_t, size_t, size_t, Real* const*, Real* const*, Real* const*);
#define GEMM_NS(X) X(3) X(7) X(17) X(23) X(27) X(31) X(33) X(61) X(101) X(211) X(253) X(307) X(397) X(997)
static itj_t itj_for(size_t n, bool& lit) {
    lit = true;
    switch (n) {
#define X(v) case v: return itj<v>;
    GEMM_NS(X)
#undef X
    }
    lit = false;
    return itj<0>;
}
static void do_gemm(size_t m, size_t k, size_t n) {
    Mat A(m, k, true), B(k, n, true), C(m, n, false), R(m, n, false);
    Real* const* a = A.row.data(); Real* const* b = B.row.data(); Real* const* c = C.row.data();
    bool lit;
    const itj_t loop = itj_for(n, lit);
    const std::string sub = std::to_string(m) + "x" + std::to_string(k) + "x" + std::to_string(n);
    std::printf("REF %s: the i-t-j loop (row length %s)\n", sub.c_str(), lit ? "literal" : "run time");
    live(a, m, k);
    loop(m, k, n, a, b, R.row.data());
    std::vector<Arm> v;
    add(v, "loop", [=] { loop(m, k, n, a, b, c); });
    add(v, "packed", [=] { blade_pgemm::gemm_driver<false>(m, k, n, a, b, c, false); });
    if (ob_gemm) add(v, "openblas", [=, &A, &B, &C] { ob_gemm(RowMajor, NoTrans, NoTrans, (int)m, (int)n, (int)k, 1.0, A.pool, (int)k, B.pool, (int)n, 0.0, C.pool, (int)n); });
    if (!v.empty() && v.back().name == "openblas") v.back().note = "core=" + ob_core;
    if (g_sweep) {
        for (size_t kc : {192, 256, 384, 512})
            add(v, "packed-kc" + std::to_string(kc), [=] { drive<Shipped>(m, k, n, a, b, c, kc, 96); });
        add(v, "packed-kc256-mc384", [=] { drive<Shipped>(m, k, n, a, b, c, 256, 384); });
    }
    check(v, C.pool, R.pool, C.cells, (double)k);
    time_arms(v, sub, (double)m * (double)k * (double)n, C.pool);
}

// ---- the triangles ------------------------------------------------------------------
template <size_t N>
__attribute__((always_inline)) static inline Real plain_dot(const Real* a, const Real* b, size_t nr) {
    const size_t n = N ? N : nr;
    Real ps = 0;
    for (size_t t = 0; t < n; t++) ps += a[t] * b[t];
    return ps;
}
template <size_t N> struct Nest {
    NOINLINE static void syrk(size_t p, size_t n, Real* const* X, Real* const* C) {
        for (size_t i = 0; i < p; i++)
            for (size_t j = i; j < p; j++) C[i][j - i] = plain_dot<N>(X[i], X[j], n);
    }
    /// The comm nest of a licensed build: the K-lane fold per cell, or its inline chain at short literal lengths.
    /// At short rows this arm reads slow: 0.29 ns a mac at k = 31, where the program Blade emits takes 0.18 (not explained;
    /// from k = 201 the two agree). So the fold gate was checked on emitted programs, not here.
    NOINLINE static void fold(size_t p, size_t nr, Real* const* X, Real* const* C) {
        const size_t n = N ? N : nr;
        for (size_t i = 0; i < p; i++)
            for (size_t j = i; j < p; j++) {
                if constexpr (N >= 1 && N < 64 / sizeof(Real)) C[i][j - i] = blade_fold::chain<Real, (int)N>::dot(X[i], X[j]);
                else C[i][j - i] = blade_fold::dot<Real, 8>(X[i], X[j], n);
            }
    }
    /// gram(A, A)'s triangular jam: six cells of a row at a time.
    NOINLINE static void jam(size_t p, size_t nr, Real* const* X, Real* const* C) {
        const size_t n = N ? N : nr;
        for (size_t i = 0; i < p; i++) {
            const Real* __restrict__ a = X[i];
            size_t j = i;
            for (; j + 6 <= p; j += 6) {
                const Real *__restrict__ b0 = X[j], *__restrict__ b1 = X[j + 1], *__restrict__ b2 = X[j + 2];
                const Real *__restrict__ b3 = X[j + 3], *__restrict__ b4 = X[j + 4], *__restrict__ b5 = X[j + 5];
                Real s0 = 0, s1 = 0, s2 = 0, s3 = 0, s4 = 0, s5 = 0;
                for (size_t t = 0; t < n; t++) {
                    s0 += a[t] * b0[t]; s1 += a[t] * b1[t]; s2 += a[t] * b2[t];
                    s3 += a[t] * b3[t]; s4 += a[t] * b4[t]; s5 += a[t] * b5[t];
                }
                Real* c = &C[i][j - i];
                c[0] = s0; c[1] = s1; c[2] = s2; c[3] = s3; c[4] = s4; c[5] = s5;
            }
            for (; j < p; j++) C[i][j - i] = plain_dot<N>(a, X[j], n);
        }
    }
    NOINLINE static void anti(size_t p, size_t n, Real* const* const* Z, Real* out) {
        for (size_t i = 0; i + 1 < p; i++)
            for (size_t j = i + 1; j < p; j++)
                *out++ = plain_dot<N>(Z[i][0], Z[j][1], n) - plain_dot<N>(Z[j][0], Z[i][1], n);
    }
    NOINLINE static void sym3(size_t p, size_t nr, Real* const* X, Real* out) {
        const size_t n = N ? N : nr;
        for (size_t i = 0; i < p; i++)
            for (size_t j = i; j < p; j++)
                for (size_t k = j; k < p; k++) {
                    const Real *a = X[i], *b = X[j], *c = X[k];
                    Real ps = 0;
                    for (size_t t = 0; t < n; t++) ps += a[t] * b[t] * c[t];
                    *out++ = ps;
                }
    }
};
#define SAMPLE_NS(X) X(4) X(5) X(8) X(11) X(31) X(67) X(201) X(257) X(401) X(513) X(1001) X(2003) X(3001)
#define NEST_FOR(which)                                                         \
    [&]() -> decltype(&Nest<0>::which) {                                        \
        switch (n) { SAMPLE_NS(X) }                                             \
        std::printf("REF: run-time sample length\n");                           \
        return Nest<0>::which;                                                  \
    }()

static void do_syrk(size_t p, size_t n) {
    Mat Xm(p, n, true);
    Real* const* X = Xm.row.data();
    const size_t cells = p * (p + 1) / 2;
    Mat Cm(1, cells, false), Rm(1, cells, false);
    std::vector<Real*> crow(p);
    for (size_t i = 0, off = 0; i < p; off += p - i, i++) crow[i] = Cm.pool + off;
    Real* const* C = crow.data();
#define X(v) case v: return Nest<v>::syrk;
    const auto nest = NEST_FOR(syrk);
#undef X
#define X(v) case v: return Nest<v>::fold;
    const auto fold = NEST_FOR(fold);
#undef X
#define X(v) case v: return Nest<v>::jam;
    const auto jam = NEST_FOR(jam);
#undef X
    const std::string sub = std::to_string(p) + "x" + std::to_string(n);
    std::printf("REF %s: one fma per step\n", sub.c_str());
    live(X, p, n);
    for (size_t i = 0, off = 0; i < p; off += p - i, i++) fma_dots(X[i], X, i, p, n, Rm.pool + off);
    std::vector<Arm> v;
    add(v, "nest", [=] { nest(p, n, X, C); });
    add(v, "fold", [=] { fold(p, n, X, C); });
    add(v, "jam", [=] { jam(p, n, X, C); });
    for (size_t g : {1, 2, 4, 8})
        add(v, "tile-g" + std::to_string(g), [=] { blade_pgemm::syrk_tri<Real>(p, n, X, C, 0, false, 336, 0, 0, g, 1); });
    if (g_sweep) for (size_t kc : {192, 512, 672, 1008})
        add(v, "tile-g4-kc" + std::to_string(kc), [=] { blade_pgemm::syrk_tri<Real>(p, n, X, C, 0, false, kc, 0, 0, 4, 1); });
    check(v, Cm.pool, Rm.pool, cells, (double)n);
    Mat F(ob_syrk ? p : 1, ob_syrk ? p : 1, false);
    if (ob_syrk && wanted("openblas")) {   // full square storage: checked cell by cell, no packing into the triangle
        auto f = [&, p, n] { ob_syrk(RowMajor, Upper, NoTrans, (int)p, (int)n, 1.0, Xm.pool, (int)n, 0.0, F.pool, (int)p); };
        const double first = once(f, 1);
        for (size_t i = 0, off = 0; i < p; i++) for (size_t j = i; j < p; j++, off++)
            if (!close_to(&F.row[i][j], &Rm.pool[off], 1, (double)n)) { std::printf("MISMATCH openblas\n"); i = p; break; }
        v.push_back({"openblas", f, "-", "core=" + ob_core + ";square-output", first});
    }
    time_arms(v, sub, (double)cells * (double)n, Cm.pool);
}

#if BENCH_F64
static void do_anti(size_t p, size_t n) {
    Mat Zm(2 * p, n, true);                 // Z(p, c, n): rows 2 r + c
    std::vector<double* const*> zrow(p);
    for (size_t i = 0; i < p; i++) zrow[i] = &Zm.row[2 * i];
    double* const* const* Z = zrow.data();
    const size_t cells = p * (p - 1) / 2;
    Mat Cm(1, cells, false), Rm(1, cells, false), F(p, p, false);
    double* C = Cm.pool;
#define X(v) case v: return Nest<v>::anti;
    const auto nest = NEST_FOR(anti);
#undef X
    const std::string sub = std::to_string(p) + "x" + std::to_string(n);
    std::printf("REF %s: one fma per step in both chains, one subtraction\n", sub.c_str());
    live(Zm.row.data(), 2 * p, n);
    {
        std::vector<double*> x(p), y(p);
        std::vector<double> P(p), Q(p);
        for (size_t i = 0; i < p; i++) { x[i] = Z[i][0]; y[i] = Z[i][1]; }
        for (size_t i = 0, off = 0; i + 1 < p; i++) {
            fma_dots(x[i], y.data(), i + 1, p, n, P.data());
            fma_dots(y[i], x.data(), i + 1, p, n, Q.data());
            for (size_t j = 0; j < p - i - 1; j++) Rm.pool[off++] = P[j] - Q[j];
        }
    }
    std::vector<Arm> v;
    add(v, "nest", [=] { nest(p, n, Z, C); });
    for (size_t g : {1, 2, 4, 8})
        add(v, "tile-g" + std::to_string(g), [=] { blade_pgemm::dantisym_tri(p, n, Z, 0, 1, C, 0, 0.0, false, 0, 0, 0, g); });
    if (g_sweep) {
        add(v, "tile-g1-kc128", [=] { blade_pgemm::dantisym_tri(p, n, Z, 0, 1, C, 0, 0.0, false, 0, 0, 128, 1); });
        add(v, "tile-g4-kc256", [=] { blade_pgemm::dantisym_tri(p, n, Z, 0, 1, C, 0, 0.0, false, 0, 0, 256, 4); });
        add(v, "tile-4x4-g1", [=] { blade_pgemm::dantisym_tri(p, n, Z, 0, 1, C, 0, 0.0, false, 1, 0, 0, 1); });
    }
    if (ob_gemm) {                          // F = X Y^T has both chains of every pair: L(i, j) = F(i, j) - F(j, i)
        add(v, "openblas", [=, &Zm, &F] {
            ob_gemm(RowMajor, NoTrans, Trans, (int)p, (int)p, (int)n, 1.0, Zm.pool, (int)(2 * n), Zm.pool + n, (int)(2 * n), 0.0, F.pool, (int)p);
            for (size_t i = 0, off = 0; i + 1 < p; i++) for (size_t j = i + 1; j < p; j++) C[off++] = F.row[i][j] - F.row[j][i];
        });
        if (!v.empty() && v.back().name == "openblas") v.back().note = "core=" + ob_core;
    }
    check(v, C, Rm.pool, cells, (double)n);
    time_arms(v, sub, 2.0 * (double)cells * (double)n, C);
}

static void do_sym3(size_t p, size_t n) {
    Mat Xm(p, n, true);
    double* const* X = Xm.row.data();
    const size_t cells = p * (p + 1) * (p + 2) / 6;
    Mat Cm(1, cells, false), Rm(1, cells, false);
    double* C = Cm.pool;
#define X(v) case v: return Nest<v>::sym3;
    const auto nest = NEST_FOR(sym3);
#undef X
    const std::string sub = std::to_string(p) + "x" + std::to_string(n);
    std::printf("REF %s: round(a * b), then one fma per step\n", sub.c_str());
    live(X, p, n);
    {
        std::vector<double> w(n);
        for (size_t i = 0, off = 0; i < p; i++) for (size_t j = i; j < p; j++) {
            for (size_t t = 0; t < n; t++) w[t] = X[i][t] * X[j][t];
            fma_dots(w.data(), X, j, p, n, Rm.pool + off);
            off += p - j;
        }
    }
    std::vector<Arm> v;
    add(v, "nest", [=] { nest(p, n, X, C); });
    add(v, "tile", [=] { blade_pgemm::dsym3_tri(p, n, X, C, 0, 0.0, false, 336, 1); });
    if (g_sweep) {
        add(v, "tile-edge0", [=] { blade_pgemm::dsym3_tri(p, n, X, C, 0, 0.0, false, 336, 0); });
        for (size_t kc : {192, 672})
            add(v, "tile-kc" + std::to_string(kc), [=] { blade_pgemm::dsym3_tri(p, n, X, C, 0, 0.0, false, kc, 1); });
    }
    check(v, C, Rm.pool, cells, (double)n);
    time_arms(v, sub, (double)cells * (double)n, C);
}

// ---- kernel: clock, port peak, L1-resident tiles ----------------------------------------
#define IMUL4 "imulq $5, %0, %0\n\timulq $5, %0, %0\n\timulq $5, %0, %0\n\timulq $5, %0, %0\n\t"
#define FMA8(w, r) "vfmadd231pd %%" w r ", %%" w r ", %%" w "0\n\tvfmadd231pd %%" w r ", %%" w r ", %%" w "1\n\t" \
                   "vfmadd231pd %%" w r ", %%" w r ", %%" w "2\n\tvfmadd231pd %%" w r ", %%" w r ", %%" w "3\n\t" \
                   "vfmadd231pd %%" w r ", %%" w r ", %%" w "4\n\tvfmadd231pd %%" w r ", %%" w r ", %%" w "5\n\t" \
                   "vfmadd231pd %%" w r ", %%" w r ", %%" w "6\n\tvfmadd231pd %%" w r ", %%" w r ", %%" w "7\n\t"
#define CLOB "xmm0", "xmm1", "xmm2", "xmm3", "xmm4", "xmm5", "xmm6", "xmm7", "xmm8", "xmm9", "xmm10", "xmm11", "xmm12"
/// ns per core cycle: a chain of 4 imul (12 cycles) per step, with 8 FMAs of width w (0 = none) beside it.
/// The chain, not the FMA ports, sets the pace, so a longer time means a lower clock.
template <int W> NOINLINE static double cycle_ns(long steps) {
    unsigned long long x = 3;
    const double one = 1e-3;
    const double t0 = mk_now();
    if (W == 256) __asm__ __volatile__("vbroadcastsd %0, %%ymm8" :: "m"(one) : CLOB);
#if defined(__AVX512F__)
    if (W == 512) __asm__ __volatile__("vbroadcastsd %0, %%zmm8" :: "m"(one) : CLOB);
#endif
    for (long i = 0; i < steps; i++) {
        if (W == 0) __asm__ __volatile__(IMUL4 : "+r"(x));
        if (W == 256) __asm__ __volatile__(IMUL4 FMA8("ymm", "8") : "+r"(x)::CLOB);
#if defined(__AVX512F__)
        if (W == 512) __asm__ __volatile__(IMUL4 FMA8("zmm", "8") : "+r"(x)::CLOB);
#endif
    }
    const double t = mk_now() - t0;
    __asm__ __volatile__("vzeroupper" ::: CLOB);
    return t * 1e9 / (12.0 * (double)steps);
}
#define FMA12(w) FMA8(w, "12") "vfmadd231pd %%" w "12, %%" w "12, %%" w "8\n\tvfmadd231pd %%" w "12, %%" w "12, %%" w "9\n\t" \
                 "vfmadd231pd %%" w "12, %%" w "12, %%" w "10\n\tvfmadd231pd %%" w "12, %%" w "12, %%" w "11\n\t"
template <int W> NOINLINE static double fma_peak_ns(long steps) {      // 12 independent chains, registers only
    const double t0 = mk_now();
    for (long i = 0; i < steps; i++) {
        if (W == 256) __asm__ __volatile__(FMA12("ymm") ::: CLOB);
#if defined(__AVX512F__)
        if (W == 512) __asm__ __volatile__(FMA12("zmm") ::: CLOB);
#endif
    }
    const double t = mk_now() - t0;
    __asm__ __volatile__("vzeroupper" ::: CLOB);
    return t * 1e9 / (12.0 * (W / 64) * (double)steps);
}
static double med(std::vector<double> v) { std::sort(v.begin(), v.end()); return v[v.size() / 2]; }
static void krow(const char* arm, const char* per, const std::vector<double>& v) {
    std::printf("ROW arm=%s sub=L1 per=%s ns=%.6g bits=- note=\n", arm, per, med(v));
}
template <class K> static void l1_tile(const char* name, size_t kc) {
    if (!wanted(name)) return;
    Mat A(kc, K::MR, true), B(kc, K::NR, true), C(K::MR, K::NR, false);
    double* const* c = C.row.data();
    std::vector<double*> aligned;
    static blade_pgemm::Scratch as, bs;
    double* ap = as.get(A.cells); double* bp = bs.get(B.cells);
    std::memcpy(ap, A.pool, A.cells * 8); std::memcpy(bp, B.pool, B.cells * 8);
    std::vector<double> t;
    const long reps = 4000;
    for (int r = 0; r < 9; r++) {
        for (size_t i = 0; i < C.cells; i++) C.pool[i] = 0.0;
        t.push_back(once([=] { K::tile(kc, ap, bp, c, 0, 0, K::MR, K::NR, false); }, reps) * 1e9 / (double)(kc * K::MR * K::NR));
        g_sum += C.pool[0];
    }
    krow(name, "mac", t);
}
static void do_kernel() {
    std::vector<double> s, y, z, ya, za, zl, py, pz;
    for (int r = 0; r < 25; r++) {
        cycle_ns<0>(100000); s.push_back(cycle_ns<0>(5000));
        cycle_ns<256>(100000); y.push_back(cycle_ns<256>(5000));
        py.push_back(fma_peak_ns<256>(20000));
        fma_peak_ns<256>(200000); ya.push_back(cycle_ns<0>(1000));   // the control for the next one
#if defined(__AVX512F__)
        cycle_ns<512>(100000); z.push_back(cycle_ns<512>(5000));
        pz.push_back(fma_peak_ns<512>(20000));
        fma_peak_ns<512>(200000); za.push_back(cycle_ns<0>(1000));   // about 4 us, right after the burst
        fma_peak_ns<512>(200000); zl.push_back(cycle_ns<0>(10000));  // about 40 us: a fixed cost fades, a low clock stays
#endif
    }
    krow("clock-scalar", "cycle", s); krow("clock-in-ymm-fma", "cycle", y);
    krow("clock-4us-after-ymm", "cycle", ya); krow("fma-peak-ymm", "mac", py);
#if defined(__AVX512F__)
    krow("clock-in-zmm-fma", "cycle", z); krow("clock-4us-after-zmm", "cycle", za); krow("clock-40us-after-zmm", "cycle", zl);
    krow("fma-peak-zmm", "mac", pz);
#endif
    l1_tile<Shipped>(blade_pgemm::MR == 8 ? "tile-8x24-kc256" : "tile-6x8-kc256", 256);
}
#endif  // BENCH_F64

int main(int argc, char** argv) {
    if (argc < 2) return 2;
    setvbuf(stdout, nullptr, _IOLBF, 0);
    const std::string mode = argv[1];
    std::vector<std::vector<size_t>> shapes;
    for (int i = 2; i < argc; i++) {
        const std::string s = argv[i];
        if (s.rfind("rounds=", 0) == 0) g_rounds = std::atoi(s.c_str() + 7);
        else if (s.rfind("ms=", 0) == 0) g_ms = std::atof(s.c_str() + 3);
        else if (s.rfind("sweep=", 0) == 0) g_sweep = std::atoi(s.c_str() + 6);
        else if (s.rfind("arms=", 0) == 0) g_arms = s.substr(5);
        else {
            std::vector<size_t> d;
            for (const char* p = s.c_str(); *p;) { char* e; d.push_back(std::strtoull(p, &e, 10)); p = *e ? e + 1 : e; }
            shapes.push_back(d);
        }
    }
    ob_open();
    std::printf("OPENBLAS core %s\n", ob_core.c_str());
#if BENCH_F64
    if (mode == "kernel") do_kernel();
#endif
    for (auto& d : shapes) {
        if (mode == "gemm" && d.size() == 3) do_gemm(d[0], d[1], d[2]);
        else if (mode == "syrk" && d.size() == 2) do_syrk(d[0], d[1]);
#if BENCH_F64
        else if (mode == "anti" && d.size() == 2) do_anti(d[0], d[1]);
        else if (mode == "sym3" && d.size() == 2) do_sym3(d[0], d[1]);
#endif
        else return 2;
    }
    std::printf("DONE checksum %.17g\n", g_sum);
    return 0;
}

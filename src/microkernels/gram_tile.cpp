// gram_tile.cpp -- gram(A, B) over two arrays: the emitted dense jam against the packed
// tile (src/cpp/blade_packed_gemm.hpp dgemm_nt), over a grid of m x k x p. Decides
// CodeGenExprSupport.packedGramWorth.
//
//   C(i, j) = sum_t A(i, t) B(j, t),   A: m x k, B: p x k
//
// k and p are LITERALS in the jam, as they are in emitted code (the width rule reads p);
// m only bounds the outer loop. Arms:
//   jam    the emitted nest at CodeGenExpr's width rule (R = p to 10, a divisor in 4..10, else 6)
//   jam3   the same nest at R = 3 (the best fixed width on Golden Cove, RESULTS section 21)
//   tile   blade_pgemm::dgemm_nt
// -DBENCH_FLOAT runs all three in Float32 (sgemm_nt).
// Every arm is checked: the tile must equal one std::fma chain per cell bit for bit
// (build with -ffp-contract=fast on an FMA target), the jams must be close.
// With -fopenmp and threads=1 on the command line the jam carries the emitted pragma and the
// tile its team.
//
// usage: gram_tile [threads=0|1] [ms=1.0] [rounds=7] [m,m,...] [kmin=..] [kmax=..]

#include "mk_port.h"
#include "blade_packed_gemm.hpp"
#include <algorithm>
#include <chrono>
#include <cmath>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <string>
#include <vector>

#define NOINLINE __attribute__((noinline))
#define BR __restrict__
typedef std::chrono::steady_clock clk;

#ifdef BENCH_FLOAT
typedef float Real;
#else
typedef double Real;
#endif
static inline Real conj_scalar(Real x) { return x; }

constexpr size_t rule(size_t p) {
    if (p <= 10) return p;
    for (size_t d = 10; d >= 4; d--) if (p % d == 0) return d;
    return 6;
}

#define JD(r) const Real* BR __growj##r = &B[__gj + r][0]; Real __gacc##r = Real();
#define JA(r) __gacc##r += __growi[__gk] * conj_scalar(__growj##r[__gk]);
#define JS(r) C[__gi][__gj + r] = __gacc##r;
#define L1(X) X(0)
#define L2(X) L1(X) X(1)
#define L3(X) L2(X) X(2)
#define L4(X) L3(X) X(3)
#define L5(X) L4(X) X(4)
#define L6(X) L5(X) X(5)
#define L7(X) L6(X) X(6)
#define L8(X) L7(X) X(7)
#define L9(X) L8(X) X(8)
#define L10(X) L9(X) X(9)

#define ROW(R)                                                                              \
    {                                                                                       \
        const Real* BR __growi = &A[__gi][0];                                             \
        size_t __gj = 0;                                                                    \
        for (; __gj + R <= P; __gj += R) {                                                  \
            L##R(JD)                                                                        \
            for (size_t __gk = 0; __gk < K; __gk++) { L##R(JA) }                            \
            L##R(JS)                                                                        \
        }                                                                                   \
        for (; __gj < P; __gj++) {                                                          \
            const Real* BR __growj = &B[__gj][0];                                         \
            Real __gacc = Real();                                                       \
            for (size_t __gk = 0; __gk < K; __gk++) __gacc += __growi[__gk] * conj_scalar(__growj[__gk]); \
            C[__gi][__gj] = __gacc;                                                         \
        }                                                                                   \
    }
#define PRAGMA(x) _Pragma(#x)
#ifdef _OPENMP
#define OMPFOR PRAGMA(omp parallel for)
#else
#define OMPFOR
#endif

typedef void (*nest_t)(size_t, Real* const*, Real* const*, Real* const*);
template <size_t R, size_t K, size_t P, bool T> struct Jam;
#define JAM(R)                                                                              \
template <size_t K, size_t P> struct Jam<R, K, P, false> {                                  \
    NOINLINE static void run(size_t M, Real* const* A, Real* const* B, Real* const* C) { \
        for (size_t __gi = 0; __gi < M; __gi++) ROW(R)                                      \
    }                                                                                       \
};                                                                                          \
template <size_t K, size_t P> struct Jam<R, K, P, true> {                                   \
    NOINLINE static void run(size_t M, Real* const* A, Real* const* B, Real* const* C) { \
        OMPFOR                                                                              \
        for (size_t __gi = 0; __gi < M; __gi++) ROW(R)                                      \
    }                                                                                       \
};
JAM(1) JAM(2) JAM(3) JAM(4) JAM(5) JAM(6) JAM(7) JAM(8) JAM(9) JAM(10)

struct Shape { size_t k, p; nest_t jam[2], jam3[2]; };
template <size_t K, size_t P> Shape shape() {
    return { K, P, { Jam<rule(P), K, P, false>::run, Jam<rule(P), K, P, true>::run },
                   { Jam<3, K, P, false>::run, Jam<3, K, P, true>::run } };
}
#define PS(K) shape<K, 1>(), shape<K, 2>(), shape<K, 3>(), shape<K, 4>(), shape<K, 5>(), shape<K, 6>(), shape<K, 8>(), \
              shape<K, 11>(), shape<K, 16>(), shape<K, 24>(), shape<K, 25>(), shape<K, 61>(), shape<K, 303>()
static const Shape SHAPES[] = { PS(4), PS(8), PS(16), PS(31), PS(65), PS(257), PS(1001) };

struct Mat {
    Real* pool; std::vector<Real*> row;
    Mat(size_t r, size_t c) : pool((Real*)mk_aligned_malloc((r * c + 8) * sizeof(Real), 64)), row(r) {
        for (size_t i = 0; i < r; i++) row[i] = pool + i * c;
    }
    ~Mat() { mk_aligned_free(pool); }
    Mat(const Mat&) = delete;
};
static unsigned long long g_s = 0x243F6A8885A308D3ULL;
static double rnd() { g_s ^= g_s << 13; g_s ^= g_s >> 7; g_s ^= g_s << 17; return (double)(g_s >> 11) * (1.0 / 9007199254740992.0) + 0.5; }

int main(int argc, char** argv) {
    int threads = 0, rounds = 7; double ms = 1.0; size_t kmin = 0, kmax = 1u << 30;
    std::vector<size_t> Ms;
    for (int a = 1; a < argc; a++) {
        const std::string s = argv[a];
        if (s.rfind("threads=", 0) == 0) threads = std::atoi(s.c_str() + 8);
        else if (s.rfind("rounds=", 0) == 0) rounds = std::atoi(s.c_str() + 7);
        else if (s.rfind("ms=", 0) == 0) ms = std::atof(s.c_str() + 3);
        else if (s.rfind("kmin=", 0) == 0) kmin = (size_t)std::atol(s.c_str() + 5);
        else if (s.rfind("kmax=", 0) == 0) kmax = (size_t)std::atol(s.c_str() + 5);
        else for (size_t i = 0; i < s.size(); i = s.find(',', i) == std::string::npos ? s.size() : s.find(',', i) + 1) Ms.push_back((size_t)std::atol(s.c_str() + i));
    }
    if (Ms.empty()) Ms = {1, 2, 4, 6, 8, 12, 16, 24, 48, 61, 301};
    const bool T = threads != 0;
    double sum = 0; size_t bad = 0;
    for (const Shape& sh : SHAPES) {
        if (sh.k < kmin || sh.k > kmax) continue;
        for (size_t m : Ms) {
            const size_t k = sh.k, p = sh.p, cells = m * p;
            Mat A(m, k), B(p, k), C(m, p);
            for (size_t i = 0; i < m * k; i++) A.pool[i] = (Real)rnd();
            for (size_t i = 0; i < p * k; i++) B.pool[i] = (Real)rnd();
            Real* const* a = A.row.data(); Real* const* b = B.row.data(); Real* const* c = C.row.data();
            std::vector<Real> ref(cells);
            for (size_t i = 0; i < m; i++) for (size_t j = 0; j < p; j++) {
                Real s = 0;
                for (size_t t = 0; t < k; t++) s = std::fma(a[i][t], b[j][t], s);
                ref[i * p + j] = s;
            }
            const char* names[3] = {"jam", "jam3", "tile"};
            auto call = [&](int arm) {
                if (arm == 0) sh.jam[T](m, a, b, c);
                else if (arm == 1) sh.jam3[T](m, a, b, c);
                else blade_pgemm::gemm_driver<true>(m, k, p, a, b, c, T);
            };
            for (int arm = 0; arm < 3; arm++) {
                std::fill(C.pool, C.pool + cells, Real(-7));
                call(arm);
                size_t off = 0, wrong = 0;
                for (size_t i = 0; i < cells; i++) {
                    off += std::memcmp(&C.pool[i], &ref[i], sizeof(Real)) != 0;
                    wrong += !(std::fabs(C.pool[i] - ref[i]) <= (sizeof(Real) == 8 ? 1e-13 : 5e-5) * (double)k * 3);
                }
                if (wrong || (arm == 2 && off)) { bad++; std::printf("MISMATCH %s %zux%zux%zu off=%zu wrong=%zu\n", names[arm], m, k, p, off, wrong); }
            }
            long reps[3]; std::vector<double> t[3];
            for (int arm = 0; arm < 3; arm++) {
                long r = 1;
                for (;;) {
                    const auto t0 = clk::now(); for (long i = 0; i < r; i++) call(arm);
                    const double e = std::chrono::duration<double>(clk::now() - t0).count();
                    if (e >= ms * 1e-3) break;
                    r = e <= 0 ? r * 8 : std::max(r + 1, (long)std::min((double)r * 8, (double)r * ms * 1.15e-3 / e));
                }
                reps[arm] = r;
            }
            for (int r = 0; r < rounds; r++) for (int i = 0; i < 3; i++) {
                const int arm = (i + r) % 3;
                const auto t0 = clk::now(); for (long q = 0; q < reps[arm]; q++) call(arm);
                t[arm].push_back(std::chrono::duration<double>(clk::now() - t0).count() / (double)reps[arm]);
                sum += C.pool[0];
            }
            for (int arm = 0; arm < 3; arm++) {
                std::sort(t[arm].begin(), t[arm].end());
                std::printf("ROW arm=%s m=%zu k=%zu p=%zu ns=%.6g\n", names[arm], m, k, p, t[arm][t[arm].size() / 2] * 1e9 / (double)(m * k * p));
            }
        }
    }
    std::printf("DONE checksum %.6g bad=%zu\n", sum, bad);
    return bad ? 1 : 0;
}

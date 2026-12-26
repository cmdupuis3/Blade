#include "blade_packed_gemm.hpp"
#include "blade_fold_lanes.hpp"
#include <chrono>
#include <cstdio>
#include <vector>
#ifndef REAL
#define REAL double
#endif
typedef REAL D; using namespace std;
static double now() { return chrono::duration<double>(chrono::steady_clock::now().time_since_epoch()).count(); }
struct Mat { vector<D> p; vector<D*> r; Mat(size_t m, size_t n, int s) : p(m * n + 16), r(m) { for (size_t i = 0; i < m; i++) { r[i] = &p[i * n]; for (size_t j = 0; j < n; j++) r[i][j] = ((i * 7919 + j * 104729 + s) % 10007) / 10007.0; } } };
template <class F> static double timeit(F f) { f(); double t0 = now(); for (int i = 0; i < 20; i++) f(); double one = (now() - t0) / 20; int inner = max(1, int(8e-6 / (one + 1e-9))); double best = 1e9;
  for (int r = 0; r < 15; r++) { double a = now(); for (int i = 0; i < inner; i++) f(); best = min(best, (now() - a) / inner); } return best * 1e9; }
template <size_t M, size_t K, size_t N> __attribute__((noinline)) void loop(D* const* A, D* const* B, D* const* C) {
  for (size_t i = 0; i < M; i++) { D* __restrict__ c = C[i]; for (size_t j = 0; j < N; j++) c[j] = 0; for (size_t t = 0; t < K; t++) { const D x = A[i][t]; const D* __restrict__ b = B[t];
#pragma GCC ivdep
 for (size_t j = 0; j < N; j++) c[j] += x * b[j]; } } }
template <size_t R, size_t K, size_t P> static inline __attribute__((always_inline)) void jamrow(const D* __restrict__ a, D* const* B, D* __restrict__ c) {
  size_t j = 0; for (; j + R <= P; j += R) { const D* b[R]; D s[R]; for (size_t r = 0; r < R; r++) { b[r] = B[j + r]; s[r] = 0; } for (size_t k = 0; k < K; k++) for (size_t r = 0; r < R; r++) s[r] += a[k] * b[r][k]; for (size_t r = 0; r < R; r++) c[j + r] = s[r]; }
  for (; j < P; j++) { D s = 0; for (size_t k = 0; k < K; k++) s += a[k] * B[j][k]; c[j] = s; } }
constexpr size_t rule(size_t p) { if (p <= 10) return p; for (size_t d = 10; d >= 4; d--) if (p % d == 0) return d; return 6; }
template <size_t M, size_t K, size_t N> __attribute__((noinline)) void jam(D* const* A, D* const* B, D* const* C) { for (size_t i = 0; i < M; i++) jamrow<rule(N), K, N>(A[i], B, C[i]); }
template <size_t M, size_t K, size_t N> __attribute__((noinline)) void nn(D* const* A, D* const* B, D* const* C) { blade_pgemm::gemm_fixed<M, K, N, false, false>(A, B, C, false); }
template <size_t M, size_t K, size_t N> __attribute__((noinline)) void nt(D* const* A, D* const* B, D* const* C) { blade_pgemm::gemm_fixed<M, K, N, true, false>(A, B, C, false); }
template <size_t M, size_t K, size_t N> void one() {
  Mat a(M, K, 1), b(K, N, 2), bt(N, K, 3), c(M, N, 0); auto A = a.r.data(), B = b.r.data(), T = bt.r.data(), C = c.r.data();
#define TM(e) timeit([&] { e; asm volatile("" ::: "memory"); })
  printf("%zu %zu %zu %.1f %.1f %.1f %.1f\n", M, K, N, TM((loop<M, K, N>(A, B, C))), TM((nn<M, K, N>(A, B, C))), TM((jam<M, K, N>(A, T, C))), TM((nt<M, K, N>(A, T, C)))); }

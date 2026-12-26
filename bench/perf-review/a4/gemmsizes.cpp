#include "blade_packed_gemm.hpp"
#include <cblas.h>
#include <cmath>
#include <chrono>
#include <cstdio>
#include <cstdlib>
#include <vector>
using namespace std; typedef double D;
static double now() { return chrono::duration<double>(chrono::steady_clock::now().time_since_epoch()).count(); }
struct Mat { D* p; vector<D*> r; Mat(size_t m, size_t n, int seed) : r(m) { p = (D*)aligned_alloc(64, (m * n * 8 + 127) / 64 * 64);
  for (size_t i = 0; i < m; i++) { r[i] = p + i * n; for (size_t j = 0; j < n; j++) r[i][j] = seed ? ((i * 7919 + j * 104729 + seed) % 10007) / 10007.0 : 0; } } };
template <class F> static double timeit(F f) { f(); double t0 = now(); f(); double one = now() - t0; int inner = one < 1e-4 ? int(1e-4 / (one+1e-9)) + 1 : 1; vector<double> t;
  for (int r = 0; r < 21; r++) { double a = now(); for (int i = 0; i < inner; i++) f(); t.push_back((now() - a) / inner); } sort(t.begin(), t.end()); return t[10]; }
template <size_t M, size_t K, size_t N> void one() {
  Mat a(M, K, 1), b(K, N, 2), o(M, N, 0), q(M, N, 0); double mac = 1e-9 * M * K * N;
  D* const* A = a.r.data(); D* const* B = b.r.data(); D* const* C = o.r.data(); D* const* Q = q.r.data();
  double t0 = NOLOOP ? 0 : timeit([&] { for (size_t i = 0; i < M; i++) { D* c = Q[i]; for (size_t j = 0; j < N; j++) c[j] = 0; for (size_t t = 0; t < K; t++) { D x = A[i][t]; for (size_t j = 0; j < N; j++) c[j] += x * B[t][j]; } } asm volatile("":::"memory"); });
  double t1 = timeit([&] { blade_pgemm::dgemm_nn(M, K, N, A, B, C, false); });
  double t2 = timeit([&] { blade_pgemm::FixedGemm<M, K, N, false, D>::run(A, B, C); });
  bool ok = true; for (size_t i = 0; i < M * N; i++) ok &= fabs(o.p[i] - q.p[i]) <= 1e-12 * fabs(q.p[i]);
  double t3 = timeit([&] { cblas_dgemm(CblasRowMajor, CblasNoTrans, CblasNoTrans, M, N, K, 1, a.p, K, b.p, N, 0, q.p, N); });
  printf("%4zu %4zu %4zu  loop %.4f  tile %.4f  small %.4f  openblas %.4f  %s\n", M, K, N, t0 / mac, t1 / mac, t2 / mac, t3 / mac, ok ? "ok" : "WRONG");
}
int main() { one<3,3,3>(); one<4,4,4>(); one<5,7,6>(); one<8,8,8>(); one<13,11,12>(); one<24,65,24>(); one<17,23,23>(); one<33,33,33>(); one<61,61,61>(); one<101,101,101>(); one<61,2003,61>(); one<203,157,211>(); one<301,299,307>(); one<151,601,149>(); one<24,64,24>(); one<48,100,48>(); one<304,300,304>(); one<703,299,701>(); one<1003,1001,997>(); one<1003,1001,1000>(); }

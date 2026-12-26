// The copy of a transpose, dst[j][i] = src[i][j]: Blade's form (both through row tables) against flat forms. Float64.
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <chrono>
#include <algorithm>
#include <vector>
#define N_ __attribute__((noinline))
typedef double v8 __attribute__((vector_size(64), aligned(8), may_alias));
N_ void table(double** d, double** s, size_t m, size_t n) { for (size_t i = 0; i < m; i++) for (size_t j = 0; j < n; j++) d[j][i] = s[i][j]; }
N_ void flat(double** D, double** S, size_t m, size_t n) { double* __restrict__ d = D[0]; const double* s = S[0]; for (size_t i = 0; i < m; i++) for (size_t j = 0; j < n; j++) d[j * m + i] = s[i * n + j]; }
N_ void flat_rows(double** D, double** S, size_t m, size_t n) { double* __restrict__ d = D[0]; const double* s = S[0]; for (size_t j = 0; j < n; j++) _Pragma("GCC ivdep") for (size_t i = 0; i < m; i++) d[j * m + i] = s[i * n + j]; }
template<size_t B> N_ void dst_rows(double** D, double** S, size_t m, size_t n) { double* __restrict__ d = D[0]; const double* s = S[0]; for (size_t ib = 0; ib < m; ib += B) { const size_t ie = std::min(ib + B, m); for (size_t j = 0; j < n; j++) _Pragma("GCC ivdep") for (size_t i = ib; i < ie; i++) d[j * m + i] = s[i * n + j]; } }
N_ void blocked(double** D, double** S, size_t m, size_t n) {
  double* __restrict__ d = D[0]; const double* s = S[0]; const size_t B = 16;
  for (size_t ib = 0; ib < m; ib += B) for (size_t jb = 0; jb < n; jb += B) {
    const size_t ie = std::min(ib + B, m), je = std::min(jb + B, n);
    for (size_t j = jb; j < je; j++) for (size_t i = ib; i < ie; i++) d[j * m + i] = s[i * n + j];
  }
}
// 8 x 8 cells in registers, blocks of 8 rows by the whole width; edges cell by cell
static inline __attribute__((always_inline)) void t8(double* __restrict__ d, size_t dm, const double* s, size_t sn) {
  v8 a[8]; for (int k = 0; k < 8; k++) a[k] = *(const v8*)(s + k * sn);
  v8 b[8], c[8];
  for (int k = 0; k < 8; k += 2) { b[k] = __builtin_shufflevector(a[k], a[k + 1], 0, 8, 2, 10, 4, 12, 6, 14); b[k + 1] = __builtin_shufflevector(a[k], a[k + 1], 1, 9, 3, 11, 5, 13, 7, 15); }
  for (int k = 0; k < 8; k += 4) for (int q = 0; q < 2; q++) { c[k + q] = __builtin_shufflevector(b[k + q], b[k + q + 2], 0, 1, 8, 9, 4, 5, 12, 13); c[k + q + 2] = __builtin_shufflevector(b[k + q], b[k + q + 2], 2, 3, 10, 11, 6, 7, 14, 15); }
  for (int q = 0; q < 4; q++) { *(v8*)(d + q * dm) = __builtin_shufflevector(c[q], c[q + 4], 0, 1, 2, 3, 8, 9, 10, 11); *(v8*)(d + (q + 4) * dm) = __builtin_shufflevector(c[q], c[q + 4], 4, 5, 6, 7, 12, 13, 14, 15); }
}
N_ void regs(double** D, double** S, size_t m, size_t n) {
  double* __restrict__ d = D[0]; const double* s = S[0]; const size_t m8 = m / 8 * 8, n8 = n / 8 * 8, B = 64;
  for (size_t ib = 0; ib < m8; ib += B) for (size_t jb = 0; jb < n8; jb += B)
    for (size_t j = jb; j < std::min(jb + B, n8); j += 8) for (size_t i = ib; i < std::min(ib + B, m8); i += 8) t8(d + j * m + i, m, s + i * n + j, n);
  for (size_t j = n8; j < n; j++) for (size_t i = 0; i < m; i++) d[j * m + i] = s[i * n + j];
  for (size_t j = 0; j < n8; j++) for (size_t i = m8; i < m; i++) d[j * m + i] = s[i * n + j];
}
typedef void (*F)(double**, double**, size_t, size_t);
int main() {
  struct { const char* n; F f; } K[] = { {"table", table}, {"flat", flat}, {"flat, by dst rows", flat_rows}, {"blocks of 16", blocked}, {"8 x 8 registers", regs}, {"dst rows by 64", dst_rows<64>}, {"dst rows by 128", dst_rows<128>}, {"dst rows by 256", dst_rows<256>} };
  size_t S[][2] = { {3, 41}, {5, 7}, {13, 11}, {40, 40}, {61, 101}, {203, 157}, {301, 1001}, {1601, 1001}, {3001, 40}, {1001, 1601}, {4001, 3001} };
  printf("%-12s", "m x n"); for (auto& k : K) printf(" %18s", k.n); printf("   ns per cell, medians of 9\n");
  for (auto& z : S) {
    size_t m = z[0], n = z[1]; std::vector<double> sp(m * n), dp(m * n); std::vector<double*> sr(m), dr(n);
    for (size_t i = 0; i < m; i++) sr[i] = &sp[i * n]; for (size_t j = 0; j < n; j++) dr[j] = &dp[j * m]; for (size_t c = 0; c < m * n; c++) sp[c] = c * 0.5;
    size_t reps = std::max<size_t>(1, 1500000 / (m * n)); std::vector<double> t[8];
    for (int r = 0; r < 10; r++) for (int k = 0; k < 8; k++) {
      auto t0 = std::chrono::steady_clock::now(); for (size_t q = 0; q < reps; q++) { K[k].f(dr.data(), sr.data(), m, n); __asm__ volatile("" : : : "memory"); }
      double x = std::chrono::duration<double, std::nano>(std::chrono::steady_clock::now() - t0).count() / (double)(reps * m * n); if (r) t[k].push_back(x);
      for (size_t i = 0; i < m; i++) for (size_t j = 0; j < n; j++) if (dp[j * m + i] != sp[i * n + j]) { printf("WRONG %s\n", K[k].n); return 1; }
      std::fill(dp.begin(), dp.end(), -1.0);
    }
    char b[32]; snprintf(b, 32, "%zux%zu", m, n); printf("%-12s", b); for (auto& x : t) { std::nth_element(x.begin(), x.begin() + 4, x.end()); printf(" %18.3f", x[4]); } printf("\n");
  }
}

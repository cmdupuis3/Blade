// Aligned cells: does TELLING g++ (__builtin_assume_aligned) add anything to having them aligned?
// axpy over Float64, cells at 16 or 0 bytes past a 64-byte line, 256 and 512 bits.
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <chrono>
#include <algorithm>
#include <vector>
#define N_ __attribute__((noinline))
#define BODY for (size_t i = 0; i < n; i++) o[i] = 1.5 * a[i] + b[i];
#define TELL o = (double*)__builtin_assume_aligned(o, 64); a = (const double*)__builtin_assume_aligned(a, 64); b = (const double*)__builtin_assume_aligned(b, 64);
N_ void w4(double* __restrict__ o, const double* a, const double* b, size_t n) { _Pragma("GCC ivdep") BODY }
N_ void w4t(double* __restrict__ o, const double* a, const double* b, size_t n) { TELL _Pragma("GCC ivdep") BODY }
N_ void w8(double* __restrict__ o, const double* a, const double* b, size_t n) { _Pragma("omp simd simdlen(8)") BODY }
N_ void w8t(double* __restrict__ o, const double* a, const double* b, size_t n) { TELL _Pragma("omp simd simdlen(8)") BODY }
typedef void (*F)(double* __restrict__, const double*, const double*, size_t);
static double run(F f, double* o, double* a, double* b, size_t n) {
  size_t reps = std::max<size_t>(1, 400000 / n);
  auto t0 = std::chrono::steady_clock::now();
  for (size_t r = 0; r < reps; r++) { f(o, a, b, n); __asm__ volatile("" : : "r"(o) : "memory"); }
  return std::chrono::duration<double, std::nano>(std::chrono::steady_clock::now() - t0).count() / (double)(reps * n);
}
int main() {
  auto mk = [] (size_t off) { char* p = (char*)aligned_alloc(64, 2000003 * 8 + 128 - (2000003 * 8) % 64); double* d = (double*)(p + off); for (size_t i = 0; i < 2000003; i++) d[i] = 0.25 + (i % 97) * 0.01; return d; };
  double *a = mk(0), *b = mk(0), *o = mk(0), *a2 = mk(16), *b2 = mk(16), *o2 = mk(16);
  struct V { const char* name; F f; bool al; } v[] = { {"256 +16", w4, false}, {"256 +0", w4, true}, {"256 told", w4t, true}, {"512 +16", w8, false}, {"512 +0", w8, true}, {"512 told", w8t, true} };
  printf("%9s", "n"); for (auto& q : v) printf(" %9s", q.name); printf("   ns per cell, medians of 11\n");
  for (size_t n : {61, 101, 401, 1003, 5003, 20011, 200003, 2000003}) {
    std::vector<double> t[6];
    for (int r = 0; r < 12; r++) for (int k = 0; k < 6; k++) { double x = v[k].al ? run(v[k].f, o, a, b, n) : run(v[k].f, o2, a2, b2, n); if (r) t[k].push_back(x); }
    printf("%9zu", n); for (auto& x : t) { std::nth_element(x.begin(), x.begin() + 5, x.end()); printf(" %9.3f", x[5]); } printf("\n");
  }
}

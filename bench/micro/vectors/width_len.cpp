// Where does a 512-bit map start to pay? One loop, two widths, over the length of the loop.
// Cells sit 16 bytes past a 64-byte line, as glibc's malloc places a large block.
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <chrono>
#include <algorithm>
#include <vector>
#define N_ __attribute__((noinline))
#define W4 _Pragma("GCC ivdep")
#define W8 _Pragma("omp simd simdlen(8)")
#define MAPS(S, P)                                                                                          \
  N_ void axpy##S(double* __restrict__ o, const double* a, const double* b, size_t n) { P for (size_t i = 0; i < n; i++) o[i] = 1.5 * a[i] + b[i]; } \
  N_ void poly##S(double* __restrict__ o, const double* a, const double* b, size_t n) { P for (size_t i = 0; i < n; i++) { double x = a[i] + b[i]; o[i] = ((((x * .1 + .2) * x + .3) * x + .4) * x + .5) * x + .6; } } \
  N_ void divi##S(double* __restrict__ o, const double* a, const double* b, size_t n) { P for (size_t i = 0; i < n; i++) o[i] = a[i] / (1.0 + b[i] * b[i]); } \
  N_ void lcg##S(double* __restrict__ o, const double* a, const double* b, size_t n) { P for (size_t i = 0; i < n; i++) { int64_t k = i; k = (k * 1103515245LL + 12345) % 2147483648LL; k = (k * 1103515245LL + 12345) % 2147483648LL; o[i] = (double)k; } }
MAPS(4, W4)
MAPS(8, W8)
typedef void (*F)(double* __restrict__, const double*, const double*, size_t);
static double run(F f, double* o, double* a, double* b, size_t n) {
  size_t reps = std::max<size_t>(1, 400000 / n);
  auto t0 = std::chrono::steady_clock::now();
  for (size_t r = 0; r < reps; r++) { f(o, a, b, n); __asm__ volatile("" : : "r"(o) : "memory"); }
  return std::chrono::duration<double, std::nano>(std::chrono::steady_clock::now() - t0).count() / (double)(reps * n);
}
int main() {
  struct { const char* name; F f4, f8; } k[] = { {"axpy", axpy4, axpy8}, {"poly", poly4, poly8}, {"div", divi4, divi8}, {"lcg", lcg4, lcg8} };
  size_t ns[] = {7, 13, 29, 61, 101, 203, 401, 1003, 2003, 5003, 20011, 200003, 2000003};
  auto mk = [] (size_t n) { char* p = (char*)aligned_alloc(64, (n * 8 + 191) / 64 * 64); double* d = (double*)(p + 16); for (size_t i = 0; i < n; i++) d[i] = 0.25 + (i % 97) * 0.01; return d; };
  double *a = mk(2000003), *b = mk(2000003), *o = mk(2000003);
  printf("%-6s %9s %9s %9s %7s\n", "map", "n", "256 ns", "512 ns", "512/256");
  for (auto& q : k) for (size_t n : ns) {
    std::vector<double> x, y;
    for (int r = 0; r < 12; r++) { double p = run(q.f4, o, a, b, n), s = run(q.f8, o, a, b, n); if (r) { x.push_back(p); y.push_back(s); } }
    std::nth_element(x.begin(), x.begin() + 5, x.end()); std::nth_element(y.begin(), y.begin() + 5, y.end());
    printf("%-6s %9zu %9.3f %9.3f %7.2f\n", q.name, n, x[5], y[5], y[5] / x[5]);
  }
}

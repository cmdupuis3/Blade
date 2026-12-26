// The same sums, one loop each.
#include "support.h"
enum { N = 100003, T = 200 };
__attribute__((noinline)) static double sweep(const double* restrict x, double s) {
  double r = 0;
  #pragma omp simd reduction(+:r)
  for (int64_t i = 1; i < N-1; i++) r += (x[i-1] - 2.0*x[i] + x[i+1])*s;
  return r;
}
int main(void) {
  double t0 = now(); double* x = malloc(N*8);
  for (int64_t i = 0; i < N; i++) x[i] = (double)((i*7919) % 1009)/1009.0;
  double c = 0; for (int t = 0; t < T; t++) c += sweep(x, 1.0 + t);
  report("halofold", t0, c, 0.0); free(x); return 0;
}

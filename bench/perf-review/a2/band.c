// The expert's diagonal order (bench/kernels/band/expert.f90) in C.
#include "support.h"
enum { N = 20011, W = 101 };
int main(void) {
  double t0 = now();
  double* restrict x = malloc(N*8);
  #pragma omp simd
  for (int64_t i = 0; i < N; i++) x[i] = lcg(i, 10000019);
  double s = 0;
  for (int64_t k = -W; k <= W; k++) {
    double d = (double)k, phi = (2.0 + d/(double)(W+1))/(1.0 + d*d), sd = 0;
    int64_t lo = k > 0 ? k : 0, hi = k < 0 ? N-1+k : N-1;
    const double* xj = x - k;
    #pragma omp simd reduction(+:sd)
    for (int64_t i = lo; i <= hi; i++) sd += phi*x[i]*xj[i];
    s += sd;
  }
  double ics = 0;
  #pragma omp simd reduction(+:ics)
  for (int64_t i = 0; i < N; i++) ics += x[i];
  report("band", t0, s, ics);
  free(x); return 0;
}

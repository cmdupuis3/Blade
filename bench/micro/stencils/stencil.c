// The expert's row loop with the row's checksum behind it (bench/kernels/stencil/expert.f90) in C.
#include "support.h"
enum { NY = 1501, NX = 2003 };
static double kernel(const double* restrict u, double* restrict lap) {
  double cs = 0;
  for (int64_t i = 1; i < NY-1; i++) {
    const double *c = u + i*NX, *a = c - NX, *b = c + NX; double* restrict o = lap + (i-1)*(NX-2);
    double r = 0;
    #pragma omp simd
    for (int64_t j = 1; j < NX-1; j++) o[j-1] = (((a[j] + b[j]) + c[j-1]) + c[j+1]) - 4.0*c[j];
    #pragma omp simd reduction(+:r)
    for (int64_t j = 0; j < NX-2; j++) r += o[j]*o[j];
    cs += r;
  }
  return cs;
}
int main(void) {
  double t0 = now();
  double *u = malloc((size_t)NY*NX*8), *lap = malloc((size_t)(NY-2)*(NX-2)*8);
  #pragma omp simd
  for (int64_t k = 0; k < (int64_t)NY*NX; k++) u[k] = lcg(k, 10000019);
  double cs = kernel(u, lap), ics = 0; keep(lap);
  for (int64_t i = 0; i < NY; i++) { double r = 0;
    #pragma omp simd reduction(+:r)
    for (int64_t j = 0; j < NX; j++) r += u[i*NX+j];
    ics += r; }
  report("stencil", t0, cs, ics);
  free(u); free(lap); return 0;
}

// The same steps with two buffers, the ends taken out of the loop.
#include "support.h"
enum { N = 4001, S = 2000 };
int main(void) {
  double t0 = now(); double *a = malloc(N*8), *b = malloc(N*8);
  for (int64_t i = 0; i < N; i++) a[i] = (double)((i*7919) % 1009)/1009.0;
  for (int s = 0; s < S; s++) {
    const double* restrict u = a; double* restrict v = b;
    v[0] = u[0]; v[N-1] = u[N-1];
    #pragma omp simd
    for (int64_t i = 1; i < N-1; i++) v[i] = u[i] + 0.2*(u[i-1] - 2.0*u[i] + u[i+1]);
    b = a; a = v;
  }
  double c = 0;
  #pragma omp simd reduction(+:c)
  for (int64_t i = 0; i < N; i++) c += a[i];
  report("heat", t0, c, 0.0); free(a); free(b); return 0;
}

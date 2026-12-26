#include "common.h"
enum { p = 2003 };
int main(void) { double* s = mem(8UL * p * (p + 1) / 2), *x = mem(8 * p * 3), *v = mem(8 * p), *y = mem(8 * p), *q=mem(8UL*21*p);
 double t0 = now();
 for (int i = 0; i < p; i++) for (int j = 0; j < 3; j++) x[i * 3 + j] = ((i * 7 + j * 13) % 101) / 101.0;
 size_t o = 0; for (int i = 0; i < p; i++) for (int j = i; j < p; j++) s[o++] = x[3*i]*x[3*j] + x[3*i+1]*x[3*j+1] + x[3*i+2]*x[3*j+2];
 for (int i = 0; i < p; i++) v[i] = (i % 17) / 17.0;
 double t1 = now();
 for (int k = 0; k < 20; k++) { /* fused dot + axpy per packed row, 4 rows jammed would be better; this is the plain expert form */
  for (int i = 0; i < p; i++) y[i] = 0; const double* r = s;
  for (int i = 0; i < p; i++) { double a = r[0] * v[i], vi = v[i]; int n = p - i;
#pragma omp simd reduction(+:a)
   for (int j = 1; j < n; j++) { a += r[j] * v[i + j]; y[i + j] += r[j] * vi; } y[i] += a; r += n; }
  for (int i = 0; i < p; i++) v[i] = q[(k+1)*p+i] = y[i] * 0.0005; }
 KEEP(q); double c = sum(v, p), t2 = now(); report("spmv", t0, t2 - t1, t2, c, 0); }

// The expert's fused destination-owned pass (bench/kernels/haloadjoint/expert.f90) in C.
#include "support.h"
enum { N = 1000003, NB = 1024 };
static double *restrict x, *restrict w;
static double f(const double* x, int64_t j) { return ((x[j-1]*x[j+1]) + (sin(x[j])*x[j+2])) - ((0.5*x[j-2])*x[j-2]); }
static double dxcell(const double* x, const double* w, int64_t j) {
  double a = 0.0;
  if (j >= 4) a += w[j-2]*sin(x[j-2]);
  if (j >= 3 && j <= N-2) a += w[j-1]*x[j-2];
  if (j >= 2 && j <= N-3) a += (w[j]*x[j+2])*cos(x[j]);
  if (j >= 1 && j <= N-4) a += w[j+1]*x[j+2];
  if (j <= N-5) { a += ((-w[j+2])*x[j])*0.5; a += (-w[j+2])*(0.5*x[j]); }
  return a;
}
static double kernel(const double* restrict x, const double* restrict w, double* restrict y, double* restrict dx) {
  double sy = 0, sd = 0; double sn_[NB+2], cn[NB]; double* sn = sn_ + 2;
  for (int64_t j = 0; j < 4; j++) { if (j >= 2) { y[j] = f(x,j); sy += y[j]*y[j]; } dx[j] = dxcell(x,w,j); sd += dx[j]*dx[j]; }
  for (int64_t b = 4; b <= N-5; b += NB) {
    int64_t m = (b+NB-1 < N-5 ? b+NB-1 : N-5) - b;
    const double *X = x + b, *W = w + b; double *Y = y + b, *D = dx + b;
    #pragma omp simd
    for (int64_t k = -2; k <= m; k++) sn[k] = vsin(X[k]);
    #pragma omp simd
    for (int64_t k = 0; k <= m; k++) cn[k] = vcos(X[k]);
    #pragma omp simd reduction(+:sy,sd)
    for (int64_t k = 0; k <= m; k++) {
      double yv = ((X[k-1]*X[k+1]) + (sn[k]*X[k+2])) - ((0.5*X[k-2])*X[k-2]);
      double a = 0.0 + W[k-2]*sn[k-2];
      a = a + W[k-1]*X[k-2]; a = a + (W[k]*X[k+2])*cn[k]; a = a + W[k+1]*X[k+2];
      a = a + ((-W[k+2])*X[k])*0.5; a = a + (-W[k+2])*(0.5*X[k]);
      Y[k] = yv; D[k] = a; sy += yv*yv; sd += a*a;
    }
  }
  for (int64_t j = N-4; j < N; j++) { if (j <= N-3) { y[j] = f(x,j); sy += y[j]*y[j]; } dx[j] = dxcell(x,w,j); sd += dx[j]*dx[j]; }
  return sy + sd;
}
int main(void) {
  double t0 = now();
  x = malloc(N*8); w = malloc(N*8); double *y = malloc(N*8), *dx = malloc(N*8);
  #pragma omp simd
  for (int64_t i = 0; i < N; i++) x[i] = lcg(i, 10000019);
  #pragma omp simd
  for (int64_t i = 0; i < N; i++) w[i] = lcg(i, 20000038);
  double cs = kernel(x, w, y, dx); keep(y); keep(dx);
  double sx = 0, sw = 0;
  #pragma omp simd reduction(+:sx,sw)
  for (int64_t i = 0; i < N; i++) { sx += x[i]; sw += w[i]; }
  report("haloadjoint", t0, cs, sx + sw);
  free(x); free(w); free(y); free(dx); return 0;
}

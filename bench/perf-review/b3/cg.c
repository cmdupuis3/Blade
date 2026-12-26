/* Expert C for cg.blade: in-place conjugate gradients, fused loops; the solution, residual and direction are stored. */
#include "timing.h"
enum { N = 150, MAXIT = 600 };
static double x[N][N], r[N+2][N+2], p[N+2][N+2], ap[N][N];   /* a border of zeros for the Dirichlet edge */
int main(void){
  double t0=now(); double rr=0;
  for(int i=0;i<N;i++) for(int j=0;j<N;j++){ double b=sin(0.05*i)*cos(0.03*j); r[i+1][j+1]=b; p[i+1][j+1]=b; rr+=b*b; }
  int it=0;
  for(;it<MAXIT && rr>1.0e-10;it++){
    double pap=0;
    for(int i=0;i<N;i++){
#pragma omp simd reduction(+:pap)
      for(int j=0;j<N;j++){ double a=4.0*p[i+1][j+1]-p[i][j+1]-p[i+2][j+1]-p[i+1][j]-p[i+1][j+2]; ap[i][j]=a; pap+=p[i+1][j+1]*a; } }
    double al=rr/pap, r2=0;
    for(int i=0;i<N;i++){
#pragma omp simd reduction(+:r2)
      for(int j=0;j<N;j++){ x[i][j]+=al*p[i+1][j+1]; double v=r[i+1][j+1]-al*ap[i][j]; r[i+1][j+1]=v; r2+=v*v; } }
    double be=r2/rr; rr=r2;
    for(int i=0;i<N;i++) for(int j=0;j<N;j++) p[i+1][j+1]=r[i+1][j+1]+be*p[i+1][j+1];
  }
  double nn=0; for(int i=0;i<N;i++){
#pragma omp simd reduction(+:nn)
    for(int j=0;j<N;j++) nn+=x[i][j]*x[i][j]; }
  double t1=now();
  printf("cg completed in %.7fs\nnorm = %.15g\ncenter = %.15g\nresidual = %.15g\niterations %d\n",t1-t0,nn,x[75][75],rr,it);
}

#include "ci.h"
// LIBS: -fopenmp-simd -ffast-math -lmvec -lm
enum:int64_t{N=2000003};
int main(){ double*x=dal(N),*y=dal(N),*g=(double*)calloc(N,8); for(int64_t i=0;i<N;i++)x[i]=gv(i,7919,13,10007),y[i]=gv(i,3571,7,9973),g[i]=0;
 volatile double va=0.75,vb=0.125; double a=va,b=vb; start(); double L=0,da=0,db=0; double*R G=g;
 #pragma omp simd reduction(+:L,da,db)
 for(int64_t i=0;i<N;i++){ double z=a*x[i]+b, e=exp(z)*y[i], d=e-2*z; L+=e-z*z; db+=d; da+=d*x[i]; G[i]+=d*a; }
 stop(); printf("chk = %.17g\n",L+da+db+g[5]+g[2000000]); }

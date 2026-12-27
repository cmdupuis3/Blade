#include "ci.h"
enum:int64_t{A=1003,B=1999};
int main(){ double*g=dal(A*B); for(int64_t i=0;i<A;i++)for(int64_t j=0;j<B;j++)g[i*B+j]=(double)((i*7919+j*104729+13)%10007)/10007.0;
 size_t n=A*B; double*R c=dal(n); int*ri=(int*)malloc(n*4),*rj=(int*)malloc(n*4); size_t p=0; for(int64_t i=0;i<A;i++)for(int64_t j=0;j<B;j++){ c[p]=g[i*B+j]; ri[p]=i; rj[p]=j; p+=g[i*B+j]>0.3; }
 start(); double*R e=dal(p); double s=0;
 #pragma omp simd reduction(+:s)
 for(size_t k=0;k<p;k++){ e[k]=c[k]*ri[k]+rj[k]; s+=e[k]; }
 keep(e); stop(); printf("chk = %.17g\n",s); }

#include "ci.h"
enum:int64_t{A=2003,B=2999};
int main(){ double*g=dal(A*B); for(int64_t i=0;i<A;i++)for(int64_t j=0;j<B;j++)g[i*B+j]=(double)((i*7919+j*104729+13)%10007)/10007.0;
 start(); size_t n=A*B; double*R c=dal(n); size_t p=0; bool*R m=(bool*)malloc(n);
 for(size_t k=0;k<n;k++)m[k]=g[k]>0.3;
 for(size_t k=0;k<n;k++){ c[p]=g[k]; p+=m[k]; }
 double*R e=dal(p); double s=0;
 #pragma omp simd reduction(+:s)
 for(size_t k=0;k<p;k++){ e[k]=c[k]*c[k]+1.0; s+=e[k]; }
 keep(m); keep(c); keep(e); stop(); printf("chk = %.17g\ncnt = %zu\n",s,p); }

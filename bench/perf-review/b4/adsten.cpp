#include "ci.h"
enum:int64_t{N=2000003};
int main(){ double*x=dal(N),*g=dal(N); for(int64_t i=0;i<N;i++)x[i]=gv(i,7919,13,10007),g[i]=0;
 start(); double*R d=dal(N+2); double L=0;
 #pragma omp simd reduction(+:L)
 for(int64_t i=1;i<N-1;i++){ double t=x[i+1]-2*x[i]+x[i-1]; d[i]=t; L+=t*t; }
 double*R G=g; G[0]+=2*d[1]; G[1]+=2*(-2*d[1]+d[2]); for(int64_t i=2;i<N-2;i++) G[i]+=2*(d[i-1]-2*d[i]+d[i+1]); G[N-2]+=2*(d[N-3]-2*d[N-2]); G[N-1]+=2*d[N-2];
 keep(d); stop(); printf("v = %.17g\nchk = %.17g\n",L,g[0]+g[17]*2+g[N-1]*3); }

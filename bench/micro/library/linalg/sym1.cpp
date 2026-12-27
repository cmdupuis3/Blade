#include "ci.h"
enum{N=4001};
int main(){ double*a=dal(N); for(int i=0;i<N;i++)a[i]=gv(i,7919,13,10007);
 start(); size_t M=(size_t)N*(N+1)/2; double* R s=dal(M); double off=0,dg=0; size_t p=0;
 for(int i=0;i<N;i++){ double x=a[i]; int m=N-i; double*R q=s+p; const double*R b=a+i; double t=0;
  #pragma omp simd reduction(+:t)
  for(int j=0;j<m;j++){ q[j]=x*b[j]+x+b[j]; t+=q[j]; }
  dg+=q[0]; off+=t-q[0]; p+=m; }
 double total=dg+2*off; keep(s); stop(); printf("total = %.17g\n",total); if(s[M/2]==1e9)puts(""); }

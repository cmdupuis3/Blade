#include "ci.h"
enum{N=20001,W=101};
int main(){ double*x=dal(N); for(int i=0;i<N;i++)x[i]=gv(i,7919,13,10007);
 size_t M=(size_t)N*(2*W+1)-(size_t)W*(W+1); double*R b=dal(M); size_t p=0; double s=0;
 for(int i=0;i<N;i++){ int lo=std::max(0,i-W),hi=std::min<int>(N-1,i+W); for(int j=lo;j<=hi;j++) b[p++]=x[i]*x[j]+0.5;}
 start(); p=0;
 for(int i=0;i<N;i++){ int lo=std::max(0,i-W),hi=std::min<int>(N-1,i+W); const double*R q=b+p; const double*R y=x+lo; int m=hi-lo+1; double t=0;
  #pragma omp simd reduction(+:t)
  for(int j=0;j<m;j++) t+=q[j]*y[j];
  s+=t*x[i]; p+=m; }
 stop(); printf("total = %.17g\n",s); }

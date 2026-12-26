#include "ci.h"
enum{N=40001,W=101};
int main(){ double*x=dal(N); for(int i=0;i<N;i++)x[i]=gv(i,7919,13,10007);
 start(); size_t M=(size_t)N*(2*W+1)-(size_t)W*(W+1); double*R b=dal(M),*R t=dal(M); size_t p=0; double s=0;
 std::vector<size_t> off(N);
 for(int i=0;i<N;i++){ int lo=std::max(0,i-W),hi=std::min<int>(N-1,i+W); double xi=x[i]; double*R q=b+p,*R u=t+p; const double*R y=x+lo; int m=hi-lo+1; off[i]=p-lo;
  #pragma omp simd reduction(+:s)
  for(int j=0;j<m;j++){ q[j]=xi*y[j]+0.5; u[j]=q[j]*2.0+1.0; s+=q[j]; }
  p+=m; }
 double c=t[off[5]+7]+t[off[3000]+2990]+s; keep(b); keep(t); stop(); printf("chk = %.17g\n",c); }

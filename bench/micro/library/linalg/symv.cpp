#include "ci.h"
enum{N=4001};
int main(){ double*a=dal(N),*x=dal(N); for(int i=0;i<N;i++)a[i]=gv(i,7919,13,10007),x[i]=gv(i,3571,7,9973);
 size_t M=(size_t)N*(N+1)/2; double* R s=dal(M); size_t p=0;
 for(int i=0;i<N;i++) for(int j=i;j<N;j++) s[p++]=a[i]*a[j]+a[i]+a[j];
 start(); double*R y=(double*)calloc(N,8); p=0;
 for(int i=0;i<N;i++){ int m=N-i; const double*R q=s+p; double*R yy=y+i; const double*R xx=x+i; double t=0,xi=x[i];
  #pragma omp simd reduction(+:t)
  for(int j=1;j<m;j++){ t+=q[j]*xx[j]; yy[j]+=q[j]*xi; }
  yy[0]+=t+q[0]*xi; p+=m; }
 double c=y[0]+y[17]+y[4000]; stop(); printf("chk = %.17g\n",c); }

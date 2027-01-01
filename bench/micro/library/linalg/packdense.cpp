#include "ci.h"
enum{N=3001};
int main(){ double*a=dal(N); for(int i=0;i<N;i++)a[i]=gv(i,7919,13,10007);
 size_t M=(size_t)N*(N+1)/2; double* R s=dal(M),*R e=dal((size_t)N*N); size_t p=0;
 for(int i=0;i<N;i++) for(int j=i;j<N;j++) s[p++]=a[i]*a[j]+a[i]+a[j];
 for(int64_t i=0;i<N;i++) for(int64_t j=0;j<N;j++) e[i*N+j]=(double)((i*31+j*17)%1009)/1009.0;
 start(); double*R d=dal((size_t)N*N); enum{B=32};
 #define OFF(i) ((size_t)(i)*N-(size_t)(i)*((i)-1)/2-(i))
 for(int ib=0;ib<N;ib+=B){ int ie=std::min<int>(N,ib+B);
  for(int jb=0;jb<ib;jb+=B) for(int j=jb;j<jb+B;j++){ const double*q=s+OFF(j); for(int i=ib;i<ie;i++) d[(size_t)i*N+j]=q[i]*e[(size_t)i*N+j]; }
  for(int i=ib;i<ie;i++){ const double*R q=s+OFF(i); double*R o=d+(size_t)i*N; const double*R f=e+(size_t)i*N; for(int j=ib;j<i;j++) o[j]=s[OFF(j)+i]*f[j]; for(int j=i;j<N;j++)o[j]=q[j]*f[j];} }
 double c=d[2000ul*N+17]+d[17ul*N+2000]+d[5ul*N+5]; keep(d); stop(); printf("chk = %.17g\n",c); }

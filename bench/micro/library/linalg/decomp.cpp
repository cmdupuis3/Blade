#include "ci.h"
enum{N=4001};
int main(){ double*a=dal(N); for(int i=0;i<N;i++)a[i]=gv(i,7919,13,10007);
 size_t M=(size_t)N*(N+1)/2; double* R s=dal(M); size_t p=0;
 for(int i=0;i<N;i++) for(int j=i;j<N;j++) s[p++]=a[i]*a[j]+a[i]+a[j];
 start(); double*R d=dal((size_t)N*N); enum{B=32};
 #define OFF(i) ((size_t)(i)*N-(size_t)(i)*((i)-1)/2-(i))
 /* row i: mirror part from blocks above, then its stored part */
 for(int ib=0;ib<N;ib+=B){ int ie=std::min<int>(N,ib+B);
  for(int jb=0;jb<ib;jb+=B) for(int j=jb;j<jb+B;j++){ const double*q=s+OFF(j); for(int i=ib;i<ie;i++) d[(size_t)i*N+j]=q[i]; }
  for(int i=ib;i<ie;i++){ const double*q=s+OFF(i); for(int j=ib;j<i;j++) d[(size_t)i*N+j]=s[OFF(j)+i]; memcpy(d+(size_t)i*N+i,q+i,(N-i)*8);} }
 double c=d[3000ul*N+17]+d[17ul*N+3000]+d[5ul*N+5]; keep(d); stop(); printf("chk = %.17g\n",c); }

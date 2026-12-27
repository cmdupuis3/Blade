#include "ci.h"
enum{N=4001};
int main(){ double*a=dal(N); for(int i=0;i<N;i++)a[i]=gv(i,7919,13,10007);
 size_t M=(size_t)N*(N+1)/2; double* R s=dal(M),*R t=dal(M); size_t p=0;
 for(int i=0;i<N;i++) for(int j=i;j<N;j++) s[p]=a[i]*a[j]+a[i]+a[j],t[p++]=a[i]*a[j];
 start(); double*R u=dal(M); for(size_t k=0;k<M;k++)u[k]=s[k]*2.0+t[k];
 #define OFF(i) ((size_t)(i)*N-(size_t)(i)*((i)-1)/2-(i))
 double c=u[OFF(17)+3000]+u[OFF(5)+5]; keep(u); stop(); printf("chk = %.17g\n",c); }

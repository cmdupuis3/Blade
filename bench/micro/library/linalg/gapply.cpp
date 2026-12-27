#include "ci.h"
enum:int64_t{P=4003,S=2003};
int main(){ double*A=dal(P*S),*x=dal(P); for(int64_t i=0;i<P;i++){x[i]=gv(i,3571,7,9973);for(int64_t j=0;j<S;j++)A[i*S+j]=(double)((i*7919+j*104729+13)%10007)/10007.0;}
 start(); double*R t=(double*)calloc(S,8),*y=dal(P); int64_t i=0; for(;i+4<=P;i+=4){ const double*R a=A+i*S,*R b=a+S,*R c=b+S,*R d=c+S; for(int j=0;j<S;j++)t[j]+=x[i]*a[j]+x[i+1]*b[j]+x[i+2]*c[j]+x[i+3]*d[j]; } for(;i<P;i++)for(int j=0;j<S;j++)t[j]+=x[i]*A[i*S+j];
 for(i=0;i<P;i++){ const double*R a=A+i*S; double s=0;
  #pragma omp simd reduction(+:s)
  for(int j=0;j<S;j++)s+=a[j]*t[j]; y[i]=s; }
 stop(); printf("chk = %.17g\n",y[0]+y[17]*2+y[4000]*3); }

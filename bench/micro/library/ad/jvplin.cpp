#include "ci.h"
enum:int64_t{N=4001,K=501};
int main(){ double*X=dal(N*K),*y=dal(N),*w=dal(K),*dw=dal(K); for(int64_t i=0;i<N;i++){y[i]=gv(i,3571,7,9973);for(int64_t j=0;j<K;j++)X[i*K+j]=(double)((i*7919+j*104729+13)%10007)/10007.0;} for(int j=0;j<K;j++)w[j]=(double)((j*31+7)%97)/97.0,dw[j]=(double)((j*13+5)%89)/89.0;
 start(); double L=0,D=0;
 for(int64_t i=0;i<N;i++){ const double*R x=X+i*K; double t=0,d=0;
  #pragma omp simd reduction(+:t,d)
  for(int j=0;j<K;j++)t+=x[j]*w[j],d+=x[j]*dw[j];
  double r=t-y[i]; L+=r*r; D+=2*r*d; }
 stop(); printf("chk = %.17g\n",L+D); }

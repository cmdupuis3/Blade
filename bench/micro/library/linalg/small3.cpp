#include "ci.h"
enum:int64_t{K=500009,N=3};
int main(){ start(); double*s=dal(K); double tot=0;
 for(int64_t k=0;k<K;k++){ double a[3][3]; for(int64_t i=0;i<N;i++)for(int64_t j=0;j<N;j++)a[i][j]=(double)((k*13+i*7+j*j*5)%17)+(i==j?40.0:0.0);
  double c0=a[1][1]*a[2][2]-a[1][2]*a[2][1],c1=a[1][2]*a[2][0]-a[1][0]*a[2][2],c2=a[1][0]*a[2][1]-a[1][1]*a[2][0]; double d=a[0][0]*c0+a[0][1]*c1+a[0][2]*c2;
  double t=c0/d+(a[0][2]*a[1][0]-a[0][0]*a[1][2])/d+d*0.00001; s[k]=t; tot+=t; }
 keep(s); stop(); printf("chk = %.17g\n",tot); }

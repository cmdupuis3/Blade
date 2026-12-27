#include "ci.h"
enum:int64_t{K=200003,N=6};
int main(){ start(); double*s=dal(K); double tot=0;
 for(int64_t k=0;k<K;k++){ double A[N][N],b[N]; for(int64_t i=0;i<N;i++){b[i]=i+1;for(int64_t j=0;j<N;j++)A[i][j]=(double)((k*13+i*7+j*j*5)%17)+(i==j?40.0:0.0);}
  for(int c=0;c<N;c++){ int p=c; double m=fabs(A[c][c]); for(int i=c+1;i<N;i++) if(fabs(A[i][c])>m){m=fabs(A[i][c]);p=i;} if(p!=c){ for(int j=0;j<N;j++)std::swap(A[c][j],A[p][j]); std::swap(b[c],b[p]); }
   for(int i=c+1;i<N;i++){ double f=A[i][c]/A[c][c]; for(int j=c+1;j<N;j++)A[i][j]-=f*A[c][j]; b[i]-=f*b[c]; } }
  for(int i=N-1;i>=0;i--){ double t=b[i]; for(int j=i+1;j<N;j++)t-=A[i][j]*b[j]; b[i]=t/A[i][i]; }
  double t=0; for(int i=0;i<N;i++)t+=b[i]; s[k]=t; tot+=t; }
 keep(s); stop(); printf("chk = %.17g\n",tot); }

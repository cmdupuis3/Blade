#include "ci.h"
#include <lapacke.h>
#include <cblas.h>
static double* mkA(int64_t n){double*A=dal(n*n); for(int64_t i=0;i<n;i++)for(int64_t j=0;j<n;j++)A[i*n+j]=(double)((i*7919+j*104729+(i*j)%53*1009+13)%10007)/10007.0+(i==j?40.0:0.0); return A;}
static double* mkb(int64_t n){double*b=dal(n); for(int64_t i=0;i<n;i++)b[i]=gv(i,3571,7,9973); return b;}
/* plain blocked right-looking LU, row major, partial pivoting */
static void luc(double*A,int n,int*pv){ enum{NB=48}; for(int k=0;k<n;k+=NB){ int e=std::min(n,k+NB);
  for(int c=k;c<e;c++){ int p=c; double m=fabs(A[(size_t)c*n+c]); for(int i=c+1;i<n;i++){double t=fabs(A[(size_t)i*n+c]); if(t>m)m=t,p=i;} pv[c]=p; if(p!=c) for(int j=0;j<n;j++)std::swap(A[(size_t)c*n+j],A[(size_t)p*n+j]);
   double inv=1/A[(size_t)c*n+c]; const double*R u=A+(size_t)c*n; for(int i=c+1;i<n;i++){ double*R r=A+(size_t)i*n; double f=r[c]*=inv; for(int j=c+1;j<e;j++)r[j]-=f*u[j]; } }
  for(int c=k;c<e;c++){ const double*R u=A+(size_t)c*n; for(int i=c+1;i<e;i++){ double*R r=A+(size_t)i*n; double f=r[c]; for(int j=e;j<n;j++)r[j]-=f*u[j]; } }
  /* trailing: 4 rows of L at a time over column blocks */
  for(int jb=e;jb<n;jb+=256){ int je=std::min(n,jb+256); for(int i=e;i<n;i++){ double*R r=A+(size_t)i*n; int c=k; for(;c+4<=e;c+=4){ double f0=r[c],f1=r[c+1],f2=r[c+2],f3=r[c+3]; const double*R u0=A+(size_t)c*n,*R u1=u0+n,*R u2=u1+n,*R u3=u2+n; for(int j=jb;j<je;j++)r[j]-=f0*u0[j]+f1*u1[j]+f2*u2[j]+f3*u3[j]; } for(;c<e;c++){double f=r[c]; const double*R u=A+(size_t)c*n; for(int j=jb;j<je;j++)r[j]-=f*u[j];} } } } }
static void lusol(const double*A,int n,const int*pv,double*b){ for(int i=0;i<n;i++)if(pv[i]!=i)std::swap(b[i],b[pv[i]]); for(int i=0;i<n;i++){double t=0; const double*a=A+(size_t)i*n;
 #pragma omp simd reduction(+:t)
 for(int j=0;j<i;j++)t+=a[j]*b[j]; b[i]-=t;} for(int i=n-1;i>=0;i--){double t=0; const double*a=A+(size_t)i*n;
 #pragma omp simd reduction(+:t)
 for(int j=i+1;j<n;j++)t+=a[j]*b[j]; b[i]=(b[i]-t)/a[i];} }

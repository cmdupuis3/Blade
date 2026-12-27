/* Expert C for burgers.blade. The DNS keeps two time levels (Blade does so too: only samples are read). */
#include "timing.h"
#include <string.h>
enum { N = 1200, M = 300, T = 4001 };
static double hd, hl;
static void dns_step(const double *restrict u, double h, double *restrict v){
  const double a=0.0002; const double i2=h*h, i1=2.0*h;
#define D(i,ip,im) v[i]=u[i]+a*(0.05*((u[ip]-2.0*u[i]+u[im])/i2)-u[i]*((u[ip]-u[im])/i1))
  D(0,1,N-1); for(int i=1;i<N-1;i++) D(i,i+1,i-1); D(N-1,0,N-2);
}
static void filter(const double *restrict f, double *restrict b){ for(int j=0;j<M;j++) b[j]=(f[4*j]+f[4*j+1]+f[4*j+2]+f[4*j+3])/4.0; }
static void contrib(const double *f, double h, double *r){
  double ub[M], f2[N], t[M], g[M];
  filter(f,ub); for(int i=0;i<N;i++) f2[i]=f[i]*f[i]; filter(f2,t);
#define G(j,jp,jm) { double s=(ub[jp]-ub[jm])/(2.0*h); g[j]=-2.0*h*h*fabs(s)*s; }
  G(0,1,M-1) for(int j=1;j<M-1;j++) G(j,j+1,j-1) G(M-1,0,M-2)
  double a=0,b=0;
#pragma omp simd reduction(+:a,b)
  for(int j=0;j<M;j++){ a+=(t[j]-ub[j]*ub[j])*g[j]; b+=g[j]*g[j]; }
  r[0]+=a; r[1]+=b;
}
static inline double tau(double up,double um,double h,double c){ double s=(up-um)/(2.0*h); return c*(-2.0*h*h*fabs(s)*s); }
static void les_step(const double *restrict v,double h,double c,double *restrict w){
#define E(j,jp,jm,j2,k2) { double tp=tau(v[j2],v[j],h,c), tm=tau(v[j],v[k2],h,c); \
  w[j]=v[j]+0.0002*(0.05*((v[jp]-2.0*v[j]+v[jm])/(h*h))-v[j]*((v[jp]-v[jm])/(2.0*h))-(tp-tm)/(2.0*h)); }
  E(0,1,M-1,2,M-2) E(1,2,0,3,M-1) for(int j=2;j<M-2;j++) E(j,j+1,j-1,j+2,j-2) E(M-2,M-1,M-3,0,M-4) E(M-1,0,M-2,1,M-3)
}
static double u0[N];
static double les_run(double c,const double *bar){
  static double a[2][M]; filter(u0,a[0]);
  for(int t=1;t<T;t++) les_step(a[(t-1)&1],hl,c,a[t&1]);
  double s=0; const double *z=a[(T-1)&1];
#pragma omp simd reduction(+:s)
  for(int j=0;j<M;j++){ double d=z[j]-bar[j]; s+=d*d; } return s;
}
int main(void){
  double t0=now(); const double pi=3.141592653589793; hd=2.0*pi/N; hl=2.0*pi/M;
  for(int i=0;i<N;i++){ double t=hd*i; u0[i]=0.4+0.5*t*(2.0*pi-t)*(t-3.0)/10.0; }
  static double u[2][N]; memcpy(u[0],u0,sizeof u0); double r[2]={0,0}, bar[M];
  for(int t=0;t<T;t++){ if(t%500==0&&t<4000) contrib(u[t&1],hl,r); if(t<T-1) dns_step(u[t&1],hd,u[(t+1)&1]); }
  double c=r[0]/r[1]; filter(u[(T-1)&1],bar);
  double e1=les_run(c,bar), e2=les_run(0.0,bar);
  double t1=now();
  printf("burgers completed in %.7fs\nc_learned = %.15g\nerr_model = %.15g\nerr_nomodel = %.15g\n",t1-t0,c,e1,e2);
}

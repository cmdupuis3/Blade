/* Expert C for qg.blade: 64x64 pseudo-spectral vorticity equation, AB3. Split re/im storage, a radix-4 Stockham
   FFT over whole rows (vectorized across the other axis), three rotating tendency fields, fused pointwise loops.
   Default: the five complex transforms a step that qg.blade writes. -DPACKED: u and v (both real) share one inverse
   transform and the two fluxes one forward transform, three a step (another algorithm: reported apart). */
#include "timing.h"
#include <string.h>
enum { N = 64, STEPS = 1500 };
typedef double F[N][N] __attribute__((aligned(64)));
static double tw[3][16][3][2];
static void init_tw(void){ for(int s=0,L=N;s<3;s++,L/=4) for(int p=0;p<L/4;p++) for(int k=1;k<4;k++){ double a=-2.0*3.141592653589793*p*k/L; tw[s][p][k-1][0]=cos(a); tw[s][p][k-1][1]=sin(a);} }
/* one pass over axis 0, sign = -1 forward, +1 inverse; xr,xi <-> yr,yi ping-pong; the result ends in y (3 stages) */
static void fft0(F xr,F xi,F yr,F yi,double sg){
  double (*ar)[N]=xr,(*ai)[N]=xi,(*br)[N]=yr,(*bi)[N]=yi; int L=N,st=1;
  for(int s=0;s<3;s++,L/=4,st*=4){ int m=L/4;
    for(int p=0;p<m;p++){ double w1r=tw[s][p][0][0],w1i=-sg*tw[s][p][0][1],w2r=tw[s][p][1][0],w2i=-sg*tw[s][p][1][1],w3r=tw[s][p][2][0],w3i=-sg*tw[s][p][2][1];
      for(int q=0;q<st;q++){
        const double *restrict a0=ar[q+st*p],*restrict a1=ar[q+st*(p+m)],*restrict a2=ar[q+st*(p+2*m)],*restrict a3=ar[q+st*(p+3*m)];
        const double *restrict c0=ai[q+st*p],*restrict c1=ai[q+st*(p+m)],*restrict c2=ai[q+st*(p+2*m)],*restrict c3=ai[q+st*(p+3*m)];
        double *restrict o0=br[q+st*4*p],*restrict o1=br[q+st*(4*p+1)],*restrict o2=br[q+st*(4*p+2)],*restrict o3=br[q+st*(4*p+3)];
        double *restrict e0=bi[q+st*4*p],*restrict e1=bi[q+st*(4*p+1)],*restrict e2=bi[q+st*(4*p+2)],*restrict e3=bi[q+st*(4*p+3)];
#pragma GCC ivdep
        for(int j=0;j<N;j++){
          double s0=a0[j]+a2[j],t0=c0[j]+c2[j],s1=a0[j]-a2[j],t1=c0[j]-c2[j],s2=a1[j]+a3[j],t2=c1[j]+c3[j],s3=a1[j]-a3[j],t3=c1[j]-c3[j];
          o0[j]=s0+s2; e0[j]=t0+t2;
          double ur=s0-s2,ui=t0-t2; o2[j]=ur*w2r-ui*w2i; e2[j]=ur*w2i+ui*w2r;
          double jr=-sg*t3,ji=sg*s3;            /* sg * i * (s3 + i t3) */
          double vr=s1+jr,vi=t1+ji; o1[j]=vr*w1r-vi*w1i; e1[j]=vr*w1i+vi*w1r;
          double zr=s1-jr,zi=t1-ji; o3[j]=zr*w3r-zi*w3i; e3[j]=zr*w3i+zi*w3r;
        } } }
    double (*t)[N]=ar; ar=br; br=t; t=ai; ai=bi; bi=t; }
}
static void transp(F a,F b){ for(int ii=0;ii<N;ii+=8) for(int jj=0;jj<N;jj+=8) for(int i=ii;i<ii+8;i++) for(int j=jj;j<jj+8;j++) b[j][i]=a[i][j]; }
/* x (destroyed) -> y */
static void fft2(F xr,F xi,F yr,F yi,double sg){ static F tr,ti,ur,ui; fft0(xr,xi,tr,ti,sg); transp(tr,ur); transp(ti,ui); fft0(ur,ui,tr,ti,sg); transp(tr,yr); transp(ti,yi); }
static double lk[N]; static F k2, ainv, filt;
static F qr,qi,hr[3],hi[3],pr,pi_;
static double cfl=0;
static void tendency(F Hr,F Hi){
  static F zr,zi,wr,wi,u,v,q; const double s=1.0/(N*N);
  for(int i=0;i<N;i++) for(int j=0;j<N;j++){ pr[i][j]=ainv[i][j]*qr[i][j]; pi_[i][j]=ainv[i][j]*qi[i][j]; }
  /* uhat = (l Im p, -l Re p), vhat = (-k Im p, k Re p); pack u + i v */
#ifndef PACKED
  /* five separate complex transforms, as qg.blade writes them */
  static F vr_,vi_;
  for(int i=0;i<N;i++) for(int j=0;j<N;j++){ zr[i][j]=lk[i]*pi_[i][j]; zi[i][j]=-lk[i]*pr[i][j]; } fft2(zr,zi,u,wi,1.0);
  for(int i=0;i<N;i++) for(int j=0;j<N;j++){ zr[i][j]=-lk[j]*pi_[i][j]; zi[i][j]=lk[j]*pr[i][j]; } fft2(zr,zi,v,wi,1.0);
  memcpy(zr,qr,sizeof zr); memcpy(zi,qi,sizeof zi); fft2(zr,zi,q,wi,1.0);
  double m=cfl;
#pragma omp simd reduction(max:m) collapse(2)
  for(int r=0;r<N;r++) for(int k=0;k<N;k++){ double a=fabs(u[r][k]*s),b=fabs(v[r][k]*s); double c=a>b?a:b; m=m>c?m:c; }
  cfl=m;
  for(int r=0;r<N;r++) for(int k=0;k<N;k++){ zr[r][k]=u[r][k]*s*(q[r][k]*s); zi[r][k]=0; } fft2(zr,zi,wr,wi,-1.0);
  for(int r=0;r<N;r++) for(int k=0;k<N;k++){ zr[r][k]=v[r][k]*s*(q[r][k]*s); zi[r][k]=0; } fft2(zr,zi,vr_,vi_,-1.0);
  for(int i=0;i<N;i++) for(int j=0;j<N;j++){ Hr[i][j]=lk[j]*wi[i][j]+lk[i]*vi_[i][j]; Hi[i][j]=-lk[j]*wr[i][j]-lk[i]*vr_[i][j]; }
}
#else
  /* pack u + i v */
  for(int i=0;i<N;i++) for(int j=0;j<N;j++){ double a=lk[i]*pi_[i][j],b=-lk[i]*pr[i][j],c=-lk[j]*pi_[i][j],d=lk[j]*pr[i][j]; zr[i][j]=a-d; zi[i][j]=b+c; }
  fft2(zr,zi,wr,wi,1.0);
  double m=cfl;
#pragma omp simd reduction(max:m) collapse(2)
  for(int r=0;r<N;r++) for(int k=0;k<N;k++){ double a=wr[r][k]*s,b=wi[r][k]*s; u[r][k]=a; v[r][k]=b; a=fabs(a); b=fabs(b); double c=a>b?a:b; m=m>c?m:c; }
  cfl=m;
  memcpy(zr,qr,sizeof zr); memcpy(zi,qi,sizeof zi); fft2(zr,zi,wr,wi,1.0);
  for(int r=0;r<N;r++) for(int k=0;k<N;k++){ double g=wr[r][k]*s; zr[r][k]=u[r][k]*g; zi[r][k]=v[r][k]*g; }
  fft2(zr,zi,wr,wi,-1.0);
  /* unpack two real transforms U = (W(k)+conj W(-k))/2, V = (W(k)-conj W(-k))/(2i) ; H = -(i k U + i l V) */
  for(int i=0;i<N;i++){ int ni=(N-i)%N; double l=lk[i];
#define C(j,nj) { double ar=wr[i][j],ai=wi[i][j],br=wr[ni][nj],bi=-wi[ni][nj]; double Ur=0.5*(ar+br),Ui=0.5*(ai+bi),Vr=0.5*(ai-bi),Vi=-0.5*(ar-br); \
      Hr[i][j]=lk[j]*Ui+l*Vi; Hi[i][j]=-lk[j]*Ur-l*Vr; }
    C(0,0)
#pragma GCC ivdep
    for(int j=1;j<N;j++) C(j,N-j) }
}
#endif
int main(void){
  double t0=now(); init_tw();
  for(int i=0;i<N;i++) lk[i]= i<32 ? i : i-64.0;
  for(int i=0;i<N;i++) for(int j=0;j<N;j++){ double k=lk[i]*lk[i]+lk[j]*lk[j]; k2[i][j]=k; ainv[i][j]= k>0?-1.0/k:0.0; double r=sqrt(k)*0.098174770424681; filt[i][j]= r>2.0?exp(-23.6*(r-2.0)):1.0; }
  static F ar,ai; const double d=0.09817477042468103, dt=0.002;
  for(int i=0;i<N;i++) for(int j=0;j<N;j++){ double y=d*i,x=d*j; ar[i][j]=9.0*(sin(3.0*x+1.0)*cos(4.0*y)+cos(5.0*x-2.0*y)+0.5*sin(6.0*y+x)); ai[i][j]=0; }
  fft2(ar,ai,qr,qi,-1.0);
  for(int n=0;n<STEPS;n++){
    int a=n%3,b=(n+2)%3,c=(n+1)%3; tendency(hr[a],hi[a]);
    double d1= n==0?dt: n==1?1.5*dt:(23.0/12.0)*dt, d2= n==0?0: n==1?-0.5*dt:(-16.0/12.0)*dt, d3= n<2?0:(5.0/12.0)*dt;
    for(int r=0;r<N;r++) for(int k=0;k<N;k++){ qr[r][k]=filt[r][k]*(qr[r][k]+d1*hr[a][r][k]+d2*hr[b][r][k]+d3*hr[c][r][k]); qi[r][k]=filt[r][k]*(qi[r][k]+d1*hi[a][r][k]+d2*hi[b][r][k]+d3*hi[c][r][k]); }
  }
  double e=0,z=0;
#pragma omp simd reduction(+:e,z) collapse(2)
  for(int r=0;r<N;r++) for(int k=0;k<N;k++){ double q2=qr[r][k]*qr[r][k]+qi[r][k]*qi[r][k]; z+=q2; e+=k2[r][k]*ainv[r][k]*ainv[r][k]*q2; }
  memcpy(ar,qr,sizeof ar); memcpy(ai,qi,sizeof ai); static F br_,bi_; fft2(ar,ai,br_,bi_,1.0);
  double t1=now();
  printf("qg completed in %.7fs\nenergy = %.15g\nenstrophy = %.15g\np0 = %.15g\np1 = %.15g\ncfl = %.15g\n",t1-t0,0.5*e/16777216.0,0.5*z/16777216.0,br_[5][12]/4096,br_[33][47]/4096,cfl);
}

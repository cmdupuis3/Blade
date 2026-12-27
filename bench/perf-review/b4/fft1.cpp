#include "ci.h"
#include <complex>
/* radix-4 Stockham on n/2 complex numbers, tables built once: the same algorithm an FFT library uses for this size */
enum{K=301,N=4096,H=N/2}; static double w4[6*H],tr[H+1],ti[H+1];
static void fft(double*xr,double*xi,double*yr,double*yi){ size_t s=1; const double*w=w4; for(size_t m=H;m>=4;m/=4,s*=4){ size_t h=m/4; for(size_t p=0;p<h;p++){ double a=w[p],b=w[p+h],c=w[p+2*h],d=w[p+3*h],e=w[p+4*h],f=w[p+5*h];
  const double*R x0=xr+s*p,*R x1=x0+s*h,*R x2=x1+s*h,*R x3=x2+s*h,*R y0=xi+s*p,*R y1=y0+s*h,*R y2=y1+s*h,*R y3=y2+s*h; double*R g=yr+4*s*p,*R k=yi+4*s*p;
  #pragma omp simd
  for(size_t q=0;q<s;q++){ double a0=x0[q]+x2[q],a1=y0[q]+y2[q],b0=x0[q]-x2[q],b1=y0[q]-y2[q],c0=x1[q]+x3[q],c1=y1[q]+y3[q],d0=x1[q]-x3[q],d1=y1[q]-y3[q],u0=b0+d1,u1=b1-d0,v0=a0-c0,v1=a1-c1,t0=b0-d1,t1=b1+d0;
   g[q]=a0+c0;k[q]=a1+c1;g[q+s]=u0*a-u1*b;k[q+s]=u0*b+u1*a;g[q+2*s]=v0*c-v1*d;k[q+2*s]=v0*d+v1*c;g[q+3*s]=t0*e-t1*f;k[q+3*s]=t0*f+t1*e; } } w+=6*h; std::swap(xr,yr);std::swap(xi,yi); }
 for(size_t q=0;q<s;q++){double a=xr[q],b=xr[q+s],c=xi[q],d=xi[q+s];yr[q]=a+b;yr[q+s]=a-b;yi[q]=c+d;yi[q+s]=c-d;} }
int main(){ double*x=dal(K*N),*e=dal(K); for(int64_t k=0;k<K;k++)for(int64_t i=0;i<N;i++)x[k*N+i]=(double)((i*7919+k*104729+13)%10007)/10007.0;
 start(); { double*w=w4; for(size_t m=H;m>=4;m/=4)for(int j=1;j<=3;j++)for(int c=0;c<2;c++)for(size_t p=0;p<m/4;p++){double a=-2*M_PI*j*p/m;*w++=c?sin(a):cos(a);} for(int k=0;k<=H;k++){tr[k]=cos(-2*M_PI*k/N);ti[k]=sin(-2*M_PI*k/N);} }
 static double zr[H],zi[H],yr[H],yi[H]; double tot=0; std::complex<double>*S=(std::complex<double>*)malloc(N*16); for(int k=0;k<K;k++){ const double*R v=x+(size_t)k*N; for(int j=0;j<H;j++){zr[j]=v[2*j];zi[j]=v[2*j+1];} fft(zr,zi,yr,yi);
  /* 5 radix-4 steps and one radix-2: an even number of swaps, result in z */ double*R o=(double*)S; const double*ar=zr,*ai=zi; o[0]=ar[0]+ai[0];o[1]=0;o[N]=ar[0]-ai[0];o[N+1]=0;
  #pragma omp simd
  for(int j=1;j<H;j++){double er=.5*(ar[j]+ar[H-j]),ei=.5*(ai[j]-ai[H-j]),dr=.5*(ai[j]+ai[H-j]),di=.5*(ar[H-j]-ar[j]);double re=er+dr*tr[j]-di*ti[j],im=ei+dr*ti[j]+di*tr[j];o[2*j]=re;o[2*j+1]=im;o[2*(N-j)]=re;o[2*(N-j)+1]=-im;}
  keep(S); e[k]=S[1].real()+S[2047].imag()+S[4000].real(); tot+=e[k]; } keep(e); stop(); printf("chk = %.17g\n",tot); }

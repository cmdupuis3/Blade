#include <cstdint>
#include <cmath>
#include <cstdio>
#include <ctime>
#include <cstdlib>
#include "quiet.hpp"
typedef std::complex<double> Z;
static double now(){timespec t;clock_gettime(CLOCK_MONOTONIC,&t);return t.tv_sec+1e-9*t.tv_nsec;}
__attribute__((noinline)) void k0(const Z*__restrict w,const Z*__restrict v,Z*__restrict o,Z c){for(size_t i=0;i<1003;i++)o[i]=w[i]*v[i]+c;}
__attribute__((noinline)) int k1(const Z*__restrict w,const Z*__restrict v,Z*__restrict o,Z c){int n=0;for(size_t b=0;b<1003;b+=512){size_t e=b+512<1003?b+512:1003;int64_t bad=0;
#pragma omp simd reduction(|:bad)
for(size_t i=b;i<e;i++)o[i]=qt::zmul(w[i],v[i],bad)+c; if(bad){n++;for(size_t i=b;i<e;i++)o[i]=w[i]*v[i]+c;}}return n;}
__attribute__((noinline)) int k3(const Z*__restrict w,const Z*__restrict v,Z*__restrict o,Z c){int n=0;for(size_t b=0;b<1003;b+=512){size_t e=b+512<1003?b+512:1003;double bad=0;
#pragma omp simd reduction(+:bad)
for(size_t i=b;i<e;i++){double a=w[i].real(),p=w[i].imag(),x=v[i].real(),y=v[i].imag();double r=a*x-p*y,m=a*y+p*x;bad+=(r-r)+(m-m);o[i]=Z(r,m)+c;} if(!(bad==0)){n++;for(size_t i=b;i<e;i++)o[i]=w[i]*v[i]+c;}}return n;}
__attribute__((noinline)) void k2(const Z*__restrict w,const Z*__restrict v,Z*__restrict o,Z c){for(size_t i=0;i<1003;i++){double a=w[i].real(),b=w[i].imag(),x=v[i].real(),y=v[i].imag();o[i]=Z(a*x-b*y,a*y+b*x)+c;}}
__attribute__((noinline)) Z* al(size_t n){return new Z[n];}
int main(){static Z w[1003],v[1003],o[1003];for(int i=0;i<1003;i++){w[i]=Z(drand48(),drand48());v[i]=Z(drand48(),drand48());}
 int R=20000;double t=now();for(int r=0;r<R;r++)k0(w,v,o,Z(r*1e-9,.5));double a=now()-t;t=now();int n=0;for(int r=0;r<R;r++)n+=k1(w,v,o,Z(r*1e-9,.5));double b=now()-t;t=now();for(int r=0;r<R;r++)k2(w,v,o,Z(r*1e-9,.5));double c=now()-t;
 t=now();for(int r=0;r<R;r++){Z*p=al(1003);asm volatile(""::"r"(p):"memory");delete[]p;}double d=now()-t; t=now();for(int r=0;r<R;r++)n+=k3(w,v,o,Z(r*1e-9,.5));double e=now()-t;
 printf("naive-check %.3f quiet %.3f (%d replays) limited %.3f alloc %.3f sum-flag %.3f\n",a*1e9/R/1003,b*1e9/R/1003,n,c*1e9/R/1003,d*1e9/R/1003,e*1e9/R/1003);}

// NT store then a reader: is the loss of the cached copy repaid?
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <chrono>
#include <vector>
#include <algorithm>
#include <immintrin.h>
using clk=std::chrono::steady_clock;
__attribute__((noinline)) void ax(double*__restrict o,const double*__restrict x,const double*__restrict y,size_t n){for(size_t i=0;i<n;i++)o[i]=1.5*x[i]+y[i];}
__attribute__((noinline)) void axn(double*__restrict o,const double*__restrict x,const double*__restrict y,size_t n){size_t i=0;__m512d a=_mm512_set1_pd(1.5);for(;i+8<=n;i+=8)_mm512_stream_pd(o+i,_mm512_fmadd_pd(a,_mm512_loadu_pd(x+i),_mm512_loadu_pd(y+i)));for(;i<n;i++)o[i]=1.5*x[i]+y[i];_mm_sfence();}
__attribute__((noinline)) double sum(const double*o,size_t n){__m512d s=_mm512_setzero_pd(),t=s,u=s,v=s;size_t i=0;for(;i+32<=n;i+=32){s=_mm512_add_pd(s,_mm512_loadu_pd(o+i));t=_mm512_add_pd(t,_mm512_loadu_pd(o+i+8));u=_mm512_add_pd(u,_mm512_loadu_pd(o+i+16));v=_mm512_add_pd(v,_mm512_loadu_pd(o+i+24));}return _mm512_reduce_add_pd(_mm512_add_pd(_mm512_add_pd(s,t),_mm512_add_pd(u,v)));}
int main(){for(size_t n:{30011ul,100003ul,300007ul,700001ul,2000003ul,6000011ul}){size_t b=(n*8+127)&~63ul;double*x=(double*)aligned_alloc(64,b),*y=(double*)aligned_alloc(64,b),*o=(double*)aligned_alloc(64,b);for(size_t i=0;i<n;i++)x[i]=y[i]=o[i]=i;
 int in=std::max<size_t>(1,2000000/n);std::vector<double>a,B,ar,br;volatile double z=0;
 for(int r=0;r<15;r++){double T[4]={0,0,0,0};for(int q=0;q<in;q++){auto t0=clk::now();ax(o,x,y,n);auto t1=clk::now();z=z+sum(o,n);auto t2=clk::now();axn(o,x,y,n);auto t3=clk::now();z=z+sum(o,n);auto t4=clk::now();auto d=[](auto a,auto b){return std::chrono::duration<double,std::milli>(b-a).count();};T[0]+=d(t0,t1);T[1]+=d(t1,t2);T[2]+=d(t2,t3);T[3]+=d(t3,t4);}
  a.push_back(T[0]/in);ar.push_back(T[1]/in);B.push_back(T[2]/in);br.push_back(T[3]/in);}
 for(auto*v:{&a,&ar,&B,&br})std::sort(v->begin(),v->end());
 printf("n=%8zu  store %7.3f read %7.3f sum %7.3f | NT store %7.3f read %7.3f sum %7.3f ms\n",n,a[7],ar[7],a[7]+ar[7],B[7],br[7],B[7]+br[7]);}}

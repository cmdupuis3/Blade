// cost of a large write-only result: fresh storage, page size, store kind, freed-and-refaulted
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <chrono>
#include <vector>
#include <algorithm>
#include <sys/mman.h>
#include <sys/resource.h>
#include <immintrin.h>
using clk=std::chrono::steady_clock;
static long flt(){rusage r;getrusage(RUSAGE_SELF,&r);return r.ru_minflt;}
__attribute__((noinline)) void axpy(double*__restrict o,const double*__restrict x,const double*__restrict y,size_t n){for(size_t i=0;i<n;i++)o[i]=1.5*x[i]+y[i];}
__attribute__((noinline)) void axpy_nt(double*__restrict o,const double*__restrict x,const double*__restrict y,size_t n){
  size_t i=0;for(;i<n&&((size_t)(o+i)&63);i++)o[i]=1.5*x[i]+y[i];
  __m512d a=_mm512_set1_pd(1.5);for(;i+8<=n;i+=8)_mm512_stream_pd(o+i,_mm512_fmadd_pd(a,_mm512_loadu_pd(x+i),_mm512_loadu_pd(y+i)));
  for(;i<n;i++)o[i]=1.5*x[i]+y[i];_mm_sfence();}
__attribute__((noinline)) void axpy_z(double*__restrict o,const double*__restrict x,const double*__restrict y,size_t n){
  size_t i=0;__m512d a=_mm512_set1_pd(1.5);for(;i+8<=n;i+=8)_mm512_storeu_pd(o+i,_mm512_fmadd_pd(a,_mm512_loadu_pd(x+i),_mm512_loadu_pd(y+i)));
  for(;i<n;i++)o[i]=1.5*x[i]+y[i];}
int main(int c,char**v){size_t n=atol(v[1]);int R=c>2?atoi(v[2]):15;size_t b=n*8;
 double*x=(double*)aligned_alloc(2<<20,(b+(2<<20)-1)&~size_t((2<<20)-1)),*y=(double*)aligned_alloc(2<<20,(b+(2<<20)-1)&~size_t((2<<20)-1));
 for(size_t i=0;i<n;i++){x[i]=i;y[i]=2.0*i;}
 const char*names[]={"new+huge(madvise)","malloc fresh","malloc align64 fresh","warm reused","warm reused NT","fresh NT","huge fresh NT","warm zmm","munmap only","madv populate"};
 std::vector<double> t[10];long f[10]={0};
 double*w=(double*)aligned_alloc(64,(b+63)&~63ul);memset(w,0,b);
 for(int r=0;r<R;r++)for(int k=0;k<10;k++){ if(k==8)continue;
   size_t mb=(b+4096+(2<<20)*2)&~size_t((2<<20)-1);
   long f0=flt();auto t0=clk::now();double*o;void*m=0;
   if(k==0||k==6){m=mmap(0,mb,3,MAP_PRIVATE|MAP_ANONYMOUS,-1,0);madvise(m,mb,MADV_HUGEPAGE);o=(double*)((char*)m+64);}
   else if(k==1||k==2||k==5){m=mmap(0,mb,3,MAP_PRIVATE|MAP_ANONYMOUS,-1,0);o=(double*)((char*)m+(k==1?16:64));}
   else if(k==9){m=mmap(0,mb,3,MAP_PRIVATE|MAP_ANONYMOUS,-1,0);madvise(m,mb,MADV_HUGEPAGE);madvise(m,b+64,23);o=(double*)((char*)m+64);}
   else o=w;
   if(k==4||k==5||k==6)axpy_nt(o,x,y,n);else if(k==7)axpy_z(o,x,y,n);else axpy(o,x,y,n);
   auto t1=clk::now(); if(o[n/2]!=3.5*(n/2))abort(); f[k]+=flt()-f0;
   auto t2=clk::now(); if(m)munmap(m,mb);auto t3=clk::now();
   t[k].push_back(std::chrono::duration<double,std::milli>(t1-t0).count()); if(k==1)t[8].push_back(std::chrono::duration<double,std::milli>(t3-t2).count());}
 printf("n=%zu %.1f MB\n",n,b/1e6);
 for(int k=0;k<10;k++){std::sort(t[k].begin(),t[k].end());printf("  %-24s %8.3f ms  (min %8.3f)  faults %ld\n",names[k],t[k][t[k].size()/2],t[k][0],f[k]/R);}
}

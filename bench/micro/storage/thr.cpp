#include <cstdio>
#include <cstdlib>
#include <chrono>
#include <vector>
#include <algorithm>
#include <sys/mman.h>
#include <malloc.h>
#include <cstdint>
using clk=std::chrono::steady_clock;
__attribute__((noinline)) void ax(double*__restrict o,const double*__restrict x,size_t n){for(size_t i=0;i<n;i++)o[i]=1.5*x[i]+2.0;}
__attribute__((noinline)) double* plain(size_t n){return new double[n];}
__attribute__((noinline)) double* al(size_t b){return (double*)aligned_alloc(64,(b+63)&~63ul);}
static void adv(void*p,size_t b){uintptr_t lo=((uintptr_t)p+4095)&~4095ul,hi=((uintptr_t)p+b)&~4095ul;madvise((void*)lo,hi-lo,MADV_HUGEPAGE);}
int main(int c,char**){
 // A: small and middle arrays: allocate, one map from an array, one map onto itself elsewhere, free
 for(size_t n:{64ul,130ul,200ul,258ul,400ul,515ul,1003ul,2001ul,5003ul}){double*x[2]={plain(n),al(n*8)};for(auto p:x)for(size_t i=0;i<n;i++)p[i]=i;
  double t[2]={1e9,1e9};for(int r=0;r<15;r++)for(int k=0;k<2;k++){auto t0=clk::now();for(int q=0;q<20000;q++){double*a=k?al(n*8):plain(n);ax(a,x[k],n);double*b=k?al(n*8):plain(n);ax(b,a,n);free(a);asm volatile(""::"g"(b):"memory");free(b);}t[k]=std::min(t[k],std::chrono::duration<double,std::nano>(clk::now()-t0).count()/20000);}
  printf("cells %5zu (%6zu B)  new[] %8.1f ns   aligned64 %8.1f ns  x%.3f\n",n,n*8,t[0],t[1],t[1]/t[0]);}
 // B: huge pages by size, through malloc (fresh each time: mmap threshold pinned low as for a first allocation)
 mallopt(M_MMAP_THRESHOLD,128<<10);
 for(double mb:{1.0,1.5,2.0,2.5,3.0,4.1,5.0,6.3,8.2,12.1,24.0}){size_t n=(size_t)(mb*1048576/8)+3;std::vector<double>x(n,1.0);std::vector<double>t[3];
  for(int r=0;r<21;r++)for(int k=0;k<3;k++){auto t0=clk::now();double*a=k?al(n*8):plain(n);if(k==2)adv(a,n*8);ax(a,x.data(),n);auto t1=clk::now();free(a);auto t2=clk::now();(void)t2;t[k].push_back(std::chrono::duration<double,std::micro>(t2-t0).count());}
  for(auto&v:t)std::sort(v.begin(),v.end());printf("%5.1f MiB  new[] %8.1f us  aligned %8.1f  aligned+huge %8.1f  x%.3f\n",mb,t[0][10],t[1][10],t[2][10],t[2][10]/t[0][10]);}
}

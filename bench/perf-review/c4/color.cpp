// store/load placement: alignment to 64 and the offset modulo 4096 between the arrays
#include <cstdio>
#include <cstdlib>
#include <chrono>
#include <vector>
#include <algorithm>
#include <sys/mman.h>
using clk=std::chrono::steady_clock;
__attribute__((noinline)) void ax(double*__restrict o,const double*__restrict x,const double*__restrict y,size_t n){for(size_t i=0;i<n;i++)o[i]=1.5*x[i]+y[i];}
int main(){int off[][3]={{16,16,16},{0,0,0},{0,64,128},{0,1024,2048},{64,64+1088,64+2176},{0,0,2048},{0,2048,64},{16,16+1088,16+2176}};
 for(size_t n:{1003ul,3001ul,20011ul,100003ul,700001ul,2000003ul}){printf("n=%zu\n",n);
 for(int huge=0;huge<2;huge++){size_t mb=((n*8+8192)+(2<<20)*2)&~size_t((2<<20)-1);char*m[3];for(auto&p:m){p=(char*)mmap(0,mb,3,MAP_PRIVATE|MAP_ANONYMOUS,-1,0);if(huge)madvise(p,mb,MADV_HUGEPAGE);for(size_t i=0;i<mb/8;i++)((double*)p)[i]=1;}
 int in=std::max<size_t>(1,3000000/n);std::vector<double>t[8];
 for(int r=0;r<11;r++)for(int k=0;k<8;k++){auto*o=(double*)(m[0]+off[k][0]);auto*x=(double*)(m[1]+off[k][1]);auto*y=(double*)(m[2]+off[k][2]);ax(o,x,y,n);auto t0=clk::now();for(int q=0;q<in;q++)ax(o,x,y,n);t[k].push_back(std::chrono::duration<double,std::nano>(clk::now()-t0).count()/in/n);}
 for(int k=0;k<8;k++){std::sort(t[k].begin(),t[k].end());printf("  %s o+%-5d x+%-5d y+%-5d %7.4f ns/cell\n",huge?"huge":"norm",off[k][0],off[k][1],off[k][2],t[k][5]);}
 for(auto&p:m)munmap(p,mb);}}}

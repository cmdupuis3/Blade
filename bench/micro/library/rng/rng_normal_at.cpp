#include "rngc.h"
int main(){ size_t n=5000011; start(); double*u=dal(n); double a[16],b[16]; for(size_t i=0;i<n;i+=16){ blk(i,16,3,42,a,b); size_t m=std::min<size_t>(16,n-i); for(size_t l=0;l<m;l++)u[i+l]=sqrt(-2.0*log(a[l]<1/9007199254740992.0?1/9007199254740992.0:a[l]))*cos(6.283185307179586476925286766559*b[l]); } stop(); printf("chk = %.17g\n",u[0]+u[1]+u[1000000]); }

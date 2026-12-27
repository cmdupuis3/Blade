#include "la.h"
// LIBS: -I$INC -L/usr/lib/x86_64-linux-gnu -Wl,-rpath,/usr/lib/x86_64-linux-gnu -Wl,--allow-shlib-undefined -llapacke -lopenblas
int main(){ const int n=1003; double*A=dal((size_t)n*n); for(int64_t i=0;i<n;i++)for(int64_t j=0;j<n;j++)A[i*n+j]=(double)((i*7919+j*104729+(i*j)%53*1009+13)%10007)/10007.0/1003.0+(i==j?1.0:0.0); std::vector<int> p(n); start(); double*B=dal((size_t)n*n); memcpy(B,A,(size_t)n*n*8); luc(B,n,p.data()); double d=1; for(int i=0;i<n;i++)d*=(p[i]!=i?-1:1)*B[(size_t)i*n+i]; stop(); printf("chk = %.17g\n",d); }

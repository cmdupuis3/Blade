#include "la.h"
// LIBS: -I$INC -L/usr/lib/x86_64-linux-gnu -Wl,-rpath,/usr/lib/x86_64-linux-gnu -Wl,--allow-shlib-undefined -llapacke -lopenblas
int main(){ openblas_set_num_threads(1); const int64_t n=1003; double*A=dal(n*n); for(int64_t i=0;i<n;i++)for(int64_t j=0;j<n;j++)A[i*n+j]=1.0/(1.0+(double)llabs(i-j))+(i==j?10.0:0.0); start(); double*B=dal(n*n); memcpy(B,A,n*n*8); LAPACKE_dpotrf(LAPACK_COL_MAJOR,'U',n,B,n); for(int64_t i=0;i<n;i++)for(int64_t j=i+1;j<n;j++)B[i*n+j]=0; stop(); printf("chk = %.17g\n",B[0]+B[17*n+5]*2+B[500*n+499]*3); }

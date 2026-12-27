#include "la.h"
// LIBS: -I$INC -L/usr/lib/x86_64-linux-gnu -Wl,-rpath,/usr/lib/x86_64-linux-gnu -Wl,--allow-shlib-undefined -llapacke -lopenblas
int main(){ openblas_set_num_threads(1); const int n=503; double*A=mkA(n); std::vector<int> p(n); start(); double*B=dal((size_t)n*n); memcpy(B,A,(size_t)n*n*8); LAPACKE_dgetrf(LAPACK_COL_MAJOR,n,n,B,n,p.data()); LAPACKE_dgetri(LAPACK_COL_MAJOR,n,B,n,p.data()); stop(); printf("chk = %.17g\n",B[0]+B[17*n+5]*2+B[500*n+499]*3); }

#include "la.h"
// LIBS: -I$INC -L/usr/lib/x86_64-linux-gnu -Wl,-rpath,/usr/lib/x86_64-linux-gnu -Wl,--allow-shlib-undefined -llapacke -lopenblas
int main(){ const int n=1003; double*A=mkA(n),*b=mkb(n); std::vector<int> p(n); start(); double*B=dal((size_t)n*n); memcpy(B,A,(size_t)n*n*8); luc(B,n,p.data()); lusol(B,n,p.data(),b); stop(); printf("chk = %.17g\n",b[0]+b[17]*2+b[500]*3); }

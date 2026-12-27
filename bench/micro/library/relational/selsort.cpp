#include "ci.h"
#include "radix.h"
enum:int64_t{N=3000017};
int main(){ double*x=dal(N); for(int64_t i=0;i<N;i++)x[i]=(double)((i*7919+13)%3000017)/3000017.0;
 start(); double*R h=dal(N); size_t p=0; for(int64_t i=0;i<N;i++){h[p]=x[i]; p+=x[i]>0.5;}
 radix_f64_desc(h,p); stop(); printf("a0 = %.17g\na1 = %.17g\na2 = %.17g\ncnt = %zu\n",h[0],h[100001],h[1400000],p); }

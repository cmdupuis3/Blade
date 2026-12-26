#include "ci.h"
#include "radix.h"
enum:int64_t{N=3000017};
int main(){ double*x=dal(N); for(int64_t i=0;i<N;i++)x[i]=(double)((i*791919+13)%3000017)/3000017.0;
 start(); double*R h=dal(N); memcpy(h,x,N*8); radix_f64_asc(h,N); stop(); printf("a0 = %.17g\na1 = %.17g\na2 = %.17g\n",h[0],h[100001],h[1400000]);
 memcpy(h,x,N*8); double t=now(); std::sort(h,h+N); printf("stdsort %.4f\n",now()-t); }

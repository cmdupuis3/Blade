#include "ci.h"
enum:int64_t{N=1000003};
int main(){ volatile double va=0.75,vb=0.125; double a=va,x0=vb; start(); double*s=dal(N); double L=s[0]=x0; for(int64_t n=1;n<N;n++){ double p=s[n-1]; s[n]=p+0.000001*a*p*(1.0-p)-0.0000001; L+=s[n]; }
 double ad=0,b=1; for(int64_t n=N-1;n>0;n--){ double p=s[n-1]; ad+=b*0.000001*p*(1.0-p); b=1.0+b*(1.0+0.000001*a*(1.0-2*p)); }
 keep(s); stop(); printf("chk = %.17g\n",L+ad+b); }

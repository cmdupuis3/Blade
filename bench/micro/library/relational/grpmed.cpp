#include "ci.h"
enum:int64_t{N=2000003,G=50021};
int main(){ int64_t*k=(int64_t*)malloc(N*8); double*v=dal(N); for(int64_t i=0;i<N;i++)k[i]=(i*791919+13)%50021,v[i]=gv(i,7919,13,10007);
 start(); std::vector<int32_t> o(G+2,0); for(int64_t i=0;i<N;i++)o[k[i]+2]++; for(int g=0;g<=G;g++)o[g+1]+=o[g]; double*R w=dal(N); for(int64_t i=0;i<N;i++)w[o[k[i]+1]++]=v[i];
 double c=0; for(int g=0;g<G;g++){ double*b=w+o[g]; int n=o[g+1]-o[g]; std::sort(b,b+n); c+=b[n/2]; }
 stop(); printf("chk = %.17g\n",c); }

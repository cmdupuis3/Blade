#include "ci.h"
#include <random>
static uint64_t mix(uint64_t z){z+=0x9E3779B97F4A7C15ULL;z=(z^(z>>30))*0xBF58476D1CE4E5B9ULL;z=(z^(z>>27))*0x94D049BB133111EBULL;return z^(z>>31);}
int main(){ size_t n=5000011; start(); double*u=dal(n); std::mt19937_64 g(mix(42)); for(size_t i=0;i<n;i++){double a=(double)(int64_t)(g()>>11)*(1.0/9007199254740992.0),b=(double)(int64_t)(g()>>11)*(1.0/9007199254740992.0); if(a<1/9007199254740992.0)a=1/9007199254740992.0; u[i]=sqrt(-2.0*log(a))*cos(6.283185307179586476925286766559*b);} stop(); printf("chk = %.17g\n",u[0]+u[1]+u[1000000]); }

#include "ci.h"
#include <random>
static uint64_t mix(uint64_t z){z+=0x9E3779B97F4A7C15ULL;z=(z^(z>>30))*0xBF58476D1CE4E5B9ULL;z=(z^(z>>27))*0x94D049BB133111EBULL;return z^(z>>31);}
int main(){ size_t n=5000011; start(); double*u=dal(n); std::mt19937_64 g(mix(42)); for(size_t i=0;i<n;i++)u[i]=(double)(int64_t)(g()>>11)*(1.0/9007199254740992.0); stop(); printf("chk = %.17g\n",u[0]+u[1]+u[1000000]);
 {double t=now(); std::mt19937_64 h(5489); std::uniform_real_distribution<double> d; for(size_t i=0;i<n;i++)u[i]=d(h); printf("std::uniform_real_distribution %.4f %g\n",now()-t,u[n/2]);} 
 {double t=now(); std::mt19937_64 h(5489); std::normal_distribution<double> d; for(size_t i=0;i<n;i++)u[i]=d(h); printf("std::normal_distribution %.4f %g\n",now()-t,u[n/2]);} }

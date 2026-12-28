#include "rngc.h"
int main(){ size_t n=5000011; start(); double*u=dal(n); double t[16]; size_t i=0; for(;i+16<=n;i+=16)blk(i,16,3,42,u+i,0); blk(i,16,3,42,t,0); for(size_t k=i;k<n;k++)u[k]=t[k-i]; stop(); printf("chk = %.17g\n",u[0]+u[1]+u[1000000]); }

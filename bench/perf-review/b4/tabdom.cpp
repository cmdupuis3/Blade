#include "ci.h"
int main(){ enum{N=301}; double x[N]; for(int i=0;i<N;i++)x[i]=gv(i,7919,13,10007);
 start(); double tot=0; std::vector<double> r(N*N); 
 for(int k=0;k<200;k++){ size_t p=0; double s=0;
  /* residues: i%3==0: all j; ==1: j%3!=1; ==2: j%3!=2 */
  for(int i=0;i<N;i++) for(int j=0;j<N;j++) if((i*j)%3!=1) r[p++]=x[i]*x[j]+k;
  #pragma omp simd reduction(+:s)
  for(size_t q=0;q<p;q++) s+=r[q];
  tot+=s; }
 stop(); printf("chk = %.17g\n",tot); }

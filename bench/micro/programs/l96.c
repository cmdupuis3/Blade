/* Expert C for l96.blade: ghost cells for the periodic stencil, stack stages, trajectory stored. */
#include "timing.h"
enum { N = 40, T = 60001 };
static const double DT = 0.05;
static inline void tend(const double *restrict x, double f, double *restrict k) { /* x has 2 ghosts left, 1 right */
  for (int i = 0; i < N; i++) k[i] = (x[i+3] - x[i]) * x[i+1] - x[i+2] + f;
}
static inline void ghosts(double *g){ g[0]=g[N]; g[1]=g[N+1]; g[N+2]=g[2]; }
static void step(const double *restrict x, double f, double *restrict y) {
  double g[N+3], k1[N], k2[N], k3[N], k4[N];
  for (int i=0;i<N;i++) g[i+2]=x[i]; ghosts(g); tend(g,f,k1);
  for (int i=0;i<N;i++) g[i+2]=x[i]+0.5*DT*k1[i]; ghosts(g); tend(g,f,k2);
  for (int i=0;i<N;i++) g[i+2]=x[i]+0.5*DT*k2[i]; ghosts(g); tend(g,f,k3);
  for (int i=0;i<N;i++) g[i+2]=x[i]+DT*k3[i]; ghosts(g); tend(g,f,k4);
  for (int i=0;i<N;i++) y[i]=x[i]+(DT/6.0)*(k1[i]+2.0*k2[i]+2.0*k3[i]+k4[i]);
}
static double trap(const double *q){ double s=0;
#pragma omp simd reduction(+:s)
  for(int t=0;t<T;t++) s+=q[t]; return DT*(s-0.5*(q[0]+q[T-1])); }
int main(void){
  double t0=now();
  double (*x)[N]=malloc(sizeof(double[T][N]));
  double *tot=malloc(T*sizeof(double)), *en=malloc(T*sizeof(double));
  for(int i=0;i<N;i++) x[0][i]=8.0+0.01*(double)i;
  for(int t=1;t<T;t++) step(x[t-1],8.0,x[t]);
  for(int t=0;t<T;t++){ double s=0,e=0;
#pragma omp simd reduction(+:s,e)
    for(int i=0;i<N;i++){ s+=x[t][i]; e+=x[t][i]*x[t][i]; }
    tot[t]=s; en[t]=0.5*e; }
  double f=(2.0*trap(en)+en[T-1]-en[0])/trap(tot);
  double a=x[100][0], b=x[200][0];
  double t1=now();
  printf("l96 completed in %.7fs\nf_est = %.15g\nfirst = %.15g\nlast = %.15g\n",t1-t0,f,a,b);
}

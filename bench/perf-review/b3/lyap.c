/* Expert C for lyap.blade: tangent of RK4 by hand, modified as Blade writes it (classical Gram-Schmidt on built rows). */
#include "timing.h"
#include <string.h>
enum { N = 40, T = 3001 };
static const double DT = 0.05;
static inline void gh(double *g){ g[0]=g[N]; g[1]=g[N+1]; g[N+2]=g[2]; }
static inline void tend(const double *restrict x,double f,double *restrict k){ for(int i=0;i<N;i++) k[i]=(x[i+3]-x[i])*x[i+1]-x[i+2]+f; }
static inline void tlin(const double *restrict x,const double *restrict d,double *restrict k){
  for(int i=0;i<N;i++) k[i]=(d[i+3]-d[i])*x[i+1]+(x[i+3]-x[i])*d[i+1]-d[i+2]; }
/* the four stage states of one step (shared by all tangents: they do not depend on v) */
static void stages(const double *restrict x,double f,double s[4][N+3],double *restrict y){
  double k[4][N]; const double c[4]={0,0.5*DT,0.5*DT,DT};
  for(int j=0;j<4;j++){ if(j==0) for(int i=0;i<N;i++) s[0][i+2]=x[i]; else for(int i=0;i<N;i++) s[j][i+2]=x[i]+c[j]*k[j-1][i];
    gh(s[j]); tend(s[j],f,k[j]); }
  if(y) for(int i=0;i<N;i++) y[i]=x[i]+(DT/6.0)*(k[0][i]+2.0*k[1][i]+2.0*k[2][i]+k[3][i]);
}
static void tangent(double s[4][N+3],const double *restrict v,double *restrict y){
  double k[4][N], g[N+3]; const double c[4]={0,0.5*DT,0.5*DT,DT};
  for(int j=0;j<4;j++){ if(j==0) for(int i=0;i<N;i++) g[i+2]=v[i]; else for(int i=0;i<N;i++) g[i+2]=v[i]+c[j]*k[j-1][i];
    gh(g); tlin(s[j],g,k[j]); }
  for(int i=0;i<N;i++) y[i]=v[i]+(DT/6.0)*(k[0][i]+2.0*k[1][i]+2.0*k[2][i]+k[3][i]);
}
static inline double dot(const double *restrict a,const double *restrict b){ double s=0;
#pragma omp simd reduction(+:s)
  for(int i=0;i<N;i++) s+=a[i]*b[i]; return s; }
int main(void){
  double t0=now();
  double (*x)[N]=malloc(sizeof(double[T][N])); double (*fr)[N][N]=calloc(T,sizeof(double[N][N]));
  for(int i=0;i<N;i++) x[0][i]=8.0+0.01*(double)i;
  double s[4][N+3];
  for(int t=1;t<T;t++) stages(x[t-1],8.0,s,x[t]);
  for(int k=0;k<N;k++) fr[0][k][k]=1.0;
  double (*lg)[2500]=malloc(sizeof(double[N][2500]));
  for(int t=1;t<T;t++){
    stages(x[t-1],8.0,s,0);
    double g[N][N], l2[N];
    for(int k=0;k<N;k++){ double v[N], r=sqrt(dot(fr[t-1][k],fr[t-1][k])); for(int i=0;i<N;i++) v[i]=fr[t-1][k][i]/r; tangent(s,v,g[k]); }
    double (*restrict u)[N]=fr[t];
    for(int k=0;k<N;k++){
      double c[N], p[N]; for(int i=0;i<N;i++) p[i]=0;
      for(int j=0;j<k;j++) c[j]= l2[j]>0 ? dot(g[k],u[j])/l2[j] : 0.0;
      int j=0;
      for(;j+4<=k;j+=4) for(int i=0;i<N;i++) p[i]+=c[j]*u[j][i]+c[j+1]*u[j+1][i]+c[j+2]*u[j+2][i]+c[j+3]*u[j+3][i];
      for(;j<k;j++) for(int i=0;i<N;i++) p[i]+=c[j]*u[j][i];
      for(int i=0;i<N;i++) u[k][i]=g[k][i]-p[i];
      l2[k]=dot(u[k],u[k]);
    }
  }
  for(int k=0;k<N;k++) for(int t=501;t<3001;t++) lg[k][t-501]=0.5*log(dot(fr[t][k],fr[t][k]));
  double tot=0, l0=0;
  for(int k=0;k<N;k++){ double m=0;
#pragma omp simd reduction(+:m)
    for(int t=0;t<2500;t++) m+=lg[k][t]; m=m/2500.0/DT; if(k==0) l0=m; tot+=m; }
  double t1=now();
  printf("lyap completed in %.7fs\ntotal = %.15g\nleading = %.15g\n",t1-t0,tot,l0);
}

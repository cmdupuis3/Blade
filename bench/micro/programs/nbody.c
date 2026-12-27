/* Expert C for nbody.blade. The stacked state keeps two time levels, as Blade's ring does.
   The pair sums: the source's fold is a lambda over tuples. Default: that order. -DLICENSED: reordered sums. */
#include "timing.h"
#include <string.h>
enum { N = 150, T = 400 };
int main(void){
  double t0=now(); static double s[2][6][N], a[N][3], m[N]; const double soft=0.01, g=1.0, dt=0.001;
  for(int i=0;i<N;i++){ double t=i; m[i]=(1.0+0.001*t)/150.0; s[0][0][i]=sin(1.3*t); s[0][1][i]=cos(2.1*t); s[0][2][i]=sin(0.7*t+1.0); s[0][3][i]=0.3*cos(1.3*t); s[0][4][i]=0.3*sin(2.1*t); s[0][5][i]=0.0; }
  for(int n=1;n<=T;n++){
    double (*restrict p)[N]=s[(n-1)&1], (*restrict q)[N]=s[n&1]; const double *x=p[0],*y=p[1],*z=p[2];
    for(int i=0;i<N;i++){ double xi=x[i],yi=y[i],zi=z[i],sx=0,sy=0,sz=0;
#ifdef LICENSED
#pragma omp simd reduction(+:sx,sy,sz)
#endif
      for(int j=0;j<N;j++){ double dx=x[j]-xi,dy=y[j]-yi,dz=z[j]-zi; double r2=dx*dx+dy*dy+dz*dz+soft; double w=m[j]/(r2*sqrt(r2)); sx+=w*dx; sy+=w*dy; sz+=w*dz; }
      a[i][0]=g*sx; a[i][1]=g*sy; a[i][2]=g*sz; }
    for(int i=0;i<N;i++) for(int c=0;c<3;c++){ double v=p[3+c][i]+dt*a[i][c]; q[3+c][i]=v; q[c][i]=p[c][i]+dt*v; }
  }
  double (*l)[N]=s[T&1], e=0, zs=0; for(int i=0;i<N;i++){ e+=m[i]*(l[3][i]*l[3][i]+l[4][i]*l[4][i]+l[5][i]*l[5][i]); zs+=l[2][i]; }
  double t1=now();
  printf("nbody completed in %.7fs\ne_end = %.15g\nx_end = %.15g\nz_sum = %.15g\n",t1-t0,0.5*e,l[0][7],zs);
}

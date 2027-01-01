/* Expert C for the fold census. Extents are compile-time constants, as in the Blade source.
   SIMD(...) is the reorder permission Blade's default regime has; the k_r* kernels are ordered and get none. */
#include <math.h>
#include <stdint.h>
#include <stddef.h>
#include <complex.h>
#define PR(x) _Pragma(#x)
#define SIMD(...) PR(omp simd reduction(__VA_ARGS__))
#define V const double *restrict
#define L for (size_t i = 0; i < N; i++)
double k_sum(V x){double s=0; SIMD(+:s) L s+=x[i]; return s;}
double k_prod(V x){double s=1; SIMD(*:s) L s*=x[i]; return s;}
double k_max(V x){double s=x[0]; SIMD(max:s) L s=x[i]>s?x[i]:s; return s;}
double k_maxcomm(V x){return k_max(x);}
double k_maxabs(V x){double s=0; SIMD(max:s) L {double t=fabs(x[i]); s=t>s?t:s;} return s;}
/* argmax: the value first, then its place (the usual fast form: a max pass is vector code, the search stops early). */
#define BL 512
static inline int64_t argext(V x,int sgn){
  double best=sgn*x[0]; size_t bb=0;
  for(size_t b=0;b<N;b+=BL){ size_t e=b+BL<N?b+BL:N; double m=sgn*x[b]; SIMD(max:m) for(size_t i=b;i<e;i++){double t=sgn*x[i]; m=t>m?t:m;} if(m>best){best=m;bb=b;} }
  for(size_t i=bb;i<N;i++) if(sgn*x[i]==best) return (int64_t)i;
  return 0;}
int64_t k_argmax(V x){return argext(x,1);}
int64_t k_argmin(V x){return argext(x,-1);}
double k_mean(V x){return k_sum(x)/N;}
double k_variance(V x){double m=k_sum(x)/N,s=0; SIMD(+:s) L {double d=x[i]-m; s+=d*d;} return s/N;}
double k_norm2(V x){double s=0; SIMD(+:s) L s+=x[i]*x[i]; return sqrt(s);}
double k_norm1(V x){double s=0; SIMD(+:s) L s+=fabs(x[i]); return s;}
double k_poly(V x){double s=0; SIMD(+:s) L s+=x[i]*x[i]*x[i]+2.0*x[i]; return s;}
int64_t k_count(V x){int64_t s=0; SIMD(+:s) L s+=x[i]>0.5; return s;}
double k_masksum(V x){double s=0; SIMD(+:s) L s+=x[i]>0.5?x[i]:0.0; return s;}
/* any / all: blocks with an early exit. */
int64_t k_any(V x){for(size_t b=0;b<N;b+=BL){size_t e=b+BL<N?b+BL:N; int s=0; SIMD(|:s) for(size_t i=b;i<e;i++) s|=x[i]>2.0; if(s) return 1;} return 0;}
int64_t k_all(V x){for(size_t b=0;b<N;b+=BL){size_t e=b+BL<N?b+BL:N; int s=0; SIMD(|:s) for(size_t i=b;i<e;i++) s|=!(x[i]<2.0); if(s) return 0;} return 1;}
void k_two(V x,double*o){double s=0,q=0; SIMD(+:s,q) L {s+=x[i]; q+=x[i]*x[i];} o[0]=s;o[1]=q;}
void k_four(V x,double*o){double a=0,b=0,c=0,d=0; SIMD(+:a,b,c,d) L {double t=x[i],u=t*t; a+=t;b+=u;c+=u*t;d+=u*u;} o[0]=a;o[1]=b;o[2]=c;o[3]=d;}
void k_sibling(V x,double*o){k_two(x,o);}
void k_summary(V x,double*o){double s=0,lo=x[0],hi=x[0];
  _Pragma("omp simd reduction(+:s) reduction(min:lo) reduction(max:hi)") L {s+=x[i]; lo=x[i]<lo?x[i]:lo; hi=x[i]>hi?x[i]:hi;} o[0]=s;o[1]=lo;o[2]=hi;}
void k_cumsum(V x,double*restrict o){double s=0; L {s+=x[i]; o[i]=s;}}
void k_cumrec(V x,double*restrict o){k_cumsum(x,o);}
double k_emalast(V x){double s=0; L s=0.9*s+0.1*x[i]; return s;}
double k_dot(V x,V y){double s=0; SIMD(+:s) L s+=x[i]*y[i]; return s;}
double k_sqdist(V x,V y){double s=0; SIMD(+:s) L {double d=x[i]-y[i]; s+=d*d;} return s;}
double k_maxdiff(V x,V y){double s=0; SIMD(max:s) L {double d=fabs(x[i]-y[i]); s=d>s?d:s;} return s;}
double k_covar(V x,V y){double a=0,b=0,s=0; SIMD(+:a,b) L {a+=x[i];b+=y[i];} a/=N;b/=N; SIMD(+:s) L s+=(x[i]-a)*(y[i]-b); return s/N;}
double k_wmean(V x,V w){double a=0,b=0; SIMD(+:a,b) L {a+=x[i]*w[i];b+=w[i];} return a/b;}
#define F const float *restrict
float k_sumf32(F x){float s=0; SIMD(+:s) L s+=x[i]; return s;}
float k_dotf32(F x){float s=0; SIMD(+:s) L s+=x[i]*x[i]; return s;}
float k_maxf32(F x){float s=x[0]; SIMD(max:s) L s=x[i]>s?x[i]:s; return s;}
double k_sumf32w(F x){double s=0; SIMD(+:s) L s+=x[i]; return s;}
int32_t k_sumi32(const int32_t*restrict x){uint32_t s=0; L s+=x[i]; return (int32_t)s;}
int64_t k_sumi32w(const int32_t*restrict x){int64_t s=0; L s+=x[i]; return s;}
int64_t k_sumi64(const int64_t*restrict x){uint64_t s=0; L s+=x[i]; return (int64_t)s;}
int32_t k_maxi32(const int32_t*restrict x){int32_t s=x[0]; L s=x[i]>s?x[i]:s; return s;}
int64_t k_argmaxi32(const int32_t*restrict x){int32_t best=x[0]; size_t bb=0;
  for(size_t b=0;b<N;b+=BL){size_t e=b+BL<N?b+BL:N; int32_t m=x[b]; for(size_t i=b;i<e;i++) m=x[i]>m?x[i]:m; if(m>best){best=m;bb=b;}}
  for(size_t i=bb;i<N;i++) if(x[i]==best) return (int64_t)i; return 0;}
void k_sumc128(V x,double*o){double a=0,b=0; SIMD(+:a,b) L {a+=x[2*i];b+=x[2*i+1];} o[0]=a;o[1]=b;}
void k_norm2c128(V x,double*o){double a=0; SIMD(+:a) for(size_t i=0;i<2*N;i++) a+=x[i]*x[i]; o[0]=a;o[1]=0;}
double k_rsum(V x){double s=0; L s+=x[i]; return s;}
double k_rdot(V x,V y){double s=0; L s+=x[i]*y[i]; return s;}
double k_rvariance(V x){double m=k_rsum(x)/N,s=0; L s+=(x[i]-m)*(x[i]-m); return s/N;}
/* ordered row sums: eight rows at once, one chain a row. */
void k_rrowsum(V a,double*restrict o){size_t i=0; for(;i+8<=R;i+=8){double s[8]={0}; for(size_t j=0;j<C;j++) for(int k=0;k<8;k++) s[k]+=a[(i+k)*C+j]; for(int k=0;k<8;k++) o[i+k]=s[k];}
  for(;i<R;i++){double s=0; for(size_t j=0;j<C;j++) s+=a[i*C+j]; o[i]=s;}}
#define RI for(size_t i=0;i<R;i++)
#define CJ for(size_t j=0;j<C;j++)
void k_rowsum(V a,double*restrict o){RI {const double*r=a+i*C; double s=0; SIMD(+:s) CJ s+=r[j]; o[i]=s;}}
void k_rowmean(V a,double*restrict o){k_rowsum(a,o); RI o[i]/=C;}
void k_rowvar(V a,double*restrict o){RI {const double*r=a+i*C; double s=0,q=0; SIMD(+:s) CJ s+=r[j]; s/=C; SIMD(+:q) CJ q+=(r[j]-s)*(r[j]-s); o[i]=q/C;}}
void k_rowmax(V a,double*restrict o){RI {const double*r=a+i*C; double s=r[0]; SIMD(max:s) CJ s=r[j]>s?r[j]:s; o[i]=s;}}
void k_rownorm(V a,double*restrict o){RI {const double*r=a+i*C; double s=0; SIMD(+:s) CJ s+=r[j]*r[j]; o[i]=sqrt(s);}}
void k_rowargmax(V a,int64_t*restrict o){RI {const double*r=a+i*C; double s=r[0]; SIMD(max:s) CJ s=r[j]>s?r[j]:s; size_t j=0; while(r[j]!=s) j++; o[i]=(int64_t)j;}}
void k_matvec(V a,V u,double*restrict o){RI {const double*r=a+i*C; double s=0; SIMD(+:s) CJ s+=r[j]*u[j]; o[i]=s;}}
/* column sums: rows added into the result, four rows a pass. */
void k_colsum(V a,double*restrict o){CJ o[j]=0; size_t i=0; for(;i+4<=R;i+=4){const double*restrict p=a+i*C; CJ o[j]+=(p[j]+p[C+j])+(p[2*C+j]+p[3*C+j]);} for(;i<R;i++) CJ o[j]+=a[i*C+j];}
void k_colsum2(V a,double*restrict o){k_colsum(a,o);}
#define M (R*C)
double k_allsum(V a){double s=0; SIMD(+:s) for(size_t i=0;i<M;i++) s+=a[i]; return s;}
double k_allsum2(V a){return k_allsum(a);}
double k_allmax(V a){double s=a[0]; SIMD(max:s) for(size_t i=0;i<M;i++) s=a[i]>s?a[i]:s; return s;}
double k_frob(V a){double s=0; SIMD(+:s) for(size_t i=0;i<M;i++) s+=a[i]*a[i]; return s;}
double k_frobop(V a){return k_frob(a);}
double k_frobdiff(V a,V b){double s=0; SIMD(+:s) for(size_t i=0;i<M;i++) s+=(a[i]-b[i])*(a[i]-b[i]); return s;}
double k_quad(V a,V r,V u){double t=0; RI {const double*p=a+i*C; double s=0; SIMD(+:s) CJ s+=p[j]*u[j]; t+=r[i]*s;} return t;}
double k_outerall(V r,V u){double s=0; RI {double q=0; SIMD(+:q) CJ q+=(r[i]-u[j])*(r[i]-u[j]); s+=q;} return s;}
void k_outerrow(V r,V u,double*restrict o){RI {double q=0; SIMD(+:q) CJ q+=(r[i]-u[j])*(r[i]-u[j]); o[i]=q;}}

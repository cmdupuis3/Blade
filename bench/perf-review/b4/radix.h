#pragma once
/* LSD radix, 11-bit digits, skipping digits that are constant; keys are bits of the double made order-preserving */
static inline uint64_t fk(double d){uint64_t u;memcpy(&u,&d,8);uint64_t m=-(int64_t)(u>>63)|0x8000000000000000ull;return u^m;}
static inline double kf(uint64_t u){uint64_t m=((u>>63)-1)|0x8000000000000000ull;u^=m;double d;memcpy(&d,&u,8);return d;}
static void lsd(uint64_t*a,uint64_t*b,size_t n,uint64_t*&out){ enum{D=11,P=6}; static size_t h[P][1<<D]; memset(h,0,sizeof h);
 for(size_t i=0;i<n;i++){uint64_t k=a[i]; for(int p=0;p<P;p++)h[p][(k>>(p*D))&((1<<D)-1)]++;}
 for(int p=0;p<P;p++){ size_t*q=h[p]; bool one=false; for(int j=0;j<(1<<D);j++) if(q[j]==n)one=true; if(one)continue;
  size_t s=0; for(int j=0;j<(1<<D);j++){size_t c=q[j];q[j]=s;s+=c;}
  for(size_t i=0;i<n;i++){uint64_t k=a[i]; b[q[(k>>(p*D))&((1<<D)-1)]++]=k;} std::swap(a,b);} out=a; }
static void radix_f64_asc(double*x,size_t n){ uint64_t*a=(uint64_t*)malloc(n*8),*b=(uint64_t*)malloc(n*8),*o; for(size_t i=0;i<n;i++)a[i]=fk(x[i]); lsd(a,b,n,o); for(size_t i=0;i<n;i++)x[i]=kf(o[i]); free(a);free(b);}
static void radix_f64_desc(double*x,size_t n){ uint64_t*a=(uint64_t*)malloc(n*8),*b=(uint64_t*)malloc(n*8),*o; for(size_t i=0;i<n;i++)a[i]=~fk(x[i]); lsd(a,b,n,o); for(size_t i=0;i<n;i++)x[i]=kf(~o[i]); free(a);free(b);}

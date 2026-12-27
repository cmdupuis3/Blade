#include "ci.h"
enum:int64_t{N=3000017};
struct Map{ std::vector<int64_t> t; std::vector<int32_t> f; size_t mask; int cnt; Map(){mask=(1<<12)-1;t.resize(mask+1);f.assign(mask+1,-1);cnt=0;}
 static size_t H(int64_t k){return ((uint64_t)k*0x9E3779B97F4A7C15ull)>>32;}
 int id(int64_t k){ size_t p=H(k)&mask; while(f[p]>=0){ if(t[p]==k)return f[p]; p=(p+1)&mask;} t[p]=k;f[p]=cnt++; int r=f[p]; if((size_t)cnt*2>mask)grow(); return r;}
 void grow(){ std::vector<int64_t> o; std::vector<int32_t> g; o.swap(t); g.swap(f); size_t m=mask; mask=mask*2+1; t.resize(mask+1); f.assign(mask+1,-1); for(size_t i=0;i<=m;i++) if(g[i]>=0){ size_t p=H(o[i])&mask; while(f[p]>=0)p=(p+1)&mask; t[p]=o[i]; f[p]=g[i]; } } };
int main(){ int64_t*k=(int64_t*)malloc(N*8); double*v=dal(N); for(int64_t i=0;i<N;i++)k[i]=(i*791919+13)%100003*7,v[i]=gv(i,7919,13,10007);
 start(); Map m; int32_t*g=(int32_t*)malloc(N*4); for(int64_t i=0;i<N;i++)g[i]=m.id(k[i]); int G=m.cnt;
 struct A{double s,q,n,m;}; std::vector<A> a(G,A{0,0,0,0}); for(int64_t i=0;i<N;i++){A&z=a[g[i]]; z.s+=v[i]; z.n+=1;} for(auto&z:a)z.m=z.s/z.n;
 for(int64_t i=0;i<N;i++){A&z=a[g[i]]; double d=v[i]-z.m; z.q+=d*d;} double c=0; for(auto&z:a)c+=z.q/z.n;
 stop(); printf("chk = %.17g\nng = %d\n",c,G); }

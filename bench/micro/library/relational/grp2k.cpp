#include "ci.h"
enum:int64_t{N=3000017};
struct Map{ std::vector<int64_t> t; std::vector<int32_t> f; size_t mask; int cnt; Map(){mask=(1<<12)-1;t.resize(mask+1);f.assign(mask+1,-1);cnt=0;}
 static size_t H(int64_t k){return ((uint64_t)k*0x9E3779B97F4A7C15ull)>>32;}
 int id(int64_t k){ size_t p=H(k)&mask; while(f[p]>=0){ if(t[p]==k)return f[p]; p=(p+1)&mask;} t[p]=k;f[p]=cnt++; int r=f[p]; if((size_t)cnt*2>mask)grow(); return r;}
 void grow(){ std::vector<int64_t> o; std::vector<int32_t> g; o.swap(t); g.swap(f); size_t m=mask; mask=mask*2+1; t.resize(mask+1); f.assign(mask+1,-1); for(size_t i=0;i<=m;i++) if(g[i]>=0){ size_t p=H(o[i])&mask; while(f[p]>=0)p=(p+1)&mask; t[p]=o[i]; f[p]=g[i]; } } };
int main(){ int64_t*k=(int64_t*)malloc(N*8),*k2=(int64_t*)malloc(N*8); double*v=dal(N); for(int64_t i=0;i<N;i++)k[i]=(i*791919+13)%101,k2[i]=(i*7919+13)%997,v[i]=gv(i,7919,13,10007);
 start(); /* expert: measured ranges, combined key, then the hash for first-occurrence order */
 Map m; std::vector<double> s; for(int64_t i=0;i<N;i++){ int g=m.id(k[i]<<32|k2[i]); if((size_t)g==s.size())s.push_back(0); s[g]+=v[i]; }
 stop(); printf("chk = %.17g\n",s[0]+s[50001]*3.0); }

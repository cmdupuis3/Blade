#include "ci.h"
enum:int64_t{N=3000017};
/* open addressing set, power-of-two, grows; multiplicative hash */
struct Set{ std::vector<int64_t> t; std::vector<uint8_t> f; size_t mask,cnt; Set(){mask=(1<<12)-1;t.resize(mask+1);f.assign(mask+1,0);cnt=0;}
 static size_t H(int64_t k){return ((uint64_t)k*0x9E3779B97F4A7C15ull)>>32;}
 bool ins(int64_t k){ size_t p=H(k)&mask; while(f[p]){ if(t[p]==k)return false; p=(p+1)&mask;} t[p]=k;f[p]=1; if(++cnt*2>mask)grow(); return true;}
 bool has(int64_t k)const{ size_t p=H(k)&mask; while(f[p]){ if(t[p]==k)return true; p=(p+1)&mask;} return false;}
 void grow(){ std::vector<int64_t> o; std::vector<uint8_t> g; o.swap(t); g.swap(f); size_t m=mask; mask=mask*2+1; t.resize(mask+1); f.assign(mask+1,0); for(size_t i=0;i<=m;i++) if(g[i]){ size_t p=H(o[i])&mask; while(f[p])p=(p+1)&mask; t[p]=o[i]; f[p]=1; } } };
int main(){ int64_t*k=(int64_t*)malloc(N*8),*k2=(int64_t*)malloc(N*8); for(int64_t i=0;i<N;i++)k[i]=(i*791919+13)%100003,k2[i]=(i*7919+13)%90001+50000;
 start(); std::vector<int64_t> u,v,w; { Set s; for(int64_t i=0;i<N;i++) if(s.ins(k[i]))u.push_back(k[i]); }
 { Set b,s; for(int64_t i=0;i<N;i++)b.ins(k2[i]); for(int64_t i=0;i<N;i++) if(b.has(k[i])&&s.ins(k[i]))v.push_back(k[i]); }
 { Set s; for(int64_t i=0;i<N;i++) if(s.ins(k[i]))w.push_back(k[i]); for(int64_t i=0;i<N;i++) if(s.ins(k2[i]))w.push_back(k2[i]); }
 int64_t s1=v[17]+w[100017]; for(auto q:u)s1+=q; stop(); printf("n1 = %zu\nn2 = %zu\nn3 = %zu\ns1 = %ld\n",u.size(),v.size(),w.size(),(long)s1); }

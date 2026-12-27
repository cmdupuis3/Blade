#pragma once
#include <complex>
#include <cfloat>
namespace qt {
inline int32_t idiv32(int32_t a,int32_t b,int64_t&bad){ bad|=(b==0); double q=(double)a/(double)(b==0?1:b); return (int32_t)(int64_t)q; }
inline int32_t imod32(int32_t a,int32_t b,int64_t&bad){ int32_t q=idiv32(a,b,bad); return (int32_t)((uint32_t)a-(uint32_t)q*(uint32_t)b); }
inline int64_t absl_(int64_t a){return a<0?-a:a;}
inline int64_t idiv64(int64_t a,int64_t b,int64_t&bad){ const uint64_t L=1ull<<52; bad|=(int64_t)((b==0)|((uint64_t)a+L>2*L)|((uint64_t)b+L>2*L)); double q=(double)a/(double)(b==0?1:b); return (int64_t)q; }
inline std::complex<double> zmul(std::complex<double> x,std::complex<double> y,int64_t&bad){ double a=x.real(),b=x.imag(),c=y.real(),d=y.imag(); double r=a*c-b*d,i=a*d+b*c; bad|=(int64_t)((r!=r)&(i!=i)); return {r,i}; }
inline std::complex<double> zdiv(std::complex<double> x,std::complex<double> y,int64_t&bad){ double a=x.real(),b=x.imag(),c=y.real(),d=y.imag();
  const bool s=std::fabs(c)<std::fabs(d); const double big=s?d:c, sm=s?c:d; const double p=s?b:a, q=s?a:b; // |c|>=|d|: x=(a+b r)/den, y=(b-a r)/den; else x=(a r+b)/den, y=(b r-a)/den
  const double r=sm/big, den=sm*r+big; const double re=(q*r+p)/den; const double t=s?(b*r-a):(b-a*r); const double im=t/den;
  const double ab=std::fabs(big), ar=std::fabs(r), aa=std::fabs(a), bb=std::fabs(b);
  bad|=(int64_t)(!(ab<0x1p1022)|!(ab>0x1p-900)|!((ar>DBL_MIN)|(sm==0))|!((aa<0x1p500)&(bb<0x1p500)&((aa>0x1p-900)|(a==0))&((bb>0x1p-900)|(b==0)))|((re!=re)&(im!=im)));
  return {re,im}; }
}

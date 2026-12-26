#include "ci.h"
/* Philox4x32-10, 16 samples at a time; two 53-bit uniforms per block */
static inline void blk(uint64_t s0,int m,uint32_t stream,uint64_t key,double*R u1,double*R u2){
 uint32_t c0[16],c1[16],c2[16],c3[16]; for(int l=0;l<16;l++){uint64_t s=s0+l;c0[l]=(uint32_t)s;c1[l]=(uint32_t)(s>>32);c2[l]=stream;c3[l]=0;}
 uint32_t k0=(uint32_t)key,k1=(uint32_t)(key>>32);
 for(int r=0;r<10;r++){ for(int l=0;l<16;l++){ uint64_t p0=(uint64_t)0xD2511F53u*c0[l],p1=(uint64_t)0xCD9E8D57u*c2[l]; uint32_t n0=(uint32_t)(p1>>32)^c1[l]^k0,n2=(uint32_t)(p0>>32)^c3[l]^k1; c1[l]=(uint32_t)p1; c3[l]=(uint32_t)p0; c0[l]=n0; c2[l]=n2; } k0+=0x9E3779B9u; k1+=0xBB67AE85u; }
 const double S=1.0/9007199254740992.0;
 for(int l=0;l<16;l++){ uint64_t a=((uint64_t)c0[l]<<32)|c1[l]; u1[l]=(double)(int64_t)(a>>11)*S; }
 if(u2) for(int l=0;l<16;l++){ uint64_t a=((uint64_t)c2[l]<<32)|c3[l]; u2[l]=(double)(int64_t)(a>>11)*S; } }

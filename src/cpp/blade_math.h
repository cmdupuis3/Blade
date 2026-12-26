// ============================================================================
// blade_math.h -- Blade's own exp, log, sin, cos and pow (Float64), scalar and in 2, 4 and 8 lanes.
//
// Why: formalism 2.4. In the default regime these functions are DEFINED here,
// not by the platform's libm, so a loop may compute several cells at once, and a
// program prints the same digits on every system. Under `where repro` and
// BLADE_FP_REPRO=1 (and with BLADE_VECTOR_MATH=libm) the platform libm's value
// stays (blade_vecmath.h).
//
// ONE DEFINITION. blade_math_body.h is compiled once per number of lanes. Its
// operations are the same at every width, every fused one is written out, and
// contraction is off, so a cell's bits do not depend on its place in the array.
// src/BladeMath.fs holds the same operations for the interpreter and for
// constants. A build without the fused multiply-add instruction computes it with
// integers (blade_bm_softfma): the same bits, slowly. The C library's own `fma`
// is not used, because mingw-w64's rounds twice. `blade test vector-math` compares all of these and
// measures the error against libquadmath; the bounds are in docs/formalism.md.
//
// Plain C. Define BLADE_MATH_<FN> for each function wanted, then include once in
// a unit. The scalar is blade_own_<fn>; its vector forms carry the names of the
// x86-64 vector function ABI, so that a call in a loop g++ vectorizes takes them.
//
// Every constant is computed by tools/blade-math/generate.py from the functions
// themselves (blade_math_constants.h). The methods are the textbook ones
// (argument reduction by Cody and Waite, minimax polynomials by Remez, Estrin's
// scheme). No code or table is taken from another library. Blade's licence.
// ============================================================================
#pragma once
#include <stdint.h>
#include <string.h>
#include "blade_math_constants.h"

#if defined(__clang__)
#pragma clang fp contract(off)
#elif defined(__GNUC__)
#pragma GCC push_options
#pragma GCC optimize("fp-contract=off")
#endif
#define BM static inline __attribute__((always_inline, unused))
#if defined(__cplusplus)
#define BM_C extern "C"
#else
#define BM_C
#endif
#define BM_SHIFT 0x1.8p52
#define BM_SHIFT_BITS 0x4338000000000000ll

// The integer masks. In memory, and `used` so that the compiler has to read them there: it would build each one in a
// general register and move it over, two instructions on the port the table lookups need.
enum { BMI_ABS, BMI_SIGN, BMI_TOP12, BMI_LOGOFF, BMI_MAGIC, BMI_MINNORMAL, BMI_NORMALS, BMI_ONE, BMI_TWO, BMI_LOW3, BMI_LOW6 };
static __attribute__((used, aligned(64))) int64_t blade_bmi[] = {
  INT64_MAX, INT64_MIN, (int64_t)0xfff0000000000000ull, 0x3fe6000000000000ll, 0x4330000000000000ll,
  0x0010000000000000ll, 0x7fdfffffffffffffll, 1, 2, 7, 63 };

// ---- one lane ---------------------------------------------------------------
typedef double blade_bm1_v;
typedef int64_t blade_bm1_l;
// a b + c, rounded once, in integers: the product and c as 126-bit numbers, the smaller one shifted down with a sticky
// bit, then one rounding to the 53 bits (or fewer, below 2^-1022) of the result.
static __attribute__((noinline, unused)) double blade_bm_softfma(double a, double b, double c) {
  uint64_t u[3]; memcpy(u, &a, 8); memcpy(u + 1, &b, 8); memcpy(u + 2, &c, 8);
  uint64_t m[3]; int e[3];
  for (int i = 0; i < 3; i++) {
    const int x = (int)(u[i] >> 52) & 2047;
    if (x == 2047) return a * b + c;                             // an infinity or a NaN: nothing is rounded
    m[i] = u[i] & 0x000fffffffffffffull; e[i] = (x ? x : 1) - 1075;
    if (x) m[i] |= 0x0010000000000000ull;
    if (!m[i]) return i < 2 ? a * b + c : a * b;                 // a zero: at most one rounding is left
    const int z = __builtin_clzll(m[i]) - 11; m[i] <<= z; e[i] -= z; }
  unsigned __int128 p = (unsigned __int128)m[0] * m[1] << 20, q = (unsigned __int128)m[2] << 72;
  int ep = e[0] + e[1] - 20, eq = e[2] - 72, sp = (int)((u[0] ^ u[1]) >> 63), sq = (int)(u[2] >> 63);
  if (ep < eq || (ep == eq && p < q)) {                          // p: the one with the larger exponent
    const unsigned __int128 t = p; p = q; q = t; int k = ep; ep = eq; eq = k; k = sp; sp = sq; sq = k; }
  const int d = ep - eq;
  if (d > 126) q = 1;
  else if (d) q = q >> d | ((q & (((unsigned __int128)1 << d) - 1)) != 0);
  unsigned __int128 s;
  if (sp == sq) s = p + q;
  else if (p >= q) s = p - q;
  else { s = q - p; sp = sq; }
  if (!s) return 0.0;
  const uint64_t top = (uint64_t)(s >> 64);
  const int msb = top ? 127 - __builtin_clzll(top) : 63 - __builtin_clzll((uint64_t)s);
  int cut = msb - 52;                                            // the bits that go
  if (ep + cut < -1074) cut = -1074 - ep;
  uint64_t r;
  if (cut <= 0) { r = (uint64_t)s; cut = 0; }
  else if (cut > 127) r = 0;
  else {
    const unsigned __int128 rest = s & (((unsigned __int128)1 << cut) - 1), half = (unsigned __int128)1 << (cut - 1);
    r = (uint64_t)(s >> cut); r += rest > half || (rest == half && (r & 1)); }
  const int x = ep + cut;                                        // r 2^x, with r <= 2^53 and x >= -1074
  const uint64_t scale = x > 1023 ? 0x7fe0000000000000ull : x >= -1022 ? (uint64_t)(x + 1023) << 52 : 1ull << (x + 1074);
  double y; memcpy(&y, &scale, 8); y = (double)(int64_t)r * y;
  return sp ? -y : y; }
#if defined(__FMA__) || defined(__aarch64__) || defined(__FP_FAST_FMA)
BM double blade_bm1_fma(double a, double b, double c) { return __builtin_fma(a, b, c); }
#else
BM double blade_bm1_fma(double a, double b, double c) { return blade_bm_softfma(a, b, c); }
#endif
BM double blade_bm1_K(double x) { return x; }
BM int64_t blade_bm1_KL(int64_t x) { return x; }
BM double blade_bm1_sel(int64_t m, double a, double b) { return m ? a : b; }
BM int64_t blade_bm1_gt(double a, double b) { return -(int64_t)(a > b); }
BM int64_t blade_bm1_asl(double x) { int64_t i; memcpy(&i, &x, 8); return i; }
BM double blade_bm1_asd(int64_t i) { double x; memcpy(&x, &i, 8); return x; }
// is |x| > lim, or x a NaN, in some lane?
BM int blade_bm1_beyond(double x, double lim) { return !(__builtin_fabs(x) <= lim); }
// two columns of 8 rows: side by side in `tt`, one by one in `a` and `b`
BM void blade_bm1_look8(const uint64_t* tt, const uint64_t* a, const uint64_t* b, int64_t i, double* x, double* y) {
  (void)a; (void)b; memcpy(x, tt + 2 * i, 8); memcpy(y, tt + 2 * i + 1, 8); }
BM void blade_bm1_look64(const uint64_t* tt, int64_t i, double* x, double* y) { memcpy(x, tt + 2 * i, 8); memcpy(y, tt + 2 * i + 1, 8); }
BM void blade_bm1_look64x3(const uint64_t* tt, int64_t i, double* x, double* y, double* z) {
  memcpy(x, tt + 4 * i, 8); memcpy(y, tt + 4 * i + 1, 8); memcpy(z, tt + 4 * i + 2, 8); }
BM int64_t blade_bm1_eq(double a, double b) { return -(int64_t)(a == b); }
BM int64_t blade_bm1_shr(int64_t a, int n) { return (int64_t)((uint64_t)a >> n); }
// is x, given as its bits, anything but a normal positive number in some lane?
BM int blade_bm1_abnormal(int64_t ix) { return (uint64_t)ix - 0x0010000000000000ull >= 0x7fe0000000000000ull; }

#if defined(BLADE_MATH_SIN) || defined(BLADE_MATH_COS)
// a = q pi/2 + r + t for any a > 2^20, by Payne and Hanek's method: only the binary digits of 2/pi matter that are not
// multiples of 4 after the product, and 192 of them are enough (no double is nearer than 2^-62 to a multiple of pi/2).
static __attribute__((noinline, unused)) int64_t blade_bm_reduce(double a, double* r, double* t) {
  if (!(a <= 0x1.fffffffffffffp1023)) { *r = a - a; *t = 0.0; return 0; }
  const int64_t bits = blade_bm1_asl(a);
  const uint64_t m = ((uint64_t)bits & 0x000fffffffffffffull) | 0x0010000000000000ull;
  const int skip = (int)(bits >> 52) - 1075 + 62, word = skip >> 6, sh = skip & 63;
  uint64_t d[3];
  for (int j = 0; j < 3; j++) {
    const uint64_t* w = blade_bmk_sin_2opi + word + j;
    d[j] = sh ? w[0] << sh | w[1] >> (64 - sh) : w[0]; }
  const unsigned __int128 p1 = (unsigned __int128)m * d[1], p2 = (unsigned __int128)m * d[2];
  const unsigned __int128 low = (unsigned __int128)(uint64_t)p1 + (uint64_t)(p2 >> 64);
  uint64_t h = m * d[0] + (uint64_t)(p1 >> 64) + (uint64_t)(low >> 64), l = (uint64_t)low;
  int64_t q = (int64_t)(h >> 62);
  h = h << 2 | l >> 62; l = l << 2 | (uint64_t)p2 >> 62;
  const int neg = (int)(h >> 63);
  if (neg) { q++; l = ~l + 1; h = ~h + (l == 0); }
  const int z = h ? __builtin_clzll(h) : 63;                       // (h is never 0: see above)
  if (z) { h = h << z | l >> (64 - z); l <<= z; }
  const double hd = (double)(int64_t)(h >> 11) * blade_bm1_asd((int64_t)(1023 - 53 - z) << 52);
  const double ld = (double)(int64_t)((h & 0x7ff) << 42 | l >> 22) * blade_bm1_asd((int64_t)(1023 - 106 - z) << 52);
  const double ph = blade_bm1_asd((int64_t)BMK_SIN_PIO2_H), pl = blade_bm1_asd((int64_t)BMK_SIN_PIO2_L);
  const double rh = hd * ph, rl = blade_bm1_fma(hd, ph, -rh) + blade_bm1_fma(hd, pl, ld * ph);
  const double s = rh + rl, e = (rh - s) + rl;
  *r = neg ? -s : s; *t = neg ? -e : e;
  return q; }
#endif
#define BM_W 1
#include "blade_math_body.h"
#undef BM_W

// ---- vectors ----------------------------------------------------------------
#if defined(__GNUC__) && (defined(__clang__) || __GNUC__ >= 12) && defined(__x86_64__) && defined(__AVX2__) && defined(__FMA__) \
    && !defined(_WIN32) && !defined(__CUDACC__) && !defined(BLADE_MATH_SCALAR_ONLY)
#define BLADE_MATH_X86 1
#endif
#if defined(BLADE_MATH_X86)
// a table of eight in registers (the two compilers name the instruction differently)
#if defined(__clang__)
#define BM_PERM8(lo, i, hi) (blade_bm4_v)__builtin_ia32_vpermi2varpd256(lo, i, hi)
#define BM_PERM512(t, i) (blade_bm8_v)__builtin_ia32_permvardf512(t, i)
#define BM_GATHER8(t, i) (blade_bm8_v)__builtin_ia32_gatherdiv8df(blade_bm8_K(0.0), t, i, (unsigned char)-1, 8)
#else
#define BM_PERM8(lo, i, hi) (blade_bm4_v)__builtin_ia32_vpermt2varpd256_mask(i, lo, hi, (unsigned char)-1)
#define BM_PERM512(t, i) (blade_bm8_v)__builtin_ia32_permvardf512_mask(t, i, blade_bm8_K(0.0), (unsigned char)-1)
#define BM_GATHER8(t, i) (blade_bm8_v)__builtin_ia32_gatherdiv8df(blade_bm8_K(0.0), t, i, (unsigned char)-1, 8)
#endif
// four rows of a table of two columns, turned to columns
#define BM_PAIRS4(tt, i, x, y) {                                                                                             \
  blade_bm2_v r0 = *(const blade_bm2_u*)((tt) + 2 * i[0]), r1 = *(const blade_bm2_u*)((tt) + 2 * i[1]);                      \
  blade_bm2_v r2 = *(const blade_bm2_u*)((tt) + 2 * i[2]), r3 = *(const blade_bm2_u*)((tt) + 2 * i[3]);                      \
  blade_bm4_v p = __builtin_shufflevector(r0, r2, 0, 1, 2, 3), q = __builtin_shufflevector(r1, r3, 0, 1, 2, 3);              \
  *(x) = __builtin_shufflevector(p, q, 0, 4, 2, 6); *(y) = __builtin_shufflevector(p, q, 1, 5, 3, 7); }
typedef double blade_bm2_v __attribute__((vector_size(16)));
typedef double blade_bm2_u __attribute__((vector_size(16), aligned(8), may_alias));
typedef double blade_bm4_v __attribute__((vector_size(32), may_alias));
typedef double blade_bm4_u __attribute__((vector_size(32), aligned(8), may_alias));
typedef long long blade_bm4_l __attribute__((vector_size(32)));
typedef unsigned long long blade_bm4_ul __attribute__((vector_size(32)));
BM blade_bm4_v blade_bm4_fma(blade_bm4_v a, blade_bm4_v b, blade_bm4_v c) { return (blade_bm4_v)__builtin_ia32_vfmaddpd256(a, b, c); }
BM blade_bm4_v blade_bm4_K(double x) { return (blade_bm4_v){x, x, x, x}; }
BM blade_bm4_l blade_bm4_KL(int64_t x) { return (blade_bm4_l){x, x, x, x}; }
BM blade_bm4_v blade_bm4_sel(blade_bm4_l m, blade_bm4_v a, blade_bm4_v b) { return (blade_bm4_v)__builtin_ia32_blendvpd256(b, a, (blade_bm4_v)m); }
BM blade_bm4_l blade_bm4_gt(blade_bm4_v a, blade_bm4_v b) { return (blade_bm4_l)(a > b); }
BM blade_bm4_l blade_bm4_asl(blade_bm4_v x) { return (blade_bm4_l)x; }
BM blade_bm4_v blade_bm4_asd(blade_bm4_l x) { return (blade_bm4_v)x; }
BM blade_bm4_l blade_bm4_eq(blade_bm4_v a, blade_bm4_v b) { return (blade_bm4_l)(a == b); }
BM blade_bm4_l blade_bm4_shr(blade_bm4_l a, int n) { return (blade_bm4_l)((blade_bm4_ul)a >> n); }
BM blade_bm4_v blade_bm4_each(double (*f)(double), blade_bm4_v x) { for (int j = 0; j < 4; j++) x[j] = f(x[j]); return x; }
BM blade_bm4_v blade_bm4_each2(double (*f)(double, double), blade_bm4_v x, blade_bm4_v y) { for (int j = 0; j < 4; j++) x[j] = f(x[j], y[j]); return x; }
BM int blade_bm4_beyond(blade_bm4_v x, double lim) {
  blade_bm4_v a = (blade_bm4_v)((blade_bm4_l)x & blade_bm4_KL(blade_bmi[BMI_ABS]));
  return __builtin_ia32_movmskpd256((blade_bm4_v)__builtin_ia32_cmppd256(a, blade_bm4_K(lim), 6)) != 0; }
BM int blade_bm4_abnormal(blade_bm4_l ix) {
  // (a signed comparison: the bits less those of 2^-1022 fall under 0 or reach the top)
  blade_bm4_l u = ix - blade_bm4_KL(blade_bmi[BMI_MINNORMAL]);
  return __builtin_ia32_movmskpd256((blade_bm4_v)(u | (blade_bm4_l)(u > blade_bm4_KL(blade_bmi[BMI_NORMALS])))) != 0; }
BM void blade_bm4_look64(const uint64_t* tt, blade_bm4_l i, blade_bm4_v* x, blade_bm4_v* y) { BM_PAIRS4(tt, i, x, y) }
BM void blade_bm4_look64x3(const uint64_t* tt, blade_bm4_l i, blade_bm4_v* x, blade_bm4_v* y, blade_bm4_v* z) {
  blade_bm4_v r0 = *(const blade_bm4_u*)(tt + 4 * i[0]), r1 = *(const blade_bm4_u*)(tt + 4 * i[1]);
  blade_bm4_v r2 = *(const blade_bm4_u*)(tt + 4 * i[2]), r3 = *(const blade_bm4_u*)(tt + 4 * i[3]);
  blade_bm4_v p = __builtin_shufflevector(r0, r1, 0, 4, 2, 6), q = __builtin_shufflevector(r2, r3, 0, 4, 2, 6);
  blade_bm4_v s = __builtin_shufflevector(r0, r1, 1, 5, 3, 7), t = __builtin_shufflevector(r2, r3, 1, 5, 3, 7);
  *x = __builtin_shufflevector(p, q, 0, 1, 4, 5); *z = __builtin_shufflevector(p, q, 2, 3, 6, 7);
  *y = __builtin_shufflevector(s, t, 0, 1, 4, 5); }
BM void blade_bm4_look8(const uint64_t* tt, const uint64_t* a, const uint64_t* b, blade_bm4_l i, blade_bm4_v* x, blade_bm4_v* y) {
#if defined(__AVX512VL__)
  (void)tt;
  *x = BM_PERM8(*(const blade_bm4_v*)a, i, *(const blade_bm4_v*)(a + 4));
  *y = BM_PERM8(*(const blade_bm4_v*)b, i, *(const blade_bm4_v*)(b + 4));
#else
  (void)a; (void)b; BM_PAIRS4(tt, i, x, y)
#endif
}
#define BM_W 4
#include "blade_math_body.h"
#undef BM_W
#if defined(__AVX512F__)
typedef double blade_bm8_v __attribute__((vector_size(64), may_alias));
typedef long long blade_bm8_l __attribute__((vector_size(64)));
typedef unsigned long long blade_bm8_ul __attribute__((vector_size(64)));
BM blade_bm8_v blade_bm8_fma(blade_bm8_v a, blade_bm8_v b, blade_bm8_v c) { return (blade_bm8_v)__builtin_ia32_vfmaddpd512_mask(a, b, c, (unsigned char)-1, 4); }
BM blade_bm8_v blade_bm8_K(double x) { return (blade_bm8_v){x, x, x, x, x, x, x, x}; }
BM blade_bm8_l blade_bm8_KL(int64_t x) { return (blade_bm8_l){x, x, x, x, x, x, x, x}; }
BM blade_bm8_v blade_bm8_sel(blade_bm8_l m, blade_bm8_v a, blade_bm8_v b) { return (blade_bm8_v)((m & (blade_bm8_l)a) | (~m & (blade_bm8_l)b)); }
BM blade_bm8_l blade_bm8_gt(blade_bm8_v a, blade_bm8_v b) { return (blade_bm8_l)(a > b); }
BM blade_bm8_l blade_bm8_asl(blade_bm8_v x) { return (blade_bm8_l)x; }
BM blade_bm8_v blade_bm8_asd(blade_bm8_l x) { return (blade_bm8_v)x; }
BM blade_bm8_l blade_bm8_eq(blade_bm8_v a, blade_bm8_v b) { return (blade_bm8_l)(a == b); }
BM blade_bm8_l blade_bm8_shr(blade_bm8_l a, int n) { return (blade_bm8_l)((blade_bm8_ul)a >> n); }
BM blade_bm8_v blade_bm8_each(double (*f)(double), blade_bm8_v x) { for (int j = 0; j < 8; j++) x[j] = f(x[j]); return x; }
BM blade_bm8_v blade_bm8_each2(double (*f)(double, double), blade_bm8_v x, blade_bm8_v y) { for (int j = 0; j < 8; j++) x[j] = f(x[j], y[j]); return x; }
BM int blade_bm8_beyond(blade_bm8_v x, double lim) {
  blade_bm8_v a = (blade_bm8_v)((blade_bm8_l)x & blade_bm8_KL(blade_bmi[BMI_ABS]));
  return (unsigned char)__builtin_ia32_cmppd512_mask(a, blade_bm8_K(lim), 6, (unsigned char)-1, 4) != 0; }
BM int blade_bm8_abnormal(blade_bm8_l ix) {
  blade_bm8_l u = ix - blade_bm8_KL(blade_bmi[BMI_MINNORMAL]);
  return (unsigned char)__builtin_ia32_ucmpq512_mask(u, blade_bm8_KL(blade_bmi[BMI_NORMALS]), 6, (unsigned char)-1) != 0; }
// (gathers here and loads in pairs at four lanes: the processors whose gather is slow have no use for 512 bits)
BM void blade_bm8_look64(const uint64_t* tt, blade_bm8_l i, blade_bm8_v* x, blade_bm8_v* y) {
  *x = BM_GATHER8((const double*)tt, i + i); *y = BM_GATHER8((const double*)tt + 1, i + i); }
BM void blade_bm8_look64x3(const uint64_t* tt, blade_bm8_l i, blade_bm8_v* x, blade_bm8_v* y, blade_bm8_v* z) {
  const double* t = (const double*)tt; i = i << 2; *x = BM_GATHER8(t, i); *y = BM_GATHER8(t + 1, i); *z = BM_GATHER8(t + 2, i); }
BM void blade_bm8_look8(const uint64_t* tt, const uint64_t* a, const uint64_t* b, blade_bm8_l i, blade_bm8_v* x, blade_bm8_v* y) {
  (void)tt;
  *x = BM_PERM512(*(const blade_bm8_v*)a, i);
  *y = BM_PERM512(*(const blade_bm8_v*)b, i); }
#define BM_W 8
#include "blade_math_body.h"
#undef BM_W
#endif
#endif

// ---- the names a call takes -------------------------------------------------
#define BM_FN(ret, name, params, sym)                                          \
  BM_C __attribute__((visibility("hidden"))) ret name params __asm__(sym);     \
  BM_C ret name params
#if defined(__APPLE__) || (defined(_WIN32) && !defined(_WIN64))
#define BM_SYM(s) "_" s
#else
#define BM_SYM(s) s
#endif
#define BM_SCALAR1(FN) BM_FN(double, blade_bm_scalar_##FN, (double x), BM_SYM("blade_own_" #FN)) { return blade_bm1_##FN(x); }
#if defined(BLADE_MATH_X86)
// (the mask of a call in one arm of an `if` is not read: blade_vecmath.h says why)
#define BM_VECTOR1(FN)                                                                                                    \
  BM_FN(blade_bm4_v, blade_bm_##FN##_d, (blade_bm4_v x), "_ZGVdN4v_blade_own_" #FN) { return blade_bm4_##FN(x); }          \
  BM_FN(blade_bm4_v, blade_bm_##FN##_dm, (blade_bm4_v x, blade_bm4_v m), "_ZGVdM4v_blade_own_" #FN) { (void)m; return blade_bm_##FN##_d(x); } \
  BM_FN(blade_bm4_v, blade_bm_##FN##_c, (blade_bm4_v x), "_ZGVcN4v_blade_own_" #FN) { return blade_bm_##FN##_d(x); }       \
  BM_FN(blade_bm4_v, blade_bm_##FN##_cm, (blade_bm4_v x, blade_bm4_v m), "_ZGVcM4v_blade_own_" #FN) { (void)m; return blade_bm_##FN##_d(x); } \
  BM_FN(blade_bm2_v, blade_bm_##FN##_b, (blade_bm2_v x), "_ZGVbN2v_blade_own_" #FN) {                                       \
    blade_bm4_v y = blade_bm_##FN##_d(__builtin_shufflevector(x, x, 0, 1, 0, 1)); return __builtin_shufflevector(y, y, 0, 1); } \
  BM_FN(blade_bm2_v, blade_bm_##FN##_bm, (blade_bm2_v x, blade_bm2_v m), "_ZGVbM2v_blade_own_" #FN) { (void)m; return blade_bm_##FN##_b(x); }
#if defined(__AVX512F__)
#define BM_VECTOR1_E(FN)                                                                                                  \
  BM_FN(blade_bm8_v, blade_bm_##FN##_e, (blade_bm8_v x), "_ZGVeN8v_blade_own_" #FN) { return blade_bm8_##FN(x); }          \
  BM_FN(blade_bm8_v, blade_bm_##FN##_em, (blade_bm8_v x, unsigned char m), "_ZGVeM8v_blade_own_" #FN) { (void)m; return blade_bm_##FN##_e(x); }
#else
#define BM_VECTOR1_E(FN)
#endif
#else
#define BM_VECTOR1(FN)
#define BM_VECTOR1_E(FN)
#endif
#define BM_SCALAR2(FN) BM_FN(double, blade_bm_scalar_##FN, (double x, double y), BM_SYM("blade_own_" #FN)) { return blade_bm1_##FN(x, y); }
#if defined(BLADE_MATH_X86)
#define BM_VECTOR2(FN)                                                                                                    \
  BM_FN(blade_bm4_v, blade_bm_##FN##_d, (blade_bm4_v x, blade_bm4_v y), "_ZGVdN4vv_blade_own_" #FN) { return blade_bm4_##FN(x, y); } \
  BM_FN(blade_bm4_v, blade_bm_##FN##_dm, (blade_bm4_v x, blade_bm4_v y, blade_bm4_v m), "_ZGVdM4vv_blade_own_" #FN) { (void)m; return blade_bm_##FN##_d(x, y); } \
  BM_FN(blade_bm4_v, blade_bm_##FN##_c, (blade_bm4_v x, blade_bm4_v y), "_ZGVcN4vv_blade_own_" #FN) { return blade_bm_##FN##_d(x, y); } \
  BM_FN(blade_bm4_v, blade_bm_##FN##_cm, (blade_bm4_v x, blade_bm4_v y, blade_bm4_v m), "_ZGVcM4vv_blade_own_" #FN) { (void)m; return blade_bm_##FN##_d(x, y); } \
  BM_FN(blade_bm2_v, blade_bm_##FN##_b, (blade_bm2_v x, blade_bm2_v y), "_ZGVbN2vv_blade_own_" #FN) {                       \
    blade_bm4_v z = blade_bm_##FN##_d(__builtin_shufflevector(x, x, 0, 1, 0, 1), __builtin_shufflevector(y, y, 0, 1, 0, 1)); \
    return __builtin_shufflevector(z, z, 0, 1); }                                                                          \
  BM_FN(blade_bm2_v, blade_bm_##FN##_bm, (blade_bm2_v x, blade_bm2_v y, blade_bm2_v m), "_ZGVbM2vv_blade_own_" #FN) { (void)m; return blade_bm_##FN##_b(x, y); }
#if defined(__AVX512F__)
#define BM_VECTOR2_E(FN)                                                                                                  \
  BM_FN(blade_bm8_v, blade_bm_##FN##_e, (blade_bm8_v x, blade_bm8_v y), "_ZGVeN8vv_blade_own_" #FN) { return blade_bm8_##FN(x, y); } \
  BM_FN(blade_bm8_v, blade_bm_##FN##_em, (blade_bm8_v x, blade_bm8_v y, unsigned char m), "_ZGVeM8vv_blade_own_" #FN) { (void)m; return blade_bm_##FN##_e(x, y); }
#else
#define BM_VECTOR2_E(FN)
#endif
#else
#define BM_VECTOR2(FN)
#define BM_VECTOR2_E(FN)
#endif
#define BM_ENTRY2(FN) BM_SCALAR2(FN) BM_VECTOR2(FN) BM_VECTOR2_E(FN)
#define BM_ENTRY1(FN) BM_SCALAR1(FN) BM_VECTOR1(FN) BM_VECTOR1_E(FN)
#if defined(BLADE_MATH_EXP)
BM_ENTRY1(exp)
#endif
#if defined(BLADE_MATH_LOG)
BM_ENTRY1(log)
#endif
#if defined(BLADE_MATH_SIN)
BM_ENTRY1(sin)
#endif
#if defined(BLADE_MATH_COS)
BM_ENTRY1(cos)
#endif
#if defined(BLADE_MATH_POW)
BM_ENTRY2(pow)
#endif

#if defined(__GNUC__) && !defined(__clang__)
#pragma GCC pop_options
#endif
#if defined(BLADE_MATH_X86) && !defined(__clang__)
#define BM_SIMD , simd
#else
#define BM_SIMD
#endif
#if defined(BLADE_MATH_EXP)
BM_C double blade_own_exp(double) __asm__(BM_SYM("blade_own_exp")) __attribute__((const, nothrow BM_SIMD));
#endif
#if defined(BLADE_MATH_LOG)
BM_C double blade_own_log(double) __asm__(BM_SYM("blade_own_log")) __attribute__((const, nothrow BM_SIMD));
#endif
#if defined(BLADE_MATH_SIN)
BM_C double blade_own_sin(double) __asm__(BM_SYM("blade_own_sin")) __attribute__((const, nothrow BM_SIMD));
#endif
#if defined(BLADE_MATH_COS)
BM_C double blade_own_cos(double) __asm__(BM_SYM("blade_own_cos")) __attribute__((const, nothrow BM_SIMD));
#endif
#if defined(BLADE_MATH_POW)
BM_C double blade_own_pow(double, double) __asm__(BM_SYM("blade_own_pow")) __attribute__((const, nothrow BM_SIMD));
#endif

// the emitted spelling, with blade_libm's overloads: a Float32 is computed in
// double and rounded once, an integer converted
#if defined(__cplusplus)
#define BM_CXX1(n)                                                                     \
  inline double n(double x) { return blade_own_##n(x); }                               \
  inline float n(float x) { return static_cast<float>(blade_own_##n(x)); }             \
  template <typename T> inline double n(T x) { return blade_own_##n(static_cast<double>(x)); }
namespace blade_own {
#if defined(BLADE_MATH_EXP)
  BM_CXX1(exp)
#endif
#if defined(BLADE_MATH_LOG)
  BM_CXX1(log)
#endif
#if defined(BLADE_MATH_SIN)
  BM_CXX1(sin)
#endif
#if defined(BLADE_MATH_COS)
  BM_CXX1(cos)
#endif
#if defined(BLADE_MATH_POW)
  // `^` with a floating exponent: blade_arith::fpow with Blade's own function
  inline double fpow(double x, double e) { return e == 2.0 ? x * x : blade_own_pow(x, e); }
  inline float fpowf(double x, double e) { return static_cast<float>(fpow(x, e)); }
#endif
}
#undef BM_CXX1
#endif
#undef BM
#undef BM_SIMD
#undef BM_SHIFT
#undef BM_SHIFT_BITS
#undef BM_PERM8
#undef BM_GATHER8
#undef BM_PAIRS4
#undef BM_PERM512

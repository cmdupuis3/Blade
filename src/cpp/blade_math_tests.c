/* The test of blade_math.h (blade test vector-math). For every function and range:
 *   - each vector form that this build has gives the scalar form's bits, whatever stands in the lanes beside;
 *   - the largest error against libquadmath (113 bits), in units in the last place of the correctly rounded value, is
 *     printed and must not pass the bound that docs/formalism.md states (the last column of `rows`). Every result is
 *     compared in long double first (64 bits, wrong by about 0.0005 units), and in quad precision when that comes
 *     within 0.02 units of the worst so far;
 *   - a hash of all results is printed, which the harness compares with the F# twin's (src/BladeMath.fs).
 * Then the special values and the exact cases. Usage: blade_math_tests <arguments a range> [function]
 * Built with -DBLADE_MATH_<FN> for every function and -lquadmath (on ARM64 long double has the 113 bits). */
#include <math.h>
#if defined(__aarch64__)
typedef long double quad;
#define Q(FN) FN##l
#define fabsq fabsl
#else
#include <quadmath.h>
typedef __float128 quad;
#define Q(FN) FN##q
#endif
#include <stdio.h>
#include <stdlib.h>
#include "blade_math.h"

static uint64_t state;
static uint64_t next(void) {                 /* splitmix64; the F# twin has the same one */
  uint64_t z = (state += 0x9e3779b97f4a7c15ull);
  z = (z ^ (z >> 30)) * 0xbf58476d1ce4e5b9ull; z = (z ^ (z >> 27)) * 0x94d049bb133111ebull; return z ^ (z >> 31); }
static double bitsd(uint64_t b) { double x; memcpy(&x, &b, 8); return x; }
static uint64_t dbits(double x) { uint64_t b; memcpy(&b, &x, 8); return b; }
/* a range [lo, hi]; lo > hi: any bit pattern at all */
static double argument(double lo, double hi) {
  uint64_t z = next();
  if (lo > hi) return bitsd(z);
  volatile double u = (double)(z >> 11) * 0x1p-53, t = (hi - lo) * u; return lo + t; }
static double ulp_of(double y) { int e; if (fabs(y) < 0x1p-1022) return 0x1p-1074; frexp(y, &e); return ldexp(1.0, e - 53); }
static int bad = 0;

#define FORMS1(FN)                                                                                            \
  static double s_##FN(const double* x) { return blade_bm_scalar_##FN(*x); }                                  \
  static quad q_##FN(const double* x) { return Q(FN)((quad)*x); }                                             \
  static long double l_##FN(const double* x) { return FN##l((long double)*x); }                               \
  static void v_##FN(const double* x, double* y) { FORM4(FN) FORM8(FN) SCALAR8(FN) }
#if defined(BLADE_MATH_X86)
#define FORM4(FN) { blade_bm4_v a, b; memcpy(&a, x, 32); memcpy(&b, x + 4, 32); a = blade_bm_##FN##_d(a); b = blade_bm_##FN##_d(b); \
    memcpy(y, &a, 32); memcpy(y + 4, &b, 32);                                                                 \
    blade_bm2_v c; double z[2]; memcpy(&c, x + 2, 16); c = blade_bm_##FN##_b(c); memcpy(z, &c, 16); if (memcmp(z, y + 2, 16)) y[2] = 0.123; }
#define SCALAR8(FN)
#if defined(__AVX512F__)
#define FORM8(FN) { blade_bm8_v a; double z[8]; memcpy(&a, x, 64); a = blade_bm_##FN##_e(a); memcpy(z, &a, 64); if (memcmp(z, y, 64)) y[0] = 0.123; }
#else
#define FORM8(FN)
#endif
#else
#define FORM4(FN)
#define FORM8(FN)
#define SCALAR8(FN) for (int i = 0; i < 8; i++) y[i] = blade_bm_scalar_##FN(x[i]);
#endif
/* pow takes x[j] as its base and a second array as its exponents */
static double second[8];
FORMS1(exp) FORMS1(log) FORMS1(sin) FORMS1(cos)

typedef struct { const char* name; double (*s)(const double*); quad (*q)(const double*); long double (*l)(const double*); void (*v)(const double*, double*); double lo, hi, bound; } Row;
static const double* first;                  /* the block that `second` belongs to */
static double s_pow(const double* x) { return blade_bm_scalar_pow(*x, second[x - first]); }
static quad q_pow(const double* x) { return Q(pow)((quad)*x, (quad)second[x - first]); }
static long double l_pow(const double* x) { return powl((long double)*x, (long double)second[x - first]); }
static void v_pow(const double* x, double* y) {
#if defined(BLADE_MATH_X86)
  blade_bm4_v a, b, c, d; memcpy(&a, x, 32); memcpy(&b, x + 4, 32); memcpy(&c, second, 32); memcpy(&d, second + 4, 32);
  a = blade_bm_pow_d(a, c); b = blade_bm_pow_d(b, d); memcpy(y, &a, 32); memcpy(y + 4, &b, 32);
#if defined(__AVX512F__)
  blade_bm8_v e, f; double z[8]; memcpy(&e, x, 64); memcpy(&f, second, 64); e = blade_bm_pow_e(e, f); memcpy(z, &e, 64); if (memcmp(z, y, 64)) y[0] = 0.123;
#endif
#else
  for (int i = 0; i < 8; i++) y[i] = blade_bm_scalar_pow(x[i], second[i]);
#endif
}
/* The bounds: of a normal result in each row, and of a subnormal one, which is rounded twice. */
#define SUBNORMAL 0.85
static const Row rows[] = {
  { "exp", s_exp, q_exp, l_exp, v_exp, -1, 1, 0.65 },
  { "exp", s_exp, q_exp, l_exp, v_exp, -708, 709.78, 0.65 },
  { "exp", s_exp, q_exp, l_exp, v_exp, -745.2, -708, 0.65 },
  { "exp", s_exp, q_exp, l_exp, v_exp, -0x1p-20, 0x1p-20, 0.65 },
  { "exp", s_exp, q_exp, l_exp, v_exp, 1, 0, 0.65 },
#define R(FN, lo, hi, bound) { #FN, s_##FN, q_##FN, l_##FN, v_##FN, lo, hi, bound }
  R(log, 0.5, 2, 0.8), R(log, 0.98, 1.02, 0.8), R(log, 0, 1e6, 0.8), R(log, 0x1p-1074, 0x1p-1020, 0.8), R(log, 1, 0, 0.8),
  R(sin, -0.8, 0.8, 0.85), R(sin, -100, 100, 0.85), R(sin, -0x1p20, 0x1p20, 0.85), R(sin, 0x1p20, 1e9, 0.85), R(sin, 1, 0, 0.85),
  R(cos, -0.8, 0.8, 0.85), R(cos, -100, 100, 0.85), R(cos, -0x1p20, 0x1p20, 0.85), R(cos, 0x1p20, 1e9, 0.85), R(cos, 1, 0, 0.85),
  /* the exponents: [-20, 20], [-300, 300], [-1e6, 1e6], [-1, 1], any bits */
  R(pow, 0, 10, 0.7), R(pow, 0.1, 10, 0.7), R(pow, 0.999, 1.001, 0.7), R(pow, 0x1p-1074, 0x1p-1000, 0.7), R(pow, 1, 0, 0.7),
};

static void special(const char* name, double got, double want) {
  if (dbits(got) == dbits(want) || (got != got && want != want)) return;
  bad++; printf("special %s: %a, expected %a\n", name, got, want); }

int main(int argc, char** argv) {
  long n = argc > 1 ? atol(argv[1]) : 4000000; const char* only = argc > 2 ? argv[2] : NULL;
  for (unsigned r = 0; r < sizeof rows / sizeof rows[0]; r++) {
    static const double ye[] = { 20, 300, 1e6, 1, -1 };
    const Row* w = rows + r; if (only && strcmp(only, w->name)) continue;
    state = 1000 + r; const int two = w->s == s_pow; const double yr = two ? ye[r % 5] : 0;
    double worst = 0, low = 0, at = 0, at2 = 0; uint64_t hash = 0xcbf29ce484222325ull; long differ = 0;
    for (long i = 0; i < n; i += 8) {
      double x[8], y[8], z[8];
      first = x;
      for (int j = 0; j < 8; j++) { x[j] = argument(w->lo, w->hi); if (two) second[j] = argument(-yr, yr); y[j] = w->s(x + j); }
      w->v(x, z);
      for (int j = 0; j < 8; j++) {
        if (y[j] != y[j] ? z[j] == z[j] : dbits(y[j]) != dbits(z[j])) differ++;
        hash = (hash ^ (y[j] != y[j] ? 0x7ff8000000000000ull : dbits(y[j]))) * 0x100000001b3ull;
        if (x[j] != x[j] || y[j] - y[j] != 0) continue;
        long double near = w->l(x + j);
        const int sub = fabs(y[j]) < 0x1p-1022;
        if (fabsl(near - y[j]) / ulp_of((double)near) < (sub ? low : worst) - 0.02) continue;
        quad q = w->q(x + j); double e = (double)(fabsq(q - (quad)y[j]) / ulp_of((double)q));
        if (sub) { if (e > low) low = e; } else if (e > worst) { worst = e; at = x[j]; at2 = second[j]; } } }
    if (differ || worst > w->bound || low > SUBNORMAL) bad++;
    printf("%s [%g, %g] worst %.4f ulp at %a", w->name, w->lo, w->hi, worst, at);
    if (two) printf(" ^ %a", at2);
    if (low > 0) printf(", subnormal results %.4f", low);
    printf(", bound %.2f, vector cells that differ %ld | seed %u lo %016llx hi %016llx exponents %g hash %016llx\n", w->bound, differ,
           1000 + r, (unsigned long long)dbits(w->lo), (unsigned long long)dbits(w->hi), yr, (unsigned long long)hash); }
  if (only && strcmp(only, "special")) goto done;
  const double inf = INFINITY, nan_ = NAN;
#define E blade_bm_scalar_exp
  special("exp(0)", E(0.0), 1.0); special("exp(-0)", E(-0.0), 1.0); special("exp(inf)", E(inf), inf); special("exp(-inf)", E(-inf), 0.0);
  special("exp(nan)", E(nan_), nan_); special("exp(1)", E(1.0), 0x1.5bf0a8b145769p+1);
  special("exp(largest)", E(0x1.62e42fefa39efp+9), 0x1.fffffffffff2ap+1023); special("exp(past it)", E(0x1.62e42fefa39f0p+9), inf);
  special("exp(least)", E(-0x1.74910d52d3051p+9), 0x1p-1074); special("exp(under it)", E(-0x1.74910d52d3052p+9), 0.0);
  special("exp(1e300)", E(1e300), inf); special("exp(-1e300)", E(-1e300), 0.0); special("exp(5e-324)", E(0x1p-1074), 1.0);
#undef E
#define E blade_bm_scalar_log
  special("log(1)", E(1.0), 0.0); special("log(0)", E(0.0), -inf); special("log(-0)", E(-0.0), -inf); special("log(-1)", E(-1.0), nan_);
  special("log(inf)", E(inf), inf); special("log(-inf)", E(-inf), nan_); special("log(nan)", E(nan_), nan_);
  special("log(least)", E(0x1p-1074), -0x1.74385446d71c3p+9); special("log(largest)", E(0x1.fffffffffffffp+1023), 0x1.62e42fefa39efp+9);
#define P blade_bm_scalar_pow
  { const double v[] = { 0.0, -0.0, 1.0, -1.0, inf, -inf, nan_, 2.0, 0.5, -2.0, -0.5, 3.0, -3.0, 4.0, 0x1p53, -0x1p53, 0x1.8p52, 0x1p-1074, -0x1p-1074, 1e300, -1e300, 1e-300, 0x1.fffffffffffffp-1, 0x1.0000000000001p0 };
    const int nv = sizeof v / sizeof v[0];     /* where C fixes the value, the C library's pow has it too */
    for (int i = 0; i < nv; i++) for (int j = 0; j < nv; j++) {
      const double w = pow(v[i], v[j]);
      if (w == w && w - w == 0 && w != 0 && fabs(w) != 1.0) { if (fabs(P(v[i], v[j]) - w) > 2 * ulp_of(w)) special("pow, finite", P(v[i], v[j]), w); }
      else special("pow, fixed by C", P(v[i], v[j]), w); } }
  /* the fused multiply-add in integers, against the instruction (or a C library that is known to be right) */
#if defined(__FMA__) || defined(__aarch64__) || defined(__GLIBC__)
  state = 79;
  for (int i = 0; i < 3000000; i++) {
    double a = argument(1, 0), b = argument(1, 0), c = argument(1, 0);
    if (i % 3 == 1) { a = argument(-2, 2); b = argument(-2, 2); c = -a * b * argument(0.9999999, 1.0000001); }
    if (i % 3 == 2) { a = ldexp(argument(-2, 2), -500); b = ldexp(argument(-2, 2), -(int)(next() % 40) - 520); c = ldexp(argument(-2, 2), -(int)(next() % 60) - 1015); }
    special("fma in integers", blade_bm_softfma(a, b, c), fma(a, b, c));
    if (bad > 20) break; }
#endif
  state = 78;
  for (int i = 0; i < 1000000; i++) {
    double x = argument(1, 0);
    special("pow(x, 0)", P(x, 0.0), 1.0); special("pow(x, 1)", P(x, 1.0), x); special("pow(1, x)", P(1.0, x), 1.0);
    if (bad > 20) break; }
  for (int i = 0; i < 53; i++) special("pow(2, i)", P(2.0, i), (double)(1ll << i));
  special("10^3", P(10.0, 3.0), 1000.0); special("4^0.5", P(4.0, 0.5), 2.0); special("(-2)^3", P(-2.0, 3.0), -8.0);
#undef E
#define E blade_bm_scalar_sin
  special("sin(0)", E(0.0), 0.0); special("sin(-0)", E(-0.0), -0.0); special("sin(inf)", E(inf), nan_); special("sin(-inf)", E(-inf), nan_);
  special("sin(nan)", E(nan_), nan_); special("sin(5e-324)", E(0x1p-1074), 0x1p-1074); special("sin(-1e-310)", E(-1e-310), -1e-310);
#undef E
#define E blade_bm_scalar_cos
  special("cos(0)", E(0.0), 1.0); special("cos(-0)", E(-0.0), 1.0); special("cos(inf)", E(inf), nan_); special("cos(nan)", E(nan_), nan_);
  special("cos(1e-9)", E(1e-9), 1.0);
  /* the double nearest to a multiple of pi/2, relative to its size: 6381956970095103 * 2^797 */
  special("cos(hard)", E(0x1.6ac5b262ca1ffp+849), (double)Q(cos)((quad)0x1.6ac5b262ca1ffp+849));
  state = 77;
  for (int i = 0; i < 1000000; i++) {
    double x = i & 1 ? argument(1, 0) : argument(0, 1000);
    special("sin(-x)", blade_bm_scalar_sin(-x), -blade_bm_scalar_sin(x)); special("cos(-x)", E(-x), E(x));
    if (bad > 20) break; }
done:
  printf("BLADE MATH TESTS: %s\n", bad ? "FAILED" : "all as stated");
  return bad != 0; }

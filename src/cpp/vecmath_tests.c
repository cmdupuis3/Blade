/* Every vector entry of blade_vecmath.h against the scalar libm, cell by cell, bit by bit: moderate and wide arguments,
 * arguments near 1, any bit pattern, tiny ones, neighbours of the multiples of pi/2, zeros, infinities and NaN.
 * tests/LinAlgTests.fs, runVectorMathTests, builds it in both contraction modes and runs it twice: as the machine is
 * (the check at start must accept, where the target has the bodies), and with GLIBC_TUNABLES taking the FMA variants of
 * libm away, whose bits are others: then the check must refuse and every lane must still give the scalar bits. */
#include <stdio.h>
#include <stdlib.h>
#include <math.h>
#define DECL1(f) extern double blade_libm_##f(double) __asm__(#f) __attribute__((const, nothrow));
DECL1(exp) DECL1(log) DECL1(sin) DECL1(cos) DECL1(tanh) DECL1(sinh) DECL1(cosh) DECL1(log10) DECL1(atan)
extern double blade_libm_pow(double, double) __asm__("pow") __attribute__((const, nothrow));
extern double blade_libm_atan2(double, double) __asm__("atan2") __attribute__((const, nothrow));
#define BLADE_VEC_EXP
#define BLADE_VEC_LOG
#define BLADE_VEC_SIN
#define BLADE_VEC_COS
#define BLADE_VEC_POW
#define BLADE_VEC_TANH
#define BLADE_VEC_SINH
#define BLADE_VEC_COSH
#define BLADE_VEC_LOG10
#define BLADE_VEC_ATAN
#define BLADE_VEC_ATAN2
#define BLADE_VECMATH_CLANG
#include "blade_vecmath.h"
#if !defined(BLADE_VECMATH_ON)
int main(void) { puts("VECTOR MATH TESTS: no vector bodies on this target"); return 0; }
#else
static uint64_t st = 88172645463325252ull;
static uint64_t u64(void) { st ^= st << 13; st ^= st >> 7; st ^= st << 17; return st; }
static double u01(void) { return (u64() >> 11) * 0x1p-53; }
/* an argument of regime k: moderate, wide, near 1, any bit pattern, small, near a multiple of pi/2 */
static double arg(int k) {
  switch (k) {
    case 0: return 14 * u01() - 7; case 1: return 1600 * u01() - 800; case 2: return 0.9 + 0.25 * u01();
    case 3: { uint64_t b = u64(); double d; memcpy(&d, &b, 8); return d; }
    case 4: return (u01() - 0.5) * exp2(-60 * u01()); case 5: return (double)(u64() % 2000000) * 1.5707963267948966 + (u01() - 0.5) * exp2(-40 * u01());
    default: { static const double s[8] = {0.0, -0.0, INFINITY, -INFINITY, NAN, 0x1p-1074, -0x1p-1022, 1.0}; return s[u64() % 8]; } } }
static int same(double a, double b) { return (a != a && b != b) || memcmp(&a, &b, 8) == 0; }
static long bad, cells;
static void miss(const char* f, double x, double y, double g, double w) { if (bad++ < 20) printf("%s(%a, %a) = %a, scalar %a\n", f, x, y, g, w); }
int main(int argc, char** argv) {
  long n = argc > 1 ? atol(argv[1]) : 100000;
  printf("accepted: exp %d log %d sin %d cos %d pow %d tanh %d sinh %d cosh %d log10 %d atan %d atan2 %d\n", blade_bvm_exp_ok, blade_bvm_log_ok, blade_bvm_sin_ok, blade_bvm_cos_ok, blade_bvm_pow_ok,
         blade_bvm_tanh_ok, blade_bvm_sinh_ok, blade_bvm_cosh_ok, blade_bvm_log10_ok, blade_bvm_atan_ok, blade_bvm_atan2_ok);
  for (long r = 0; r < n; r++) {
    double x[8], y[8], m[8]; int kx = u64() % 7, ky = u64() % 7; unsigned bits = u64() & 255;
    for (int i = 0; i < 8; i++) { x[i] = arg(kx); y[i] = arg(ky); uint64_t b = (bits >> i & 1) ? ~0ull : 0; memcpy(&m[i], &b, 8); }
    blade_bvm4_v X, Y, M, Z; memcpy(&X, x, 32); memcpy(&Y, y, 32); memcpy(&M, m, 32); blade_bvm2_v X2, Y2, M2, Z2; memcpy(&X2, x, 16); memcpy(&Y2, y, 16); memcpy(&M2, m, 16);
#define ONE(f, call4, call4m, call2, call2m, want) \
    Z = call4; for (int i = 0; i < 4; i++) { cells++; double w = want; if (!same(Z[i], w)) miss(#f, x[i], y[i], Z[i], w); } \
    Z = call4m; for (int i = 0; i < 4; i++) if (bits >> i & 1) { double w = want; if (!same(Z[i], w)) miss(#f " masked", x[i], y[i], Z[i], w); } \
    Z2 = call2; for (int i = 0; i < 2; i++) { double w = want; if (!same(Z2[i], w)) miss(#f " two", x[i], y[i], Z2[i], w); } \
    Z2 = call2m; for (int i = 0; i < 2; i++) if (bits >> i & 1) { double w = want; if (!same(Z2[i], w)) miss(#f " two masked", x[i], y[i], Z2[i], w); }
#define F1(f) ONE(f, blade_vm_##f##4(X), blade_vm_##f##4m(X, M), blade_vm_##f##2(X2), blade_vm_##f##2m(X2, M2), blade_libm_##f(x[i]))
    F1(exp) F1(log) F1(sin) F1(cos) F1(tanh) F1(sinh) F1(cosh) F1(log10) F1(atan)
#define F2(f) ONE(f, blade_vm_##f##4(X, Y), blade_vm_##f##4m(X, Y, M), blade_vm_##f##2(X2, Y2), blade_vm_##f##2m(X2, Y2, M2), blade_libm_##f(x[i], y[i]))
    F2(pow) F2(atan2)
#if defined(__AVX512F__)
    blade_bvm8_v X8, Y8, Z8; memcpy(&X8, x, 64); memcpy(&Y8, y, 64);
#define F8(f, call, callm, want) \
    Z8 = call; for (int i = 0; i < 8; i++) { double w = want; if (!same(Z8[i], w)) miss(#f " eight", x[i], y[i], Z8[i], w); } \
    Z8 = callm; for (int i = 0; i < 8; i++) if (bits >> i & 1) { double w = want; if (!same(Z8[i], w)) miss(#f " eight masked", x[i], y[i], Z8[i], w); }
#define E1(f) F8(f, blade_vm_##f##8(X8), blade_vm_##f##8m(X8, bits), blade_libm_##f(x[i]))
    E1(exp) E1(log) E1(sin) E1(cos) E1(tanh) E1(sinh) E1(cosh) E1(log10) E1(atan)
#define E2(f) F8(f, blade_vm_##f##8(X8, Y8), blade_vm_##f##8m(X8, Y8, bits), blade_libm_##f(x[i], y[i]))
    E2(pow) E2(atan2)
#endif
  }
  printf("VECTOR MATH TESTS: %ld differing cells of %ld\n", bad, cells); return bad != 0; }
#endif

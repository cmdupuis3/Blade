/* The math functions with a vector form, for the LLVM lane.
 *
 * The emitted `.ll` calls blade_libm_<fn> where the C++ lane calls
 * blade_libm::<fn>. The call names the vector functions of blade_vecmath.h as
 * its vector forms, so clang may vectorize a loop that makes it; the bits are
 * those of the platform's scalar function (blade_vecmath.h says how, and checks
 * it at start). This file holds those functions and the scalar ones.
 *
 * The scalar function has a name of its own because clang computes a call of
 * `exp` with a constant argument itself, with the libm it was built with; the
 * value is the platform's at run time (docs/formalism.md section 2.4).
 *
 * Compiled by Build.buildLlvmVecmathObject with one BLADE_VEC_<FN> per function
 * the program calls, and never with -ffp-contract=fast. */
#include <math.h>
#define BLADE_VECMATH_CLANG 1
#include "blade_vecmath.h"

/* Blade's own functions (blade_own_<fn>, scalar and vector) under -DBLADE_VEC_OWN_<FN>. */
#if defined(BLADE_VEC_OWN_EXP)
#define BLADE_MATH_EXP
#endif
#if defined(BLADE_VEC_OWN_LOG)
#define BLADE_MATH_LOG
#endif
#if defined(BLADE_VEC_OWN_SIN)
#define BLADE_MATH_SIN
#endif
#if defined(BLADE_VEC_OWN_COS)
#define BLADE_MATH_COS
#endif
#if defined(BLADE_VEC_OWN_POW)
#define BLADE_MATH_POW
#endif
#include "blade_math.h"

#define BLADE_SCALAR1(fn) double blade_libm_##fn(double x) { return fn(x); }
#if defined(BLADE_VEC_EXP)
BLADE_SCALAR1(exp)
#endif
#if defined(BLADE_VEC_LOG)
BLADE_SCALAR1(log)
#endif
#if defined(BLADE_VEC_LOG10)
BLADE_SCALAR1(log10)
#endif
#if defined(BLADE_VEC_SIN)
BLADE_SCALAR1(sin)
#endif
#if defined(BLADE_VEC_COS)
BLADE_SCALAR1(cos)
#endif
#if defined(BLADE_VEC_TANH)
BLADE_SCALAR1(tanh)
#endif
#if defined(BLADE_VEC_SINH)
BLADE_SCALAR1(sinh)
#endif
#if defined(BLADE_VEC_COSH)
BLADE_SCALAR1(cosh)
#endif
#if defined(BLADE_VEC_ATAN)
BLADE_SCALAR1(atan)
#endif
#if defined(BLADE_VEC_ATAN2)
double blade_libm_atan2(double y, double x) { return atan2(y, x); }
#endif
#if defined(BLADE_VEC_POW)
double blade_libm_pow(double x, double y) { return pow(x, y); }
#endif

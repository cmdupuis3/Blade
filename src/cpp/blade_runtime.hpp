// Blade runtime error support: shadow call stack + panic, plus the scalar
// math the interpreter cannot borrow from libm (lgamma, digamma). Host-only;
// device compilation sees no-op stubs.
//
// The shadow call stack is a thread_local array of Frames (correct under
// OpenMP) pushed/popped by an RAII Scope at each Blade function-body entry
// (BLADE_FRAME), or by the failure site itself where only the body's own
// sites can fail (panic_in). On failure, blade_rt::panic prints an `error[BLxxxx]:`
// line, the failing source location (when carried), and the Blade call
// stack (innermost first), then ends the process with status 1 -- once, even
// when several OpenMP workers fail together (see panic).
//
// __CUDA_ARCH__ is defined ONLY during nvcc's device passes: host passes get
// the real implementation, device passes get a no-op BLADE_FRAME macro and
// no blade_rt symbols.
#pragma once
#include <iostream>
#include <cstdlib>
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <cstring>
#include <atomic>
#include <type_traits>
#include <locale>
#include <initializer_list>
#include <functional>
#include <sstream>
#include <string>
#include <vector>
#include "blade_first_index.hpp"  // unique, intersect, union, group_keys
#include "blade_shortest.h"  // the display print form's float spelling (P3-26)
#if !defined(__CUDA_ARCH__)
// ---- AddressSanitizer builds (--memcheck, GCC and clang) ------------------
// LeakSanitizer (Linux) would report every module-level binding, leaked by
// design, and turn a clean exit into a failure; blade_memcheck.hpp's report
// does the leak accounting. ASAN_OPTIONS=detect_leaks=1 brings it back.
#if defined(__SANITIZE_ADDRESS__)
#  define BLADE_ASAN_BUILD 1
#elif defined(__has_feature)
#  if __has_feature(address_sanitizer)
#    define BLADE_ASAN_BUILD 1
#  endif
#endif
#if defined(BLADE_ASAN_BUILD) && !defined(_MSC_VER)
extern "C" __attribute__((used, weak)) const char* __asan_default_options() { return "detect_leaks=0"; }
#endif
// ---- libm, evaluated at RUN TIME (docs/formalism.md section 2.4) ----------
//
// The contract: a transcendental intrinsic's value is the PLATFORM libm's,
// computed when the program runs -- the value the interpreter gets by
// P/Invoking the same library (src/Interp/Numerics.fs, mathBackend). g++
// broke that on constant arguments: `std::sin(7.35615)` is the builtin
// `sin`, which g++ folds at compile time through MPFR (correctly rounded),
// and ucrt's sin is 1 ulp off there, so `(sin(7.35615) - 0.87862006801244397)
// * 1e17` printed 0 compiled and 11.1 interpreted -- and a literal disagreed
// with the same value routed through an array inside ONE executable.
//
// The mechanism: each function is re-declared under a Blade-owned C name
// whose ASSEMBLER name is the libm symbol. g++ recognizes builtins by the
// declared identifier, so `blade_libm_sin` is never folded, sincos-combined
// or strength-reduced -- but it is declared `const`, so the optimizer still
// hoists a loop-invariant call and shares a repeated one, which
// -fno-builtin-sin (the flag alternative) would have lost along with the
// fold. `const` asserts no errno write: the same promise -fno-math-errno
// already makes for every build. __USER_LABEL_PREFIX__ keeps the symbol
// right where C symbols carry a leading underscore.
//
// Overloads fix the OPERAND domain, which libstdc++ leaves to builtins: its
// float and integral std::sin overloads are inline wrappers over
// __builtin_sinf / __builtin_sin, which no flag reaches. Here a Float32
// operand is evaluated by the double function and rounded ONCE to float (the
// interpreter rounds the same way), and an integral one widens to double.
// sqrt/floor/ceil/fabs/fma are NOT routed here: they are correctly rounded,
// so a compile-time fold IS the run-time value, and sqrt must stay the
// builtin the vectorizer knows.
//
// MSVC (the nvcc host compiler, the ASan fallback) has no asm labels; there
// the names forward to std::, and folding is whatever cl.exe does (the
// documented exception).
//
// COMPLEX intrinsics are inside the contract too (below the real ones): the
// <complex> functions forward to __builtin_cexp & co., which g++ folds through
// MPC on a constant operand exactly as it folds the real builtins through
// MPFR -- measured: a constant atan(0.5i) came out 1 ulp off the library's
// run-time value. The same asm-label barrier binds the C99 complex functions
// (cexp, clog, csqrt, csin, ..., catan, cpow) under Blade-owned names.
#include <complex>
#if defined(__GNUC__)
#define BLADE_LIBM_STR2(x) #x
#define BLADE_LIBM_STR(x) BLADE_LIBM_STR2(x)
#define BLADE_LIBM_SYM(n) BLADE_LIBM_STR(__USER_LABEL_PREFIX__) #n
#define BLADE_LIBM_DECL1(n) \
  extern "C" double blade_libm_##n(double) __asm__(BLADE_LIBM_SYM(n)) __attribute__((const, nothrow));
#define BLADE_LIBM_DECL2(n) \
  extern "C" double blade_libm_##n(double, double) __asm__(BLADE_LIBM_SYM(n)) __attribute__((const, nothrow));
#else
#define BLADE_LIBM_DECL1(n) inline double blade_libm_##n(double x) { return std::n(x); }
#define BLADE_LIBM_DECL2(n) inline double blade_libm_##n(double a, double b) { return std::n(a, b); }
#endif
BLADE_LIBM_DECL1(exp) BLADE_LIBM_DECL1(log) BLADE_LIBM_DECL1(log10)
BLADE_LIBM_DECL1(sin) BLADE_LIBM_DECL1(cos) BLADE_LIBM_DECL1(tan)
BLADE_LIBM_DECL1(sinh) BLADE_LIBM_DECL1(cosh) BLADE_LIBM_DECL1(tanh)
BLADE_LIBM_DECL1(asin) BLADE_LIBM_DECL1(acos) BLADE_LIBM_DECL1(atan)
BLADE_LIBM_DECL1(erf) BLADE_LIBM_DECL1(log2) BLADE_LIBM_DECL1(log1p) BLADE_LIBM_DECL1(expm1)
BLADE_LIBM_DECL2(atan2) BLADE_LIBM_DECL2(pow) BLADE_LIBM_DECL2(hypot)
// The emitted spelling: blade_libm::sin(x). double -> double; float ->
// float, rounded once; any other arithmetic operand (the integral ones)
// widens to double. A non-template exact match beats the template, so the
// template only ever catches what the two plain overloads do not.
namespace blade_libm {
#define BLADE_LIBM_WRAP1(n)                                                     \
  inline double n(double x) { return blade_libm_##n(x); }                       \
  inline float n(float x) { return static_cast<float>(blade_libm_##n(x)); }     \
  template <typename T> inline double n(T x) { return blade_libm_##n(static_cast<double>(x)); }
#define BLADE_LIBM_WRAP2(n)                                                               \
  inline double n(double a, double b) { return blade_libm_##n(a, b); }                    \
  inline float n(float a, float b) { return static_cast<float>(blade_libm_##n(a, b)); }  \
  template <typename A, typename B> inline double n(A a, B b) {                           \
    return blade_libm_##n(static_cast<double>(a), static_cast<double>(b)); }
  BLADE_LIBM_WRAP1(exp) BLADE_LIBM_WRAP1(log) BLADE_LIBM_WRAP1(log10)
  BLADE_LIBM_WRAP1(sin) BLADE_LIBM_WRAP1(cos) BLADE_LIBM_WRAP1(tan)
  BLADE_LIBM_WRAP1(sinh) BLADE_LIBM_WRAP1(cosh) BLADE_LIBM_WRAP1(tanh)
  BLADE_LIBM_WRAP1(asin) BLADE_LIBM_WRAP1(acos) BLADE_LIBM_WRAP1(atan)
  BLADE_LIBM_WRAP1(erf) BLADE_LIBM_WRAP1(log2) BLADE_LIBM_WRAP1(log1p) BLADE_LIBM_WRAP1(expm1)
  BLADE_LIBM_WRAP2(atan2) BLADE_LIBM_WRAP2(hypot)
#undef BLADE_LIBM_WRAP1
#undef BLADE_LIBM_WRAP2
}

// ---- complex intrinsics, evaluated at RUN TIME (same contract) -------------
//
// complex<double>: the C99 function itself (cexp, clog, csqrt, csin, ccos,
// ctan, csinh, ccosh, ctanh, casin, cacos, catan, cpow), bound by asm label
// so g++ never sees a builtin -- the value std::exp(complex) & co. compute at
// run time (libstdc++ forwards them to exactly these), minus the fold.
// Marshalled through __real__/__imag__, not libstdc++'s __rep(), so libc++
// (the clang64 memcheck profile) takes the same path.
//
// complex<float>: evaluated in double and each component rounded ONCE to
// float, the rule the real Float32 overloads follow (and the interpreter's
// complex arithmetic, which is double throughout).
//
// pow: the three libstdc++ overloads Blade's `^` reaches, re-spelled over the
// barrier functions with the libstdc++ algorithm unchanged --
//   pow(complex, complex) = cpow
//   pow(complex, real)    = x real & > 0 ? pow(re, y)
//                           : polar(exp(y * log(x).re), y * log(x).im)
//   pow(real, complex)    = x > 0 ? polar(pow(x, y.re), y.im * log(x))
//                           : cpow(complex(x), y)
// with polar(r, t) = (r * cos(t), r * sin(t)). Codegen casts an integer
// operand to the component type first, which is where libstdc++'s
// __promote_2 overload sends it too.
#if defined(__GNUC__)
#define BLADE_CLIBM_DECL1(n) \
  extern "C" __complex__ double blade_libm_c##n(__complex__ double) __asm__(BLADE_LIBM_SYM(c##n)) __attribute__((const, nothrow));
BLADE_CLIBM_DECL1(exp) BLADE_CLIBM_DECL1(log) BLADE_CLIBM_DECL1(sqrt)
BLADE_CLIBM_DECL1(sin) BLADE_CLIBM_DECL1(cos) BLADE_CLIBM_DECL1(tan)
BLADE_CLIBM_DECL1(sinh) BLADE_CLIBM_DECL1(cosh) BLADE_CLIBM_DECL1(tanh)
BLADE_CLIBM_DECL1(asin) BLADE_CLIBM_DECL1(acos) BLADE_CLIBM_DECL1(atan)
extern "C" __complex__ double blade_libm_cpow(__complex__ double, __complex__ double) __asm__(BLADE_LIBM_SYM(cpow)) __attribute__((const, nothrow));
#undef BLADE_CLIBM_DECL1
namespace blade_libm {
  inline __complex__ double c99_(std::complex<double> z) {
    __complex__ double c; __real__ c = z.real(); __imag__ c = z.imag(); return c; }
  inline std::complex<double> cxx_(__complex__ double c) {
    return std::complex<double>(__real__ c, __imag__ c); }
#define BLADE_CLIBM_WRAP1(n) \
  inline std::complex<double> n(std::complex<double> z) { return cxx_(blade_libm_c##n(c99_(z))); }
  BLADE_CLIBM_WRAP1(exp) BLADE_CLIBM_WRAP1(log) BLADE_CLIBM_WRAP1(sqrt)
  BLADE_CLIBM_WRAP1(sin) BLADE_CLIBM_WRAP1(cos) BLADE_CLIBM_WRAP1(tan)
  BLADE_CLIBM_WRAP1(sinh) BLADE_CLIBM_WRAP1(cosh) BLADE_CLIBM_WRAP1(tanh)
  BLADE_CLIBM_WRAP1(asin) BLADE_CLIBM_WRAP1(acos) BLADE_CLIBM_WRAP1(atan)
#undef BLADE_CLIBM_WRAP1
  inline std::complex<double> pow(std::complex<double> x, std::complex<double> y) {
    return cxx_(blade_libm_cpow(c99_(x), c99_(y))); }
}
#else
namespace blade_libm {
#define BLADE_CLIBM_WRAP1(n) \
  inline std::complex<double> n(std::complex<double> z) { return std::n(z); }
  BLADE_CLIBM_WRAP1(exp) BLADE_CLIBM_WRAP1(log) BLADE_CLIBM_WRAP1(sqrt)
  BLADE_CLIBM_WRAP1(sin) BLADE_CLIBM_WRAP1(cos) BLADE_CLIBM_WRAP1(tan)
  BLADE_CLIBM_WRAP1(sinh) BLADE_CLIBM_WRAP1(cosh) BLADE_CLIBM_WRAP1(tanh)
  BLADE_CLIBM_WRAP1(asin) BLADE_CLIBM_WRAP1(acos) BLADE_CLIBM_WRAP1(atan)
#undef BLADE_CLIBM_WRAP1
  inline std::complex<double> pow(std::complex<double> x, std::complex<double> y) { return std::pow(x, y); }
}
#endif
namespace blade_libm {
  inline std::complex<double> polar_(double r, double t) {
    return std::complex<double>(r * blade_libm_cos(t), r * blade_libm_sin(t)); }
  inline std::complex<double> pow(std::complex<double> x, double y) {
    if (x.imag() == 0.0 && x.real() > 0.0) return std::complex<double>(blade_libm_pow(x.real(), y));
    std::complex<double> t = blade_libm::log(x);
    return polar_(blade_libm_exp(y * t.real()), y * t.imag()); }
  inline std::complex<double> pow(double x, std::complex<double> y) {
    return x > 0.0 ? polar_(blade_libm_pow(x, y.real()), y.imag() * blade_libm_log(x))
                   : blade_libm::pow(std::complex<double>(x), y); }
  // complex<float>: double evaluation, each component rounded once.
  inline std::complex<float> narrow_(std::complex<double> r) {
    return std::complex<float>(static_cast<float>(r.real()), static_cast<float>(r.imag())); }
#define BLADE_CLIBM_WRAPF(n) \
  inline std::complex<float> n(std::complex<float> z) { return narrow_(n(std::complex<double>(z))); }
  BLADE_CLIBM_WRAPF(exp) BLADE_CLIBM_WRAPF(log) BLADE_CLIBM_WRAPF(sqrt)
  BLADE_CLIBM_WRAPF(sin) BLADE_CLIBM_WRAPF(cos) BLADE_CLIBM_WRAPF(tan)
  BLADE_CLIBM_WRAPF(sinh) BLADE_CLIBM_WRAPF(cosh) BLADE_CLIBM_WRAPF(tanh)
  BLADE_CLIBM_WRAPF(asin) BLADE_CLIBM_WRAPF(acos) BLADE_CLIBM_WRAPF(atan)
#undef BLADE_CLIBM_WRAPF
  inline std::complex<float> pow(std::complex<float> x, std::complex<float> y) {
    return narrow_(pow(std::complex<double>(x), std::complex<double>(y))); }
  inline std::complex<float> pow(std::complex<float> x, float y) {
    return narrow_(pow(std::complex<double>(x), static_cast<double>(y))); }
  inline std::complex<float> pow(float x, std::complex<float> y) {
    return narrow_(pow(static_cast<double>(x), std::complex<double>(y))); }
}

// ---- Complex64 `*` and `/` (round 6): Blade's OWN algorithms over plain
// float operations, so the interpreter (Numerics.c64Mul / c64Div) and this
// lane agree bit for bit by construction under BLADE_FP_CONTRACT=off --
// libgcc's __mulsc3 / __divsc3 (NaN recovery, scaling, a double-precision
// intermediate in newer GCCs) are not reproduced. Complex128 keeps libgcc's.
//   mul: (a + bi)(c + di) = (ac - bd) + (ad + bc)i, each product rounded.
//   div: Smith's algorithm -- scale by the larger of |c|, |d|.
// Panic-free (blade_arith is in codegen's panicFreeNamespaces).
namespace blade_arith {
  inline std::complex<float> c64_mul(std::complex<float> x, std::complex<float> y) {
    const float a = x.real(), b = x.imag(), c = y.real(), d = y.imag();
    const float ac = a * c, bd = b * d, ad = a * d, bc = b * c;
    return std::complex<float>(ac - bd, ad + bc);
  }
  // Complex128: libgcc's product (__muldc3), with its Annex-G recovery of infinities. blade_quiet::c128_mul is the
  // product without the recovery, which a loop can vectorize.
  inline std::complex<double> c128_mul(std::complex<double> x, std::complex<double> y) { return x * y; }
  inline std::complex<float> c64_div(std::complex<float> x, std::complex<float> y) {
    const float a = x.real(), b = x.imag(), c = y.real(), d = y.imag();
    if (std::fabs(c) >= std::fabs(d)) {
      const float r = d / c;
      const float den = c + d * r;
      return std::complex<float>((a + b * r) / den, (b - a * r) / den);
    } else {
      const float r = c / d;
      const float den = c * r + d;
      return std::complex<float>((a * r + b) / den, (b * r - a) / den);
    }
  }
}

// The PANIC-FREE half of the arithmetic contract (docs/formalism.md section
// 2.4). Nothing in this namespace may reach blade_rt::panic: codegen lists
// `blade_arith::` in panicFreeNamespaces, so a kernel that calls only these
// keeps its shadow frame elided. The faulting forms live in blade_rt below.
namespace blade_arith {
  // `min` and `max`: IEEE 754-2019 minimum / maximum on floats. A NaN operand
  // gives NaN (never the other operand, as fmin and `a < b ? a : b` do), and
  // -0.0 is below 0.0, so the operands commute exactly and a fold may take them
  // in any order. Two equal floats have one bit pattern unless they are zeros,
  // where `|` keeps a sign and `&` drops it. No branch: a loop vectorizes it.
  // T is written at each call (an integer keeps its width). The interpreter's
  // twin is Blade.RealFns; the LLVM lane calls llvm.minimum / llvm.maximum.
  template <typename T, bool Max> inline T pick_(T a, T b) {
    if constexpr (std::is_floating_point_v<T>) {
      using U = std::conditional_t<sizeof(T) == 8, uint64_t, uint32_t>;
      U x, y; T zero;
      std::memcpy(&x, &a, sizeof x); std::memcpy(&y, &b, sizeof y);
      x = Max ? (x & y) : (x | y);
      std::memcpy(&zero, &x, sizeof zero);
      const bool first = Max ? a > b : a < b, second = Max ? b > a : b < a;
      return first ? a : second ? b : a == b ? zero : a + b;
    } else {
      return (Max ? b > a : b < a) ? b : a;
    }
  }
  template <typename T> inline T minimum(T a, T b) { return pick_<T, false>(a, b); }
  template <typename T> inline T maximum(T a, T b) { return pick_<T, true>(a, b); }
  // `sign`: 1, -1, or the number itself where it is a zero or a NaN.
  inline double sign(double x) { return x > 0.0 ? 1.0 : x < 0.0 ? -1.0 : x; }
  inline float sign(float x) { return x > 0.0f ? 1.0f : x < 0.0f ? -1.0f : x; }
  template <typename T> inline double sign(T x) { return sign(static_cast<double>(x)); }

  // Float64(x) of an Int64: the correctly rounded conversion, spelled so a
  // vectorizer can widen it. AVX2 has no packed int64 -> double instruction
  // (that is AVX-512DQ's vcvtqq2pd), and g++ will not vectorize a loop that
  // holds one -- it does not narrow by value range either -- so a domain fold
  // computing `Float64(i - j)` per cell stayed scalar (bench gap G30). Split
  // v = hi * 2^32 + lo with hi the signed high word and lo the unsigned low
  // word: hi converts through the packed int32 form, lo through the 2^52
  // magic-exponent bit pattern (exact: lo < 2^32 < 2^52), hi * 2^32 is exact,
  // so the one addition (or the fma a contracting build makes of it) rounds the
  // exact value v once -- bit for bit what cvtsi2sd returns, in every rounding
  // mode. With AVX-512DQ the plain conversion vectorizes and is used as is.
  // Codegen calls it ONLY in a closed-form domain's cell code (the domain map
  // kernel and what it calls; CodeGenExprSupport, "WHERE Float64(x)"): in
  // scalar code the split costs ~6 instructions over one cvtsi2sd for the same
  // double (+27% on an integer generator loop), so everywhere else codegen
  // keeps static_cast<double>.
  inline double i64_to_f64(int64_t v) {
#if defined(__AVX512DQ__)
    return static_cast<double>(v);
#else
    const uint64_t u = static_cast<uint64_t>(v);
    const double hi = static_cast<double>(static_cast<int32_t>(static_cast<uint32_t>(u >> 32)));
    const uint64_t lo_bits = (u & 0xFFFFFFFFull) | 0x4330000000000000ull;
    double lo;
    std::memcpy(&lo, &lo_bits, sizeof lo);
    return hi * 4294967296.0 + (lo - 4503599627370496.0);
#endif
  }
  // b^e for e >= 0, exact modulo 2^w: square-and-multiply in the UNSIGNED
  // type, whose wraparound is defined, then back to T -- the two's-complement
  // residue every lane computes (any multiplication order gives the same
  // residue, so the interpreter's loop need not match this one step for
  // step). 0^0 = 1. A literal exponent constant-propagates: ipow_nn64(b, 2)
  // inlines to b * b.
  template <typename T> inline T ipow_nn(T b, uint64_t e) {
    using U = std::make_unsigned_t<T>;
    U r = 1, x = static_cast<U>(b);
    uint64_t n = e;
    while (n != 0) {
      if (n & 1u) r = static_cast<U>(r * x);
      x = static_cast<U>(x * x);
      n >>= 1;
    }
    return static_cast<T>(r);
  }
  // Real `^`: the platform libm's pow, except that an exponent of exactly 2
  // is x * x -- one correctly rounded multiply, and what a literal `x ^ 2`
  // constant-propagates to, so the idiom costs no call (g++ used to get the
  // same product by folding pow(x, 2.0) as a builtin; blade_libm_pow, which
  // keeps every OTHER pow call honest, is not a builtin). The interpreter's
  // Numerics.realPow runs the same test on the value, so a non-literal 2
  // agrees too.
  inline double fpow(double x, double e) { return e == 2.0 ? x * x : blade_libm_pow(x, e); }
  // Rounded ONCE to float: the Float32 `^` (a double pow stored straight into a
  // float was an implicit narrowing, -Werror=float-conversion).
  inline float fpowf(double x, double e) { return static_cast<float>(fpow(x, e)); }
  // Real or complex base `^` an INTEGER exponent (formalism 2.4: the exponent
  // of `^` is polymorphic -- an integer one keeps the base's type and is
  // computed by repeated squaring, never by libm pow). libgcc's __powidf2 /
  // libstdc++'s pow(complex, int) algorithm over a 64-bit exponent: the
  // product starts at x for an odd exponent (else 1), and each later set bit
  // multiplies in the running square; a negative exponent is the reciprocal of
  // the positive power (1 / y, so 2.0 ^ -1074 is 1 / inf = 0). The SAME
  // sequence of IEEE multiplies in every lane -- Numerics.realPowInt /
  // complexPowInt in the interpreter, blade_fpowi in the LLVM shim,
  // StaticEval.floatPowInt at compile time -- so the lanes agree bit for bit
  // (no fast-math reassociation exists to reorder it). A literal exponent
  // constant-propagates to the multiply chain (`x ^ 2` is x * x).
  // fpown / cpown take the unsigned exponent (Nat32, Nat64), which is never
  // negative and may be past Int64's range.
  inline double fpown(double x, uint64_t n) {
    double y = (n & 1ULL) ? x : 1.0;
    while ((n >>= 1) != 0) {
      x = x * x;
      if (n & 1ULL) y = y * x;
    }
    return y;
  }
  inline double fpowi(double x, int64_t e) {
    return e < 0 ? 1.0 / fpown(x, 0ULL - static_cast<uint64_t>(e)) : fpown(x, static_cast<uint64_t>(e));
  }
  // Float32 base: evaluated in double and rounded ONCE to float, the fpowf rule.
  inline float fpowif(double x, int64_t e) { return static_cast<float>(fpowi(x, e)); }
  inline float fpownf(double x, uint64_t n) { return static_cast<float>(fpown(x, n)); }
  // Complex base: the same squaring over std::complex's multiply (libgcc's
  // __muldc3 semantics, which the interpreter's complexMul ports) and the
  // reciprocal through its divide (__divdc3, the interpreter's complexDiv).
  inline std::complex<double> cpown(std::complex<double> x, uint64_t n) {
    std::complex<double> y = (n & 1ULL) ? x : std::complex<double>(1.0, 0.0);
    while ((n >>= 1) != 0) {
      x = x * x;
      if (n & 1ULL) y = y * x;
    }
    return y;
  }
  inline std::complex<double> cpowi(std::complex<double> x, int64_t e) {
    return e < 0 ? std::complex<double>(1.0, 0.0) / cpown(x, 0ULL - static_cast<uint64_t>(e)) : cpown(x, static_cast<uint64_t>(e));
  }
  // Complex64: evaluated as Complex128, each component rounded once (the
  // blade_libm complex<float> rule).
  inline std::complex<float> cpowi(std::complex<float> x, int64_t e) {
    std::complex<double> r = cpowi(std::complex<double>(x), e);
    return std::complex<float>(static_cast<float>(r.real()), static_cast<float>(r.imag()));
  }
  inline std::complex<float> cpown(std::complex<float> x, uint64_t n) {
    std::complex<double> r = cpown(std::complex<double>(x), n);
    return std::complex<float>(static_cast<float>(r.real()), static_cast<float>(r.imag()));
  }
  // NON-template entry points are what codegen emits: the shadow-frame scan
  // (CodeGen.scanBodyCalls) reads `f<T>(` as a call through a value, which
  // would cost the kernel its frame elision.
  inline int64_t ipow_nn64(int64_t b, int64_t e) { return ipow_nn<int64_t>(b, e); }
  inline int32_t ipow_nn32(int32_t b, int64_t e) { return ipow_nn<int32_t>(b, e); }
  // The key table of an INTEGER EnumIdx (F5): a value of the type is a key
  // represented as its position, and an observation reads
  // `key_table<k0, k1, ...>::tab[p]` -- ONE static table per distinct key
  // list in the whole program (a template instantiation), read in O(1).
  // No call shape, so the frame-elision scan sees nothing to follow.
  template <int64_t... K> struct key_table { static constexpr int64_t tab[sizeof...(K)] = { K... }; };
}
namespace blade_rt {

// Do two runs of cells share no byte? A loop that writes one and reads the other may then run its cells in any
// order (CodeGenBinding.genForRangeBinding, the wide form of a gradient's pass).
template <typename A, typename B>
inline bool disjoint(const A* a, std::size_t na, const B* b, std::size_t nb) {
    const auto x = reinterpret_cast<std::uintptr_t>(a), y = reinterpret_cast<std::uintptr_t>(b);
    return x + na * sizeof(A) <= y || y + nb * sizeof(B) <= x;
}

  // sort(A, key)'s key order (docs/features/sql.md section 9; the
  // interpreter's F# `compare`): ascending under a TOTAL preorder -- every NaN
  // key before every other key and all NaNs tie, -0.0 and +0.0 tie, other keys
  // by `<`. A strict weak order, so std::stable_sort's result is unique (the
  // plain `<` with a NaN key was not one: its result was unspecified).
  template <class K> inline bool sort_key_less(const K& a, const K& b) {
    if constexpr (std::is_floating_point<K>::value) return a < b || (a != a && b == b);
    else return a < b;
  }
}
// The text a failure points at outlives the function that built it. A program ends
// there, so one buffer serves; in a library build several workers may fail at once.
#ifdef BLADE_LIBRARY
#define BLADE_PANIC_TEXT thread_local
#else
#define BLADE_PANIC_TEXT static
#endif
namespace blade_rt {
  struct Frame { const char* fn; const char* file; int line; };
  // 65 slots, not 64: slots 0..63 are the trace, slot 64 is a write-only
  // scratch sink for overflow frames (see Scope below). panic never reads it.
  inline thread_local Frame stack[65];
  inline thread_local int   depth = 0;
  struct Scope {
    Scope(const char* fn, const char* file, int line) {
      // BRANCHLESS on purpose: the obvious `if (depth < 64) stack[depth] = ...`
      // costs 13-27 ns PER ELEMENT in a loop over an inlined kernel. NOT the
      // emulated-TLS lookup (GCC hoists it out of the loop) -- it is the
      // branch on a value reloaded from TLS-opaque memory each iteration,
      // which the compiler cannot prove doesn't alias the user pool, forcing
      // a loop-carried load->branch->store->load chain. Clamping to a
      // scratch slot compiles to a `cmov` instead: ~0.02 ns/element.
      //
      // Observably IDENTICAL to the guarded form: slots 0..63 get the same
      // frames, overflow frames land in slot 64 (never read by panic). The
      // interpreter twin (src/Interp/Core.fs InterpState.FrameNames) pins
      // that window, staying correct.
      stack[depth < 64 ? depth : 64] = {fn, file, line};
      ++depth;
    }
    ~Scope() { --depth; }
  };
  // INVARIANT, load-bearing: the ONLY reader of the shadow stack, called
  // ONLY from generated code. resolveShadowFrames (CodeGen) omits the frame
  // for kernel bodies that reach no panic, from generated text alone, so a
  // panic call added to another runtime header would silently cost those
  // kernels their trace frame -- add one only with a matching
  // resolveShadowFrames rule (tripwire in tests/Test_Diagnostics.fs).
  // The failure that ended the run, for the run record (blade_run_record.hpp
  // reads these at exit): empty code = the program exited normally.
  inline const char* exit_code = "";
  inline const char* exit_message = "";
  // panic leaves through std::_Exit: no static destructors and no atexit
  // handlers -- tearing down iostreams, the OpenMP runtime or a provider
  // library under worker threads that are still running is what made the old
  // std::exit unsafe. What must still happen on the way out registers here
  // (during static initialization, which is single-threaded) and runs in
  // registration order: the run record's writer (blade_run_record.hpp) and a
  // netcdf program's library finalize (CodeGen.netcdfRegisterLines). A
  // private registry rather than at_quick_exit, which not every C++ runtime
  // Blade targets provides.
  inline void (*failure_exit_hooks[8])() = {};
  // Checked registration for mandatory resources. Existing callers retain
  // their void API; a new owner must not silently lose its exit cleanup.
  inline bool try_on_failure_exit(void (*f)()) {
    if (!f) return false;
    for (auto& h : failure_exit_hooks) if (!h) { h = f; return true; }
    return false;
  }
  inline void on_failure_exit(void (*f)()) {
    (void)try_on_failure_exit(f);
  }
  //
  // `panicking` is set by the FIRST panic. OpenMP workers routinely fail
  // together (every iteration of a parallel loop dividing by the same zero),
  // and exiting from several threads at once is undefined -- the old
  // std::exit ran the static destructors twice, concurrently. So exactly one
  // failure reports and exits; any other parks here until the process ends
  // under it (the atomic load is the forward-progress side effect an empty
  // spin would lack).
  inline std::atomic<int> panicking{0};
  [[noreturn]] inline void panic(const char* code, const char* msg,
                                 const char* file, int line) {
#ifdef BLADE_LIBRARY
    // A guest does not end its host: the entry point turns this into a status
    // (blade_library_entry.hpp). A failing omp worker's is caught in the worker
    // and rethrown after the join (CodeGenLibrary.fs).
    std::ostringstream where, trace;
    if (file && line > 0) where << file << ":" << line;
    for (int i = (depth < 64 ? depth : 64) - 1; i >= 0; --i) trace << stack[i].fn << "\n";
    throw blade_lib::Failure{ code, blade_lib::take_detail(msg), where.str(), trace.str() };
#else
    if (panicking.exchange(1) != 0) { for (;;) (void)panicking.load(); }
    exit_code = code;
    exit_message = msg;
    std::cerr << "error[" << code << "]: " << msg << "\n";
    if (file && line > 0) std::cerr << "  --> " << file << ":" << line << "\n";
    int d = depth < 64 ? depth : 64;
    for (int i = d - 1; i >= 0; --i) {
      std::cerr << "  at " << stack[i].fn;
      if (stack[i].file && stack[i].line > 0)
        std::cerr << " (" << stack[i].file << ":" << stack[i].line << ")";
      std::cerr << "\n";
    }
    // Everything printed before the failure is kept (std::exit flushed it
    // through the static destructors _Exit skips), then the hooks.
    std::cerr.flush();
    std::cout.flush();
    std::fflush(nullptr);
    for (auto h : failure_exit_hooks) if (h) h();
    std::fflush(nullptr);
    std::_Exit(1);
#endif
  }
  // A failure site that brings its function's frame with it. A body whose
  // only way to a panic is its own failure sites (nothing it calls reaches
  // one) opens no Scope: CodeGen.resolveShadowFrames writes each of its sites
  // as panic_in(<its frame>, ...), so the frame is pushed here, on the failing
  // path, and the calls that do not fail pay nothing for it. The trace is the
  // one the Scope gave: the callers' frames, then this one. The second and
  // last writer of the shadow stack, and like panic called ONLY from generated
  // code. Out of line and cold: inlined, its body grew every small function
  // that holds a site, and they stopped being inlined themselves (measured on
  // bench/rvsearch: half of what dropping the frames gained).
  [[noreturn]]
#if defined(__GNUC__) || defined(__clang__)
  __attribute__((noinline, cold))
#endif
  inline void panic_in(const char* fn, const char* code, const char* msg,
                                    const char* file, int line) {
    stack[depth < 64 ? depth : 64] = {fn, nullptr, 0};
    ++depth;
    panic(code, msg, file, line);
  }
  // The generated main's catch-all for a C++ exception. A runtime header
  // that must fail with a specific code (but may not call panic itself --
  // see the shadow-frame elision note in tests/Test_Diagnostics.fs) throws
  // a std exception whose what() starts "[BLnnnn] ": that code is reported
  // with the rest of the message. Anything else is BL8005, as before.
  [[noreturn]] inline void panic_exception(const std::exception& e) {
    static char code[8];
    const char* w = e.what();
    if (w && w[0] == '[' && w[1] == 'B' && w[2] == 'L' && w[7] == ']' && w[8] == ' ') {
      for (int i = 0; i < 6; ++i) code[i] = w[i + 1];
      code[6] = '\0';
      panic(code, w + 9, nullptr, 0);
    }
    panic("BL8005", w, nullptr, 0);
  }
  // The entry point a Blade-built DLL fails through (blade_dll_panic.hpp).
  // The DLL is its own image and must not carry a second copy of this
  // header's state, so the host binds this function into it at static
  // initialization (codegen's dllPanicBindLines) and a DLL-side failure runs
  // THIS executable's panic: its hooks, its run record, its single exit. No
  // trace frame is lost: a body that calls into a DLL names an extern "C"
  // symbol the shadow-frame analysis cannot follow, so it keeps its frame.
  [[noreturn]] inline void dll_panic(const char* code, const char* msg) {
    panic(code, msg, nullptr, 0);
  }
}

// ---- A stack overflow names its function (BL8017; TAILCALLS-OFF round) -------
//
// A runaway recursion ends in the OS's stack-overflow status (0xC00000FD),
// which no C++ code can catch, and `blade run` used to be able to say only
// that. The shadow stack above already knows WHERE: blade_rt::Scope records
// every frame it keeps, and once depth passes 64 the scratch slot stack[64]
// holds the MOST RECENT frame -- in a runaway recursion, the recursing
// function. So at program start (static initialization of the inline variable
// below: no emitted code changes, nothing added per call or per frame) a
// VECTORED exception handler is installed that, on EXCEPTION_STACK_OVERFLOW
// on the MAIN thread, writes ONE report to stderr with WriteFile (no iostream,
// no allocation, no TLS lookup: the main thread's stack / depth addresses are
// taken at install time), then returns EXCEPTION_CONTINUE_SEARCH, so the
// process still dies with 0xC00000FD and `blade run` adds only its note
// (Build.describeCrashExitAfter). SetThreadStackGuarantee reserves the stack
// the handler runs on. What it can tell:
//   - `in `f``: the innermost frame is a function still recursing (the
//     frame at slot 63 and the one in the scratch slot are the same function);
//   - `under `g``: the innermost RECORDED frame -- the recursing function's
//     own frame may have been resolved away (resolveShadowFrames keeps a frame
//     only where a panic is reachable), so g is a caller, not the culprit;
//   - nothing more when no frame is recorded (depth 0).
// Frames carry a NAME only (BLADE_FRAME(name, nullptr, 0)): no declaration
// line is available without changing every emitted body, so none is printed.
// Not covered, falling back to `blade run`'s exit-code report: an OpenMP worker
// or any other thread (the handler answers the main thread only, whose stack
// guarantee it set) and a CUDA program (nvcc host passes skip this block).
// POSIX has the same report from a SIGSEGV / SIGBUS handler on an alternate
// stack: the fault is the main thread's overflow when its address lies in the
// region the stack limit allows below the frame that installed the handler
// (the stack grows on demand, so an access inside it never faults), and the
// handler, reset on entry, returns to the same access, so the process still
// dies of the signal (exit 139). No report under an unlimited stack.
// The declarations are hand-written, as in blade_run_record.hpp: <windows.h>
// would drag its macros into every program; these redeclare the SDK's own
// entry points compatibly in either include order.
// AddressSanitizer (the --memcheck build) owns exception dispatch on Windows (it maps its shadow memory on
// demand from its own handler); a program built under it keeps the exit-code report instead.
#if defined(__SANITIZE_ADDRESS__) && !defined(BLADE_NO_STACK_REPORT)
#define BLADE_NO_STACK_REPORT 1
#endif
#if defined(__has_feature) && !defined(BLADE_NO_STACK_REPORT)
#if __has_feature(address_sanitizer)
#define BLADE_NO_STACK_REPORT 1
#endif
#endif
#if defined(_WIN32) && !defined(__CUDACC__) && !defined(BLADE_NO_STACK_REPORT)
struct _EXCEPTION_POINTERS;
struct _OVERLAPPED;
extern "C" __declspec(dllimport) void* __stdcall AddVectoredExceptionHandler(unsigned long first, long (__stdcall* handler)(struct _EXCEPTION_POINTERS*));
extern "C" __declspec(dllimport) int __stdcall SetThreadStackGuarantee(unsigned long* bytes);
extern "C" __declspec(dllimport) void* __stdcall GetStdHandle(unsigned long which);
extern "C" __declspec(dllimport) int __stdcall WriteFile(void* file, const void* buffer, unsigned long n, unsigned long* written, struct _OVERLAPPED* overlapped);
extern "C" __declspec(dllimport) unsigned long __stdcall GetCurrentThreadId(void);
namespace blade_rt {
  inline unsigned long so_main_thread = 0;
  inline Frame* so_stack = nullptr;
  inline int* so_depth = nullptr;
  inline volatile long so_reported = 0;
  inline void so_write(void* h, const char* s) {
    unsigned long n = 0, w = 0;
    while (s[n]) ++n;
    WriteFile(h, s, n, &w, nullptr);
  }
  inline long __stdcall so_handler(struct _EXCEPTION_POINTERS* info) {
    // EXCEPTION_POINTERS -> EXCEPTION_RECORD, whose first field is the code.
    const unsigned long code = **reinterpret_cast<unsigned long**>(info);
    if (code != 0xC00000FDul || GetCurrentThreadId() != so_main_thread || so_reported) return 0;
    so_reported = 1;
    void* h = GetStdHandle(static_cast<unsigned long>(-12));   // STD_ERROR_HANDLE
    so_write(h, "error[BL8017]: the program overflowed its stack: unbounded or very deep recursion\n");
    const int d = so_depth ? *so_depth : 0;
    if (d > 0 && so_stack) {
      const char* fn = so_stack[d - 1 < 64 ? d - 1 : 64].fn;
      const bool recursing = d > 64 && so_stack[63].fn == so_stack[64].fn;
      so_write(h, recursing ? "  in `" : "  under `");
      so_write(h, fn ? fn : "?");
      so_write(h, recursing ? "`, still recursing when the stack ran out\n"
                            : "`, the innermost function that keeps a frame\n");
    }
    return 0;   // EXCEPTION_CONTINUE_SEARCH: the process still ends with 0xC00000FD
  }
  inline bool install_stack_overflow_report() {
    unsigned long guarantee = 64 * 1024;
    SetThreadStackGuarantee(&guarantee);
    so_main_thread = GetCurrentThreadId();
    so_stack = stack;
    so_depth = &depth;
    return AddVectoredExceptionHandler(1, &so_handler) != nullptr;
  }
  inline const bool so_installed = install_stack_overflow_report();
}
#elif !defined(_WIN32) && !defined(__CUDACC__) && !defined(BLADE_NO_STACK_REPORT)
#include <signal.h>
#include <sys/resource.h>
#include <unistd.h>
namespace blade_rt {
  inline Frame* so_stack = nullptr;
  inline int* so_depth = nullptr;
  inline std::uintptr_t so_top = 0, so_low = 0;   // the main thread's stack region
  alignas(16) inline char so_altstack[64 * 1024];
  inline void so_write(const char* s) {
    std::size_t n = 0;
    while (s[n]) ++n;
    if (::write(2, s, n) < 0) return;
  }
  inline void so_handler(int, siginfo_t* info, void*) {
    const std::uintptr_t at = reinterpret_cast<std::uintptr_t>(info->si_addr);
    if (at < so_low || at >= so_top) return;
    so_write("error[BL8017]: the program overflowed its stack: unbounded or very deep recursion\n");
    const int d = so_depth ? *so_depth : 0;
    if (d > 0 && so_stack) {
      const char* fn = so_stack[d - 1 < 64 ? d - 1 : 64].fn;
      const bool recursing = d > 64 && so_stack[63].fn == so_stack[64].fn;
      so_write(recursing ? "  in `" : "  under `");
      so_write(fn ? fn : "?");
      so_write(recursing ? "`, still recursing when the stack ran out\n"
                         : "`, the innermost function that keeps a frame\n");
    }
  }
  inline bool install_stack_overflow_report() {
    struct rlimit lim;
    if (::getrlimit(RLIMIT_STACK, &lim) != 0 || lim.rlim_cur == RLIM_INFINITY) return false;
    so_stack = stack;
    so_depth = &depth;
    so_top = reinterpret_cast<std::uintptr_t>(&lim);
    // 1 MiB more than the limit: the access that overflows may be a frame past it
    const std::uintptr_t span = static_cast<std::uintptr_t>(lim.rlim_cur) + 1024 * 1024;
    so_low = so_top > span ? so_top - span : 0;
    stack_t alt{};
    alt.ss_sp = so_altstack;
    alt.ss_size = sizeof so_altstack;
    if (::sigaltstack(&alt, nullptr) != 0) return false;
    struct sigaction act{};
    act.sa_sigaction = so_handler;
    act.sa_flags = SA_SIGINFO | SA_ONSTACK | SA_RESETHAND;
    sigemptyset(&act.sa_mask);
    return ::sigaction(SIGSEGV, &act, nullptr) == 0 && ::sigaction(SIGBUS, &act, nullptr) == 0;
  }
  inline const bool so_installed = install_stack_overflow_report();
}
#endif
namespace blade_rt {

  // ---- The provider boundary rule (BL8015) --------------------------------
  //
  // A missing value never crosses a provider boundary disguised as a number:
  // a cell a store marks missing (NaN / +-Inf in a floating variable, a
  // NetCDF _FillValue / missing_value / valid-range sentinel) refuses the
  // read instead of reaching the program as data. The provider emitters
  // decide WHICH cells are missing (one rule per variable, baked at compile
  // time: ProviderRegistry.MissingRule, whose F# predicate the interpreter
  // and the static fold apply to the same cells); these helpers only count
  // and report. The message is the interpreter's
  // ProviderRegistry.missingMessage, character for character.
  //
  // `lead` are fixed leading coordinates (a streamed fiber's site), `origin`
  // the per-dimension offset of the scanned buffer inside the variable (a
  // window), `ext` the buffer's own row-major shape: the first offending
  // cell is reported in the VARIABLE's coordinates.
  struct missing_tally {
    size_t count = 0;
    size_t first = 0;
    // The smallest flat index, whatever order the cells were visited in
    // (chunked assembly is not row-major): the report names the same cell
    // the interpreter's row-major scan finds first.
    void note(size_t i) { if (count == 0 || i < first) first = i; ++count; }
  };
  [[noreturn]] inline void missing_report(size_t count, size_t first,
                                          const char* var, const char* path, const char* rule,
                                          std::initializer_list<long long> lead,
                                          std::initializer_list<long long> origin,
                                          std::initializer_list<long long> ext) {
    std::vector<long long> coords(lead.begin(), lead.end());
    const size_t r = ext.size();
    std::vector<long long> local(r, 0);
    size_t rem = first;
    for (size_t d = r; d-- > 0;) {
      long long n = ext.begin()[d];
      if (n > 0) { local[d] = (long long)(rem % (size_t)n); rem /= (size_t)n; }
    }
    for (size_t d = 0; d < r; ++d)
      coords.push_back(local[d] + (d < origin.size() ? origin.begin()[d] : 0));
    std::ostringstream os;
    os << "provider read of '" << var << "' from '" << path << "': " << count
       << " cell(s) hold a missing value (first at [";
    for (size_t i = 0; i < coords.size(); ++i) os << (i ? ", " : "") << coords[i];
    os << "]; missing here: " << rule
       << ") -- read it with .read_present for the present cells as a compound array, or .present for the presence mask";
    BLADE_PANIC_TEXT std::string msg;
    msg = os.str();
    panic("BL8015", msg.c_str(), nullptr, 0);
  }
  // Scan a filled destination buffer; refuse if any cell is missing.
  template <class T, class Missing>
  inline void refuse_missing(const T* buf, size_t n, Missing missing,
                             const char* var, const char* path, const char* rule,
                             std::initializer_list<long long> lead,
                             std::initializer_list<long long> origin,
                             std::initializer_list<long long> ext) {
    missing_tally t;
    for (size_t i = 0; i < n; ++i) if (missing(buf[i])) t.note(i);
    if (t.count) missing_report(t.count, t.first, var, path, rule, lead, origin, ext);
  }
  // The write side of the same rule: a floating cell that is NaN or infinite
  // is not written, since every reader of the store would refuse it.
  // The report itself, shared with provider-sink-stream v1's validation pass
  // (which tallies recomputed cells block by block, then reports here).
  inline void refuse_nonfinite_report(const missing_tally& t, const char* var, const char* path) {
    if (t.count == 0) return;
    std::ostringstream os;
    os << "provider write of '" << var << "' to '" << path << "': " << t.count
       << " cell(s) are NaN or infinite (first at flat cell " << t.first
       << ") -- a read of the store would refuse them; mask or replace them before writing";
    BLADE_PANIC_TEXT std::string msg;
    msg = os.str();
    panic("BL8015", msg.c_str(), nullptr, 0);
  }
  template <class T>
  inline void refuse_nonfinite_write(const T* buf, size_t n, const char* var, const char* path) {
    missing_tally t;
    for (size_t i = 0; i < n; ++i) if (!std::isfinite((double)buf[i])) t.note(i);
    if (t.count == 0) return;
    std::ostringstream os;
    os << "provider write of '" << var << "' to '" << path << "': " << t.count
       << " cell(s) are NaN or infinite (first at flat cell " << t.first
       << ") -- a read of the store would refuse them; mask or replace them before writing";
    BLADE_PANIC_TEXT std::string msg;
    msg = os.str();
    panic("BL8015", msg.c_str(), nullptr, 0);
  }

  // ---- Typed float spelling: a floating value prints with a decimal point.
  // `cout << 2.0` under setprecision(15) writes "2", the spelling of the
  // Int64 2; Blade, like F#, keeps the decimal as the float/int
  // differentiator in output as in source, so a defaultfloat rendering that
  // is a bare digit run gains ".0" (`2.0`, `-3.0`, `0.0`, `-0.0`). Exponent
  // forms (`1e+20`) and `nan`/`inf` cannot be an integer's spelling and pass
  // through unchanged. Installed on cout by every generated main
  // (typed_float_print) as a num_put facet, so EVERY double reaching cout
  // gets it -- scalar bindings, array cells, struct fields, and each
  // std::complex component (operator<< for complex formats through a stream
  // imbued with cout's locale); a float promotes to double before reaching
  // the facet. Other streams (display-frame JSON, provider writers) are not
  // imbued and keep their own number rules. The interpreter's twin is
  // src/Interp/CppFormat.fs markFloat; the LLVM lane's is blade_fmt_f64.
  //
  // BLADE_PRINT_BITS (read once, when main installs the facet; a RUN-TIME
  // test instrument, never read by the compiler): `1`/`on` appends each
  // double's raw IEEE-754 bit pattern, ` #<16 hex digits>`, after its decimal
  // text -- the exact-bits channel the differential tests compare (signed
  // zero and NaN payload included). The LLVM lane's blade_fmt_f64 reads the
  // same variable; unset / `0` / `off` = the ordinary text.
  inline bool print_bits_requested() {
    const char* e = std::getenv("BLADE_PRINT_BITS");
    if (!e || !*e) return false;
    return !(std::strcmp(e, "0") == 0 || std::strcmp(e, "off") == 0 || std::strcmp(e, "OFF") == 0
             || std::strcmp(e, "false") == 0);
  }
  // THE DISPLAY PRINT FORM (P3-26; src/PrintForm.fs): set by a generated main
  // built under BLADE_PRINT_FORM=display, before any print. A float then
  // prints at its SHORTEST round-trip digits (blade_shortest.h, the text the
  // LLVM shim runs too), and BLADE_PRINT_BITS -- a test instrument of the
  // test form -- appends nothing.
  inline bool& print_display_flag() { static bool f = false; return f; }
  struct float_put : std::num_put<char> {
    using base = std::num_put<char>;
    using iter_type = base::iter_type;
    using base::do_put;  // keep the integral/bool/pointer overloads visible
    const bool bits_ = print_bits_requested();
  protected:
    // A fixed sink for one rendering; overflow (never reached at the
    // precisions marked here) leaves the iterator failed and the text cut.
    struct sink : std::streambuf {
      char b[128];
      sink() { setp(b, b + sizeof b); }
      std::size_t size() const { return static_cast<std::size_t>(pptr() - pbase()); }
    };
    template <class F>
    iter_type put_marked(iter_type out, std::ios_base& io, char fill, F x) const {
      // Every NaN prints "nan" (formalism 2.4). The sign bit goes before the
      // base facet formats: glibc writes "-nan" where ucrt writes "nan". The
      // bit suffix below reads the value as it came.
      const F v = std::isnan(x) ? std::fabs(x) : x;
      // Only the defaultfloat layout drops the point; fixed/scientific/
      // hexfloat and showpoint keep theirs, and a huge precision is left
      // to the base facet rather than the fixed sink.
      if ((io.flags() & (std::ios_base::floatfield | std::ios_base::showpoint)) != 0
          || io.precision() > 64)
        return base::do_put(out, io, fill, v);
      const std::streamsize w = io.width(0);
      sink s;
      std::size_t n;
      std::size_t i;
      if (print_display_flag()) {
        // The display form: shortest round-trip digits, marked as a float
        // (blade_shortest.h); no bit suffix.
        blade_fmt_display_f64(s.b, sizeof s.b, static_cast<double>(v));
        n = std::strlen(s.b);
        i = (n > 0 && s.b[0] == '-') ? 1 : 0;
      } else {
        base::do_put(iter_type(&s), io, fill, v);
        n = s.size();
        i = (n > 0 && (s.b[0] == '-' || s.b[0] == '+')) ? 1 : 0;
        bool bare = n > i;
        for (std::size_t k = i; k < n; ++k)
          if (s.b[k] < '0' || s.b[k] > '9') { bare = false; break; }
        if (bare) { s.b[n++] = '.'; s.b[n++] = '0'; }
        if constexpr (std::is_same<F, double>::value) {
          if (bits_ && n + 20 < sizeof s.b) {
            unsigned long long u;
            std::memcpy(&u, &x, sizeof u);
            n += (std::size_t)std::snprintf(s.b + n, sizeof s.b - n, " #%016llx", u);
          }
        }
      }
      // Re-apply the width the rendering was taken without.
      std::size_t pad = w > static_cast<std::streamsize>(n) ? static_cast<std::size_t>(w) - n : 0;
      const auto adjust = io.flags() & std::ios_base::adjustfield;
      std::size_t k = 0;
      if (pad && adjust == std::ios_base::internal && i == 1) *out++ = s.b[k++];
      if (pad && adjust != std::ios_base::left) for (; pad; --pad) *out++ = fill;
      for (; k < n; ++k) *out++ = s.b[k];
      for (; pad; --pad) *out++ = fill;
      return out;
    }
    iter_type do_put(iter_type out, std::ios_base& io, char fill, double v) const override {
      return put_marked(out, io, fill, v);
    }
    iter_type do_put(iter_type out, std::ios_base& io, char fill, long double v) const override {
      return put_marked(out, io, fill, v);
    }
  };
  inline void typed_float_print(std::ostream& os) {
    os.imbue(std::locale(os.getloc(), new float_put));
  }

  // ---- Float32 spelling (round 6 rule 8): a Float32 prints with 6
  // significant digits (FLT_DIG), "%.6g" -- scientific iff the decimal
  // exponent is < -4 or >= 6 -- where a Float64 keeps 15 (DBL_DIG). The
  // facet above cannot tell a promoted float from a double, so every value
  // print site in the generated code streams `blade_rt::pv(x)`: the identity
  // for every other type, a print proxy for `float` and
  // `std::complex<float>` (Complex64 prints "(re,im)", each part like a
  // Float32). Same rules as the double spelling: "nan" with no sign,
  // "inf"/"-inf", a bare digit run gains ".0" ("2.0", "-0.0"); under
  // BLADE_PRINT_BITS the FLOAT's own raw bits follow as " #<8 hex digits>".
  // Twins: CppFormat.formatFloat32 (interpreter), blade_fmt_f32 (LLVM shim).
  inline bool print_bits_cached() {
    static const bool b = print_bits_requested();
    return b;
  }
  inline void fmt_f32(char* buf, std::size_t cap, float v) {
    if (print_display_flag()) { blade_fmt_display_f32(buf, cap, v); return; }
    if (std::isnan(v)) std::snprintf(buf, cap, "nan");
    else if (std::isinf(v)) std::snprintf(buf, cap, v < 0.0f ? "-inf" : "inf");
    else {
      int n = std::snprintf(buf, cap, "%.6g", (double)v);
      if (n > 0 && (std::size_t)n + 3 <= cap) {
        int i = (buf[0] == '-') ? 1 : 0;
        bool bare = n > i;
        for (int k = i; k < n; ++k)
          if (buf[k] < '0' || buf[k] > '9') { bare = false; break; }
        if (bare) { buf[n] = '.'; buf[n + 1] = '0'; buf[n + 2] = '\0'; }
      }
    }
    if (print_bits_cached()) {
      std::uint32_t u;
      std::memcpy(&u, &v, sizeof u);
      std::size_t used = std::strlen(buf);
      if (used + 12 < cap) std::snprintf(buf + used, cap - used, " #%08x", (unsigned)u);
    }
  }
  struct f32_out { float v; };
  inline std::ostream& operator<<(std::ostream& os, f32_out x) {
    char b[64];
    fmt_f32(b, sizeof b, x.v);
    return os << b;
  }
  struct c64_out { std::complex<float> v; };
  inline std::ostream& operator<<(std::ostream& os, const c64_out& x) {
    return os << '(' << f32_out{x.v.real()} << ',' << f32_out{x.v.imag()} << ')';
  }
  template <class T> inline const T& pv(const T& x) { return x; }
  inline f32_out pv(float x) { return f32_out{x}; }
  inline c64_out pv(const std::complex<float>& x) { return c64_out{x}; }

  // PRINT REPLAY (rec-print-replay v1, round 4 wave 4 B1): a module-level
  // recursion's ring sweep is ONE lambda run twice -- at its slot with
  // emit = false (filling the snapshots; a failing step fails there, before
  // any print) and at the trajectory's print with emit = true (printing each
  // row). Both runs go through this one call, never inlined into either site
  // nor cloned per constant argument, so they execute the same machine code:
  // the printed rows are the bits the first run computed, whatever
  // -ffp-contract decides for the sweep body.
  template <class F>
#if defined(__GNUC__) && !defined(__clang__)
  __attribute__((noipa))
#elif defined(__clang__)
  __attribute__((noinline))
#elif defined(_MSC_VER)
  __declspec(noinline)
#endif
  void replay_sweep(F& f, bool emit) {
    // An opaque flag: no compiler may specialize the sweep body per run.
    volatile bool e = emit;
    f(e);
  }

  // ---- The arithmetic contract's FAULTS (docs/formalism.md section 2.4,
  // "Arithmetic semantics"). Each is transcribed into the interpreter
  // (src/Interp/Numerics.fs computeReal / intPow / evalCast) and the LLVM
  // lane's shim (src/cpp/blade_llvm_shim.c blade_idiv / blade_imod /
  // blade_ipow / blade_f2i64) with the SAME code and the SAME message: the
  // three lanes must fail identically, not merely all fail.
  //
  // Codegen emits these only where a fault is possible: a nonzero literal
  // divisor other than -1 stays a plain `/`, and a literal nonnegative
  // exponent calls the panic-free blade_arith::ipow_nn directly (so such a
  // kernel keeps its shadow-frame elision -- CodeGen.panicFreeNamespaces).
  //
  // `file` / `line` are the SOURCE position of the `/`, `%`, `^` or cast
  // (the IR node's SrcLoc), so the panic can say `--> file:line` like every
  // other located guard. They cost nothing on the hot path: two constants
  // that only the cold [[noreturn]] branch ever materializes.
  //
  // Integer `/` and `%` truncate toward zero; a zero divisor panics BL8013.
  // MIN / -1 WRAPS to MIN and MIN % -1 is 0, the two's-complement answers
  // -fwrapv gives every other integer op -- in C++ both are UB, and x86's
  // idiv traps on them, so the -1 arm is explicit rather than left to `/`.
  template <typename T> inline T idiv(T a, T b, const char* file = nullptr, int line = 0) {
    if (b == 0) panic("BL8013", "integer division by zero", file, line);
    if (b == T(-1))
      return static_cast<T>(static_cast<std::make_unsigned_t<T>>(0) -
                            static_cast<std::make_unsigned_t<T>>(a));
    return a / b;
  }
  template <typename T> inline T imod(T a, T b, const char* file = nullptr, int line = 0) {
    if (b == 0) panic("BL8013", "integer modulo by zero", file, line);
    if (b == T(-1)) return T(0);
    return a % b;
  }
  // Integer `^`: exact (see blade_arith::ipow_nn); a negative exponent has
  // no integer answer and panics BL8013.
  template <typename T> inline T ipow(T b, int64_t e, const char* file = nullptr, int line = 0) {
    if (e < 0) panic("BL8013", "integer power with a negative exponent", file, line);
    return blade_arith::ipow_nn<T>(b, e);
  }
  // Float -> integer conversion (`Int64(floor(x))`, `Int32(ceil(x))`, ...):
  // truncation toward zero of a value the target can hold. NaN, +-inf and
  // anything outside [-2^(w-1), 2^(w-1)) panic BL8014 -- static_cast is UB
  // there (x86 answers the INT_MIN sentinel), and a NaN bin index is a bug
  // the program should hear about, not a 0 or a clamp it should compute on.
  // The comparisons are exact: both bounds are powers of two.
  template <typename T> inline T f2i(double x, const char* file = nullptr, int line = 0) {
    constexpr double lim = static_cast<double>(std::make_unsigned_t<T>(1) << (sizeof(T) * 8 - 1));
    if (!(x >= -lim && x < lim))
      panic("BL8014", "float-to-integer conversion of NaN or an out-of-range value", file, line);
    return static_cast<T>(x);
  }
  // The unsigned integers, Nat32 and Nat64: no -1 arm, and a value held in
  // [0, 2^w). An exponent is signed (and may be negative) or unsigned (and may not).
  template <typename T> inline T idivn(T a, T b, const char* file, int line) {
    if (b == 0) panic("BL8013", "integer division by zero", file, line);
    return a / b;
  }
  template <typename T> inline T imodn(T a, T b, const char* file, int line) {
    if (b == 0) panic("BL8013", "integer modulo by zero", file, line);
    return a % b;
  }
  template <typename T> inline T f2in(double x, const char* file, int line) {
    constexpr double lim = 2.0 * static_cast<double>(T(1) << (sizeof(T) * 8 - 1));
    if (!(x > -1.0 && x < lim))
      panic("BL8014", "float-to-integer conversion of NaN or an out-of-range value", file, line);
    return static_cast<T>(x);
  }
  // The NaN rule (decision G848, BLADE_NAN_POISON): the value itself, or a stop
  // where it is a NaN. `what` is the whole sentence. A complex number is a NaN
  // when either part is. Never compile with -ffinite-math-only: it deletes the test.
  template <typename T> inline bool is_nan(const T& x) {
    if constexpr (std::is_arithmetic_v<T>) return x != x;
    else return x.real() != x.real() || x.imag() != x.imag();
  }
  // BLADE_NAN_POISON=trace: the operation that made the last NaN, in words, on this
  // thread; and how many were made. A program that ends has thrown them all away.
  inline thread_local char nan_origin[256] = "";
  inline std::atomic<long long> nans_made{0};
  inline void nan_farewell() {
    if (nans_made.load() > 0 && panicking.load() == 0)
      std::cerr << "nan-poison: " << nans_made.load() << " NaNs were made and thrown away\n";
  }
  inline void nan_text(char* to, size_t n, double x) {
    std::snprintf(to, n, "%g", x);
    if (!std::strpbrk(to, ".einf") && std::strlen(to) + 3 < n) std::strcat(to, ".0");
  }
  template <typename T> inline void nan_text(char* to, size_t n, const std::complex<T>& z) {
    char re[32], im[32];
    nan_text(re, sizeof re, static_cast<double>(z.real())); nan_text(im, sizeof im, static_cast<double>(z.imag()));
    std::snprintf(to, n, "(%s, %s)", re, im);
  }
  template <typename T, std::enable_if_t<std::is_arithmetic_v<T>, int> = 0> inline void nan_text(char* to, size_t n, T x) { nan_text(to, n, static_cast<double>(x)); }
  inline void nan_was_made(const char* text, const char* file, int line) {
    if (nans_made.fetch_add(1) == 0) std::atexit(nan_farewell);
    if (file && line > 0) std::snprintf(nan_origin, sizeof nan_origin, "%s at %s:%d", text, file, line);
    else std::snprintf(nan_origin, sizeof nan_origin, "%s", text);
  }
  // the results of `a op b` and `f(a)`: a NaN out of operands that are none was made here
  template <typename R, typename A, typename B> inline R nan_traced(R r, const A& a, const B& b, const char* op, bool infix, const char* file, int line) {
    if (is_nan(r) && !is_nan(a) && !is_nan(b)) {
      char x[80], y[80], text[200];
      nan_text(x, sizeof x, a); nan_text(y, sizeof y, b);
      std::snprintf(text, sizeof text, infix ? "%s %s %s" : "%s(%s, %s)", infix ? x : op, infix ? op : x, y);
      nan_was_made(text, file, line);
    }
    return r;
  }
  template <typename R, typename A> inline R nan_traced(R r, const A& a, const char* f) {
    if (is_nan(r) && !is_nan(a)) {
      char x[80], text[200];
      nan_text(x, sizeof x, a);
      std::snprintf(text, sizeof text, "%s(%s)", f, x);
      nan_was_made(text, nullptr, 0);
    }
    return r;
  }
  [[noreturn]] inline void nan_stop(const char* what, const char* file, int line) {
    char full[640]; // (two threads may stop at once; `panic` does not return)
    if (nan_origin[0]) { std::snprintf(full, sizeof full, "%s (made by %s)", what, nan_origin); panic("BL8018", full, file, line); }
    panic("BL8018", what, file, line);
  }
  template <typename T> inline T nan_test(T x, const char* what, const char* file = nullptr, int line = 0) {
    if (is_nan(x)) nan_stop(what, file, line);
    return x;
  }
  inline uint64_t idivn64(uint64_t a, uint64_t b, const char* file = nullptr, int line = 0) { return idivn<uint64_t>(a, b, file, line); }
  inline uint32_t idivn32(uint32_t a, uint32_t b, const char* file = nullptr, int line = 0) { return idivn<uint32_t>(a, b, file, line); }
  inline uint64_t imodn64(uint64_t a, uint64_t b, const char* file = nullptr, int line = 0) { return imodn<uint64_t>(a, b, file, line); }
  inline uint32_t imodn32(uint32_t a, uint32_t b, const char* file = nullptr, int line = 0) { return imodn<uint32_t>(a, b, file, line); }
  inline uint64_t f2in64(double x, const char* file = nullptr, int line = 0) { return f2in<uint64_t>(x, file, line); }
  inline uint32_t f2in32(double x, const char* file = nullptr, int line = 0) { return f2in<uint32_t>(x, file, line); }
  inline int64_t idiv64(int64_t a, int64_t b, const char* file = nullptr, int line = 0) { return idiv<int64_t>(a, b, file, line); }
  inline int32_t idiv32(int32_t a, int32_t b, const char* file = nullptr, int line = 0) { return idiv<int32_t>(a, b, file, line); }
  inline int64_t imod64(int64_t a, int64_t b, const char* file = nullptr, int line = 0) { return imod<int64_t>(a, b, file, line); }
  inline int32_t imod32(int32_t a, int32_t b, const char* file = nullptr, int line = 0) { return imod<int32_t>(a, b, file, line); }
  inline int64_t ipow64(int64_t b, int64_t e, const char* file = nullptr, int line = 0) { return ipow<int64_t>(b, e, file, line); }
  inline int32_t ipow32(int32_t b, int64_t e, const char* file = nullptr, int line = 0) { return ipow<int32_t>(b, e, file, line); }
  inline int64_t f2i64(double x, const char* file = nullptr, int line = 0) { return f2i<int64_t>(x, file, line); }
  inline int32_t f2i32(double x, const char* file = nullptr, int line = 0) { return f2i<int32_t>(x, file, line); }

  // ---- lgamma(x) = log Gamma(x), x > 0. Lanczos approximation, g = 7, n = 9.
  //
  // HAND-ROLLED ON PURPOSE; this is deliberately NOT std::lgamma. The
  // tree-walking interpreter (src/Interp/Numerics.fs) must reproduce every
  // double these binaries print, BIT FOR BIT. It manages that for the other
  // intrinsics by P/Invoking the very ucrtbase.dll that MinGW's libstdc++
  // forwards <cmath> to -- a trick with no counterpart here, because .NET has
  // no gamma function at all to fall back on and the ucrt/glibc lgamma
  // implementations are not the same function. A series written out in plain
  // sequential double arithmetic is the only form BOTH sides can execute
  // identically, so this function is transcribed statement for statement into
  // Interp/Numerics.fs `lgammaLanczos`. KEEP THE TWO IN LOCKSTEP: same
  // coefficients, same association, no reassociation, no reordering. (Byte
  // identity also needs FMA contraction off, which is what the differential
  // gates already pin -- BLADE_FP_CONTRACT=off, see src/Build.fs:38.)
  //
  // DOMAIN: x > 0 only. `!(x > 0.0)` also catches NaN. Log-densities (Gamma /
  // Poisson / Beta, the callers this exists for) never need a non-positive
  // argument, so the reflection formula that would extend it to x < 0 is
  // deliberately absent: one fewer thing to keep bit-identical, and a
  // non-positive argument is a caller bug that panics rather than seeping
  // through as a silent NaN.
  //
  // The panic is also why a generated body calling this KEEPS its shadow
  // frame: `blade_rt::` is deliberately absent from CodeGen's
  // panicFreeNamespaces (CodeGen.fs:15178), so the frame analysis classifies
  // such a body as UNKNOWN and resolveShadowFrames leaves its BLADE_FRAME in
  // place. That is the reason this must live HERE and nowhere else -- the
  // tripwire in tests/Test_Diagnostics.fs fails if any other src/cpp header
  // names blade_rt::panic.
  inline double lgamma(double x) {
    if (!(x > 0.0))
      panic("BL8008", "lgamma: argument must be positive", nullptr, 0);
    // Gamma(1) = Gamma(2) = 1 exactly; the series lands a few ulp off zero.
    // The same two comparisons run on the interpreter side, so this stays
    // exact on both.
    if (x == 1.0 || x == 2.0) return 0.0;
    // The series is usually written over z = x - 1 with denominators (z + k);
    // it is written over x here instead (same values, z + k == x + (k-1)),
    // because forming `(x - 1) + k` cancels catastrophically for small x --
    // (1e-8 - 1) + 1 is not 1e-8 -- and costs ~9 digits below x ~ 1e-6.
    double s = 0.99999999999980993;
    s += 676.5203681218851     / x;
    s += -1259.1392167224028   / (x + 1.0);
    s += 771.32342877765313    / (x + 2.0);
    s += -176.61502916214059   / (x + 3.0);
    s += 12.507343278686905    / (x + 4.0);
    s += -0.13857109526572012  / (x + 5.0);
    s += 9.9843695780195716e-6 / (x + 6.0);
    s += 1.5056327351493116e-7 / (x + 7.0);
    const double t = x + 6.5;   // (x - 1) + g + 0.5, with g = 7
    // 0.9189385332046727 = log(2*pi) / 2
    return 0.9189385332046727 + (x - 0.5) * blade_libm_log(t) - t + blade_libm_log(s);
  }

  // ---- digamma(x) = psi(x) = d/dx log Gamma(x), x > 0.
  //
  // HAND-ROLLED for the same reason lgamma above is, and under the same
  // contract: transcribed statement for statement into Interp/Numerics.fs
  // `digammaSeries`, and the two must stay in LOCKSTEP -- same constants,
  // same association, no reassociation, no reordering. Neither ucrtbase nor
  // .NET has a digamma to borrow, so a series in plain sequential double
  // arithmetic is again the only form both evaluators can run identically.
  //
  // METHOD: recurrence down to the asymptotic regime, then the Stirling-type
  // asymptotic series. psi(x) = psi(x+1) - 1/x is applied until x >= 10,
  // accumulating the shifts in `r`; then
  //
  //   psi(x) ~ log(x) - 1/(2x) - sum_{n>=1} B_{2n} / (2n x^{2n})
  //
  // truncated after n = 7. The seven coefficients B_{2n}/(2n) are, with
  // B_2..B_14 = 1/6, -1/30, 1/42, -1/30, 5/66, -691/2730, 7/6:
  //
  //   n=1  B_2 /2  =  1/12          n=5  B_10/10 =  1/132
  //   n=2  B_4 /4  = -1/120         n=6  B_12/12 = -691/32760
  //   n=3  B_6 /6  =  1/252         n=7  B_14/14 =  1/12
  //   n=4  B_8 /8  = -1/240
  //
  // WHY x >= 10 AND SEVEN TERMS: the series is asymptotic, so the pair is a
  // measured choice, not a convention. Against a long-double reference
  // (same series, shifted to x >= 40) over 206,001 probes -- a 200,000-point
  // linear sweep of (0, 100] and a 6,001-point geometric sweep of
  // 1e-30..1e30, scored as |err| / max(|psi|, 1) so the metric stays
  // meaningful across psi's zero at x = 1.4616... -- the worst error is:
  //
  //   shift to  4 terms   5 terms   6 terms   7 terms
  //   x >= 6    ...       8.8e-12   9.3e-13   1.3e-13
  //   x >= 8    ...       2.9e-13   1.8e-14   2.1e-15
  //   x >= 10   ...       2.1e-14   1.8e-15   1.1e-15   <-- chosen
  //
  // 1.1e-15 is the double-roundoff floor of the recurrence itself (the
  // accumulated -1/x cancels against log(x) to about one digit near x ~ 1.2),
  // so more terms or a larger shift buy nothing. The customary "shift to
  // x >= 6" would have left ~1e-13, two orders short.
  //
  // FMA-FREE BY CONSTRUCTION: the series is summed as `c / p` with p stepped
  // by `p = p * x2`, never as the Horner `s = s * f + c`. Both forms measure
  // identically (1.130e-15 worst, same argument), but this one contains no
  // multiply-add pair anywhere, so no contraction setting on either side can
  // perturb it -- the byte-identity claim does not rest on -ffp-contract=off
  // for this function. (lgamma above is FMA-free for the same reason: its
  // terms are add-of-divide.)
  //
  // Nothing is pinned at special points, unlike lgamma's exact zeros at
  // x = 1 and x = 2: psi has no rational value at any convenient argument
  // (psi(1) = -gamma), so there is nothing exact to return.
  //
  // DOMAIN: x > 0, `!(x > 0.0)` so NaN is refused too, panicking with the
  // same BL8008 lgamma uses. Same reasoning: a non-positive argument here is
  // a caller bug, and a silent NaN would surface much later as an
  // unexplained NaN gradient. The reflection formula is deliberately absent.
  inline double digamma(double x) {
    if (!(x > 0.0))
      panic("BL8008", "digamma: argument must be positive", nullptr, 0);
    // psi(x) = psi(x+1) - 1/x, applied until the asymptotic series is good.
    double r = 0.0;
    while (x < 10.0) { r -= 1.0 / x; x += 1.0; }
    const double x2 = x * x;
    double p = x2;                                  // x^2, then x^4, x^6, ...
    double s =      (1.0 / 12.0)      / p;  p = p * x2;
    s = s +        (-1.0 / 120.0)     / p;  p = p * x2;
    s = s +         (1.0 / 252.0)     / p;  p = p * x2;
    s = s +        (-1.0 / 240.0)     / p;  p = p * x2;
    s = s +         (1.0 / 132.0)     / p;  p = p * x2;
    s = s +      (-691.0 / 32760.0)   / p;  p = p * x2;
    s = s +         (1.0 / 12.0)      / p;
    return r + blade_libm_log(x) - 0.5 / x - s;
  }
  // At Float32 (D4, formalism 2.4): the Float64 series, rounded once -- as accurate as a float result can be (the
  // double is good to ~1e-15 relative) and the interpreter's VFloat32 arm does the same. An integer argument keeps
  // the double overload (it would otherwise be ambiguous between the two).
  inline float lgamma(float x) { return static_cast<float>(lgamma(static_cast<double>(x))); }
  inline float digamma(float x) { return static_cast<float>(digamma(static_cast<double>(x))); }
  template <class I, std::enable_if_t<std::is_integral_v<I>, int> = 0> inline double lgamma(I x) { return lgamma(static_cast<double>(x)); }
  template <class I, std::enable_if_t<std::is_integral_v<I>, int> = 0> inline double digamma(I x) { return digamma(static_cast<double>(x)); }
}
// ---- quiet twins (check-replay v1, CodeGenLoopNest.replayedLoop) ----------
//
// Each stands for the blade_rt operation of its name in the vector pass of a
// block: where that operation would fail, or where the twin's own shortcut is
// not exact, it returns some defined value and sets `bad`, and the block runs
// again with the operation itself. No branch and no call, so the loop
// vectorizes. Where `bad` stays 0 the value is the operation's, bit for bit.
// The trailing arguments (the failure's place) are accepted and not used.
//
// The 64-bit quotient through double: for |a|, |b| <= 2^52 both convert
// exactly, and the rounded quotient truncates to the integer one. The closest
// case is a = k*b - 1, whose quotient lies 1/b >= k * 2^-52 below k, more than
// the half step k * 2^-53 that could round it up. 32-bit operands always fit.
namespace blade_quiet {
  inline int64_t f2i64(int64_t& bad, double x, const char* = nullptr, int = 0) {
    const bool ok = x >= -0x1p63 && x < 0x1p63;
    bad |= static_cast<int64_t>(!ok);
    return static_cast<int64_t>(ok ? x : 0.0);
  }
  inline int32_t f2i32(int64_t& bad, double x, const char* = nullptr, int = 0) {
    const bool ok = x >= -0x1p31 && x < 0x1p31;
    bad |= static_cast<int64_t>(!ok);
    return static_cast<int32_t>(ok ? x : 0.0);
  }
  inline uint64_t f2in64(int64_t& bad, double x, const char* = nullptr, int = 0) {
    const bool ok = x > -1.0 && x < 0x1p64;
    bad |= static_cast<int64_t>(!ok);
    return static_cast<uint64_t>(ok ? x : 0.0);
  }
  inline uint32_t f2in32(int64_t& bad, double x, const char* = nullptr, int = 0) {
    const bool ok = x > -1.0 && x < 0x1p32;
    bad |= static_cast<int64_t>(!ok);
    return static_cast<uint32_t>(ok ? x : 0.0);
  }
  // (where the value behind the loop tells of every NaN)
  template <typename T> inline T nan_seen_later(T x, const char*, const char* = nullptr, int = 0) { return x; }
  template <typename T> inline T nan_test(int64_t& bad, T x, const char*, const char* = nullptr, int = 0) {
    // (a bit of its own: the other twins may also flag a block that then runs clean)
    if constexpr (std::is_arithmetic_v<T>) bad |= static_cast<int64_t>(x != x) << 1;
    else bad |= static_cast<int64_t>((x.real() != x.real()) | (x.imag() != x.imag())) << 1;
    return x;
  }
  inline int32_t idiv32(int64_t& bad, int32_t a, int32_t b, const char* = nullptr, int = 0) {
    bad |= static_cast<int64_t>(b == 0);
    const double q = static_cast<double>(a) / static_cast<double>(b == 0 ? 1 : b);
    return static_cast<int32_t>(static_cast<int64_t>(q));   // MIN / -1 wraps, as idiv's
  }
  inline int32_t imod32(int64_t& bad, int32_t a, int32_t b, const char* = nullptr, int = 0) {
    const uint32_t q = static_cast<uint32_t>(idiv32(bad, a, b));
    return static_cast<int32_t>(static_cast<uint32_t>(a) - q * static_cast<uint32_t>(b));
  }
  inline int64_t idiv64(int64_t& bad, int64_t a, int64_t b, const char* = nullptr, int = 0) {
    constexpr uint64_t lim = 1ull << 52;
    bad |= static_cast<int64_t>((b == 0) | (static_cast<uint64_t>(a) + lim > 2 * lim) | (static_cast<uint64_t>(b) + lim > 2 * lim));
    const double q = static_cast<double>(a) / static_cast<double>(b == 0 ? 1 : b);
    // (a flagged operand can push q out of range: clamped, for the cast)
    return static_cast<int64_t>(q < 0x1p62 && q > -0x1p62 ? q : 0.0);
  }
  inline int64_t imod64(int64_t& bad, int64_t a, int64_t b, const char* = nullptr, int = 0) {
    const uint64_t q = static_cast<uint64_t>(idiv64(bad, a, b));
    return static_cast<int64_t>(static_cast<uint64_t>(a) - q * static_cast<uint64_t>(b));
  }
  // The Complex128 product without libgcc's recovery. The two differ only where both parts come out NaN, so it needs no
  // flag of its own: a flag in the loop costs what it saves. Where every such NaN reaches the output
  // (CodeGenLoopNest.nanReachesOutput), the block's output is searched for one when the loop is done.
  inline std::complex<double> c128_mul(std::complex<double> x, std::complex<double> y) {
    return std::complex<double>(x.real() * y.real() - x.imag() * y.imag(), x.real() * y.imag() + x.imag() * y.real());
  }
  // (with AVX2 by hand, two vectors to a comparison: a search of a block that holds none is all a map pays for this)
  inline int64_t holds_nan(const double* p, size_t n) {
    int64_t found = 0;
    size_t i = 0;
#if defined(__GNUC__) && defined(__AVX2__) && !defined(__CUDACC__)
    typedef double V __attribute__((vector_size(32)));
    typedef double U __attribute__((vector_size(32), aligned(8), may_alias));
    typedef long long M __attribute__((vector_size(32)));
    M a = {0, 0, 0, 0}, b = {0, 0, 0, 0};
    for (; i + 16 <= n; i += 16) {
      a |= (M)__builtin_ia32_cmppd256((V)*(const U*)(p + i), (V)*(const U*)(p + i + 4), 3);
      b |= (M)__builtin_ia32_cmppd256((V)*(const U*)(p + i + 8), (V)*(const U*)(p + i + 12), 3);
    }
    a |= b;
    found = a[0] | a[1] | a[2] | a[3];
#endif
    for (; i < n; i++) found |= static_cast<int64_t>(p[i] != p[i]);
    return found;
  }
  template <typename T> inline int64_t holds_nan(const T* p, size_t n) {
    int64_t found = 0;
    for (size_t i = 0; i < n; i++) found |= static_cast<int64_t>(blade_rt::is_nan(p[i]));
    return found;
  }
  inline int64_t holds_nan(const std::complex<double>* p, size_t n) { return holds_nan(reinterpret_cast<const double*>(p), 2 * n); }
}
#define BLADE_FRAME(fn, file, line) blade_rt::Scope __blade_frame_(fn, file, line)
#else
#define BLADE_FRAME(fn, file, line)
#endif

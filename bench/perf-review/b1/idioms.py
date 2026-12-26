#!/usr/bin/env python3
"""The census of elementwise idioms: one table, three languages.

gen(outdir, names, sizes) writes <name>_<size>.{blade,c,f90}. Every program has one shape:

    inputs x, y, z (or i, j; or complex w, v) of n cells from the same integer generator
    s(0) = pick(kernel(inputs, c(0)));  s(t) = pick(kernel(inputs, c(s(t-1))))   for `reps` steps
    checksum = sum of s

`kernel` stores the n cells of one idiom. The scalar c depends on the step before, so no compiler can
lift the kernel out of the loop. `pick` reads one cell. The time printed covers the inputs and the steps.
"""
import sys, os

# name: (kind, blade, c, fortran, cost)   cost: ns per cell, roughly, to choose the number of steps
# kinds: f8 (x, y, z, c real), f4, i8 (i, j, k, c integers), i4, z16/z8 (w, v, c), b (f8 in, Bool out),
#        fi (f8 in, Int64 out), if (Int64 in, f8 out), r (a range of n points: no input), i8i4 ...
def m2(u): return u
I = {}
def add(name, kind, blade, c, f, cost=0.4, decl=""): I[name] = (kind, blade, c, f, cost, decl)
Z2 = "method_for(zip(x, y)) <@> lambda(u, v) -> "
Z1 = "method_for(x) <@> lambda(u) -> "
Z3 = "method_for(zip(x, y, z)) <@> lambda(u, v, w) -> "

# arithmetic
add("axpy_ops", "f8", "x * c + y", "x[i]*c + y[i]", "x*c + y")
add("axpy_zip", "f8", Z2 + "u * c + v", "x[i]*c + y[i]", "x*c + y")
add("triad_ops", "f8", "x + y * z + c", "x[i] + y[i]*z[i] + c", "x + y*z + c")
add("long_ops", "f8", "(x - y) * (x + y) * (z + c) + x * y - z", "(x[i]-y[i])*(x[i]+y[i])*(z[i]+c) + x[i]*y[i] - z[i]", "(x-y)*(x+y)*(z+c) + x*y - z", 0.6)
add("div_ops", "f8", "(x + c) / (y + 1.0)", "(x[i]+c)/(y[i]+1.0)", "(x+c)/(y+1.0d0)", 1.2)
add("chain_obj", "f8", "(object_for(lambda(u) -> u * 2.0 + c) >>@ object_for(lambda(u) -> u * u - 1.0)) <@> x",
    "(x[i]*2.0+c)*(x[i]*2.0+c) - 1.0", "(x*2d0+c)*(x*2d0+c) - 1d0")
add("poly_pow", "f8", Z1 + "u ^ 3 + 2.0 * u ^ 2 - c", "x[i]*x[i]*x[i] + 2.0*(x[i]*x[i]) - c", "x**3 + 2d0*x**2 - c")
# correctly rounded functions
add("sqrt", "f8", "sqrt(x + c)", "sqrt(x[i]+c)", "sqrt(x+c)", 1.2)
add("floor", "f8", "floor(x * 100.0 + c)", "floor(x[i]*100.0+c)", "anint(x*0) + real(floor(x*100d0+c,8),8)", 0.4)
add("absdiff", "f8", "abs(x - y) + c", "fabs(x[i]-y[i]) + c", "abs(x-y)+c")
add("minmax", "f8", Z2 + "{ let m = if u > c + 0.25 then u else c + 0.25\n  if m < v then m else v }", "({double m = x[i] > c+0.25 ? x[i] : c+0.25; m < y[i] ? m : y[i];})", "min(max(x, c+0.25d0), y)")
# the math library
for fn, b, cc, ff, cost in [
    ("exp", "exp(x + c)", "exp(x[i]+c)", "exp(x+c)", 5),
    ("log", "log(x + c + 0.5)", "log(x[i]+c+0.5)", "log(x+c+0.5d0)", 5),
    ("sin", "sin(x * 6.0 + c)", "sin(x[i]*6.0+c)", "sin(x*6d0+c)", 12),
    ("cos", "cos(x * 6.0 + c)", "cos(x[i]*6.0+c)", "cos(x*6d0+c)", 12),
    ("tan", "tan(x + c)", "tan(x[i]+c)", "tan(x+c)", 20),
    ("tanh", "tanh(x * 3.0 + c)", "tanh(x[i]*3.0+c)", "tanh(x*3d0+c)", 20),
    ("sinh", "sinh(x * 3.0 + c)", "sinh(x[i]*3.0+c)", "sinh(x*3d0+c)", 20),
    ("cosh", "cosh(x * 3.0 + c)", "cosh(x[i]*3.0+c)", "cosh(x*3d0+c)", 20),
    ("asin", "asin(x * 0.9 + c * 0.01)", "asin(x[i]*0.9+c*0.01)", "asin(x*0.9d0+c*0.01d0)", 20),
    ("acos", "acos(x * 0.9 + c * 0.01)", "acos(x[i]*0.9+c*0.01)", "acos(x*0.9d0+c*0.01d0)", 20),
    ("atan", "atan(x * 3.0 + c)", "atan(x[i]*3.0+c)", "atan(x*3d0+c)", 20),
    ("log10", "log10(x + c + 0.5)", "log10(x[i]+c+0.5)", "log10(x+c+0.5d0)", 10),
    ("atan2", "atan2(x - 0.5, y - 0.5) + c", "atan2(x[i]-0.5, y[i]-0.5) + c", "atan2(x-0.5d0, y-0.5d0) + c", 25),
    ("pow", "(x + 0.5) ^ (y + c)", "pow(x[i]+0.5, y[i]+c)", "(x+0.5d0)**(y+c)", 15),
]: add(fn, "f8", b, cc, ff, cost)
add("sincos", "f8", Z2 + "u * cos(v * 6.0 + c) - v * sin(v * 6.0 + c)", "x[i]*cos(y[i]*6.0+c) - y[i]*sin(y[i]*6.0+c)",
    "x*cos(y*6d0+c) - y*sin(y*6d0+c)", 25)
add("sigmoid", "f8", Z1 + "1.0 / (1.0 + exp(-(u * 4.0 + c)))", "1.0/(1.0+exp(-(x[i]*4.0+c)))", "1d0/(1d0+exp(-(x*4d0+c)))", 6)
add("magnus", "f8", Z2 + "{ let es = 6.112 * exp(17.62 * u / (u + 243.12))\n  es * v / (1013.25 - es) + c }",
    "({double es = 6.112*exp(17.62*x[i]/(x[i]+243.12)); es*y[i]/(1013.25-es) + c;})",
    "6.112d0*exp(17.62d0*x/(x+243.12d0))*y/(1013.25d0-6.112d0*exp(17.62d0*x/(x+243.12d0))) + c", 8)
# branches
add("if_cheap", "f8", Z2 + "if u > v then u * c else v", "x[i] > y[i] ? x[i]*c : y[i]", "merge(x*c, y, x > y)")
add("if_sqrt", "f8", Z2 + "if u > v then sqrt(u - v) else u * v + c", "x[i] > y[i] ? sqrt(x[i]-y[i]) : x[i]*y[i]+c", "@if(x(i) > y(i)) then; o(i) = sqrt(x(i)-y(i)); else; o(i) = x(i)*y(i)+c; end if", 1.2)
add("if_exp", "f8", Z2 + "if u > v then exp(u - v) else u * v + c", "x[i] > y[i] ? exp(x[i]-y[i]) : x[i]*y[i]+c", "@if(x(i) > y(i)) then; o(i) = exp(x(i)-y(i)); else; o(i) = x(i)*y(i)+c; end if", 6)
add("match3", "f8", Z1 + "match u with\n  | t if t < 0.25 -> t * c\n  | t if t < 0.5 -> 1.0 - t\n  | t -> t * t",
    "x[i] < 0.25 ? x[i]*c : x[i] < 0.5 ? 1.0-x[i] : x[i]*x[i]", "merge(x*c, merge(1d0-x, x*x, x < 0.5d0), x < 0.25d0)", 0.6)
# comparisons
add("cmp", "b", "x > y + c", "x[i] > y[i]+c", "x > y+c")
add("cmp_and", "b", "x > c && y < 0.5", "x[i] > c && y[i] < 0.5", "x > c .and. y < 0.5d0")
add("cmp_select", "f8", "Float64(Int64(x > y)) * z + c", "(double)(x[i]>y[i])*z[i]+c", "merge(1d0,0d0,x>y)*z+c")
# conversions
add("i2f", "if", "Float64(i) * 0.5 + c", "(double)i_[i]*0.5 + c", "real(i_,8)*0.5d0 + c")
add("f2i", "fi", "Int64(floor(x * 1000.0 + c))", "(int64_t)floor(x[i]*1000.0+c)", "floor(x*1000d0+c, 8)", 1)
add("f2i32", "fi4", "Int32(floor(x * 1000.0 + c))", "(int32_t)floor(x[i]*1000.0+c)", "floor(x*1000d0+c, 4)", 1)
# integers
add("i_axpy", "i8", "i * c + j", "i_[i]*c + j_[i]", "i_*c + j_")
add("i4_axpy", "i4", "i * c + j", "i_[i]*c + j_[i]", "i_*c + j_")
add("i_divlit", "i8", "(i + c) / 7", "(i_[i]+c)/7", "(i_+c)/7_8", 1.5)
add("i_modlit", "i8", "(i + c) % 1000", "(i_[i]+c)%1000", "mod(i_+c, 1000_8)", 1.5)
add("i_modp2", "i8", "(i + c) % 1024", "(i_[i]+c)%1024", "mod(i_+c, 1024_8)", 0.6)
add("i_divvar", "i8", "(i + c) / j", "(i_[i]+c)/j_[i]", "(i_+c)/j_", 4)
add("i_divinv", "i8", "i / (c + 17)", "i_[i]/(c+17)", "i_/(c+17_8)", 4)
add("i4_divvar", "i4", "(i + c) / j", "(i_[i]+c)/j_[i]", "(i_+c)/j_", 2)
add("i4_modinv", "i4", "i % (c + 17)", "i_[i]%(c+17)", "mod(i_, c+17)", 2)
add("i_if", "i8", "method_for(zip(i, j)) <@> lambda(a, b) -> if a > b then a - b else a + c", "i_[i] > j_[i] ? i_[i]-j_[i] : i_[i]+c", "merge(i_-j_, i_+c, i_>j_)")
# narrow floats
add("f4_axpy", "f4", "x * c + y", "x[i]*c + y[i]", "x*c + y", 0.2)
add("f4_sqrt", "f4", "sqrt(x + c)", "sqrtf(x[i]+c)", "sqrt(x+c)", 0.4)
add("f4_exp", "f4", "exp(x + c)", "expf(x[i]+c)", "exp(x+c)", 5)
add("f4_sin", "f4", "sin(x * 6.0 + c)", "sinf(x[i]*6.0f+c)", "sin(x*6.0+c)", 10)
add("f4_pow", "f4", "(x + 0.5) ^ (y + c)", "powf(x[i]+0.5f, y[i]+c)", "(x+0.5)**(y+c)", 15)
# complex
add("z_mul", "z16", "w * v + c", "w[i]*v[i] + c", "w*v + c", 1)
add("z_norm", "z16", "w * conj(w) + c", "w[i]*conj(w[i]) + c", "w*conjg(w) + c", 1)
add("z_conj", "z16", "w * conj(w)", "w[i]*conj(w[i])", "w*conjg(w)", 1)
add("z_div", "z16", "(w + c) / (v + complex(1.0, 0.0))", "(w[i]+c)/(v[i]+1.0)", "(w+c)/(v+1d0)", 4)
add("z_abs", "zf", "abs(w + c)", "cabs(w[i]+c)", "abs(w+c)", 4)
add("z_exp", "z16", "exp(w + c)", "cexp(w[i]+c)", "exp(w+c)", 25)
add("z8_mul", "z8", "w * v + c", "w[i]*v[i] + c", "w*v + c", 0.6)
# ranges
add("linspace", "r", "c + 0.001 * Float64(0..n)", "c + 0.001*(double)i", "c + 0.001d0*real(i-1,8)")
add("grid_sin", "r", "sin(c + 0.001 * Float64(0..n))", "sin(c + 0.001*(double)i)", "sin(c + 0.001d0*real(i-1,8))", 12)
add("range_map", "r", "method_for(range<Ix>) <@> lambda(k) -> { let t = c + 0.001 * Float64(k)\n  t * (1.0 - t) }", "({double t = c + 0.001*(double)i; t*(1.0-t);})", "(c + 0.001d0*real(i-1,8))*(1d0 - (c + 0.001d0*real(i-1,8)))")
# units
add("units", "fu", "x * dt + y", "x[i]*c + y[i]", "x*c + y")
# rank two
add("mat_ops", "m", "a * c + b", "a[i][j]*c + b[i][j]", "a*c + b")
add("mat_row", "m", "method_for(a) <@> lambda(row: Array<Float64 like Jx>) -> row * c + row(0)", "a[i][j]*c + a[i][0]", "@row")
# a generic function lifted over the array
add("generic", "f8", "f(x, y, c)", "x[i]*y[i] + c", "x*y + c", 0.4, "function f(a: T^1, b: T^1, k: T^0) -> T^1 = a * b + k\n")

SIZES = {"s": 1003, "l": 2000003}
NJ = 17   # the inner length of the rank-two programs: rows n / 17

BGEN = """function gi(k: Int64, seed: Int64) -> Int64 = {
    let h1 = ((k + seed) * 1103515245 + 12345) % 2147483648
    let h2 = (h1 * (h1 / 4096 + 1)) % 2147483648
    (h2 * 1103515245 + 12345) % 2147483648
}
function gen(k: Int64, seed: Int64) -> Float64 = Float64(gi(k, seed)) / 2147483648.0
"""
CGEN = """#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <math.h>
#include <time.h>
#ifdef __cplusplus
#include <complex>
#else
#include <complex.h>
#endif
#ifdef MVEC
/* the vector math library by declaration: what an expert writes to get libmvec without -ffast-math */
#pragma omp declare simd notinbranch
extern double exp(double) __attribute__((const,nothrow));
#pragma omp declare simd notinbranch
extern double log(double) __attribute__((const,nothrow));
#pragma omp declare simd notinbranch
extern double sin(double) __attribute__((const,nothrow));
#pragma omp declare simd notinbranch
extern double cos(double) __attribute__((const,nothrow));
#pragma omp declare simd notinbranch
extern double tan(double) __attribute__((const,nothrow));
#pragma omp declare simd notinbranch
extern double tanh(double) __attribute__((const,nothrow));
#pragma omp declare simd notinbranch
extern double sinh(double) __attribute__((const,nothrow));
#pragma omp declare simd notinbranch
extern double cosh(double) __attribute__((const,nothrow));
#pragma omp declare simd notinbranch
extern double asin(double) __attribute__((const,nothrow));
#pragma omp declare simd notinbranch
extern double acos(double) __attribute__((const,nothrow));
#pragma omp declare simd notinbranch
extern double atan(double) __attribute__((const,nothrow));
#pragma omp declare simd notinbranch
extern double log10(double) __attribute__((const,nothrow));
#pragma omp declare simd notinbranch
extern double atan2(double, double) __attribute__((const,nothrow));
#pragma omp declare simd notinbranch
extern double pow(double, double) __attribute__((const,nothrow));
#pragma omp declare simd notinbranch
extern float expf(float) __attribute__((const,nothrow));
#pragma omp declare simd notinbranch
extern float sinf(float) __attribute__((const,nothrow));
#pragma omp declare simd notinbranch
extern float powf(float, float) __attribute__((const,nothrow));
#define SIMD _Pragma("omp simd")
#else
#define SIMD
#endif
static int64_t gi(int64_t k, int64_t seed) {
  int64_t h1 = ((k + seed) * 1103515245 + 12345) % 2147483648LL;
  int64_t h2 = (h1 * (h1 / 4096 + 1)) % 2147483648LL;
  return (h2 * 1103515245 + 12345) % 2147483648LL; }
static double gen(int64_t k, int64_t seed) { return (double)gi(k, seed) / 2147483648.0; }
static double now(void) { struct timespec t; clock_gettime(CLOCK_MONOTONIC, &t); return t.tv_sec + 1e-9 * t.tv_nsec; }
"""
FGEN = """module g
use iso_fortran_env
implicit none
contains
pure elemental integer(8) function gi(k, seed)
  integer(8), intent(in) :: k, seed
  integer(8) :: h1, h2
  h1 = mod((k + seed) * 1103515245_8 + 12345_8, 2147483648_8)
  h2 = mod(h1 * (h1 / 4096_8 + 1_8), 2147483648_8)
  gi = mod(h2 * 1103515245_8 + 12345_8, 2147483648_8)
end function
pure elemental real(8) function gen(k, seed)
  integer(8), intent(in) :: k, seed
  gen = real(gi(k, seed), 8) / 2147483648d0
end function
"""
# per kind: inputs [(name, blade type, blade init, c name, c type, c init, f type, f init)], c-type of c, out
def kinds(kind):
    f8 = lambda nm, sd: (nm, "Float64", f"gen(Int64(q), {sd})", nm, "double", f"gen(i, {sd})", "real(8)", f"gen(i-1_8, {sd}_8)")
    f4 = lambda nm, sd: (nm, "Float32", f"Float32(gen(Int64(q), {sd}))", nm, "float", f"(float)gen(i, {sd})", "real(4)", f"real(gen(i-1_8, {sd}_8),4)")
    i8 = lambda nm, sd: (nm, "Int64", f"gi(Int64(q), {sd}) % 100000 + 1", nm + "_", "int64_t", f"gi(i, {sd}) % 100000 + 1", "integer(8)", f"mod(gi(i-1_8, {sd}_8), 100000_8) + 1_8")
    i4 = lambda nm, sd: (nm, "Int32", f"Int32(gi(Int64(q), {sd}) % 10000 + 1)", nm + "_", "int32_t", f"(int32_t)(gi(i, {sd}) % 10000 + 1)", "integer(4)", f"int(mod(gi(i-1_8, {sd}_8), 10000_8) + 1_8, 4)")
    z16 = lambda nm, sd: (nm, "Complex128", f"complex(gen(Int64(q), {sd}), gen(Int64(q), {sd+7}))", nm, "double _Complex", f"gen(i, {sd}) + gen(i, {sd+7})*I", "complex(8)", f"cmplx(gen(i-1_8, {sd}_8), gen(i-1_8, {sd+7}_8), 8)")
    z8 = lambda nm, sd: (nm, "Complex64", f"complex(Float32(gen(Int64(q), {sd})), Float32(gen(Int64(q), {sd+7})))", nm, "float _Complex", f"(float)gen(i, {sd}) + (float)gen(i, {sd+7})*I", "complex(4)", f"cmplx(real(gen(i-1_8, {sd}_8),4), real(gen(i-1_8, {sd+7}_8),4), 4)")
    c8 = ("Float64", "p * 0.001", "double", "p*0.001", "real(8)", "p*0.001d0")
    ci8 = ("Int64", "Int64(floor(p)) % 7", "int64_t", "(int64_t)floor(p) % 7", "integer(8)", "mod(int(p, 8), 7_8)")
    X = {"f8": ([f8("x", 1019), f8("y", 2038), f8("z", 3057)], c8, ("Float64", "O", "double", "O", "real(8)", "O"))}
    X["b"] = (X["f8"][0], c8, ("Bool", "(if O then 1.0 else 0.5)", "unsigned char", "(O ? 1.0 : 0.5)", "logical(1)", "merge(1d0, 0.5d0, O)"))
    X["fi"] = (X["f8"][0], c8, ("Int64", "Float64(O)", "int64_t", "(double)O", "integer(8)", "real(O,8)"))
    X["fi4"] = (X["f8"][0], c8, ("Int32", "Float64(O)", "int32_t", "(double)O", "integer(4)", "real(O,8)"))
    X["i8"] = ([i8("i", 1019), i8("j", 2038)], ci8, X["fi"][2])
    X["if"] = ([i8("i", 1019), i8("j", 2038)], c8, X["f8"][2])
    X["i4"] = ([i4("i", 1019), i4("j", 2038)], ("Int32", "Int32(floor(p)) % Int32(7)", "int32_t", "(int32_t)floor(p) % 7", "integer(4)", "mod(int(p, 4), 7)"), X["fi4"][2])
    X["f4"] = ([f4("x", 1019), f4("y", 2038)], ("Float32", "Float32(p * 0.001)", "float", "(float)(p*0.001)", "real(4)", "real(p*0.001d0,4)"), ("Float32", "Float64(O)", "float", "(double)O", "real(4)", "real(O,8)"))
    X["z16"] = ([z16("w", 1019), z16("v", 2038)], ("Complex128", "complex(p * 0.001, 0.5)", "double _Complex", "p*0.001 + 0.5*I", "complex(8)", "cmplx(p*0.001d0, 0.5d0, 8)"), ("Complex128", "abs(O)", "double _Complex", "cabs(O)", "complex(8)", "abs(O)"))
    X["zf"] = (X["z16"][0], X["z16"][1], X["f8"][2])
    X["z8"] = ([z8("w", 1019), z8("v", 2038)], ("Complex64", "complex(Float32(p * 0.001), Float32(0.5))", "float _Complex", "(float)(p*0.001) + 0.5f*I", "complex(4)", "cmplx(real(p*0.001d0,4), 0.5, 4)"), ("Complex64", "Float64(abs(O))", "float _Complex", "(double)cabsf(O)", "complex(4)", "real(abs(O),8)"))
    X["r"] = ([], c8, X["f8"][2])
    X["fu"] = (X["f8"][0][:2], c8, X["f8"][2])
    return X[kind]

def reps_for(n, cost):
    return int(max(3, min(300000, 6e7 / (n * cost + 60)))) if n < 100000 else int(max(3, min(30, 6e7 / (n * (cost + 0.6)))))

def write(out, name, sz):
    kind, bl, ce, fe, cost, decl = I[name]
    n = SIZES[sz]; R = reps_for(n, cost); base = os.path.join(out, f"{name}_{sz}")
    if kind == "m": return write_mat(out, name, sz)
    ins, cc, o = kinds(kind)
    units = kind == "fu"
    # ---- Blade
    b = f"let static n: Int64 = {n}\ntype Ix = Idx<n>\ntype Rep = Idx<{R}>\n" + BGEN + decl
    T = lambda t, nm: (f"Float64<{'mps' if nm=='x' else 'meters'}>" if units else t)
    if units: b = "Unit meters\nUnit seconds\nUnit mps = meters / seconds\nlet one_mps: Float64<mps> = 1.0\nlet one_meters: Float64<meters> = 1.0\nlet one_second: Float64<seconds> = 1.0\n" + b
    ps = "".join(f"{nm}: Array<{T(t,nm)} like Ix>, " for nm, t, *_ in ins)
    cdecl = "dt: Float64<seconds>" if units else f"c: {cc[0]}"
    outT = "Float64<meters>" if units else o[0]
    b += f"function kernel({ps}{cdecl}) -> Array<{outT} like Ix> = {bl} |> compute\n"
    for nm, t, init, *_ in ins:
        if units: init = f"{init} * one_{'mps' if nm=='x' else 'meters'}"
        b += f"let {nm}: Array<{T(t,nm)} like Ix> = method_for(range<Ix>) <@> lambda(q) -> {init} |> compute\n"
    ce_b = cc[1] + (" * one_second" if units else "")
    pick = o[1].replace("O", "o(((Int64(t) * 7) % n : Ix))")
    if units: pick += " / one_meters"
    b += f"""let rec s: Array<Float64 like Rep> =
    match s with
    | zero -> zero
    | prefix :: t -> prefix :: {{ let p = prefix(t - 1)
                                 let o = kernel({''.join(nm + ', ' for nm, *_ in ins)}{ce_b})
                                 {pick} }}
let checksum = reduce(s, (+))
"""
    open(base + ".blade", "w").write(b)
    # ---- C
    c = CGEN + f"#define N {n}\n#define R {R}\n"
    c += "__attribute__((noinline)) static void kernel(" + "".join(f"const {i[4]} *restrict {i[3]}, " for i in ins) + f"{cc[2]} c, {o[2]} *restrict o) {{\n  SIMD\n  for (int64_t i = 0; i < N; i++) o[i] = {ce};\n}}\n"
    c += "int main(void) {\n  double t0 = now();\n" + "".join(f"  {i[4]} *{i[3]} = malloc(N * sizeof *{i[3]}); for (int64_t i = 0; i < N; i++) {i[3]}[i] = {i[5]};\n" for i in ins)
    c += f"  {o[2]} *o = malloc(N * sizeof *o); double *s = malloc(R * sizeof *s); double p = 0;\n"
    pk = o[3].replace("O", "o[(t * 7) % N]")
    c += f"  for (int64_t t = 0; t < R; t++) {{ kernel({''.join(i[3] + ', ' for i in ins)}{cc[3]}, o); s[t] = p = {pk}; }}\n"
    c += '  double sum = 0; for (int64_t t = 0; t < R; t++) sum += s[t];\n  printf("completed in %.9fs\\nchecksum = %.17g\\n", now() - t0, sum);\n}\n'
    open(base + ".c", "w").write(c)
    # ---- Fortran
    fnames = [i[3] for i in ins]
    f = FGEN + "subroutine kernel(" + "".join(x + ", " for x in fnames) + f"c, o)\n  integer(8), parameter :: n = {n}\n"
    for i in ins: f += f"  {i[6]}, intent(in) :: {i[3]}(n)\n"
    f += f"  {cc[4]}, intent(in), value :: c\n  {o[4]}, intent(out) :: o(n)\n  integer(8) :: i\n"
    if fe.startswith("@"): f += "  do i = 1, n\n    " + fe[1:].replace("; ", "\n    ").replace(";", "\n") + "\n  end do\n"
    elif kind == "r": f += f"  do i = 1, n\n    o(i) = {fe}\n  end do\n"
    else: f += f"  o = {fe.replace('anint(x*0) + ', '')}\n"
    f += "end subroutine\nend module\nprogram p_\nuse g\n" + f"integer(8), parameter :: n = {n}, r = {R}\n"
    for i in ins: f += f"{i[6]}, allocatable :: {i[3]}(:)\n"
    f += f"{o[4]}, allocatable :: o(:)\nreal(8), allocatable :: s(:)\nreal(8) :: p\ninteger(8) :: i, t, t0, t1, hz\n"
    f += "call system_clock(t0, hz)\n" + "".join(f"allocate({i[3]}(n))\ndo i = 1, n\n {i[3]}(i) = {i[7]}\nend do\n" for i in ins)
    pk = o[5].replace("O", "o(mod(t * 7, n) + 1)")
    f += f"allocate(o(n), s(r))\np = 0\ndo t = 0, r - 1\n  call kernel({''.join(x + ', ' for x in fnames)}{cc[5]}, o)\n  p = {pk}\n  s(t + 1) = p\nend do\np = sum(s)\ncall system_clock(t1)\n"
    f += "print '(a,f0.9,a)', 'completed in ', real(t1 - t0, 8) / real(hz, 8), 's'\nprint '(a,es25.17)', 'checksum = ', p\nend program\n"
    if "i_" in f: f = f.replace("i_", "ii").replace("j_", "jj")
    open(base + ".f90", "w").write(f)

def write_mat(out, name, sz):
    kind, bl, ce, fe, cost, decl = I[name]
    ni = SIZES[sz] // NJ; n = ni * NJ; R = reps_for(n, cost); base = os.path.join(out, f"{name}_{sz}")
    b = f"let static ni: Int64 = {ni}\ntype Ix = Idx<ni>\ntype Jx = Idx<{NJ}>\ntype Rep = Idx<{R}>\n" + BGEN
    M = "Array<Float64 like Ix, Jx>"
    b += f"function kernel(a: {M}, b: {M}, c: Float64) -> {M} = {bl} |> compute\n"
    for nm, sd in (("a", 1019), ("b", 2038)): b += f"let {nm}: {M} = method_for(range<Ix>, range<Jx>) <@> lambda(q, r) -> gen(Int64(q) * {NJ} + Int64(r), {sd}) |> compute\n"
    b += f"""let rec s: Array<Float64 like Rep> =
    match s with
    | zero -> zero
    | prefix :: t -> prefix :: {{ let o = kernel(a, b, prefix(t - 1) * 0.001)
                                 o(((Int64(t) * 7) % ni : Ix), 3) }}
let checksum = reduce(s, (+))
"""
    open(base + ".blade", "w").write(b)
    c = CGEN + f"#define NI {ni}\n#define NJ {NJ}\n#define R {R}\ntypedef double Row[NJ];\n"
    c += f"__attribute__((noinline)) static void kernel(const Row *restrict a, const Row *restrict b, double c, Row *restrict o) {{\n  for (int64_t i = 0; i < NI; i++) for (int64_t j = 0; j < NJ; j++) o[i][j] = {ce};\n}}\n"
    c += """int main(void) { double t0 = now();
  Row *a = malloc(NI * sizeof(Row)), *b = malloc(NI * sizeof(Row)), *o = malloc(NI * sizeof(Row)); double *s = malloc(R * sizeof *s), p = 0;
  for (int64_t i = 0; i < NI; i++) for (int64_t j = 0; j < NJ; j++) { a[i][j] = gen(i * NJ + j, 1019); b[i][j] = gen(i * NJ + j, 2038); }
  for (int64_t t = 0; t < R; t++) { kernel(a, b, p * 0.001, o); s[t] = p = o[(t * 7) % NI][3]; }
  double sum = 0; for (int64_t t = 0; t < R; t++) sum += s[t];
  printf("completed in %.9fs\\nchecksum = %.17g\\n", now() - t0, sum); }
"""
    open(base + ".c", "w").write(c)
    body = "  o = a*c + b\n" if fe != "@row" else f"  integer(8) :: i, j\n  do i = 1, ni\n   do j = 1, nj\n    o(j,i) = a(j,i)*c + a(1,i)\n   end do\n  end do\n"
    f = FGEN + f"subroutine kernel(a, b, c, o)\n  integer(8), parameter :: ni = {ni}, nj = {NJ}\n  real(8), intent(in) :: a(nj,ni), b(nj,ni)\n  real(8), value :: c\n  real(8), intent(out) :: o(nj,ni)\n" + body
    f += f"""end subroutine
end module
program p_
use g
integer(8), parameter :: ni = {ni}, nj = {NJ}, r = {R}
real(8), allocatable :: a(:,:), b(:,:), o(:,:), s(:)
real(8) :: p
integer(8) :: i, j, t, t0, t1, hz
call system_clock(t0, hz)
allocate(a(nj,ni), b(nj,ni), o(nj,ni), s(r))
do i = 1, ni
 do j = 1, nj
  a(j,i) = gen((i-1)*nj + j-1, 1019_8)
  b(j,i) = gen((i-1)*nj + j-1, 2038_8)
 end do
end do
p = 0
do t = 0, r - 1
  call kernel(a, b, p*0.001d0, o)
  p = o(4, mod(t*7, ni) + 1)
  s(t+1) = p
end do
p = sum(s)
call system_clock(t1)
print '(a,f0.9,a)', 'completed in ', real(t1 - t0, 8) / real(hz, 8), 's'
print '(a,es25.17)', 'checksum = ', p
end program
"""
    open(base + ".f90", "w").write(f)

if __name__ == "__main__":
    out = sys.argv[1]; sizes = sys.argv[2].split(","); names = sys.argv[3:] or list(I)
    os.makedirs(out, exist_ok=True)
    for n in names:
        for s in sizes: write(out, n, s)

/* blade_select_fold.h -- folds whose kernel PICKS one of its two arguments by one comparison: a maximum, a minimum
 * (`reduce(x, lambda(a, b) -> if a > b then a else b)`), and the search for the cell where one stands (argmax).
 *
 * NO REORDER LICENCE IS USED. The value is the serial left fold's, bit for bit, in every build, `where repro` and
 * BLADE_FP_REPRO=1 included. A selection returns one of the cells, never a rounded sum, so the order of the steps
 * can only show in two places, and both are repaired:
 *
 *   NaN. Every comparison with a NaN is false. `a > b ? a : b` (the accumulator first) then takes the cell, so the
 *   chain forgets all that came before the LAST NaN, and the vector form is right only without one. The loop looks
 *   for NaNs as it goes (one compare for two vectors); when it met one, the fold starts again after the last.
 *   `b > a ? b : a` (the cell first) keeps the accumulator, so the chain skips NaNs as every lane does.
 *   Zeros. +0 and -0 compare equal: the serial chain returns the first or the last of the equal cells, the lanes
 *   any. Only zeros are equal without being the same bits, so a result that is zero is looked up again.
 *
 * KINDS (BSF_*): which comparison keeps what, for an accumulator a and a cell x:
 *   0  a >  x ? a : x      4  a <  x ? a : x      (equal: the cell, the later one;  NaN: the cell)
 *   1  a >= x ? a : x      5  a <= x ? a : x      (equal: the accumulator, the earlier; NaN: the cell)
 *   2  x >  a ? x : a      6  x <  a ? x : a      (equal: the accumulator;           NaN: the accumulator)
 *   3  x >= a ? x : a      7  x <= a ? x : a      (equal: the cell;                   NaN: the accumulator)
 *
 * C, not C++: the C++ lane includes it (blade_fold_select.hpp wraps it) and the LLVM lane's helper object compiles
 * it. Vectors are GCC / clang vector extensions of 64 bytes with AVX-512, else 32: the width never shows in a value.
 */
#ifndef BLADE_SELECT_FOLD_H
#define BLADE_SELECT_FOLD_H

#include <stddef.h>
#include <stdint.h>
#include <string.h>

#if defined(__GNUC__) || defined(__clang__)
#if defined(__AVX512F__)
#define BSF_VB 64
#else
#define BSF_VB 32
#endif

#define BSF_STEP_0(a, x) ((a) > (x) ? (a) : (x))
#define BSF_STEP_1(a, x) ((a) >= (x) ? (a) : (x))
#define BSF_STEP_2(a, x) ((x) > (a) ? (x) : (a))
#define BSF_STEP_3(a, x) ((x) >= (a) ? (x) : (a))
#define BSF_STEP_4(a, x) ((a) < (x) ? (a) : (x))
#define BSF_STEP_5(a, x) ((a) <= (x) ? (a) : (x))
#define BSF_STEP_6(a, x) ((x) < (a) ? (x) : (a))
#define BSF_STEP_7(a, x) ((x) <= (a) ? (x) : (a))

/* clang chooses between vectors with `?:` in C only for its own vector spelling */
#if defined(__clang__)
#define BSF_VEC(T, NAME, BYTES) typedef T NAME __attribute__((ext_vector_type((BYTES) / sizeof(T))))
#else
#define BSF_VEC(T, NAME, BYTES) typedef T NAME __attribute__((vector_size(BYTES)))
#endif
#define BSF_VECS(T, S) BSF_VEC(T, bsf_v##S, BSF_VB); BSF_VEC(T, bsf_h##S, 32); BSF_VEC(T, bsf_q##S, 16);
BSF_VECS(double, f64) BSF_VECS(float, f32) BSF_VECS(int64_t, i64) BSF_VECS(int32_t, i32)

/* BSF_ORD_*(k, u, v): the mask k, and no lane of u or v is a NaN. BSF_ALL: k at the start; BSF_SEEN: some lane fell. */
#if defined(__AVX512F__) && !defined(__clang__)
#define BSF_MASK_f64 unsigned char
#define BSF_MASK_f32 unsigned short
#define BSF_ALL_f64 0xFF
#define BSF_ALL_f32 0xFFFF
#define BSF_ORD_f64(k, u, v) __builtin_ia32_cmppd512_mask((u), (v), 7, (k), 4)
#define BSF_ORD_f32(k, u, v) __builtin_ia32_cmpps512_mask((u), (v), 7, (k), 4)
#define BSF_SEEN_f64(k) ((k) != 0xFF)
#define BSF_SEEN_f32(k) ((k) != 0xFFFF)
#else
#define BSF_MASK_f64 bsf_vi64
#define BSF_MASK_f32 bsf_vi32
#define BSF_ALL_f64 (~(bsf_vi64){0})
#define BSF_ALL_f32 (~(bsf_vi32){0})
#define BSF_ORD_f64(k, u, v) ((k) & (bsf_vi64)((u) == (u)) & (bsf_vi64)((v) == (v)))
#define BSF_ORD_f32(k, u, v) ((k) & (bsf_vi32)((u) == (u)) & (bsf_vi32)((v) == (v)))
static inline int bsf_seen_(const int64_t *p) { int64_t r = -1; for (int i = 0; i < BSF_VB / 8; i++) r &= p[i]; return r != -1; }
static inline int BSF_SEEN_f64(bsf_vi64 k) { int64_t t[BSF_VB / 8]; memcpy(t, &k, BSF_VB); return bsf_seen_(t); }
static inline int BSF_SEEN_f32(bsf_vi32 k) { int64_t t[BSF_VB / 8]; memcpy(t, &k, BSF_VB); return bsf_seen_(t); }
#endif

/* The fold in vectors, n >= W cells, from `*acc`, which is no NaN. Answers 0, or 1 when the kind drops what precedes a
 * NaN and there was one: then *acc means nothing.
 * Taking a cell twice changes nothing here (that is what a sum cannot do), so the loop has no scalar ends: one
 * unaligned vector covers the cells before the first 64-byte boundary and one the last cells, both overlapping the
 * rest. Aligned reads are worth up to 1.9 times when the cells come from the second-level cache. */
#define BSF_VECTORS(S, T, KIND, CHECK)                                                                           \
static inline __attribute__((always_inline)) int bsf_vectors_##S##_##KIND(T *acc, const T *p, size_t n) {        \
    enum { W = BSF_VB / sizeof(T), B = 8 * W };                                                                  \
    bsf_v##S a[8], x[8]; bsf_h##S h0, h1; bsf_q##S q0, q1;                                                       \
    a[0] = *acc - (bsf_v##S){0};                                                                                 \
    CHECK(BSF_MASK_##S ord = BSF_ALL_##S;)                                                                       \
    memcpy(&x[0], p, BSF_VB); memcpy(&x[1], p + n - W, BSF_VB);                                                  \
    a[0] = BSF_STEP_##KIND(a[0], x[0]);                                                                          \
    a[0] = BSF_STEP_##KIND(a[0], x[1]);                                                                          \
    CHECK(ord = BSF_ORD_##S(ord, x[0], x[1]);)                                                                   \
    size_t i = (BSF_VB - (size_t)((uintptr_t)p % BSF_VB)) / sizeof(T);                                           \
    if (i < n && n - i >= B) {                                                                                   \
        for (int k = 1; k < 8; k++) a[k] = a[0];                                                                 \
        for (; n - i >= B; i += B) {                                                                             \
            _Pragma("GCC unroll 8") for (int k = 0; k < 8; k++) memcpy(&x[k], p + i + k * W, BSF_VB);            \
            _Pragma("GCC unroll 8") for (int k = 0; k < 8; k++) a[k] = BSF_STEP_##KIND(a[k], x[k]);              \
            CHECK(_Pragma("GCC unroll 4") for (int k = 0; k < 8; k += 2) ord = BSF_ORD_##S(ord, x[k], x[k + 1]);) \
        }                                                                                                        \
        for (int k = 1; k < 8; k++) a[0] = BSF_STEP_##KIND(a[0], a[k]);                                          \
    }                                                                                                            \
    for (; i < n && n - i >= W; i += W) {                                                                        \
        memcpy(&x[0], p + i, BSF_VB);                                                                            \
        a[0] = BSF_STEP_##KIND(a[0], x[0]);                                                                      \
        CHECK(ord = BSF_ORD_##S(ord, x[0], x[0]);)                                                               \
    }                                                                                                            \
    CHECK(if (BSF_SEEN_##S(ord)) return 1;)                                                                      \
    memcpy(&h0, &a[0], 32);                                                                                      \
    if (BSF_VB == 64) { memcpy(&h1, (char *)&a[0] + BSF_VB - 32, 32); h0 = BSF_STEP_##KIND(h0, h1); }            \
    memcpy(&q0, &h0, 16); memcpy(&q1, (char *)&h0 + 16, 16);                                                     \
    q0 = BSF_STEP_##KIND(q0, q1);                                                                                \
    { T r = q0[0]; for (int w = 1; w < (int)(16 / sizeof(T)); w++) r = BSF_STEP_##KIND(r, q0[w]); *acc = r; }    \
    return 0;                                                                                                    \
}
#define BSF_YES(...) __VA_ARGS__
#define BSF_NO(...)

/* The zero the serial chain ends with (the result is known to be a zero): the first or the last one of
 * seed, p[0], ..., p[n - 1]. */
#define BSF_ZERO(S, T)                                                                                           \
static __attribute__((noinline)) T bsf_zero_##S(T seed, const T *p, size_t n, int last) {                        \
    if (last) { while (n > 0) { n--; if (p[n] == 0) return p[n]; } return seed; }                                \
    if (seed == 0) return seed;                                                                                  \
    for (size_t i = 0; i < n; i++) if (p[i] == 0) return p[i];                                                   \
    return seed;                                                                                                 \
}
BSF_ZERO(f64, double)
BSF_ZERO(f32, float)

#define BSF_CHAIN(T, KIND, r, p, n) for (size_t bsf_i = 0; bsf_i < (n); bsf_i++) r = BSF_STEP_##KIND(r, (p)[bsf_i]);

/* Kinds that take the cell on a NaN: 0, 1, 4, 5. */
#define BSF_FLOAT_DROP(S, T, KIND, LAST)                                                                         \
BSF_VECTORS(S, T, KIND, BSF_YES)                                                                                 \
static __attribute__((noinline)) T bsf_fold_##S##_##KIND(T seed, const T *p, size_t n) {                         \
    enum { W = BSF_VB / sizeof(T) };                                                                             \
    T r = seed;                                                                                                  \
    while (r != r && n > 0) { r = p[0]; p++; n--; }                                                              \
    if (n < W) { BSF_CHAIN(T, KIND, r, p, n) return r; }                                                         \
    T first = r;                                                                                                 \
    if (bsf_vectors_##S##_##KIND(&r, p, n)) {                                                                    \
        size_t j = n; while (p[j - 1] == p[j - 1]) j--;                                                          \
        if (j == n) return p[n - 1];                                                                             \
        r = first = p[j]; p += j + 1; n -= j + 1;                                                                \
        if (n < W) { BSF_CHAIN(T, KIND, r, p, n) return r; }                                                     \
        bsf_vectors_##S##_##KIND(&r, p, n);                                                                      \
    }                                                                                                            \
    return r == 0 ? bsf_zero_##S(first, p, n, LAST) : r;                                                         \
}
/* Kinds that keep the accumulator on a NaN: 2, 3, 6, 7. */
#define BSF_FLOAT_KEEP(S, T, KIND, LAST)                                                                         \
BSF_VECTORS(S, T, KIND, BSF_NO)                                                                                  \
static __attribute__((noinline)) T bsf_fold_##S##_##KIND(T seed, const T *p, size_t n) {                         \
    enum { W = BSF_VB / sizeof(T) };                                                                             \
    T r = seed;                                                                                                  \
    if (r != r) return r;                                                                                        \
    if (n < W) { BSF_CHAIN(T, KIND, r, p, n) return r; }                                                         \
    bsf_vectors_##S##_##KIND(&r, p, n);                                                                          \
    return r == 0 ? bsf_zero_##S(seed, p, n, LAST) : r;                                                          \
}
#define BSF_INT(S, T, KIND)                                                                                      \
BSF_VECTORS(S, T, KIND, BSF_NO)                                                                                  \
static __attribute__((noinline)) T bsf_fold_##S##_##KIND(T seed, const T *p, size_t n) {                         \
    T r = seed;                                                                                                  \
    if (n < BSF_VB / sizeof(T)) { BSF_CHAIN(T, KIND, r, p, n) return r; }                                        \
    bsf_vectors_##S##_##KIND(&r, p, n);                                                                          \
    return r;                                                                                                    \
}
#define BSF_FLOAT(S, T)                                                                                          \
    BSF_FLOAT_DROP(S, T, 0, 1) BSF_FLOAT_DROP(S, T, 1, 0) BSF_FLOAT_KEEP(S, T, 2, 0) BSF_FLOAT_KEEP(S, T, 3, 1)  \
    BSF_FLOAT_DROP(S, T, 4, 1) BSF_FLOAT_DROP(S, T, 5, 0) BSF_FLOAT_KEEP(S, T, 6, 0) BSF_FLOAT_KEEP(S, T, 7, 1)
BSF_FLOAT(f64, double)
BSF_FLOAT(f32, float)
BSF_INT(i64, int64_t, 0) BSF_INT(i64, int64_t, 4)
BSF_INT(i32, int32_t, 0) BSF_INT(i32, int32_t, 4)

/* The position of the first of n cells that equals best; one does. */
#define BSF_FIRST(S, T)                                                                                          \
static inline size_t bsf_first_##S(const T *p, T best, size_t n) {                                               \
    enum { W = BSF_VB / sizeof(T) };                                                                             \
    size_t i = 0;                                                                                                \
    BSF_SKIP_##S                                                                                                 \
    while (p[i] != best) i++;                                                                                    \
    (void)n; (void)W;                                                                                            \
    return i;                                                                                                    \
}
/* whole vectors without the cell, where one instruction answers for a vector */
#if defined(__AVX512F__) && defined(__AVX512DQ__) && !defined(__clang__)
#define BSF_SKIP(S, CMP, ...)                                                                                    \
    { const bsf_v##S b = best - (bsf_v##S){0}; bsf_v##S x;                                                       \
      for (; n - i >= W; i += W) { memcpy(&x, p + i, BSF_VB); if (CMP((bsf_c##S)x, (bsf_c##S)b, __VA_ARGS__)) break; } }
typedef double bsf_cf64 __attribute__((vector_size(64)));
typedef float bsf_cf32 __attribute__((vector_size(64)));
typedef long long bsf_ci64 __attribute__((vector_size(64)));
typedef int bsf_ci32 __attribute__((vector_size(64)));
#define BSF_SKIP_f64 BSF_SKIP(f64, __builtin_ia32_cmppd512_mask, 0, -1, 4)
#define BSF_SKIP_f32 BSF_SKIP(f32, __builtin_ia32_cmpps512_mask, 0, -1, 4)
#define BSF_SKIP_i64 BSF_SKIP(i64, __builtin_ia32_cmpq512_mask, 0, -1)
#define BSF_SKIP_i32 BSF_SKIP(i32, __builtin_ia32_cmpd512_mask, 0, -1)
#else
#define BSF_SKIP_f64
#define BSF_SKIP_f32
#define BSF_SKIP_i64
#define BSF_SKIP_i32
#endif
BSF_FIRST(f64, double)
BSF_FIRST(f32, float)
BSF_FIRST(i64, int64_t)
BSF_FIRST(i32, int32_t)

/* WHERE THE PICKED CELL STANDS: the position of the cell the serial chain ends with, or -1 when it ends with `seed`.
 * `nan_first` is the rule of the library's argmax: a NaN beats every number and is never replaced.
 * One block at a time: its extreme in vectors, then the chain's own question, does this cell replace the best one so
 * far? Only the block that holds the answer is searched, at the end. A block with a NaN in it, or a best cell that is
 * one, goes cell by cell. */
#define BSF_ARG(S, T, VMAX, VMIN)                                                                                \
static inline int bsf_takes_##S(int kind, int nan_first, T a, T x) {                                             \
    switch (kind) {                                                                                              \
        case 0: return !(a > x);                                                                                 \
        case 1: return !(a >= x);                                                                                \
        case 2: return x > a || (nan_first && x != x && a == a);                                                 \
        case 3: return x >= a;                                                                                   \
        case 4: return !(a < x);                                                                                 \
        case 5: return !(a <= x);                                                                                \
        case 6: return x < a || (nan_first && x != x && a == a);                                                 \
        default: return x <= a;                                                                                  \
    }                                                                                                            \
}                                                                                                                \
static __attribute__((noinline)) int64_t bsf_arg_##S(int kind, int nan_first, T seed, const T *p, size_t n) {    \
    enum { W = BSF_VB / sizeof(T), BL = 1024 };                                                                  \
    const int last = kind == 0 || kind == 3 || kind == 4 || kind == 7;                                           \
    T best = seed; int64_t at = -1; size_t lo = 0, hi = 0; /* lo < hi: the best cell is somewhere in there */    \
    for (size_t b = 0; b < n; b += BL) {                                                                         \
        size_t m = n - b < BL ? n - b : BL;                                                                      \
        T x = p[b];                                                                                              \
        if (m >= W && best == best && x == x                                                                     \
            && !(kind < 4 ? bsf_vectors_##S##_##VMAX(&x, p + b, m) : bsf_vectors_##S##_##VMIN(&x, p + b, m))) {  \
            if (bsf_takes_##S(kind, nan_first, best, x)) { best = x; lo = b; hi = b + m; }                       \
            continue;                                                                                            \
        }                                                                                                        \
        if (lo < hi) {                                                                                           \
            if (last) { size_t i = hi - 1; while (p[i] != best) i--; at = (int64_t)i; }                          \
            else at = (int64_t)(lo + bsf_first_##S(p + lo, best, hi - lo));                                    \
            lo = hi = 0;                                                                                         \
        }                                                                                                        \
        for (size_t i = b; i < b + m; i++)                                                                       \
            if (bsf_takes_##S(kind, nan_first, best, p[i])) { best = p[i]; at = (int64_t)i; }                    \
    }                                                                                                            \
    if (lo < hi) {                                                                                               \
        if (last) { size_t i = hi - 1; while (p[i] != best) i--; at = (int64_t)i; }                              \
        else at = (int64_t)(lo + bsf_first_##S(p + lo, best, hi - lo));                                        \
    }                                                                                                            \
    return at;                                                                                                   \
}
BSF_ARG(f64, double, 0, 4)
BSF_ARG(f32, float, 0, 4)
BSF_ARG(i64, int64_t, 0, 4)
BSF_ARG(i32, int32_t, 0, 4)

#endif /* GNUC || clang */
#endif /* BLADE_SELECT_FOLD_H */

// Blade: dense factorizations and the direct solvers on them -- LU, determinant,
// inverse, Cholesky, QR -- for row-major Float64 and Float32 matrices.
//
// The native bodies of the math module's synthesized kernels (MathDecls.fs) and of
// the LU nodes, for builds that may reorder. The Blade source of each kernel stays
// the definition: the interpreter, the LLVM lane and every reproducible build run it,
// and these agree with it to rounding, with the same conventions (signs, pivots, what
// is refused).
//
// One shape for all of them: a factor of NB columns by plain loops, then one
// matrix-matrix update of the rest (`sub_mul`), whose register tile does nearly all
// the arithmetic of a large size. `n` is a literal at almost every call, so a small
// size unrolls into straight code and never reaches the tile.
#pragma once
#include <algorithm>
#include <cmath>
#include <cstddef>
#include <cstdint>
#include <cstring>
#include <memory>
#include "blade_portability.hpp"
#include "blade_tiles.h"

// A body is one site per shape and wants its literal `n`: inlined into the function that calls it.
#if defined(__GNUC__) || defined(__clang__)
#define BLADE_DENSE_BODY inline __attribute__((always_inline))
#else
#define BLADE_DENSE_BODY inline
#endif

#if defined(__GNUC__) && !defined(__clang__)
#define BLADE_DENSE_UNROLL _Pragma("GCC unroll 8")
#elif defined(__clang__)
#define BLADE_DENSE_UNROLL _Pragma("clang loop unroll(full) vectorize(disable)")
#else
#define BLADE_DENSE_UNROLL
#endif

namespace blade_dense {

constexpr size_t NB = 48;      // columns factored by plain loops before one update
constexpr size_t SMALL = 40;   // sizes up to this are plain loops only

// (Below 8 terms in order: `fixed::solve` adds the same way, so `lu_solve(lu(A), b)` and
// `solve(A, b)` give the same bits at every size.)
template <class R> inline R dot(size_t n, const R* a, const R* b) {
  R s = 0;
  if (n < 8) {
    BLADE_DENSE_UNROLL for (size_t i = 0; i < n; i++) s += a[i] * b[i];
    return s;
  }
  BLADE_OMP_SIMD_REDUCTION(+:s)
  for (size_t i = 0; i < n; i++) s += a[i] * b[i];
  return s;
}
// y -= f * x
template <class R> inline void axpy_sub(size_t n, R f, const R* BLADE_RESTRICT x, R* BLADE_RESTRICT y) {
  BLADE_IVDEP
  for (size_t i = 0; i < n; i++) y[i] -= f * x[i];
}

#if defined(__GNUC__) || defined(__clang__)
template <class R> struct tile {
  typedef R vec __attribute__((vector_size(BLADE_TILE_VBYTES)));
  typedef R uvec __attribute__((vector_size(BLADE_TILE_VBYTES), aligned(sizeof(R)), may_alias));
  static constexpr size_t VL = BLADE_TILE_VBYTES / sizeof(R), MR = BLADE_TILE_MR, NR = VL * BLADE_TILE_NV;
  // c[MR][NR] -= l[MR][k] * u[k][NR], both packed.
  static void run(size_t k, const R* BLADE_RESTRICT l, const R* BLADE_RESTRICT u, R* c, size_t ldc) {
    vec a[MR][BLADE_TILE_NV];
    for (size_t r = 0; r < MR; r++) for (size_t v = 0; v < BLADE_TILE_NV; v++) a[r][v] = *reinterpret_cast<const uvec*>(c + r * ldc + v * VL);
    for (size_t t = 0; t < k; t++, l += MR, u += NR) {
      vec b[BLADE_TILE_NV];
      for (size_t v = 0; v < BLADE_TILE_NV; v++) b[v] = *reinterpret_cast<const uvec*>(u + v * VL);
      for (size_t r = 0; r < MR; r++) { const vec f = l[r] - vec{}; for (size_t v = 0; v < BLADE_TILE_NV; v++) a[r][v] -= f * b[v]; }
    }
    for (size_t r = 0; r < MR; r++) for (size_t v = 0; v < BLADE_TILE_NV; v++) *reinterpret_cast<uvec*>(c + r * ldc + v * VL) = a[r][v];
  }
};
#endif

// C -= L U with L m x k, U k x n (or, `trans`, U the transpose of an n x k matrix).
template <class R>
inline void sub_mul(size_t m, size_t n, size_t k, const R* L, size_t ldl, const R* U, size_t ldu, bool trans, R* C, size_t ldc) {
  if (!m || !n || !k) return;
#if defined(__GNUC__) || defined(__clang__)
  typedef tile<R> T;
  constexpr size_t MR = T::MR, NR = T::NR;
  const size_t ms = (m + MR - 1) / MR, ns = (n + NR - 1) / NR;
  std::unique_ptr<R[]> store(new R[k * (ms * MR + ns * NR)]);
  R* const lp = store.get();
  R* const up = lp + k * ms * MR;
  for (size_t s = 0; s < ms; s++) {
    R* d = lp + s * MR * k;
    const size_t h = std::min(MR, m - s * MR);
    for (size_t t = 0; t < k; t++, d += MR) {
      for (size_t r = 0; r < h; r++) d[r] = L[(s * MR + r) * ldl + t];
      for (size_t r = h; r < MR; r++) d[r] = 0;
    }
  }
  for (size_t s = 0; s < ns; s++) {
    R* d = up + s * NR * k;
    const size_t w = std::min(NR, n - s * NR);
    for (size_t t = 0; t < k; t++, d += NR) {
      if (trans) for (size_t c = 0; c < w; c++) d[c] = U[(s * NR + c) * ldu + t];
      else for (size_t c = 0; c < w; c++) d[c] = U[t * ldu + s * NR + c];
      for (size_t c = w; c < NR; c++) d[c] = 0;
    }
  }
  for (size_t i = 0; i < m; i += MR) {
    const size_t h = std::min(MR, m - i);
    for (size_t j = 0; j < n; j += NR) {
      const size_t w = std::min(NR, n - j);
      const R* const l = lp + i * k; const R* const u = up + j * k;
      if (h == MR && w == NR) { T::run(k, l, u, C + i * ldc + j, ldc); continue; }
      R edge[MR * NR] = {};
      for (size_t r = 0; r < h; r++) std::memcpy(edge + r * NR, C + (i + r) * ldc + j, w * sizeof(R));
      T::run(k, l, u, edge, NR);
      for (size_t r = 0; r < h; r++) std::memcpy(C + (i + r) * ldc + j, edge + r * NR, w * sizeof(R));
    }
  }
#else
  for (size_t i = 0; i < m; i++) for (size_t t = 0; t < k; t++) for (size_t j = 0; j < n; j++)
    C[i * ldc + j] -= L[i * ldl + t] * (trans ? U[j * ldu + t] : U[t * ldu + j]);
#endif
}

// The partial-pivoted LU of `a` in place: multipliers below the diagonal, piv[k] the
// row exchanged with row k. The pivot is the first of the largest magnitudes. False
// when a pivot is exactly zero: at once, or, `through`, after the whole elimination
// (that column then has nothing to eliminate). Every cell takes the source form's operations in
// its order, a DIVISION by the pivot included: the factors, the pivots and the refusals are the
// source form's to the bit when both are compiled the same way. The reciprocal of the pivot gave
// another row on up to 6 of 100 matrices with many near-ties (bench/notes/perf-review-2026-12-26.md, section 15).
template <class R>
BLADE_DENSE_BODY bool lu(size_t n, R* a, int64_t* piv, bool through = false) {
  bool regular = true;
  const size_t nb = n <= SMALL ? n : NB;
  for (size_t k = 0; k < n; k += nb) {
    const size_t e = std::min(n, k + nb);
    for (size_t c = k; c < e; c++) {
      size_t p = c;
      R big = std::fabs(a[c * n + c]);
      for (size_t i = c + 1; i < n; i++) { const R m = std::fabs(a[i * n + c]); if (m > big) { big = m; p = i; } }
      piv[c] = static_cast<int64_t>(p);
      if (p != c) for (size_t j = 0; j < n; j++) std::swap(a[c * n + j], a[p * n + j]);
      R d = a[c * n + c];
      if (d == R(0)) { if (!through) return false; regular = false; d = 1; }
      for (size_t i = c + 1; i < n; i++) {
        const R f = a[i * n + c] = a[i * n + c] / d;
        axpy_sub(e - c - 1, f, a + c * n + c + 1, a + i * n + c + 1);
      }
    }
    if (e == n) break;
    for (size_t c = k; c < e; c++)
      for (size_t i = c + 1; i < e; i++) axpy_sub(n - e, a[i * n + c], a + c * n + e, a + i * n + e);
    sub_mul(n - e, n - e, e - k, a + e * n + k, n, a + k * n + e, n, false, a + e * n + e, n);
  }
  return regular;
}

// A x = b from the factors.
template <class R> BLADE_DENSE_BODY void lu_solve(size_t n, const R* const* f, const int64_t* piv, const R* b, R* x) {
  if (x != b) for (size_t i = 0; i < n; i++) x[i] = b[i];
  for (size_t k = 0; k < n; k++) { const size_t p = static_cast<size_t>(piv[k]); if (p != k) std::swap(x[k], x[p]); }
  for (size_t i = 1; i < n; i++) x[i] -= dot(i, f[i], x);
  for (size_t i = n; i-- > 0;) x[i] = (x[i] - dot(n - 1 - i, f[i] + i + 1, x + i + 1)) / f[i][i];
}
// A^T x = b from the same factors.
template <class R> BLADE_DENSE_BODY void lu_solve_t(size_t n, const R* const* f, const int64_t* piv, const R* b, R* x) {
  if (x != b) for (size_t i = 0; i < n; i++) x[i] = b[i];
  for (size_t k = 0; k < n; k++) { x[k] /= f[k][k]; axpy_sub(n - 1 - k, x[k], f[k] + k + 1, x + k + 1); }
  for (size_t k = n; k-- > 1;) axpy_sub(k, x[k], f[k], x);
  for (size_t k = n; k-- > 0;) { const size_t p = static_cast<size_t>(piv[k]); if (p != k) std::swap(x[k], x[p]); }
}

// The operands come as row pointers (a row of a larger array need not touch the next); every result is one pool.
template <class R> inline void copy_rows(size_t m, size_t n, const R* const* a, R* to) {
  for (size_t i = 0; i < m; i++) for (size_t j = 0; j < n; j++) to[i * n + j] = a[i][j];
}

template <class R> struct work {   // n cells: in the frame when few
  R near[64]; std::unique_ptr<R[]> far; R* p;
  explicit work(size_t n) : far(n > 64 ? new R[n] : nullptr), p(n > 64 ? far.get() : near) {}
};

// A x = b in one go, false when A is singular.
template <class R> BLADE_DENSE_BODY bool solve(size_t n, const R* const* a, const R* b, R* x) {
  work<R> w(n * n); work<int64_t> piv(n); work<const R*> rows(n);
  copy_rows(n, n, a, w.p);
  if (!lu(n, w.p, piv.p)) return false;
  for (size_t i = 0; i < n; i++) rows.p[i] = w.p + i * n;
  lu_solve(n, rows.p, piv.p, b, x);
  return true;
}

// (`+ 0`: a zero determinant is +0 whatever the exchanges did to its sign)
template <class R> BLADE_DENSE_BODY R det(size_t n, const R* const* a) {
  work<R> w(n * n); work<int64_t> piv(n);
  copy_rows(n, n, a, w.p);
  lu(n, w.p, piv.p, true);
  R d = 1;
  for (size_t k = 0; k < n; k++) d *= piv.p[k] == static_cast<int64_t>(k) ? w.p[k * n + k] : -w.p[k * n + k];
  return d + R(0);
}

// x = a^-1, false when a is singular. With P a = L U: Y = L^-1 (lower triangular), then U X = Y, then the
// row exchanges undone on X's columns.
template <class R> BLADE_DENSE_BODY bool inverse(size_t n, const R* const* a, R* BLADE_RESTRICT x) {
  work<R> w(n * n); work<int64_t> piv(n);
  R* const f = w.p;
  copy_rows(n, n, a, f);
  if (!lu(n, f, piv.p)) return false;
  const size_t nb = n <= SMALL ? n : NB;
  for (size_t i = 0; i < n * n; i++) x[i] = 0;
  for (size_t k = 0; k < n; k += nb) {
    const size_t e = std::min(n, k + nb);
    sub_mul(e - k, k, k, f + k * n, n, x, n, false, x + k * n, n);
    for (size_t i = k; i < e; i++) {
      x[i * n + i] = 1;
      for (size_t c = k; c < i; c++) axpy_sub(c + 1, f[i * n + c], x + c * n, x + i * n);   // row c ends at its diagonal
    }
  }
  for (size_t e = n; e > 0;) {
    const size_t k = e % nb ? e - e % nb : e - nb;
    sub_mul(e - k, n, n - e, f + k * n + e, n, x + e * n, n, false, x + k * n, n);
    for (size_t i = e; i-- > k;) {
      for (size_t c = i + 1; c < e; c++) axpy_sub(n, f[i * n + c], x + c * n, x + i * n);
      const R by = R(1) / f[i * n + i];
      for (size_t j = 0; j < n; j++) x[i * n + j] *= by;
    }
    e = k;
  }
  for (size_t k = n; k-- > 0;) {
    const size_t p = static_cast<size_t>(piv.p[k]);
    if (p != k) for (size_t i = 0; i < n; i++) std::swap(x[i * n + k], x[i * n + p]);
  }
  return true;
}

// The lower-triangular l with a = l l^T, reading a's lower triangle; false when a is not positive definite.
template <class R> BLADE_DENSE_BODY bool cholesky(size_t n, const R* const* a, R* BLADE_RESTRICT l) {
  const size_t nb = n <= SMALL ? n : NB;
  for (size_t i = 0; i < n; i++) {
    for (size_t j = 0; j <= i; j++) l[i * n + j] = a[i][j];
    for (size_t j = i + 1; j < n; j++) l[i * n + j] = 0;
  }
  for (size_t k = 0; k < n; k += nb) {
    const size_t e = std::min(n, k + nb);
    for (size_t i = k; i < n; i++) {
      R* const li = l + i * n;
      const size_t to = std::min(i, e);
      for (size_t j = k; j < to; j++) li[j] = (li[j] - dot(j - k, li + k, l + j * n + k)) / l[j * n + j];
      if (i >= e) continue;
      const R d = li[i] - dot(i - k, li + k, li + k);
      if (!(d > R(0))) return false;
      li[i] = std::sqrt(d);
    }
    constexpr size_t STEP = 96;    // the update runs over the lower triangle in steps of rows
    for (size_t i = e; i < n; i += STEP) {
      const size_t h = std::min(STEP, n - i);
      sub_mul(h, i + h - e, e - k, l + i * n + k, n, l + e * n + k, n, true, l + i * n + e, n);
    }
    for (size_t i = e; i < n; i += 1) for (size_t j = i + 1; j < std::min(n, e + ((i - e) / STEP + 1) * STEP); j++) l[i * n + j] = 0;
  }
  return true;
}

// a = q r with q m x p, r p x n, p = min(m, n), r's diagonal not negative. Householder
// reflections on a copy held by COLUMN; reflection k is column k from row k down, scaled by the
// column's largest magnitude; beta(k) = 2 / v.v, 0 for a zero column.
template <class R> inline void reflect(size_t len, R beta, const R* BLADE_RESTRICT v, R* BLADE_RESTRICT c, size_t ldc, size_t count) {
  size_t j = 0;
  for (; j + 4 <= count; j += 4, c += 4 * ldc) {
    R* const c1 = c + ldc; R* const c2 = c1 + ldc; R* const c3 = c2 + ldc;
    R s0 = 0, s1 = 0, s2 = 0, s3 = 0;
    BLADE_OMP_SIMD_REDUCTION(+:s0,s1,s2,s3)
    for (size_t i = 0; i < len; i++) { s0 += v[i] * c[i]; s1 += v[i] * c1[i]; s2 += v[i] * c2[i]; s3 += v[i] * c3[i]; }
    s0 *= beta; s1 *= beta; s2 *= beta; s3 *= beta;
    BLADE_IVDEP
    for (size_t i = 0; i < len; i++) { const R x = v[i]; c[i] -= s0 * x; c1[i] -= s1 * x; c2[i] -= s2 * x; c3[i] -= s3 * x; }
  }
  for (; j < count; j++, c += ldc) axpy_sub(len, beta * dot(len, v, c), v, c);
}
template <class R> BLADE_DENSE_BODY void qr(size_t m, size_t n, const R* const* a, R* BLADE_RESTRICT q, R* BLADE_RESTRICT r) {
  const size_t p = std::min(m, n);
  work<R> cw(m * n), qw(p * m), bw(p), dw(p);
  R* const c = cw.p; R* const u = qw.p; R* const beta = bw.p; R* const diag = dw.p;
  for (size_t j = 0; j < n; j++) for (size_t i = 0; i < m; i++) c[j * m + i] = a[i][j];
  for (size_t k = 0; k < p; k++) {
    R* const v = c + k * m + k; const size_t len = m - k;
    R big = 0;
    for (size_t i = 0; i < len; i++) { const R g = std::fabs(v[i]); big = g <= big ? big : g; }   // a NaN is taken
    const R scale = big == R(0) ? R(1) : big;
    for (size_t i = 0; i < len; i++) v[i] /= scale;
    const R norm = std::sqrt(dot(len, v, v)), x0 = v[0], alpha = x0 > R(0) ? -norm : norm;
    const R vv = norm * (norm + std::fabs(x0));
    beta[k] = vv == R(0) ? R(0) : R(1) / vv;
    diag[k] = alpha * scale;
    v[0] = x0 - alpha;
    reflect(len, beta[k], v, v + m, m, n - k - 1);
  }
  for (size_t i = 0; i < p * m; i++) u[i] = 0;
  for (size_t j = 0; j < p; j++) u[j * m + j] = 1;
  for (size_t k = p; k-- > 0;) reflect(m - k, beta[k], c + k * m + k, u + k * m + k, m, p - k);
  for (size_t i = 0; i < m; i++) for (size_t j = 0; j < p; j++) { const R x = u[j * m + i]; q[i * p + j] = diag[j] < R(0) ? R(0) - x : x; }
  for (size_t i = 0; i < p; i++) for (size_t j = 0; j < n; j++) {
    const R x = c[j * m + i];
    r[i * n + j] = j < i ? R(0) : i == j ? std::fabs(diag[i]) : diag[i] < R(0) ? R(0) - x : x;
  }
}

// THE SAME FOR A SIZE UP TO 8 KNOWN TO THE COMPILER: straight code. Loops of two or three trips
// cost more as vector loops with their remainders than the arithmetic in them (a 3 x 3 inverse:
// 52 ns by the general body, 14 ns here).
namespace fixed {
template <size_t N, class R> BLADE_DENSE_BODY bool lu(R (&a)[N][N], size_t (&piv)[N], bool through) {
  bool regular = true;
  BLADE_DENSE_UNROLL for (size_t c = 0; c < N; c++) {
    size_t p = c;
    R big = std::fabs(a[c][c]);
    BLADE_DENSE_UNROLL for (size_t i = c + 1; i < N; i++) { const R m = std::fabs(a[i][c]); const bool up = m > big; p = up ? i : p; big = up ? m : big; }
    piv[c] = p;
    if (p != c) { BLADE_DENSE_UNROLL for (size_t j = 0; j < N; j++) std::swap(a[c][j], a[p][j]); }
    R d = a[c][c];
    if (d == R(0)) { if (!through) return false; regular = false; d = 1; }
    BLADE_DENSE_UNROLL for (size_t i = c + 1; i < N; i++) {
      const R f = a[i][c] = a[i][c] / d;
      BLADE_DENSE_UNROLL for (size_t j = c + 1; j < N; j++) a[i][j] -= f * a[c][j];
    }
  }
  return regular;
}
template <size_t N, class R> BLADE_DENSE_BODY void copy(const R* const* a, R (&f)[N][N]) {
  BLADE_DENSE_UNROLL for (size_t i = 0; i < N; i++) { BLADE_DENSE_UNROLL for (size_t j = 0; j < N; j++) f[i][j] = a[i][j]; }
}
template <size_t N, class R> BLADE_DENSE_BODY R det(const R* const* a) {
  R f[N][N]; size_t piv[N];
  copy<N>(a, f);
  lu<N>(f, piv, true);
  R d = 1;
  BLADE_DENSE_UNROLL for (size_t k = 0; k < N; k++) d *= piv[k] == k ? f[k][k] : -f[k][k];
  return d + R(0);
}
template <size_t N, class R> BLADE_DENSE_BODY bool solve(const R* const* a, const R* b, R* x) {
  R f[N][N], y[N]; size_t piv[N];
  copy<N>(a, f);
  if (!lu<N>(f, piv, false)) return false;
  BLADE_DENSE_UNROLL for (size_t i = 0; i < N; i++) y[i] = b[i];
  BLADE_DENSE_UNROLL for (size_t k = 0; k < N; k++) std::swap(y[k], y[piv[k]]);
  BLADE_DENSE_UNROLL for (size_t i = 1; i < N; i++) {
    R s = 0;
    BLADE_DENSE_UNROLL for (size_t k = 0; k < i; k++) s += f[i][k] * y[k];
    y[i] -= s;
  }
  BLADE_DENSE_UNROLL for (size_t r = 0; r < N; r++) {
    const size_t i = N - 1 - r;
    R s = 0;
    BLADE_DENSE_UNROLL for (size_t k = i + 1; k < N; k++) s += f[i][k] * y[k];
    y[i] = (y[i] - s) / f[i][i];
  }
  BLADE_DENSE_UNROLL for (size_t i = 0; i < N; i++) x[i] = y[i];
  return true;
}
template <size_t N, class R> BLADE_DENSE_BODY bool inverse(const R* const* a, R* x) {
  R f[N][N], y[N][N]; size_t piv[N], col[N];
  copy<N>(a, f);
  if (!lu<N>(f, piv, false)) return false;
  BLADE_DENSE_UNROLL for (size_t i = 0; i < N; i++) { col[i] = i; BLADE_DENSE_UNROLL for (size_t j = 0; j < N; j++) y[i][j] = i == j ? R(1) : R(0); }
  BLADE_DENSE_UNROLL for (size_t i = 1; i < N; i++) {
    BLADE_DENSE_UNROLL for (size_t c = 0; c < i; c++) { BLADE_DENSE_UNROLL for (size_t j = 0; j <= c; j++) y[i][j] -= f[i][c] * y[c][j]; }
  }
  BLADE_DENSE_UNROLL for (size_t r = 0; r < N; r++) {
    const size_t i = N - 1 - r;
    BLADE_DENSE_UNROLL for (size_t c = i + 1; c < N; c++) { BLADE_DENSE_UNROLL for (size_t j = 0; j < N; j++) y[i][j] -= f[i][c] * y[c][j]; }
    const R by = R(1) / f[i][i];
    BLADE_DENSE_UNROLL for (size_t j = 0; j < N; j++) y[i][j] *= by;
  }
  BLADE_DENSE_UNROLL for (size_t k = 0; k < N; k++) std::swap(col[k], col[piv[k]]);
  BLADE_DENSE_UNROLL for (size_t i = 0; i < N; i++) { BLADE_DENSE_UNROLL for (size_t j = 0; j < N; j++) x[i * N + col[j]] = y[i][j]; }
  return true;
}
}  // namespace fixed
}  // namespace blade_dense

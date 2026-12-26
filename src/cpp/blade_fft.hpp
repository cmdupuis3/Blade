// Blade: the native bodies of the spectra module's transforms (SpectraDecls.fs: fft, ifft, fft2, ifft2),
// for builds that may reorder. The Blade source of each stays the definition, run by the
// interpreter, the LLVM lane and every reproducible build; these agree with it to rounding.
//
// One kernel: a batch of B complex transforms of length n, real and imaginary parts apart, element j
// of transform b at [j * B + b], so the innermost loop is a run of adjacent cells. Stockham's
// self-sorting form in radix 4 (one radix 2 step when the exponent is odd), from the first step on
// two buffers and no bit reversal. A length that is no power of two goes through Bluestein's
// chirp on that kernel. Tables are built once per length and direction-free: a transform the other
// way swaps the roles of the real and the imaginary part.
#pragma once
#include <algorithm>
#include <cmath>
#include <complex>
#include <cstddef>
#include <cstdint>
#include <cstring>
#include <vector>
#include "blade_portability.hpp"

namespace blade_fft {

// e^(-2 pi i k / n), exact at the eight compass points
inline void unit(size_t k, size_t n, double& re, double& im) {
  k %= n;
  const double tau = 6.283185307179586476925286766559;
  const size_t oct = 8 * k / n, r = 8 * k - oct * n;   // k / n = (oct + r / n) / 8
  const double a = tau * (static_cast<double>(r) / (8.0 * static_cast<double>(n)));
  const double b = tau * (static_cast<double>(n - r) / (8.0 * static_cast<double>(n)));
  double c, s;
  if (oct % 2 == 0) { c = std::cos(a); s = std::sin(a); } else { c = std::sin(b); s = std::cos(b); }
  switch (oct / 2) {
    case 0: re = c; im = -s; break;
    case 1: re = -s; im = -c; break;
    case 2: re = -c; im = s; break;
    default: re = s; im = c; break;
  }
}

// One radix 4 step over `s` adjacent cells: the quarters x0 .. x3 into four runs of g, f, `s` apart. FIXED is s
// where the compiler may know it; a step by 1 carries no multiplication.
template <size_t FIXED, bool TURN, class R>
inline void step4(size_t count, size_t apart, const R* BLADE_RESTRICT xr, const R* BLADE_RESTRICT xi, R* BLADE_RESTRICT g, R* BLADE_RESTRICT f,
                  R p1, R q1, R p2, R q2, R p3, R q3) {
  const size_t s = FIXED ? FIXED : count;
  const R* BLADE_RESTRICT x1 = xr + apart; const R* BLADE_RESTRICT x2 = x1 + apart; const R* BLADE_RESTRICT x3 = x2 + apart;
  const R* BLADE_RESTRICT y1 = xi + apart; const R* BLADE_RESTRICT y2 = y1 + apart; const R* BLADE_RESTRICT y3 = y2 + apart;
  R* BLADE_RESTRICT g1 = g + s; R* BLADE_RESTRICT g2 = g1 + s; R* BLADE_RESTRICT g3 = g2 + s;
  R* BLADE_RESTRICT f1 = f + s; R* BLADE_RESTRICT f2 = f1 + s; R* BLADE_RESTRICT f3 = f2 + s;
  BLADE_IVDEP
  for (size_t q = 0; q < s; q++) {
    const R a0 = xr[q] + x2[q], a1 = xi[q] + y2[q], b0 = xr[q] - x2[q], b1 = xi[q] - y2[q];
    const R c0 = x1[q] + x3[q], c1 = y1[q] + y3[q], d0 = x1[q] - x3[q], d1 = y1[q] - y3[q];
    const R u0 = b0 + d1, u1 = b1 - d0, v0 = a0 - c0, v1 = a1 - c1, t0 = b0 - d1, t1 = b1 + d0;
    g[q] = a0 + c0; f[q] = a1 + c1;
    if (TURN) {
      g1[q] = u0 * p1 - u1 * q1; f1[q] = u0 * q1 + u1 * p1;
      g2[q] = v0 * p2 - v1 * q2; f2[q] = v0 * q2 + v1 * p2;
      g3[q] = t0 * p3 - t1 * q3; f3[q] = t0 * q3 + t1 * p3;
    } else { g1[q] = u0; f1[q] = u1; g2[q] = v0; f2[q] = v1; g3[q] = t0; f3[q] = t1; }
  }
}

template <class R> struct pow2 {
  size_t n; std::vector<R> w;    // for each radix 4 step of length m: (w1 w2 w3) x (re im) x m / 4
  explicit pow2(size_t len) : n(len) {
    for (size_t m = n; m >= 4; m /= 4)
      for (size_t j = 1; j <= 3; j++) for (int part = 0; part < 2; part++) for (size_t p = 0; p < m / 4; p++) {
        double re, im; unit(j * p, m, re, im); w.push_back(static_cast<R>(part ? im : re));
      }
  }
  template <size_t FIXED> static void sweep(size_t h, size_t s, const R* tab, const R* xr, const R* xi, R* yr, R* yi) {
    step4<FIXED, false>(s, s * h, xr, xi, yr, yi, R(1), R(0), R(1), R(0), R(1), R(0));
    for (size_t p = 1; p < h; p++)
      step4<FIXED, true>(s, s * h, xr + s * p, xi + s * p, yr + 4 * s * p, yi + 4 * s * p, tab[p], tab[p + h], tab[p + 2 * h], tab[p + 3 * h], tab[p + 4 * h], tab[p + 5 * h]);
  }
  // The first step of a single transform: adjacent p, results four apart.
  static void first(size_t h, const R* tab, const R* BLADE_RESTRICT xr, const R* BLADE_RESTRICT xi, R* BLADE_RESTRICT yr, R* BLADE_RESTRICT yi) {
    const R* const w1r = tab; const R* const w1i = w1r + h; const R* const w2r = w1i + h; const R* const w2i = w2r + h; const R* const w3r = w2i + h; const R* const w3i = w3r + h;
    BLADE_IVDEP
    for (size_t p = 0; p < h; p++) {
      const R a0 = xr[p] + xr[p + 2 * h], a1 = xi[p] + xi[p + 2 * h], b0 = xr[p] - xr[p + 2 * h], b1 = xi[p] - xi[p + 2 * h];
      const R c0 = xr[p + h] + xr[p + 3 * h], c1 = xi[p + h] + xi[p + 3 * h], d0 = xr[p + h] - xr[p + 3 * h], d1 = xi[p + h] - xi[p + 3 * h];
      const R u0 = b0 + d1, u1 = b1 - d0, v0 = a0 - c0, v1 = a1 - c1, t0 = b0 - d1, t1 = b1 + d0;
      yr[4 * p] = a0 + c0; yi[4 * p] = a1 + c1;
      yr[4 * p + 1] = u0 * w1r[p] - u1 * w1i[p]; yi[4 * p + 1] = u0 * w1i[p] + u1 * w1r[p];
      yr[4 * p + 2] = v0 * w2r[p] - v1 * w2i[p]; yi[4 * p + 2] = v0 * w2i[p] + v1 * w2r[p];
      yr[4 * p + 3] = t0 * w3r[p] - t1 * w3i[p]; yi[4 * p + 3] = t0 * w3i[p] + t1 * w3r[p];
    }
  }
  // Transforms (xr, xi) in place, (yr, yi) of the same size is scratch.
  void run(size_t B, R* xr, R* xi, R* yr, R* yi) const {
    R* const r0 = xr; R* const i0 = xi;
    const R* tab = w.data();
    size_t m = n, s = B;
    for (; m >= 4; m /= 4, s *= 4) {
      const size_t h = m / 4;
      if (s == 1) first(h, tab, xr, xi, yr, yi);
      else if (s == 4) sweep<4>(h, s, tab, xr, xi, yr, yi);
      else if (s == 16) sweep<16>(h, s, tab, xr, xi, yr, yi);
      else sweep<0>(h, s, tab, xr, xi, yr, yi);
      tab += 6 * h;
      std::swap(xr, yr); std::swap(xi, yi);
    }
    if (m == 2) {
      BLADE_IVDEP
      for (size_t q = 0; q < s; q++) { const R a = xr[q], b = xr[q + s], c = xi[q], d = xi[q + s]; yr[q] = a + b; yr[q + s] = a - b; yi[q] = c + d; yi[q + s] = c - d; }
      std::swap(xr, yr); std::swap(xi, yi);
    }
    if (xr != r0) { std::memcpy(r0, xr, n * B * sizeof(R)); std::memcpy(i0, xi, n * B * sizeof(R)); }
  }
};

// Arrays that are walked together start a few cache lines apart from any multiple of a page: at sizes
// that are powers of two they would all fall into the same few sets of the first cache.
constexpr size_t PAD = 72;

template <class R> struct plan {
  size_t n, m; pow2<R> core; std::vector<R> cr, ci, kr, ki;   // the chirp, and its transform over m
  static size_t padded(size_t n) { if ((n & (n - 1)) == 0) return n; size_t m = 1; while (m < 2 * n - 1) m *= 2; return m; }
  explicit plan(size_t len) : n(len), m(padded(len)), core(m) {
    if (m == n) return;
    cr.resize(n); ci.resize(n); kr.assign(m, R(0)); ki.assign(m, R(0));
    for (size_t j = 0; j < n; j++) {
      double re, im; unit(static_cast<size_t>(static_cast<unsigned long long>(j) * j % (2ull * n)), 2 * n, re, im);
      cr[j] = static_cast<R>(re); ci[j] = static_cast<R>(im);
      const R a = static_cast<R>(re / static_cast<double>(m)), b = static_cast<R>(-im / static_cast<double>(m));
      kr[j] = a; ki[j] = b; if (j) { kr[m - j] = a; ki[m - j] = b; }
    }
    std::vector<R> t(2 * m);
    core.run(1, kr.data(), ki.data(), t.data(), t.data() + m);
  }
  size_t scratch(size_t B) const { return (m == n ? 2 : 4) * (m * B + PAD); }
  void run(size_t B, R* xr, R* xi, R* t) const {
    if (m == n) { core.run(B, xr, xi, t + PAD, t + n * B + 2 * PAD); return; }
    R* const ar = t; R* const ai = ar + m * B + PAD; R* const u = ai + m * B + PAD;
    for (size_t j = 0; j < n; j++) { BLADE_IVDEP for (size_t b = 0; b < B; b++) {
      const R p = xr[j * B + b], q = xi[j * B + b]; ar[j * B + b] = p * cr[j] - q * ci[j]; ai[j * B + b] = p * ci[j] + q * cr[j]; } }
    for (size_t i = n * B; i < m * B; i++) { ar[i] = 0; ai[i] = 0; }
    core.run(B, ar, ai, u, u + m * B + PAD);
    for (size_t j = 0; j < m; j++) { BLADE_IVDEP for (size_t b = 0; b < B; b++) {   // conj(a k): the way back is the way there
      const R p = ar[j * B + b], q = ai[j * B + b]; ar[j * B + b] = p * kr[j] - q * ki[j]; ai[j * B + b] = -(p * ki[j] + q * kr[j]); } }
    core.run(B, ar, ai, u, u + m * B + PAD);
    for (size_t j = 0; j < n; j++) { BLADE_IVDEP for (size_t b = 0; b < B; b++) {
      const R p = ar[j * B + b], q = -ai[j * B + b]; xr[j * B + b] = p * cr[j] - q * ci[j]; xi[j * B + b] = p * ci[j] + q * cr[j]; } }
  }
};
// The scratch of this thread, kept between calls.
template <class R> inline R* scratch(size_t n) {
  static thread_local std::vector<R> store;
  if (store.size() < n) store.resize(n);
  return store.data();
}

// The one-dimensional transforms of real data. An even length goes as half as many complex numbers.
template <class R> struct real_plan {
  size_t n, h; plan<R> core; std::vector<R> wr, wi;
  static size_t halved(size_t n) { return n % 2 == 0 && n >= 4 ? n / 2 : 0; }
  explicit real_plan(size_t len) : n(len), h(halved(len)), core(h ? h : len) {
    for (size_t k = 0; k <= h; k++) { double re, im; unit(k, n, re, im); wr.push_back(static_cast<R>(re)); wi.push_back(static_cast<R>(im)); }
  }
  // X(k) = sum_j x(j) e^(-2 pi i j k / n)
  void forward(const R* BLADE_RESTRICT x, std::complex<R>* out) const {
    R* const zr = scratch<R>(2 * core.n + 2 * PAD + core.scratch(1)); R* const zi = zr + core.n + PAD;
    if (!h) {
      for (size_t j = 0; j < n; j++) { zr[j] = x[j]; zi[j] = 0; }
      core.run(1, zr, zi, zi + n + PAD);
      for (size_t j = 0; j < n; j++) out[j] = { zr[j], zi[j] };
      return;
    }
    BLADE_IVDEP
    for (size_t j = 0; j < h; j++) { zr[j] = x[2 * j]; zi[j] = x[2 * j + 1]; }
    core.run(1, zr, zi, zi + h + PAD);
    R* const o = reinterpret_cast<R*>(out);
    out[0] = { zr[0] + zi[0], R(0) };
    out[h] = { zr[0] - zi[0], R(0) };
    const R* const c = wr.data(); const R* const s = wi.data();
    BLADE_IVDEP
    for (size_t k = 1; k < h; k++) {
      const R er = R(0.5) * (zr[k] + zr[h - k]), ei = R(0.5) * (zi[k] - zi[h - k]), dr = R(0.5) * (zi[k] + zi[h - k]), di = R(0.5) * (zr[h - k] - zr[k]);
      const R re = er + (dr * c[k] - di * s[k]), im = ei + (dr * s[k] + di * c[k]);
      o[2 * k] = re; o[2 * k + 1] = im;
      o[2 * (n - k)] = re; o[2 * (n - k) + 1] = -im;
    }
  }
  // x(j) = Re (1/n) sum_k X(k) e^(+2 pi i j k / n)
  void inverse(const std::complex<R>* X, R* BLADE_RESTRICT x) const {
    R* const zr = scratch<R>(2 * core.n + 2 * PAD + core.scratch(1)); R* const zi = zr + core.n + PAD;
    const R* const v = reinterpret_cast<const R*>(X);
    const R by = R(1) / static_cast<R>(n);
    if (!h) {                       // (the conjugate of the forward transform of the conjugate)
      for (size_t k = 0; k < n; k++) { zr[k] = v[2 * k]; zi[k] = -v[2 * k + 1]; }
      core.run(1, zr, zi, zi + n + PAD);
      for (size_t j = 0; j < n; j++) x[j] = zr[j] * by;
      return;
    }
    // only the Hermitian part of X, H(k) = (X(k) + conj X(n - k)) / 2, reaches the real part
    const R* const c = wr.data(); const R* const s = wi.data();
    for (size_t k = 0; k < h; k++) {
      const size_t m = k ? n - k : 0, a = h - k, b = h + k;
      const R pr = R(0.5) * (v[2 * k] + v[2 * m]), pi = R(0.5) * (v[2 * k + 1] - v[2 * m + 1]);
      const R qr = R(0.5) * (v[2 * a] + v[2 * b]), qi = R(0.5) * (v[2 * b + 1] - v[2 * a + 1]);   // conj H(h - k)
      const R er = pr + qr, ei = pi + qi, dr = pr - qr, di = pi - qi;
      const R tr = dr * c[k] + di * s[k], ti = di * c[k] - dr * s[k];                             // d e^(+2 pi i k / n)
      zr[k] = er - ti; zi[k] = -(ei + tr);
    }
    core.run(1, zr, zi, zi + h + PAD);
    BLADE_IVDEP
    for (size_t j = 0; j < h; j++) { x[2 * j] = zr[j] * by; x[2 * j + 1] = -zi[j] * by; }
  }
};

// The two-dimensional transforms of an r x c real field, by columns first: columns go in pairs, as the real and
// the imaginary part of one transform, so a row of the field is a run of the batch as it stands and
// nothing is transposed. Rows then go one at a time, and only the first r / 2 + 1: the others are
// their mirror images. Operands and results are row pointers.
template <class R> struct plane_plan {
  static constexpr size_t LANE = 16;       // pairs of columns transformed together: they stay in the first cache
  size_t r, c, pairs; plan<R> down, across;
  plane_plan(size_t rows, size_t cols) : r(rows), c(cols), pairs((cols + 1) / 2), down(rows), across(cols) {}
  size_t room() const { return 2 * r * pairs + 2 * r * LANE + 2 * c + 5 * PAD + std::max(down.scratch(LANE), across.scratch(1)); }
  // The column transforms of all pairs, in place; `field` holds [i * pairs + q].
  void columns(R* re, R* im, R* t) const {
    R* const ur = t; R* const ui = ur + r * LANE + PAD; R* const s = ui + r * LANE + PAD;
    for (size_t q = 0; q < pairs; q += LANE) {
      const size_t B = std::min(LANE, pairs - q);
      for (size_t i = 0; i < r; i++) for (size_t b = 0; b < B; b++) { ur[i * B + b] = re[i * pairs + q + b]; ui[i * B + b] = im[i * pairs + q + b]; }
      down.run(B, ur, ui, s);
      for (size_t i = 0; i < r; i++) for (size_t b = 0; b < B; b++) { re[i * pairs + q + b] = ur[i * B + b]; im[i * pairs + q + b] = ui[i * B + b]; }
    }
  }
  void forward(const R* const* x, std::complex<R>* const* out) const {
    const size_t P = pairs, whole = c / 2;
    R* const zr = scratch<R>(room()); R* const zi = zr + r * P + PAD; R* const t = zi + r * P + PAD;
    for (size_t i = 0; i < r; i++) {
      const R* BLADE_RESTRICT v = x[i]; R* BLADE_RESTRICT a = zr + i * P; R* BLADE_RESTRICT b = zi + i * P;
      BLADE_IVDEP
      for (size_t q = 0; q < whole; q++) { a[q] = v[2 * q]; b[q] = v[2 * q + 1]; }
      if (whole < P) { a[whole] = v[c - 1]; b[whole] = 0; }
    }
    columns(zr, zi, t);
    for (size_t k = 0; k <= r / 2; k++) {
      const size_t m = k ? r - k : 0;
      const R* BLADE_RESTRICT pr = zr + k * P; const R* BLADE_RESTRICT pi = zi + k * P;
      const R* BLADE_RESTRICT mr = zr + m * P; const R* BLADE_RESTRICT mi = zi + m * P;
      R* const ur = t; R* const ui = ur + c + PAD;
      { R* BLADE_RESTRICT a = ur; R* BLADE_RESTRICT b = ui;      // column 2q from the even part, 2q + 1 from the odd
        BLADE_IVDEP
        for (size_t q = 0; q < whole; q++) {
          a[2 * q] = R(0.5) * (pr[q] + mr[q]); a[2 * q + 1] = R(0.5) * (pi[q] + mi[q]);
          b[2 * q] = R(0.5) * (pi[q] - mi[q]); b[2 * q + 1] = R(0.5) * (mr[q] - pr[q]);
        }
        if (whole < P) { a[c - 1] = R(0.5) * (pr[whole] + mr[whole]); b[c - 1] = R(0.5) * (pi[whole] - mi[whole]); } }
      across.run(1, ur, ui, ui + c + PAD);
      const R* BLADE_RESTRICT a = ur; const R* BLADE_RESTRICT b = ui;
      R* BLADE_RESTRICT o = reinterpret_cast<R*>(out[k]);
      BLADE_IVDEP
      for (size_t l = 0; l < c; l++) { o[2 * l] = a[l]; o[2 * l + 1] = b[l]; }
      if (m == k || m == 0) continue;
      R* BLADE_RESTRICT w = reinterpret_cast<R*>(out[m]);        // X(r - k, l) = conj X(k, c - l)
      w[0] = a[0]; w[1] = -b[0];
      BLADE_IVDEP
      for (size_t l = 1; l < c; l++) { w[2 * l] = a[c - l]; w[2 * l + 1] = -b[c - l]; }
    }
  }
  // Re (1 / r c) sum_kl X(k, l) e^(+2 pi i (i k / r + j l / c)): only the part of X with the mirror symmetry of a
  // real field, H(k, l) = (X(k, l) + conj X(-k, -l)) / 2, reaches it. Both passes are the forward transforms of
  // conjugates.
  void inverse(const std::complex<R>* const* X, R* const* x) const {
    const size_t P = pairs, whole = c / 2;
    R* const zr = scratch<R>(room()); R* const zi = zr + r * P + PAD; R* const t = zi + r * P + PAD;
    for (size_t k = 0; k <= r / 2; k++) {
      const size_t m = k ? r - k : 0;
      const R* BLADE_RESTRICT f = reinterpret_cast<const R*>(X[k]); const R* BLADE_RESTRICT g = reinterpret_cast<const R*>(X[m]);
      R* const ur = t; R* const ui = ur + c + PAD;
      { R* BLADE_RESTRICT a = ur; R* BLADE_RESTRICT b = ui;      // conj H(k, .)
        a[0] = R(0.5) * (f[0] + g[0]); b[0] = R(0.5) * (g[1] - f[1]);
        BLADE_IVDEP
        for (size_t l = 1; l < c; l++) { a[l] = R(0.5) * (f[2 * l] + g[2 * (c - l)]); b[l] = R(0.5) * (g[2 * (c - l) + 1] - f[2 * l + 1]); } }
      across.run(1, ur, ui, ui + c + PAD);                             // conj G(k, .), and G(r - k, .) = conj G(k, .)
      const R* BLADE_RESTRICT a = ur; const R* BLADE_RESTRICT b = ui;
      R* BLADE_RESTRICT pr = zr + k * P; R* BLADE_RESTRICT pi = zi + k * P;
      // conj (G(2q) + i G(2q + 1)) at k and at r - k
      BLADE_IVDEP
      for (size_t q = 0; q < whole; q++) { pr[q] = a[2 * q] + b[2 * q + 1]; pi[q] = b[2 * q] - a[2 * q + 1]; }
      if (whole < P) { pr[whole] = a[c - 1]; pi[whole] = b[c - 1]; }
      if (m == k || m == 0) continue;
      R* BLADE_RESTRICT mr = zr + m * P; R* BLADE_RESTRICT mi = zi + m * P;
      BLADE_IVDEP
      for (size_t q = 0; q < whole; q++) { mr[q] = a[2 * q] - b[2 * q + 1]; mi[q] = -b[2 * q] - a[2 * q + 1]; }
      if (whole < P) { mr[whole] = a[c - 1]; mi[whole] = -b[c - 1]; }
    }
    columns(zr, zi, t);
    const R by = R(1) / static_cast<R>(r * c);
    for (size_t i = 0; i < r; i++) {
      const R* BLADE_RESTRICT a = zr + i * P; const R* BLADE_RESTRICT b = zi + i * P; R* BLADE_RESTRICT o = x[i];
      BLADE_IVDEP
      for (size_t q = 0; q < whole; q++) { o[2 * q] = a[q] * by; o[2 * q + 1] = -b[q] * by; }
      if (whole < P) o[c - 1] = a[whole] * by;
    }
  }
};
}  // namespace blade_fft

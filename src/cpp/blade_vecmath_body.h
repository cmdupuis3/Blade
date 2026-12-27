// ============================================================================
// blade_vecmath_body.h -- the bodies of blade_vecmath.h, written once for any
// number of lanes. blade_vecmath.h defines the vector types and the few
// operations that differ (blade_bvm4_*, blade_bvm8_*) and includes this file once with
// BVM_W = 4 and, with AVX-512, once with BVM_W = 8.
//
// The algorithms are those of the GNU C Library 2.39 (sysdeps/ieee754/dbl-64),
// Copyright (C) 2001-2024 Free Software Foundation, Inc., LGPL 2.1 or later;
// this adaptation is under Blade's licence, the LGPL version 3. Every fused
// multiply-add of the FMA variant is written as blade_bvm_fma, and nothing else is
// fused. Comparisons of high words in glibc's text are kept as the same bounds.
// ============================================================================
// No include guard: included once per width.
#define BVM_P3(a, b, c) a##b##_##c
#define BVM_P2(a, b, c) BVM_P3(a, b, c)
#define BVM_P(name) BVM_P2(blade_bvm, BVM_W, name)
#define blade_bvm_v BVM_P(v)
#define blade_bvm_l BVM_P(l)
#define blade_bvm_fma BVM_P(fma)
#define blade_bvm_K BVM_P(K)
#define blade_bvm_KL BVM_P(KL)
#define blade_bvm_sel BVM_P(sel)
#define blade_bvm_any BVM_P(any)
#define blade_bvm_look2 BVM_P(look2)
#define blade_bvm_look4 BVM_P(look4)
#define blade_bvm_trunc BVM_P(trunc)
#define blade_bvm_vabs BVM_P(vabs)
#define blade_bvm_sgn BVM_P(sgn)
#define blade_bvm_i2d BVM_P(i2d)
#define blade_bvm_exp_core BVM_P(exp_core)
#define blade_bvm_sc_core BVM_P(sc_core)
#define blade_bvm_reduce BVM_P(reduce)
#define blade_bvm_expm1 BVM_P(expm1)
#define blade_bvm_exp BVM_P(exp)
#define blade_bvm_log BVM_P(log)
#define blade_bvm_sin BVM_P(sin)
#define blade_bvm_cos BVM_P(cos)
#define blade_bvm_pow BVM_P(pow)
#define blade_bvm_tanh BVM_P(tanh)
#define blade_bvm_sinh BVM_P(sinh)
#define blade_bvm_cosh BVM_P(cosh)
#define blade_bvm_log10 BVM_P(log10)
#define blade_bvm_atan BVM_P(atan)
#define blade_bvm_atan2 BVM_P(atan2)
#define blade_bvm_atan_poly BVM_P(atan_poly)
#define blade_bvm_atan_row BVM_P(atan_row)

BVM blade_bvm_v blade_bvm_vabs(blade_bvm_v x) { return (blade_bvm_v)((blade_bvm_l)x & blade_bvm_KL(0x7fffffffffffffffll)); }
BVM blade_bvm_l blade_bvm_sgn(blade_bvm_v x) { return (blade_bvm_l)x & blade_bvm_KL((int64_t)0x8000000000000000ull); }
// k as a double: exact for |k| < 2^51
BVM blade_bvm_v blade_bvm_i2d(blade_bvm_l k) { return (blade_bvm_v)(k + blade_bvm_KL(0x4338000000000000ll)) - blade_bvm_K(0x1.8p52); }
// The lanes of `bad` take the platform's scalar value.
#define BVM_LANES1(bad, y, f, x) \
  if (__builtin_expect(blade_bvm_any(bad), 0)) for (int i_ = 0; i_ < BVM_W; i_++) if (bad[i_]) y[i_] = blade_bvm_libm_##f(x[i_])

#if defined(BLADE_VEC_EXP) || defined(BLADE_VEC_POW) || defined(BLADE_VEC_COSH)
BVM blade_bvm_v blade_bvm_exp_core(blade_bvm_v x, blade_bvm_v xtail, int two) {
  blade_bvm_v kd = blade_bvm_fma(x, blade_bvm_K(0x1.71547652b82fep0*128), blade_bvm_K(0x1.8p52)); blade_bvm_l ki = (blade_bvm_l)kd; kd -= blade_bvm_K(0x1.8p52);
  blade_bvm_v r = blade_bvm_fma(kd, blade_bvm_K(-0x1.cf79abc9e3b3ap-47), blade_bvm_fma(kd, blade_bvm_K(-0x1.62e42fefa0000p-8), x)); if (two) r += xtail;
  blade_bvm_v tail, sb; blade_bvm_look2((const double*)blade_bvm_exp_tab, ki & blade_bvm_KL(127), &tail, &sb);
  blade_bvm_v s = (blade_bvm_v)((blade_bvm_l)sb + (ki << 45)), r2 = r * r;
  blade_bvm_v t = blade_bvm_fma(blade_bvm_fma(r, blade_bvm_K(0x1.555555555543cp-3), blade_bvm_K(0x1.ffffffffffdbdp-2)), r2, r + tail);
  t = blade_bvm_fma(r2 * r2, blade_bvm_fma(r, blade_bvm_K(0x1.1111167a4d017p-7), blade_bvm_K(0x1.55555cf172b91p-5)), t);
  return blade_bvm_fma(t, s, s); }
#endif

#if defined(BLADE_VEC_EXP)
BVM blade_bvm_v blade_bvm_exp(blade_bvm_v x) {
  blade_bvm_v y = blade_bvm_exp_core(x, x, 0); blade_bvm_l bad = ~(blade_bvm_l)(blade_bvm_vabs(x) < blade_bvm_K(512.0));
  BVM_LANES1(bad, y, exp, x);
  return y; }
#endif

#if defined(BLADE_VEC_LOG) || defined(BLADE_VEC_LOG10)
BVM blade_bvm_v blade_bvm_log(blade_bvm_v x) {
  blade_bvm_l ix = (blade_bvm_l)x, tmp = ix - blade_bvm_KL(0x3fe6000000000000ll);
  blade_bvm_l i = (blade_bvm_l)(tmp >> 45) & blade_bvm_KL(127); blade_bvm_l k = (tmp >> 52), iz = ix - (tmp & blade_bvm_KL((int64_t)0xfff0000000000000ull));
  blade_bvm_v invc, logc; blade_bvm_look2(blade_bvm_log_tab, i, &invc, &logc);
  blade_bvm_v r = blade_bvm_fma((blade_bvm_v)iz, invc, blade_bvm_K(-1.0)), kd = blade_bvm_i2d(k), w = blade_bvm_fma(kd, blade_bvm_K(0x1.62e42fefa3800p-1), logc), hi = w + r;
  blade_bvm_v lo = blade_bvm_fma(kd, blade_bvm_K(0x1.ef35793c76730p-45), (w - hi) + r), r2 = r * r;
  blade_bvm_v q = blade_bvm_fma(blade_bvm_fma(r, blade_bvm_K(-0x1.55575e506c89fp-3), blade_bvm_K(0x1.999b324f10111p-3)), r2, blade_bvm_fma(r, blade_bvm_K(-0x1.fffffffeb459p-3), blade_bvm_K(0x1.555555551305bp-2)));
  blade_bvm_v y = blade_bvm_fma(r * r2, q, blade_bvm_fma(r2, blade_bvm_K(-0x1.0000000000001p-1), lo)) + hi;
  blade_bvm_l near = (blade_bvm_l)(x >= blade_bvm_K(1.0 - 0x1p-4)) & (blade_bvm_l)(x < blade_bvm_K(1.0 + 0x1.09p-4));
  if (blade_bvm_any(near)) {
    blade_bvm_v R = x - blade_bvm_K(1.0), R2 = R * R, R3 = R * R2;
    blade_bvm_v a = blade_bvm_fma(R2, blade_bvm_K(0x1.999999995dd0cp-3), blade_bvm_fma(R, blade_bvm_K(-0x1.ffffffffffdcbp-3), blade_bvm_K(0x1.5555555555577p-2)));
    blade_bvm_v b = blade_bvm_fma(R2, blade_bvm_K(-0x1.fffffa4423d65p-4), blade_bvm_fma(R, blade_bvm_K(0x1.24924a344de3p-3), blade_bvm_K(-0x1.55555556745a7p-3)));
    blade_bvm_v c = blade_bvm_fma(R2, blade_bvm_K(0x1.78182f7afd085p-4), blade_bvm_fma(R, blade_bvm_K(-0x1.999eb43b068ffp-4), blade_bvm_K(0x1.c7184282ad6cap-4)));
    blade_bvm_v p = blade_bvm_fma(blade_bvm_fma(blade_bvm_fma(R3, blade_bvm_K(-0x1.5521375d145cdp-4), c), R3, b), R3, a);
    blade_bvm_v rhi = blade_bvm_fma(-R, blade_bvm_K(0x1p27), blade_bvm_fma(R, blade_bvm_K(0x1p27), R)), rlo = R - rhi, h2 = rhi * rhi, H = blade_bvm_fma(h2, blade_bvm_K(-0.5), R);
    blade_bvm_v L = blade_bvm_fma(rlo * blade_bvm_K(-0.5), R + rhi, blade_bvm_fma(h2, blade_bvm_K(-0.5), R - H));
    blade_bvm_v Y = H + blade_bvm_fma(p, R3, L); y = blade_bvm_sel(near, Y, y); }
  blade_bvm_l bad = ~((blade_bvm_l)(x >= blade_bvm_K(0x1p-1022)) & (blade_bvm_l)(x < blade_bvm_K(__builtin_inf())));
  BVM_LANES1(bad, y, log, x);
  return y; }
#endif

#if defined(BLADE_VEC_LOG10)
BVM blade_bvm_v blade_bvm_log10(blade_bvm_v x) {
  blade_bvm_l hx = (blade_bvm_l)x, k = (hx >> 52) - blade_bvm_KL(1023), i = (blade_bvm_l)((blade_bvm_l)(k < blade_bvm_KL(0)) & blade_bvm_KL(1));
  blade_bvm_v m = (blade_bvm_v)((hx & blade_bvm_KL(0x000fffffffffffffll)) | ((blade_bvm_KL(0x3ff) - i) << 52)), y = blade_bvm_i2d(k + i);
  blade_bvm_v z = y * blade_bvm_K(3.69423907715893078616e-13) + blade_bvm_K(4.34294481903251816668e-01) * blade_bvm_log(m);
  z = z + y * blade_bvm_K(3.01029995663611771306e-01);
  blade_bvm_l bad = ~((blade_bvm_l)(x >= blade_bvm_K(0x1p-1022)) & (blade_bvm_l)(x < blade_bvm_K(__builtin_inf())));
  BVM_LANES1(bad, z, log10, x);
  return z; }
#endif

#if defined(BLADE_VEC_POW)
BVM blade_bvm_v blade_bvm_pow(blade_bvm_v x, blade_bvm_v y) {
  blade_bvm_l ix = (blade_bvm_l)x, tmp = ix - blade_bvm_KL(0x3fe6955500000000ll), i = (tmp >> 45) & blade_bvm_KL(127), k = (tmp >> 52), iz = ix - (tmp & blade_bvm_KL((int64_t)0xfff0000000000000ull));
  blade_bvm_v invc, pad, logc, ltail; blade_bvm_look4(blade_bvm_pow_tab, i, &invc, &pad, &logc, &ltail);
  blade_bvm_v kd = blade_bvm_i2d(k), r = blade_bvm_fma((blade_bvm_v)iz, invc, blade_bvm_K(-1.0)), t1 = blade_bvm_fma(kd, blade_bvm_K(0x1.62e42fefa3800p-1), logc), t2 = t1 + r;
  blade_bvm_v lo1 = blade_bvm_fma(kd, blade_bvm_K(0x1.ef35793c76730p-45), ltail), lo2 = (t1 - t2) + r, ar = r * blade_bvm_K(-0.5), ar2 = r * ar, ar3 = r * ar2;
  blade_bvm_v hi = t2 + ar2, lo3 = blade_bvm_fma(ar, r, -ar2), lo4 = (t2 - hi) + ar2;
  blade_bvm_v p = blade_bvm_fma(blade_bvm_fma(blade_bvm_fma(r, blade_bvm_K(-0x1.0002b8b263fc3p-3 * -8), blade_bvm_K(0x1.2495b9b4845e9p-3 * -8)), ar2, blade_bvm_fma(r, blade_bvm_K(-0x1.555555529a47ap-3 * 4), blade_bvm_K(0x1.999999959554ep-3 * 4))), ar2,
              blade_bvm_fma(r, blade_bvm_K(-0x1.0000000000006p-2 * -2), blade_bvm_K(0x1.555555555556p-2 * -2)));
  blade_bvm_v lo = blade_bvm_fma(p, ar3, ((lo1 + lo2) + lo3) + lo4), h = hi + lo, tl = (hi - h) + lo;
  blade_bvm_v ehi = y * h, elo = blade_bvm_fma(y, tl, blade_bvm_fma(y, h, -ehi)), z = blade_bvm_exp_core(ehi, elo, 1), ay = blade_bvm_vabs(y), ae = blade_bvm_vabs(ehi);
  blade_bvm_l bad = ~((blade_bvm_l)(x >= blade_bvm_K(0x1p-1022)) & (blade_bvm_l)(x < blade_bvm_K(__builtin_inf())) & (blade_bvm_l)(ay >= blade_bvm_K(0x1p-65)) & (blade_bvm_l)(ay < blade_bvm_K(0x1p63)) & (blade_bvm_l)(ae < blade_bvm_K(512.0)) & (blade_bvm_l)(ae >= blade_bvm_K(0x1p-54)));
  if (__builtin_expect(blade_bvm_any(bad), 0)) for (int j = 0; j < BVM_W; j++) if (bad[j]) z[j] = blade_bvm_libm_pow(x[j], y[j]);
  return z; }
#endif

#if defined(BLADE_VEC_SIN) || defined(BLADE_VEC_COS)
// the common body of sin and cos: cos of (x, dx) in the lanes of `odd`, else sin; then the sign flips
BVM blade_bvm_v blade_bvm_sc_core(blade_bvm_v x, blade_bvm_v dx, blade_bvm_l odd, blade_bvm_l flip) {
  blade_bvm_v ax = blade_bvm_vabs(x), u = ax + blade_bvm_K(0x1.8p45), sx = x;
  blade_bvm_l idx = (blade_bvm_l)(u) & blade_bvm_KL(127);
  // do_cos: dx = x < 0 ? -dx : dx.  do_sin: x <= 0 ? -dx : dx (at x = +0 both dx signs give the Taylor lane)
  blade_bvm_v d = (blade_bvm_v)((blade_bvm_l)dx ^ blade_bvm_sgn(x)); blade_bvm_v h = ax - (u - blade_bvm_K(0x1.8p45));
  blade_bvm_v z = h + (blade_bvm_v)((blade_bvm_l)d & odd), xx = z * z;                        // cos folds dx into x first
  blade_bvm_v S = blade_bvm_fma(xx, blade_bvm_K(8.33333214285722277379541354343671E-03), blade_bvm_K(-1.66666666666664880952546298448555E-01));
  blade_bvm_v C = blade_bvm_fma(blade_bvm_fma(xx, blade_bvm_K(1.38888874007937613028114285595617E-03), blade_bvm_K(-4.16666666666664434524222570944589E-02)), xx, blade_bvm_K(0.5)) * xx;
  blade_bvm_v ds = (blade_bvm_v)((blade_bvm_l)d & ~odd);
  // sin: s = x + (dx + x xx S), c = x dx + xx C;  cos: s = fma(x xx, S, x), c = xx C
  blade_bvm_v zx = z * xx; blade_bvm_v s = blade_bvm_sel(odd, blade_bvm_fma(zx, S, z), z + blade_bvm_fma(zx, S, ds)); blade_bvm_v c = blade_bvm_fma(ds, z, C);
  blade_bvm_v a, aa, b, bb; blade_bvm_look4((const double*)blade_bvm_sc2_tab, idx + (odd & blade_bvm_KL(128)), &a, &aa, &b, &bb);
  // sin: a = sn, r = fma(s, cs, fnma(c, sn, fma(s, ccs, ssn)));  cos: a = cs, r = fnma(s, sn, fnma(c, cs, fnma(s, ssn, ccs)))
  blade_bvm_l neg = odd & blade_bvm_KL((int64_t)0x8000000000000000ull); blade_bvm_v ss = (blade_bvm_v)((blade_bvm_l)s ^ neg);
  blade_bvm_v cor = blade_bvm_fma(ss, b, blade_bvm_fma(-c, a, blade_bvm_fma(ss, bb, aa)));
  blade_bvm_v y = a + cor; y = blade_bvm_sel(odd, y, (blade_bvm_v)(((blade_bvm_l)y & blade_bvm_KL(0x7fffffffffffffffll)) | blade_bvm_sgn(sx)));
  blade_bvm_l small = (blade_bvm_l)(ax < blade_bvm_K(0.126)) & ~odd;
  {
    blade_bvm_v X = x * x, t = blade_bvm_fma(X, blade_bvm_K(-0x1.ADDFFC2FCDF59p-26), blade_bvm_K(0x1.71DE27B9A7ED9p-19));
    t = blade_bvm_fma(blade_bvm_fma(blade_bvm_fma(t, X, blade_bvm_K(-0x1.A01A019DB08B8p-13)), X, blade_bvm_K(0x1.1111111110ECEp-7)), X, blade_bvm_K(-0x1.5555555555555p-3));
    t = blade_bvm_fma(blade_bvm_fma(t, x, -(dx * blade_bvm_K(0.5))), X, dx); y = blade_bvm_sel(small, x + t, y); }
  return (blade_bvm_v)((blade_bvm_l)y ^ flip); }
BVM void blade_bvm_reduce(blade_bvm_v x, blade_bvm_v* a, blade_bvm_v* da, blade_bvm_l* n) {
  blade_bvm_v t = blade_bvm_fma(x, blade_bvm_K(0x1.45F306DC9C883p-1), blade_bvm_K(0x1.8p52)), xn = t - blade_bvm_K(0x1.8p52), nx = -xn; *n = (blade_bvm_l)t;
  blade_bvm_v y = blade_bvm_fma(xn, blade_bvm_K(0x1.DDE973C000000p-27), blade_bvm_fma(nx, blade_bvm_K(0x1.921FB58000000p0), x));
  blade_bvm_v t2 = blade_bvm_fma(nx, blade_bvm_K(-0x1.CB3B398000000p-55), y), db = blade_bvm_fma(nx, blade_bvm_K(-0x1.CB3B398000000p-55), y - t2);
  blade_bvm_v hi = blade_bvm_fma(nx, blade_bvm_K(-0x1.d747f23e32ed7p-83), t2); *da = blade_bvm_fma(nx, blade_bvm_K(-0x1.d747f23e32ed7p-83), t2 - hi) + db; *a = hi; }
#endif

#if defined(BLADE_VEC_SIN)
BVM blade_bvm_v blade_bvm_sin(blade_bvm_v x) {
  blade_bvm_v ax = blade_bvm_vabs(x), a, da; blade_bvm_l n; blade_bvm_reduce(x, &a, &da, &n);
  blade_bvm_l lo = (blade_bvm_l)(ax < blade_bvm_K(BVM_B0)), mid = (blade_bvm_l)(ax < blade_bvm_K(BVM_B1)) & ~lo;
  a = blade_bvm_sel(lo, x, blade_bvm_sel(mid, blade_bvm_K(0x1.921FB54442D18p0) - ax, a)); da = blade_bvm_sel(lo, blade_bvm_K(0.0), blade_bvm_sel(mid, blade_bvm_K(0x1.1A62633145C07p-54), da));
  n = (n & ~(lo | mid)) | (mid & (blade_bvm_KL(1) | ((blade_bvm_l)((blade_bvm_l)x < blade_bvm_KL(0)) & blade_bvm_KL(2))));
  blade_bvm_v y = blade_bvm_sc_core(a, da, -(n & blade_bvm_KL(1)), (n & blade_bvm_KL(2)) << 62);
  y = blade_bvm_sel((blade_bvm_l)(ax < blade_bvm_K(0x1p-26)), x, y);
  blade_bvm_l bad = ~(blade_bvm_l)(ax < blade_bvm_K(BVM_B2));
  BVM_LANES1(bad, y, sin, x);
  return y; }
#endif

#if defined(BLADE_VEC_COS)
BVM blade_bvm_v blade_bvm_cos(blade_bvm_v x) {
  blade_bvm_v ax = blade_bvm_vabs(x), a, da; blade_bvm_l n; blade_bvm_reduce(x, &a, &da, &n); n += blade_bvm_KL(1);
  blade_bvm_l lo = (blade_bvm_l)(ax < blade_bvm_K(BVM_B0)), mid = (blade_bvm_l)(ax < blade_bvm_K(BVM_B1)) & ~lo;
  blade_bvm_v y0 = blade_bvm_K(0x1.921FB54442D18p0) - ax, a1 = y0 + blade_bvm_K(0x1.1A62633145C07p-54), d1 = (y0 - a1) + blade_bvm_K(0x1.1A62633145C07p-54);
  a = blade_bvm_sel(lo, x, blade_bvm_sel(mid, a1, a)); da = blade_bvm_sel(lo, blade_bvm_K(0.0), blade_bvm_sel(mid, d1, da)); n = (n & ~(lo | mid)) | (lo & blade_bvm_KL(1));
  blade_bvm_v y = blade_bvm_sc_core(a, da, -(n & blade_bvm_KL(1)), (n & blade_bvm_KL(2)) << 62);
  blade_bvm_l bad = ~(blade_bvm_l)(ax < blade_bvm_K(BVM_B2));
  BVM_LANES1(bad, y, cos, x);
  return y; }
#endif

#if defined(BLADE_VEC_TANH) || defined(BLADE_VEC_SINH) || defined(BLADE_VEC_COSH)
// |x| <= 56 ln 2
BVM blade_bvm_v blade_bvm_expm1(blade_bvm_v x0) {
  blade_bvm_v ax = blade_bvm_vabs(x0); blade_bvm_l sg = blade_bvm_sgn(x0);
  // glibc compares high words: > 0x3fd62e42, < 0x3FF0A2B2
  blade_bvm_l hw = (blade_bvm_l)ax >> 32, red = (blade_bvm_l)(hw > blade_bvm_KL(0x3fd62e42)), one1 = red & (blade_bvm_l)(hw < blade_bvm_KL(0x3FF0A2B2));
  blade_bvm_v hf = (blade_bvm_v)((blade_bvm_l)blade_bvm_K(0.5) | sg), s1 = (blade_bvm_v)((blade_bvm_l)blade_bvm_K(1.0) | sg);
  blade_bvm_v t = blade_bvm_trunc(x0 * blade_bvm_K(1.44269504088896338700e+00) + hf);
  t = blade_bvm_sel(one1, s1, t); t = (blade_bvm_v)((blade_bvm_l)t & red);
  blade_bvm_v hi = blade_bvm_fma(-(t), blade_bvm_K(6.93147180369123816490e-01), x0), x = blade_bvm_fma(-(t), blade_bvm_K(1.90821492927058770002e-10), hi), c = blade_bvm_fma(-(t), blade_bvm_K(1.90821492927058770002e-10), hi - x);
  blade_bvm_l k = (blade_bvm_l)(t + blade_bvm_K(0x1.8p52)) - (blade_bvm_l)blade_bvm_K(0x1.8p52);
  blade_bvm_v hfx = x * blade_bvm_K(0.5), hxs = x * hfx, h2 = hxs * hxs;
  blade_bvm_v R1 = blade_bvm_fma(hxs, blade_bvm_K(-3.33333333333331316428e-02), blade_bvm_K(1.0)), R2 = blade_bvm_fma(hxs, blade_bvm_K(-7.93650757867487942473e-05), blade_bvm_K(1.58730158725481460165e-03)), R3 = blade_bvm_fma(hxs, blade_bvm_K(-2.01099218183624371326e-07), blade_bvm_K(4.00821782732936239552e-06));
  blade_bvm_v r1 = blade_bvm_fma(h2 * h2, R3, blade_bvm_fma(h2, R2, R1)), T = blade_bvm_fma(-(hfx), r1, blade_bvm_K(3.0)), e = ((r1 - T) / blade_bvm_fma(-(x), T, blade_bvm_K(6.0))) * hxs;
  blade_bvm_v y0 = x - blade_bvm_fma(x, e, -(hxs));
  blade_bvm_v E = blade_bvm_fma(e - c, x, -(c)) - hxs;
  blade_bvm_v d = E - x;
  blade_bvm_l sh = k << 52, km1 = (blade_bvm_l)(k == blade_bvm_KL(-1)), k1 = (blade_bvm_l)(k == blade_bvm_KL(1));
  blade_bvm_v yb = (blade_bvm_v)((blade_bvm_l)(blade_bvm_K(1.0) - d) + sh) - blade_bvm_K(1.0);                                   // k <= -2 or k > 56
  blade_bvm_v p2 = (blade_bvm_v)((blade_bvm_l)blade_bvm_K(1.0) - sh);                                                  // 2^-k
  blade_bvm_v y20 = (blade_bvm_v)((blade_bvm_l)((blade_bvm_K(1.0) - p2) - d) + sh);                                    // 1 < k < 20
  blade_bvm_v y56 = (blade_bvm_v)((blade_bvm_l)((x - (E + p2)) + blade_bvm_K(1.0)) + sh);                              // 20 <= k <= 56
  blade_bvm_v ym = blade_bvm_fma(x - E, blade_bvm_K(0.5), blade_bvm_K(-0.5)), y1 = blade_bvm_sel((blade_bvm_l)(x < blade_bvm_K(-0.25)), (E - (x + blade_bvm_K(0.5))) * blade_bvm_K(-2.0), blade_bvm_fma(x - E, blade_bvm_K(2.0), blade_bvm_K(1.0)));
  blade_bvm_v y = blade_bvm_sel((blade_bvm_l)(k < blade_bvm_KL(20)), y20, y56); y = blade_bvm_sel((blade_bvm_l)(k <= blade_bvm_KL(-2)) | (blade_bvm_l)(k > blade_bvm_KL(56)), yb, y); y = blade_bvm_sel(km1, ym, y); y = blade_bvm_sel(k1, y1, y);
  y = blade_bvm_sel((blade_bvm_l)(k == blade_bvm_KL(0)), y0, y);
  return blade_bvm_sel((blade_bvm_l)(hw < blade_bvm_KL(0x3c900000)), x0, y); }
#endif

#if defined(BLADE_VEC_TANH)
BVM blade_bvm_v blade_bvm_tanh(blade_bvm_v x) {
  blade_bvm_v ax = blade_bvm_vabs(x); blade_bvm_l big = (blade_bvm_l)(ax >= blade_bvm_K(1.0));
  blade_bvm_v a2 = (blade_bvm_v)((blade_bvm_l)(ax * blade_bvm_K(2.0)) ^ (~big & blade_bvm_KL((int64_t)0x8000000000000000ull)));
  a2 = blade_bvm_sel((blade_bvm_l)(ax < blade_bvm_K(22.0)), a2, blade_bvm_K(1.0));
  blade_bvm_v t = blade_bvm_expm1(a2), q = blade_bvm_sel(big, blade_bvm_K(2.0), -t) / (t + blade_bvm_K(2.0)), z = blade_bvm_sel(big, blade_bvm_K(1.0) - q, q);
  z = blade_bvm_sel((blade_bvm_l)(ax < blade_bvm_K(22.0)), z, blade_bvm_K(1.0)); z = (blade_bvm_v)((blade_bvm_l)z ^ blade_bvm_sgn(x));
  z = blade_bvm_sel((blade_bvm_l)(ax < blade_bvm_K(0x1p-55)), x * (blade_bvm_K(1.0) + x), z);
  return blade_bvm_sel((blade_bvm_l)(x == x), z, x); }
#endif

#if defined(BLADE_VEC_SINH)
BVM blade_bvm_v blade_bvm_sinh(blade_bvm_v x) {
  blade_bvm_v ax = blade_bvm_vabs(x), h = (blade_bvm_v)((blade_bvm_l)blade_bvm_K(0.5) | blade_bvm_sgn(x)); blade_bvm_l lt1 = (blade_bvm_l)(ax < blade_bvm_K(1.0));
  blade_bvm_v t = blade_bvm_expm1(ax), t1 = t + blade_bvm_K(1.0);
  blade_bvm_v y = blade_bvm_sel(lt1, h * (blade_bvm_K(2.0) * t - t * t / t1), h * (t + t / t1)); y = blade_bvm_sel((blade_bvm_l)(ax < blade_bvm_K(0x1p-28)), x, y);
  blade_bvm_l bad = ~(blade_bvm_l)(ax < blade_bvm_K(22.0));
  BVM_LANES1(bad, y, sinh, x);
  return y; }
#endif

#if defined(BLADE_VEC_COSH)
BVM blade_bvm_v blade_bvm_cosh(blade_bvm_v x) {
  blade_bvm_v ax = blade_bvm_vabs(x), t = blade_bvm_exp_core(ax, ax, 0), y = blade_bvm_K(0.5) * t + blade_bvm_K(0.5) / t; blade_bvm_l sm = (blade_bvm_l)(((blade_bvm_l)ax >> 32) < blade_bvm_KL(0x3fd62e43));
  if (blade_bvm_any(sm)) { blade_bvm_v u = blade_bvm_expm1(ax), w = blade_bvm_K(1.0) + u; blade_bvm_v z = blade_bvm_K(1.0) + (u * u) / (w + w); z = blade_bvm_sel((blade_bvm_l)(ax < blade_bvm_K(0x1p-55)), blade_bvm_K(1.0), z); y = blade_bvm_sel(sm, z, y); }
  blade_bvm_l bad = ~(blade_bvm_l)(ax < blade_bvm_K(22.0));
  BVM_LANES1(bad, y, cosh, x);
  return y; }
#endif

#if defined(BLADE_VEC_ATAN) || defined(BLADE_VEC_ATAN2)
#define BVM_HPI 0x1.921fb54442d18p0    /* pi / 2 and what it leaves; pi is twice both */
#define BVM_HPI1 0x1.1a62633145c07p-54
// d3 + v (d5 + v (.. d13))
BVM blade_bvm_v blade_bvm_atan_poly(blade_bvm_v v) {
  blade_bvm_v p = blade_bvm_fma(v, blade_bvm_K(0x1.375f08b31cbcep-4), blade_bvm_K(-0x1.7458022b13c25p-4));
  p = blade_bvm_fma(p, v, blade_bvm_K(0x1.c71c6e5129a3bp-4)); p = blade_bvm_fma(p, v, blade_bvm_K(-0x1.24924923f7603p-3));
  p = blade_bvm_fma(p, v, blade_bvm_K(0x1.99999999997fdp-3)); return blade_bvm_fma(p, v, blade_bvm_K(-0x1.5555555555555p-2)); }
// the table row nearest to u in [1/16, 1]
BVM blade_bvm_l blade_bvm_atan_row(blade_bvm_v u) {
  blade_bvm_v t = blade_bvm_fma(u, blade_bvm_K(256.0), blade_bvm_K(0x1p52)); return ((blade_bvm_l)t - (blade_bvm_l)blade_bvm_K(0x1p52) - blade_bvm_KL(16)) & blade_bvm_KL(255); }
#endif

#if defined(BLADE_VEC_ATAN)
BVM blade_bvm_v blade_bvm_atan(blade_bvm_v x) {
  blade_bvm_v u = blade_bvm_vabs(x); blade_bvm_l inv = (blade_bvm_l)(u >= blade_bvm_K(1.0));
  blade_bvm_v w = blade_bvm_sel(inv, blade_bvm_K(1.0) / u, u), t1 = w * u, t2 = blade_bvm_fma(w, u, -t1), e = (blade_bvm_K(1.0) - t1) - t2;   // 1 - w u
  blade_bvm_v ee = (blade_bvm_v)((blade_bvm_l)e & inv);
  // w below 1/16: the short polynomial
  blade_bvm_v v = w * w, p = blade_bvm_atan_poly(v), wv = w * v, hpi = blade_bvm_K(BVM_HPI), hpi1 = blade_bvm_K(BVM_HPI1);
  blade_bvm_v t3 = hpi - w, cor = (hpi - t3) - w;
  blade_bvm_v ys = blade_bvm_sel(inv, t3 + blade_bvm_fma(-wv, p, (hpi1 + cor) - e * w), blade_bvm_fma(wv, p, w));
  // else a row of the table
  blade_bvm_l i = blade_bvm_atan_row(w) << 1; blade_bvm_v c0, c1, c2, c3, c4, c5, c6, c7;
  blade_bvm_look4((const double*)blade_bvm_atan_tab, i, &c0, &c1, &c2, &c3); blade_bvm_look4((const double*)blade_bvm_atan_tab + 4, i, &c4, &c5, &c6, &c7);
  blade_bvm_v z = blade_bvm_fma(ee, w, w - c0), q = blade_bvm_fma(c6, z, c5);
  q = blade_bvm_fma(z, q, c4); q = blade_bvm_fma(z, q, c3); q = blade_bvm_fma(z, q, c2);
  blade_bvm_v yt = blade_bvm_sel(inv, blade_bvm_fma(-z, q, hpi1) + (hpi - c1), blade_bvm_fma(z, q, c1));
  blade_bvm_v y = blade_bvm_sel((blade_bvm_l)(w < blade_bvm_K(0x1p-4)), ys, yt);
  // glibc's bounds are 1/16 <= u < 1 and u < 16 for the table; w = 1/16 itself comes from u = 16, which is past it
  y = blade_bvm_sel(inv & (blade_bvm_l)(u >= blade_bvm_K(16.0)), ys, y);
  y = blade_bvm_sel((blade_bvm_l)(u >= blade_bvm_K(0x1.49ff2p52)), hpi, y);
  y = (blade_bvm_v)((blade_bvm_l)y | blade_bvm_sgn(x));
  y = blade_bvm_sel((blade_bvm_l)(u < blade_bvm_K(0x1.bb67ap-27)), x, y);
  return blade_bvm_sel((blade_bvm_l)(x == x), y, x); }
#endif

#if defined(BLADE_VEC_ATAN2)
BVM blade_bvm_v blade_bvm_atan2(blade_bvm_v y, blade_bvm_v x) {
  blade_bvm_v ax = blade_bvm_vabs(x), ay = blade_bvm_vabs(y); blade_bvm_l less = (blade_bvm_l)(ay < ax), left = (blade_bvm_l)(x < blade_bvm_K(0.0));
  blade_bvm_v n = blade_bvm_sel(less, ay, ax), d = blade_bvm_sel(less, ax, ay), u = n / d, m = d * u, mm = blade_bvm_fma(d, u, -m), du = ((n - m) - mm) / d;
  // the result is base + s atan(n / d): 0 +, pi/2 -, pi/2 + (x < 0), pi - (x < 0 and |y| <= |x|)
  blade_bvm_l tie = (blade_bvm_l)(ay == ax), first = less & ~left, sg = ((left & (less | tie)) | (~left & ~less)) & blade_bvm_KL((int64_t)0x8000000000000000ull);
  blade_bvm_v two = blade_bvm_sel(less | tie, blade_bvm_K(2.0), blade_bvm_K(1.0));
  two = blade_bvm_sel(left, two, blade_bvm_K(1.0));
  blade_bvm_v base = blade_bvm_K(BVM_HPI) * two, base1 = blade_bvm_K(BVM_HPI1) * two;
  blade_bvm_v su = (blade_bvm_v)((blade_bvm_l)u ^ sg), sdu = (blade_bvm_v)((blade_bvm_l)du ^ sg);
  blade_bvm_v v = u * u, p = blade_bvm_atan_poly(v), uv = u * v;
  blade_bvm_v t2 = base + su, cor = (base - t2) + su;
  blade_bvm_v zs = blade_bvm_sel(first, u + blade_bvm_fma(uv, p, du), t2 + (((base1 + cor) + sdu) + (blade_bvm_v)((blade_bvm_l)(uv * p) ^ sg)));
  blade_bvm_l i = blade_bvm_atan_row(u) << 1; blade_bvm_v c0, c1, c2, c3, c4, c5, c6, c7;
  blade_bvm_look4((const double*)blade_bvm_atan_tab, i, &c0, &c1, &c2, &c3); blade_bvm_look4((const double*)blade_bvm_atan_tab + 4, i, &c4, &c5, &c6, &c7);
  blade_bvm_v t3 = u - c0, z = t3 + du, dz = blade_bvm_sel((blade_bvm_l)(blade_bvm_vabs(t3) > blade_bvm_vabs(du)), (t3 - z) + du, (du - z) + t3);
  blade_bvm_v q = blade_bvm_fma(c6, z, c5); q = blade_bvm_fma(q, z, c4); q = blade_bvm_fma(q, z, c3);
  blade_bvm_v z1 = c1 + blade_bvm_fma(z, c2, blade_bvm_fma(dz, c2, (z * z) * q));
  blade_bvm_v r = (blade_bvm_v)((blade_bvm_l)blade_bvm_fma(q, z, c2) ^ sg), z2 = (base + (blade_bvm_v)((blade_bvm_l)c1 ^ sg)) + blade_bvm_fma(r, z, base1);
  blade_bvm_v a = blade_bvm_sel((blade_bvm_l)(u < blade_bvm_K(0x1p-4)), zs, blade_bvm_sel(first, z1, z2));
  a = (blade_bvm_v)((blade_bvm_l)a | blade_bvm_sgn(y));
  blade_bvm_l bad = ~((blade_bvm_l)(n >= blade_bvm_K(0x1p-500)) & (blade_bvm_l)(d <= blade_bvm_K(0x1p500)) & (blade_bvm_l)(u >= blade_bvm_K(0x1p-50)));
  if (__builtin_expect(blade_bvm_any(bad), 0)) for (int j = 0; j < BVM_W; j++) if (bad[j]) a[j] = blade_bvm_libm_atan2(y[j], x[j]);
  return a; }
#endif

#undef BVM_LANES1
#undef BVM_HPI
#undef BVM_HPI1
#undef blade_bvm_v
#undef blade_bvm_l
#undef blade_bvm_fma
#undef blade_bvm_K
#undef blade_bvm_KL
#undef blade_bvm_sel
#undef blade_bvm_any
#undef blade_bvm_look2
#undef blade_bvm_look4
#undef blade_bvm_trunc
#undef blade_bvm_vabs
#undef blade_bvm_sgn
#undef blade_bvm_i2d
#undef blade_bvm_exp_core
#undef blade_bvm_sc_core
#undef blade_bvm_reduce
#undef blade_bvm_expm1
#undef blade_bvm_exp
#undef blade_bvm_log
#undef blade_bvm_sin
#undef blade_bvm_cos
#undef blade_bvm_pow
#undef blade_bvm_tanh
#undef blade_bvm_sinh
#undef blade_bvm_cosh
#undef blade_bvm_log10
#undef blade_bvm_atan
#undef blade_bvm_atan2
#undef blade_bvm_atan_poly
#undef blade_bvm_atan_row
#undef BVM_P
#undef BVM_P2
#undef BVM_P3

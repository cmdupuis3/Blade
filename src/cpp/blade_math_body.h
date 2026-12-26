// blade_math_body.h -- the bodies of blade_math.h for one number of lanes.
// Included once per width, with BM_W = 1, 2, 4 or 8 and blade_bm<W>_{v, l, fma,
// K, KL, sel, gt, asl, asd} of that width defined. No include guard, on purpose.
//
// EVERY LINE IS THE SAME OPERATION AT EVERY WIDTH, and src/BladeMath.fs holds the
// same lines in F#. So: a fused operation only as FMA (contraction is off), no
// operation whose result depends on the lanes beside it, no "any lane" test that
// changes a value. A change here is a change there, and a new number in the test's bounds.
#define BM_J_(a, b) blade_bm##a##_##b
#define BM_J(a, b) BM_J_(a, b)
#define BMF(name) BM_J(BM_W, name)
#define BM_KL_(a) blade_bm##a##_KL
#define BM_KL(a) BM_KL_(a)
#define V BMF(v)
#define L BMF(l)
#define FMA BMF(fma)
#define KB(bits) BMF(asd)(BM_KL(BM_W)((int64_t)(bits)))
#define KN(bits) KB((uint64_t)(bits) ^ 0x8000000000000000ull)   /* the negative */
#define K BMF(K)
#define KL BMF(KL)
#define KI(name) BM_KL(BM_W)(blade_bmi[BMI_##name])                  /* an integer mask, from memory */
#define SEL BMF(sel)
#define GT BMF(gt)
#define SHR BMF(shr)
#define ASL BMF(asl)
#define ASD BMF(asd)

#if defined(BLADE_MATH_EXP) || defined(BLADE_MATH_POW)
// exp(x) = 2^(k/8) (1 + r + r^2 P(r)), k = 8 x / ln 2 rounded, |r| <= ln2 / 16.
//
// Outside +-708 (`far`) the result can overflow or be subnormal: 2^(k >> 3) then goes in as two factors at the end.
// Inside, both ways give the same bits, so a cell does not depend on which way its neighbours sent it. `more` is
// what pow adds to x, or 0 with `plain` for exp.
BM V BMF(expsum)(V x, V more, int plain, int far) {
  V kd = FMA(x, KB(BMK_EXP_INVSTEP), K(BM_SHIFT));
  V k = kd - K(BM_SHIFT);
  V r = FMA(k, KN(BMK_EXP_STEPHI), x);          // exact
  r = FMA(k, KN(BMK_EXP_STEPLO), r);
  if (!plain) r = r + more;
  V r2 = r * r;
  V a = FMA(r, KB(BMK_EXP_C1), KB(BMK_EXP_C0)), b = FMA(r, KB(BMK_EXP_C3), KB(BMK_EXP_C2));
  V c = FMA(r, KB(BMK_EXP_C5), KB(BMK_EXP_C4));
  V p = FMA(r2, FMA(r2, c, b), a);
  L q = ASL(kd);
  V t, lo; BMF(look8)(blade_bmk_exp_tt, blade_bmk_exp_t, blade_bmk_exp_tlo, q & KI(LOW3), &t, &lo);
  V s = FMA(r2, p, r + lo);
  if (__builtin_expect(!far, 1)) { t = ASD(ASL(t) + (q << 49)); return FMA(t, s, t); }
  t = ASD(ASL(t) + ((q & KI(LOW3)) << 49));
  L u = SHR((q - KL(BM_SHIFT_BITS)) + KL(2048 * 8), 3);   // (k >> 3) + 2048 > 0
  L h = SHR(u, 1);
  return FMA(t, s, t) * ASD((h - KL(1)) << 52) * ASD((u - h - KL(1)) << 52);
}
#endif
#if defined(BLADE_MATH_EXP)
BM V BMF(exp)(V x) {
  const int far = BMF(beyond)(x, 708.0);
  if (__builtin_expect(far, 0)) {
    x = SEL(GT(x, K(710.0)), K(710.0), x);      // (a NaN passes both)
    x = SEL(GT(K(-746.0), x), K(-746.0), x);
  }
  return BMF(expsum)(x, K(0.0), 1, far);
}
#endif

#if defined(BLADE_MATH_LOG)
// log(x) = k ln 2 + log c + log1p(r), x = 2^k z with z in [0.6875, 1.375), r = z / c - 1.
BM V BMF(log)(V x) {
  L ix = ASL(x);
  const int odd = BMF(abnormal)(ix);            // a lane that is not a normal positive number
  V shifted = K(0.0);
  if (__builtin_expect(odd, 0)) {
    L m = GT(K(0x1p-1022), x);                  // subnormal (zero and negative ones are mended below)
    ix = ASL(SEL(m, x * K(0x1p52), x));
    shifted = SEL(m, K(-52.0), K(0.0));
  }
  L off = ix - KI(LOGOFF);
  V z = ASD(ix - (off & KI(TOP12)));
  // the top twelve bits of `off` as a signed number
  V k = ASD(SHR(off ^ KI(SIGN), 52) | KI(MAGIC)) - K(0x1p52 + 2048.0);
  if (__builtin_expect(odd, 0)) k = k + shifted;
  V invc, logc; BMF(look64)(blade_bmk_log_tt, SHR(off, 46) & KI(LOW6), &invc, &logc);
  V r = FMA(z, invc, K(-1.0));
  V w = FMA(k, KB(BMK_LOG_LN2HI), logc);        // exact
  V hi = w + r;
  V lo = FMA(k, KB(BMK_LOG_LN2LO), (w - hi) + r);
  V r2 = r * r, r4 = r2 * r2;
  V a = FMA(r, KB(BMK_LOG_C1), KB(BMK_LOG_C0)), b = FMA(r, KB(BMK_LOG_C3), KB(BMK_LOG_C2));
  V c = FMA(r, KB(BMK_LOG_C5), KB(BMK_LOG_C4));
  V p = FMA(r4, FMA(r2, KB(BMK_LOG_C6), c), FMA(r2, b, a));
  V y = hi + FMA(r2, p, lo);
  if (__builtin_expect(odd, 0)) {
    y = SEL(GT(x, K(0x1.fffffffffffffp1023)), x, y);                 // +inf
    y = SEL(GT(K(0.0), x), K(__builtin_nan("")), y);
    y = SEL(BMF(eq)(x, K(0.0)), K(-__builtin_inf()), y);
    y = SEL(BMF(eq)(x, x), y, x);                                    // NaN
  }
  return y;
}
#endif

#if defined(BLADE_MATH_SIN) || defined(BLADE_MATH_COS)
// sin or cos of a = |x|: a = n pi/2 + r + t, |r| <= pi/4, t what r lost. `turn` is 0 for sin and 1 for cos.
// `sign` has the sign bit of the result's factor, or 0.
BM V BMF(sincos)(V a, L turn, L sign) {
  V kd = FMA(a, KB(BMK_SIN_INVPIO2), K(BM_SHIFT));
  V n = kd - K(BM_SHIFT);
  L q = ASL(kd);
  V r0 = FMA(n, KN(BMK_SIN_PIO2_1), a);         // exact
  V w = n * KB(BMK_SIN_PIO2_2);                 // exact
  V r = r0 - w;
  V t = FMA(n, KN(BMK_SIN_PIO2_3), (r0 - r) - w);
#if BM_W == 1
  if (__builtin_expect(BMF(beyond)(a, 0x1p20), 0)) q = blade_bm_reduce(a, &r, &t);
#endif
  q = q + turn;
  V z = r * r, z2 = z * z, h = K(0.5) * z;
  V s = FMA(z2, FMA(z2, FMA(z, KB(BMK_SIN_S5), KB(BMK_SIN_S4)), FMA(z, KB(BMK_SIN_S3), KB(BMK_SIN_S2))), FMA(z, KB(BMK_SIN_S1), KB(BMK_SIN_S0)));
  V c = FMA(z2, FMA(z2, FMA(z, KB(BMK_SIN_C5), KB(BMK_SIN_C4)), FMA(z, KB(BMK_SIN_C3), KB(BMK_SIN_C2))), FMA(z, KB(BMK_SIN_C1), KB(BMK_SIN_C0)));
  s = r + FMA(r * z, s, FMA(-h, t, t));
  V u = K(1.0) - h;
  c = u + FMA(z2, c, FMA(-r, t, (K(1.0) - u) - h));
  V y = SEL(KL(0) - (q & KI(ONE)), c, s);
  return ASD(ASL(y) ^ sign ^ ((q & KI(TWO)) << 62));
}
#endif
#if defined(BLADE_MATH_SIN)
BM V BMF(sin)(V x) {
  L ix = ASL(x), sign = ix & KI(SIGN);
  V a = ASD(ix ^ sign);
#if BM_W > 1
  if (__builtin_expect(BMF(beyond)(a, 0x1p20), 0)) return BMF(each)(blade_bm1_sin, x);
#endif
  return BMF(sincos)(a, KL(0), sign);
}
#endif
#if defined(BLADE_MATH_COS)
BM V BMF(cos)(V x) {
  V a = ASD(ASL(x) & KI(ABS));
#if BM_W > 1
  if (__builtin_expect(BMF(beyond)(a, 0x1p20), 0)) return BMF(each)(blade_bm1_cos, x);
#endif
  return BMF(sincos)(a, KL(1), KL(0));
}
#endif

#if defined(BLADE_MATH_POW)
// y log(x) as the sum hi + *lo, for a normal positive x given by its bits (`extra`: added to its exponent).
BM V BMF(ylogx)(L ix, V extra, V y, V* lo) {
  L off = ix - KI(LOGOFF);
  V z = ASD(ix - (off & KI(TOP12)));
  V k = ASD(SHR(off ^ KI(SIGN), 52) | KI(MAGIC)) - K(0x1p52 + 2048.0) + extra;
  V invc, logc, rest; BMF(look64x3)(blade_bmk_pow_tt, SHR(off, 46) & KI(LOW6), &invc, &logc, &rest);
  V r = FMA(z, invc, K(-1.0));                  // exact
  V t1 = FMA(k, KB(BMK_LOG_LN2HI), logc);       // exact
  V t2 = t1 + r;
  V e1 = FMA(k, KB(BMK_LOG_LN2LO), rest);
  V e2 = (t1 - t2) + r;                         // exact
  V m = K(-0.5) * r, m2 = r * m;                // -r^2/2 = m2 + e3
  V e3 = FMA(m, r, -m2);
  V t3 = t2 + m2;
  V e4 = (t2 - t3) + m2;                        // exact
  V r2 = r * r, r4 = r2 * r2;
  V a = FMA(r, KB(BMK_POW_C1), KB(BMK_POW_C0)), b = FMA(r, KB(BMK_POW_C3), KB(BMK_POW_C2));
  V c = FMA(r, KB(BMK_POW_C5), KB(BMK_POW_C4)), d = FMA(r, KB(BMK_POW_C7), KB(BMK_POW_C6));
  V p = FMA(r4, FMA(r2, d, c), FMA(r2, b, a));
  V e = (((e1 + e2) + e3) + e4) + (r * r2) * p;
  V lh = t3 + e, ll = (t3 - lh) + e;
  V hi = y * lh;
  *lo = FMA(y, ll, FMA(y, lh, -hi));
  return hi;
}
#if BM_W == 1
// The whole definition, one cell: the exact cases of C's pow, then the same arithmetic as the vectors.
static __attribute__((noinline, unused)) double blade_bm1_pow(double x, double y) {
  if (y == 0.0 || x == 1.0) return 1.0;
  if (x != x || y != y) return x + y;
  const double inf = __builtin_inf(), ax = __builtin_fabs(x), ay = __builtin_fabs(y);
  if (ay == inf) return ax == 1.0 ? 1.0 : (ax < 1.0) == (y < 0.0) ? inf : 0.0;
  // is y an odd integer? (every double from 2^53 on is even)
  int whole = 1, odd = 0;
  if (ay < 0x1p53) { const int64_t n = (int64_t)ay; whole = (double)n == ay; odd = whole && (n & 1); }
  const double sign = odd && blade_bm1_asl(x) < 0 ? -1.0 : 1.0;
  if (ax == 0.0) return sign * (y < 0.0 ? inf : 0.0);
  if (ax == inf) return sign * (y < 0.0 ? 0.0 : inf);
  if (x < 0.0 && !whole) return __builtin_nan("");
  // from 2^64 on every power overflows, underflows or is 1
  const double v = ay > 0x1p64 ? (y < 0.0 ? -0x1p64 : 0x1p64) : y;
  const int small = ax < 0x1p-1022;
  double lo, hi = blade_bm1_ylogx(blade_bm1_asl(small ? ax * 0x1p52 : ax), small ? -52.0 : 0.0, v, &lo);
  const int far = blade_bm1_beyond(hi, 708.0);
  if (hi > 710.0) { hi = 710.0; lo = 0.0; }
  if (hi < -746.0) { hi = -746.0; lo = 0.0; }
  return sign * blade_bm1_expsum(hi, lo, 0, far); }
#else
BM V BMF(pow)(V x, V y) {
  L ix = ASL(x);
  if (__builtin_expect(BMF(abnormal)(ix) | BMF(beyond)(y, 0x1p64), 0)) return BMF(each2)(blade_bm1_pow, x, y);
  V lo, hi = BMF(ylogx)(ix, K(0.0), y, &lo);
  if (__builtin_expect(BMF(beyond)(hi, 708.0), 0)) return BMF(each2)(blade_bm1_pow, x, y);
  return BMF(expsum)(hi, lo, 0, 0);
}
#endif
#endif

#undef BM_J_
#undef BM_J
#undef BM_KL_
#undef BM_KL
#undef BMF
#undef V
#undef L
#undef FMA
#undef KB
#undef K
#undef KN
#undef KL
#undef SEL
#undef KI
#undef GT
#undef ASL
#undef SHR
#undef ASD

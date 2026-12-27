/* comoment3, expert C: the expert.f90 algorithm (scale one panel by row i, a register tile over (j, k)) with an 8 x 24
 * AVX-512 tile. Packed simplex storage, rows of k. */
#include "common.h"
enum { p = 171, n = 201, MR = 8, NR = 24 };
int main(void) {
    double t0 = now();
    double* x = mem(8UL * p * n);
#pragma GCC ivdep
    for (int64_t k = 0; k < p * n; k++) x[k] = lcg(k, 10000019, 0, 1);
    double t1 = now();
    size_t cells = (size_t)p * (p + 1) * (p + 2) / 6;
    double* t = mem(8 * cells), *bp = mem(8UL * (p + NR) * n), *ap = mem(8UL * MR * n);
    size_t np = (p + NR - 1) / NR;
    memset(bp, 0, 8UL * np * NR * n);
    for (int k = 0; k < p; k++)              /* panels of k from the END, so that the last panel is full */
        for (int s = 0; s < n; s++) bp[(size_t)(k / NR) * NR * n + (size_t)s * NR + k % NR] = x[(size_t)k * n + s];
    size_t base = 0;                          /* first cell of the (i, .., ..) triangle: cells (j, k), i <= j <= k */
    for (int i = 0; i < p; i++) {
        size_t m = p - i;
        double* tri = t + base - 0;
        for (int j0 = i; j0 < p; j0 += MR) {
            int mr = p - j0 < MR ? p - j0 : MR;
            for (int r = 0; r < MR; r++)
                for (int s = 0; s < n; s++) ap[s * MR + r] = r < mr ? x[(size_t)i * n + s] * x[(size_t)(j0 + r) * n + s] : 0;
            for (size_t q = j0 / NR; q < np; q++) {
                __m512d c[MR][3];
                for (int r = 0; r < MR; r++) for (int h = 0; h < 3; h++) c[r][h] = _mm512_setzero_pd();
                const double* b = bp + q * NR * n;
                for (int s = 0; s < n; s++) {
                    __m512d b0 = _mm512_load_pd(b + s * NR), b1 = _mm512_load_pd(b + s * NR + 8), b2 = _mm512_load_pd(b + s * NR + 16);
#pragma GCC unroll 8
                    for (int r = 0; r < MR; r++) {
                        __m512d a = _mm512_set1_pd(ap[s * MR + r]);
                        c[r][0] = _mm512_fmadd_pd(a, b0, c[r][0]); c[r][1] = _mm512_fmadd_pd(a, b1, c[r][1]); c[r][2] = _mm512_fmadd_pd(a, b2, c[r][2]);
                    }
                }
                __m512d d = _mm512_set1_pd((double)n);
                for (int r = 0; r < mr; r++) {
                    int j = j0 + r;
                    size_t jj = j - i;                 /* row j of the triangle starts at jj m - jj (jj - 1) / 2 */
                    double* row = tri + jj * m - jj * (jj - 1) / 2 - jj + 0;
                    row = tri + jj * (2 * m - jj + 1) / 2;   /* cell (j, j) */
                    for (int h = 0; h < 3; h++) {
                        int64_t k0 = (int64_t)q * NR + h * 8;
                        unsigned mask = 0;
                        for (int l = 0; l < 8; l++) if (k0 + l >= j && k0 + l < p) mask |= 1u << l;
                        if (mask) _mm512_mask_storeu_pd(row + (k0 - j), (__mmask8)mask, _mm512_div_pd(c[r][h], d));
                    }
                }
            }
        }
        base += m * (m + 1) / 2;
    }
    double cs = 0; const double* c = t;
    for (int i = 0; i < p; i++)
        for (int j = i; j < p; j++) {
            double w = sumsq(c + 1, p - j - 1), d = c[0] * c[0];
            cs += i == j ? d + 3 * w : 3 * d + 6 * w;
            c += p - j;
        }
    KEEP(t);
    double t2 = now();
    double ics = sum(x, (size_t)p * n);
    double t3 = now();
    report("comoment3", t0, t2 - t1, t3, cs, ics);
}

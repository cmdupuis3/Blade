/* maskagg, expert C: vcompress compaction with the sum of squares in the same pass; y is stored. */
#include "common.h"
enum { n = 1000003 };
int main(void) {
    double t0 = now();
    double* x = mem(8UL * n), *y = mem(8UL * n + 64);
#pragma GCC ivdep
    for (int64_t k = 0; k < n; k++) x[k] = lcg(k, 10000019, 0, 2);
    double t1 = now();
    size_t m = 0, k = 0;
    __m512d one = _mm512_set1_pd(1.0), a[4];
    for (int l = 0; l < 4; l++) a[l] = _mm512_setzero_pd();
    for (; k + 32 <= n; k += 32)
        for (int l = 0; l < 4; l++) {
            __m512d v = _mm512_loadu_pd(x + k + 8 * l);
            __mmask8 b = _mm512_cmp_pd_mask(v, one, _CMP_GT_OQ);
            _mm512_storeu_pd(y + m, _mm512_maskz_compress_pd(b, v));
            m += __builtin_popcount(b);
            a[l] = _mm512_mask3_fmadd_pd(v, v, a[l], b);
        }
    double cs = _mm512_reduce_add_pd(a[0]) + _mm512_reduce_add_pd(a[1]) + _mm512_reduce_add_pd(a[2]) + _mm512_reduce_add_pd(a[3]);
    for (; k < n; k++) if (x[k] > 1.0) { y[m++] = x[k]; cs += x[k] * x[k]; }
    cs += (double)m;
    KEEP(y);
    double t2 = now();
    double ics = sum(x, n);
    double t3 = now();
    report("maskagg", t0, t2 - t1, t3, cs, ics);
}

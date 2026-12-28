/* twofir, expert C: fill, then ONE loop with both filters, both stores and three sums. */
#include "bench_c.h"
enum { N = 2000003 };
static inline double f1(const double *x) {
    return 0.0625 * x[0] + 0.125 * x[1] + 0.1875 * x[2] + 0.25 * x[3] + 0.1875 * x[4] + 0.125 * x[5] + 0.0625 * x[6];
}
int main(void) {
    double t0 = now();
    double *restrict x = dalloc(N), *restrict y1 = dalloc(N - 6), *restrict y2 = dalloc(N - 16);
#pragma omp simd
    for (int64_t k = 0; k < N; k++) x[k] = lcg(k, 10000019, 0.0, 1.0);
    double s1 = 0, s2 = 0, sx = 0;
    for (int64_t k = 0; k < 5; k++) { double v = f1(x + k); y1[k] = v; s1 += v * v; }
#pragma omp simd reduction(+ : s1, s2, sx)
    for (int64_t k = 0; k < N - 16; k++) {
        double v1 = f1(x + k + 5);
        double v2 = 0.5 * x[k + 8] - 0.25 * x[k + 4] - 0.25 * x[k + 12] + 0.125 * x[k] + 0.125 * x[k + 16];
        y1[k + 5] = v1; y2[k] = v2;
        s1 += v1 * v1; s2 += v2 * v2; sx += x[k];
    }
    for (int64_t k = N - 11; k < N - 6; k++) { double v = f1(x + k); y1[k] = v; s1 += v * v; }
    for (int64_t k = N - 16; k < N; k++) sx += x[k];
    __asm__ volatile("" : : "r"(y1), "r"(y2) : "memory");
    double t1 = now();
    report("twofir", t1 - t0, s1 + s2, sx);
    free(x); free(y1); free(y2);
    return 0;
}

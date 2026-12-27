/* onepass, expert C: fill, then one loop with the four power sums (the input sum IS the first one). */
#include "bench_c.h"
enum { N = 5000011 };
int main(void) {
    double t0 = now();
    double *restrict x = dalloc(N);
#pragma omp simd
    for (int64_t k = 0; k < N; k++) x[k] = lcg(k, 10000019, 0.0, 2.0);
    __asm__ volatile("" : : "r"(x) : "memory");
    double s1 = 0, s2 = 0, s3 = 0, s4 = 0;
#pragma omp simd reduction(+ : s1, s2, s3, s4)
    for (int64_t k = 0; k < N; k++) { double v = x[k], v2 = v * v, v3 = v2 * v; s1 += v; s2 += v2; s3 += v3; s4 += v3 * v; }
    double t1 = now();
    report("onepass", t1 - t0, s1 + 2.0 * s2 + 3.0 * s3 + 4.0 * s4, s1);
    free(x);
    return 0;
}

/* saxpy, expert C: fill, then ONE loop that stores y2 and carries the three sums. */
#include "bench_c.h"
enum { N = 2000003 };
int main(void) {
    double t0 = now();
    double *restrict x = dalloc(N), *restrict y = dalloc(N), *restrict y2 = dalloc(N);
#pragma omp simd
    for (int64_t k = 0; k < N; k++) { x[k] = lcg(k, 10000019, 0.0, 1.0); y[k] = lcg(k, 20000038, 0.0, 1.0); }
    double cs = 0, sx = 0, sy = 0;
#pragma omp simd reduction(+ : cs, sx, sy)
    for (int64_t k = 0; k < N; k++) { double v = 1.5 * x[k] + y[k]; y2[k] = v; cs += v * v; sx += x[k]; sy += y[k]; }
    __asm__ volatile("" : : "r"(y2) : "memory");
    double t1 = now();
    report("saxpy", t1 - t0, cs, sx + sy);
    free(x); free(y); free(y2);
    return 0;
}

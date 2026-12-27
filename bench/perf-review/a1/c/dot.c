/* dot, expert C: fill, then one loop with the product sum and both input sums. */
#include "bench_c.h"
enum { N = 3000017 };
int main(void) {
    double t0 = now();
    double *restrict a = dalloc(N), *restrict b = dalloc(N);
#pragma omp simd
    for (int64_t k = 0; k < N; k++) { a[k] = lcg(k, 10000019, 0.0, 1.0); b[k] = lcg(k, 20000038, 0.0, 1.0); }
    __asm__ volatile("" : : "r"(a), "r"(b) : "memory");
    double cs = 0, sa = 0, sb = 0;
#pragma omp simd reduction(+ : cs, sa, sb)
    for (int64_t k = 0; k < N; k++) { cs += a[k] * b[k]; sa += a[k]; sb += b[k]; }
    double t1 = now();
    report("dot", t1 - t0, cs, sa + sb);
    free(a); free(b);
    return 0;
}

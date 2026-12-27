/* fusedchain, expert C: fill, then one loop with the three stages, the square sum and the input sum. */
#include "bench_c.h"
enum { N = 2000003 };
int main(void) {
    double t0 = now();
    double *restrict a = dalloc(N);
#pragma omp simd
    for (int64_t k = 0; k < N; k++) a[k] = lcg(k, 10000019, 0.0, 1.0);
    __asm__ volatile("" : : "r"(a) : "memory");
    double cs = 0, sa = 0;
#pragma omp simd reduction(+ : cs, sa)
    for (int64_t k = 0; k < N; k++) {
        double u1 = 1.5 * a[k] + 0.25, u2 = u1 / (1.0 + fabs(u1)), u3 = u2 * u2 - 0.5 * u2;
        cs += u3 * u3; sa += a[k];
    }
    double t1 = now();
    report("fusedchain", t1 - t0, cs, sa);
    free(a);
    return 0;
}

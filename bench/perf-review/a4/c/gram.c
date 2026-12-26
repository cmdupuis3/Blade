/* gram, expert C: X X^T by OpenBLAS dsyrk (one thread), one triangle of a square. */
#include "common.h"
#include <cblas.h>
enum { p = 1601, n = 1001 };
int main(void) {
    double t0 = now();
    double* x = mem(8UL * p * n), *g = mem(8UL * p * p);
#pragma GCC ivdep
    for (int64_t k = 0; k < (int64_t)p * n; k++) x[k] = lcg(k, 10000019, 0, 1);
    double t1 = now();
    cblas_dsyrk(CblasRowMajor, CblasLower, CblasNoTrans, p, n, 1.0, x, n, 0.0, g, p);
    double cs = 0;
    for (int i = 0; i < p; i++) cs += 2 * sumsq(g + (size_t)i * p, i) + g[(size_t)i * p + i] * g[(size_t)i * p + i];
    KEEP(g);
    double t2 = now();
    double ics = sum(x, (size_t)p * n);
    double t3 = now();
    report("gram", t0, t2 - t1, t3, cs, ics);
}

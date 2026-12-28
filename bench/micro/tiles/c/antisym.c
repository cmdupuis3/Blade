/* antisym, expert C: M = X Y^T by OpenBLAS dgemm, then L = M - M^T on the strict triangle. The same number of
 * multiplications as the triangular form (p^2 n), all of them in dgemm. */
#include "common.h"
#include <cblas.h>
enum { p = 1201, n = 401 };
int main(void) {
    double t0 = now();
    double* x = mem(8UL * p * n), *y = mem(8UL * p * n), *m = mem(8UL * p * p), *l = mem(8UL * p * (p - 1) / 2);
#pragma GCC ivdep
    for (int64_t k = 0; k < (int64_t)p * n; k++) x[k] = lcg(k, 10000019, 0, 1);
#pragma GCC ivdep
    for (int64_t k = 0; k < (int64_t)p * n; k++) y[k] = lcg(k, 20000038, 0, 1);
    double t1 = now();
    cblas_dgemm(CblasRowMajor, CblasNoTrans, CblasTrans, p, p, n, 1.0, x, n, y, n, 0.0, m, p);
    enum { B = 32 };   /* cache blocks for the transposed read */
    for (int ib = 0; ib < p; ib += B)
        for (int jb = 0; jb <= ib; jb += B)
            for (int i = ib; i < ib + B && i < p; i++) {
                double* r = l + (size_t)i * (i - 1) / 2;
                int je = jb + B < i ? jb + B : i;
                for (int j = jb; j < je; j++) r[j] = m[(size_t)i * p + j] - m[(size_t)j * p + i];
            }
    double cs = 2 * sumsq(l, (size_t)p * (p - 1) / 2);
    KEEP(l);
    double t2 = now();
    double ics = sum(x, (size_t)p * n) + sum(y, (size_t)p * n);
    double t3 = now();
    report("antisym", t0, t2 - t1, t3, cs, ics);
}

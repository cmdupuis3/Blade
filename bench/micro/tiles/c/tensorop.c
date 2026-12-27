/* tensorop, expert C: three mode products by OpenBLAS dgemm, one thread. */
#include "common.h"
#include <cblas.h>
enum { n1 = 89, n2 = 97, n3 = 101, N = n1 * n2 * n3 };
int main(void) {
    double t0 = now();
    double* x = mem(8UL * N), *a = mem(8 * n1 * n1), *b = mem(8 * n2 * n2), *c = mem(8 * n3 * n3);
#pragma GCC ivdep
    for (int64_t k = 0; k < N; k++) x[k] = lcg(k, 10000019, 0, 1);
    for (int64_t k = 0; k < n1 * n1; k++) a[k] = lcg(k, 20000038, 0, 1);
    for (int64_t k = 0; k < n2 * n2; k++) b[k] = lcg(k, 30000057, 0, 1);
    for (int64_t k = 0; k < n3 * n3; k++) c[k] = lcg(k, 40000076, 0, 1);
    double t1 = now();
    double* t = mem(8UL * N), *u = mem(8UL * N), *y = mem(8UL * N);
    cblas_dgemm(CblasRowMajor, CblasNoTrans, CblasNoTrans, n1, n2 * n3, n1, 1.0, a, n1, x, n2 * n3, 0.0, t, n2 * n3);
    for (int i = 0; i < n1; i++)
        cblas_dgemm(CblasRowMajor, CblasNoTrans, CblasNoTrans, n2, n3, n2, 1.0, b, n2, t + i * n2 * n3, n3, 0.0, u + i * n2 * n3, n3);
    cblas_dgemm(CblasRowMajor, CblasNoTrans, CblasTrans, n1 * n2, n3, n3, 1.0, u, n3, c, n3, 0.0, y, n3);
    double cs = sumsq(y, N);
    KEEP(t); KEEP(u); KEEP(y);
    double t2 = now();
    double ics = sum(x, N) + sum(a, n1 * n1) + sum(b, n2 * n2) + sum(c, n3 * n3);
    double t3 = now();
    report("tensorop", t0, t2 - t1, t3, cs, ics);
}

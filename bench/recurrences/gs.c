/* Gauss-Seidel sweeps in the written order, in place on one grid. -DS=sweeps -DN=n. gcc -O3 -march=native */
#include <stdio.h>
#include <stdlib.h>
int main(void) {
    const int w = N + 2;                                   /* a border of zeros */
    double *u = calloc((size_t)w * w, sizeof(double));
    const double scale = 1.0 / ((double)N * (double)N);
    for (int s = 0; s < S; s++)
        for (int i = 1; i <= N; i++) {
            double *r = u + (size_t)i * w; const double *up = r - w, *dn = r + w;
            const double fi = (double)i;
            for (int j = 1; j <= N; j++)
                r[j] = 0.25 * (up[j] + r[j - 1] + dn[j] + r[j + 1] + scale * (fi * (double)j));
        }
    double total = 0.0;
    for (int i = 1; i <= N; i++) for (int j = 1; j <= N; j++) total += u[(size_t)i * w + j];
    printf("total = %.12f\n", total);
    return 0;
}

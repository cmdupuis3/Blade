/* Gauss-Seidel sweeps on the planes c = 2 s + i + j with exact bounds and a ring of two fronts:
   the loop nest a derived front order would emit. A front is stored over (s, i); every read is
   of front c - 1. -DS=sweeps -DN=n  gcc -O3 -march=native */
#include <stdio.h>
#include <stdlib.h>
int main(void) {
    const int w = N + 2;                                   /* zeros at i = -1 and i = N, and a row s = -1 */
    double *prev = calloc((size_t)(S + 1) * w, sizeof(double)), *cur = calloc((size_t)(S + 1) * w, sizeof(double));
    const double scale = 1.0 / ((double)N * (double)N);
    double total = 0.0;
    for (int c = 0; c <= 2 * (S - 1) + 2 * (N - 1) + 1; c++) {
        for (int s = 0; s < S; s++) {
            const int r = c - 2 * s;                       /* i + j on this front */
            if (r < 0) break;
            double *restrict o = cur + (size_t)(s + 1) * w + 1;
            if (r > 2 * (N - 1)) { if (r == 2 * N - 1) o[N - 1] = 0.0; continue; }
            const int lo = r - (N - 1) > 0 ? r - (N - 1) : 0, hi = r < N - 1 ? r : N - 1;
            const double *ps = prev + (size_t)(s + 1) * w + 1, *pm = prev + (size_t)s * w + 1;
            for (int i = lo; i <= hi; i++)
                o[i] = 0.25 * (ps[i - 1] + ps[i] + pm[i + 1] + pm[i] + scale * ((double)(i + 1) * (double)(r - i + 1)));
            o[lo - 1] = 0.0; o[hi + 1] = 0.0;              /* what the next front reads outside the grid */
            if (s == S - 1) for (int i = lo; i <= hi; i++) total += o[i];
        }
        double *t = prev; prev = cur; cur = t;
    }
    printf("total = %.12f\n", total);
    return 0;
}

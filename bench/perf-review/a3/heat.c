/* heat.blade with two rows and exact bounds. gcc -O3 -march=native */
#include <stdio.h>
#include <stdlib.h>
#define T 4001
#define N 20011
int main(void) {
    double *p = calloc(N + 2, sizeof(double)), *q = calloc(N + 2, sizeof(double));   /* zeros at -1 and N */
    p++; q++;
    for (int x = 0; x < N; x++) p[x] = (double)(x % 7);
    for (int t = 1; t < T; t++) {
        const double *restrict a = p; double *restrict b = q;
        for (int x = 0; x < N; x++) b[x] = 0.25 * a[x - 1] + 0.5 * a[x] + 0.25 * a[x + 1];
        double *s = p; p = q; q = s;
    }
    printf("u = %.12f\n", p[10005]);
    return 0;
}

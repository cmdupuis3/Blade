/* Edit distance on anti-diagonals with exact bounds: the loop nest a derived front order would
   emit. Front t holds the cells i + j = t; each is one branch-free row over i with the two
   edge cells peeled. -DN=.. -DM=..  gcc -O3 -march=native */
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <stddef.h>
static inline int32_t min32(int32_t x, int32_t y) { return x < y ? x : y; }
int main(void) {
    int32_t *a = malloc(sizeof(int32_t) * N), *b = malloc(sizeof(int32_t) * M), *brev = malloc(sizeof(int32_t) * M);
    int32_t *d0 = calloc(N, sizeof(int32_t)), *d1 = calloc(N, sizeof(int32_t)), *d2 = calloc(N, sizeof(int32_t));
    for (int64_t i = 0; i < N; i++) a[i] = (int32_t)((i * 7 + i / 3) % 4);
    for (int64_t j = 0; j < M; j++) b[j] = (int32_t)((j * 5 + j / 7) % 4);
    for (int64_t j = 0; j < M; j++) brev[j] = b[M - 1 - j];
    for (int32_t t = 0; t <= N + M - 2; t++) {
        const int32_t lo = t - (M - 1) > 0 ? t - (M - 1) : 0, hi = t < N - 1 ? t : N - 1;
        const ptrdiff_t off = (ptrdiff_t)(M - 1) - t;              /* brev[off + i] = b[t - i] */
        int32_t i = lo, top = hi;
        if (i == 0) {                                              /* row 0: j = t */
            const int32_t left = t > 0 ? d1[0] : 1;
            d0[0] = min32(min32(left, t + 1) + 1, t + (a[0] != b[t]));
            i = 1;
        }
        const int edge = (hi == t && hi >= 1);                     /* column 0: i = t */
        if (edge) top = hi - 1;
        {
            const int32_t *restrict p1 = d1, *restrict p2 = d2; int32_t *restrict o = d0;
            for (int32_t k = i; k <= top; k++)
                o[k] = min32(min32(p1[k], p1[k - 1]) + 1, p2[k - 1] + (a[k] != brev[off + k]));
        }
        if (edge) d0[hi] = min32(min32(hi + 1, d1[hi - 1]) + 1, hi + (a[hi] != b[0]));
        int32_t *s = d2; d2 = d1; d1 = d0; d0 = s;
    }
    printf("d = %d\n", d1[N - 1]);
    return 0;
}

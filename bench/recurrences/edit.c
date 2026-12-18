/* Edit distance in the written order, two rows. gcc -O3 -march=native -DN=.. -DM=.. */
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
int main(void) {
    int32_t *a = malloc(sizeof(int32_t) * N), *b = malloc(sizeof(int32_t) * M);
    int32_t *prev = malloc(sizeof(int32_t) * M), *cur = malloc(sizeof(int32_t) * M);
    for (int64_t i = 0; i < N; i++) a[i] = (int32_t)((i * 7 + i / 3) % 4);
    for (int64_t j = 0; j < M; j++) b[j] = (int32_t)((j * 5 + j / 7) % 4);
    for (int32_t i = 0; i < N; i++) {
        int32_t ai = a[i];
        for (int32_t j = 0; j < M; j++) {
            int32_t left = j > 0 ? cur[j - 1] : i + 1;
            int32_t up = i > 0 ? prev[j] : j + 1;
            int32_t diag = i > 0 ? (j > 0 ? prev[j - 1] : i) : j;
            int32_t x = (left < up ? left : up) + 1, y = diag + (ai != b[j]);
            cur[j] = x < y ? x : y;
        }
        int32_t *s = prev; prev = cur; cur = s;
    }
    printf("d = %d\n", prev[M - 1]);
    return 0;
}

#include <stdio.h>
#include <stdlib.h>
int main(void) {
    size_t n = 8u << 20; volatile char *none = malloc(n), *rd = malloc(n), *half = malloc(n), *full = malloc(n); long s = 0;
    for (size_t i = 0; i < n; i += 64) s += rd[i];
    for (size_t i = 0; i < n / 2; i += 64) half[i] = 1;
    for (size_t i = 0; i < n; i += 64) full[i] = 1;
    printf("%ld %d\n", s, none == rd); free((void *)full); return 0;
}

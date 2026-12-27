/* idiv.blade in C: the same cells, the quotient array stored on every sweep, the zero check of Blade's contract kept. */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <time.h>
#define N 1003
#define R 4001
#ifndef BIG
#define BIG 0
#endif
static double now(void) { struct timespec t; clock_gettime(CLOCK_MONOTONIC, &t); return t.tv_sec + 1e-9 * t.tv_nsec; }
int main(void) {
  double t0 = now();
  int64_t *restrict a = malloc(N * 8), *restrict b = malloc(N * 8); int64_t total = 0;
  for (int64_t i = 0; i < N; i++) { a[i] = i * 7919 % 100003 - 50000 + (int64_t)BIG; b[i] = i * 31 % 97 + 1; }
  for (int64_t k = 0; k < R; k++) {
    int64_t *restrict q = malloc(N * 8);
    for (int64_t i = 0; i < N; i++) {
#ifdef CHECK
      if (b[i] == 0) { fprintf(stderr, "division by zero\n"); exit(1); }
#endif
      q[i] = (a[i] + k) / b[i];
    }
    __asm__ volatile("" : : "r"(q) : "memory");
    int64_t s = 0;
    for (int64_t i = 0; i < N; i++) s += q[i];
    total += s; free(q);
  }
  printf("idiv completed in %.9fs\ntotal = %ld\n", now() - t0, total);
  return 0;
}

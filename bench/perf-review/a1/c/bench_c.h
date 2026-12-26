/* Shared by the expert C arms: the suite's generator (bench/kernels/README.md 3.2), the clock and the report. */
#ifndef BENCH_C_H
#define BENCH_C_H
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <math.h>
#include <time.h>
#define MASK 2147483647LL
static inline double lcg(int64_t k, int64_t seed, double lo, double hi) {
    int64_t h = ((k + seed) * 1103515245LL + 12345LL) & MASK;
    h = (h * ((h >> 12) + 1)) & MASK;
    h = (h * 1103515245LL + 12345LL) & MASK;
    h = ((h * h) >> 16) & MASK;
    h = (h * 1103515245LL + 12345LL) & MASK;
    return lo + (hi - lo) * ((double)h * (1.0 / 2147483648.0));
}
static inline double now(void) { struct timespec t; clock_gettime(CLOCK_MONOTONIC, &t); return t.tv_sec + 1e-9 * t.tv_nsec; }
static inline double *dalloc(size_t n) { double *p = aligned_alloc(64, (n * 8 + 63) / 64 * 64); if (!p) abort(); return p; }
static inline void report(const char *name, double t, double cs, double ics) {
    printf("%s completed in %.9fs\nchecksum = %.15g\ninput_checksum = %.15g\n", name, t, cs, ics);
}
#endif

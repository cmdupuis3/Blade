/* Shared by the expert C programs: the suite's input generator, the timer and the report. */
#pragma once
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <math.h>
#include <time.h>
#include <immintrin.h>
static double now(void) { struct timespec t; clock_gettime(CLOCK_MONOTONIC, &t); return t.tv_sec + 1e-9 * t.tv_nsec; }
static inline double lcg(int64_t k, int64_t seed, double lo, double hi) {
    const int64_t m = 2147483647;
    int64_t h1 = ((k + seed) * 1103515245 + 12345) & m;
    int64_t h2 = (h1 * (h1 / 4096 + 1)) & m;
    int64_t h3 = (h2 * 1103515245 + 12345) & m;
    int64_t h4 = (h3 * h3 / 65536) & m;
    int64_t h5 = (h4 * 1103515245 + 12345) & m;
    return lo + (hi - lo) * ((double)h5 / 2147483648.0);
}
static void* mem(size_t bytes) { return aligned_alloc(64, (bytes + 127) / 64 * 64); }
/* The array is observed here: no compiler may drop its stores. */
#define KEEP(p) __asm__ volatile("" : : "r"(p) : "memory")
static double sum(const double* x, size_t n) {
    double s = 0;
#pragma omp simd reduction(+:s)
    for (size_t i = 0; i < n; i++) s += x[i];
    return s;
}
static double sumsq(const double* x, size_t n) {
    double s = 0;
#pragma omp simd reduction(+:s)
    for (size_t i = 0; i < n; i++) s += x[i] * x[i];
    return s;
}
/* `completed` is the whole region, `kernel` leaves out the input generation. */
static void report(const char* name, double t0, double tk, double t1, double cs, double ics) {
    printf("%s completed in %.9fs\nkernel = %.9f\nchecksum = %.17g\ninput_checksum = %.17g\n", name, t1 - t0, tk, cs, ics);
}

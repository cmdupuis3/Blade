// shared by the C arms: the suite's input generator and its report lines
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <math.h>
#include <time.h>
static inline double lcg(int64_t k, int64_t seed) {
  const uint64_t m = 2147483647u;
  uint64_t h1 = ((uint64_t)(k + seed) * 1103515245u + 12345u) & m;
  uint64_t h2 = (h1 * ((h1 >> 12) + 1)) & m;
  uint64_t h3 = (h2 * 1103515245u + 12345u) & m;
  uint64_t h4 = ((h3 * h3) >> 16) & m;
  uint64_t h5 = (h4 * 1103515245u + 12345u) & m;
  return (double)(int64_t)h5 * (1.0 / 2147483648.0);
}
static inline double now(void) { struct timespec t; clock_gettime(CLOCK_MONOTONIC, &t); return t.tv_sec + 1e-9 * t.tv_nsec; }
static inline void report(const char* name, double t0, double cs, double ics) {
  printf("%s completed in %.9fs\nchecksum = %.15g\ninput_checksum = %.15g\n", name, now() - t0, cs, ics);
}
// The named outputs must be stored (bench/README.md section 1, point 5): without this clang drops every
// store to an array that is only freed.
static inline void keep(void* p) { __asm__ volatile("" : : "r"(p) : "memory"); }
#if defined(__GNUC__) && !defined(__clang__)
extern double vsin(double) __asm__("sin") __attribute__((const, nothrow, simd("notinbranch")));
extern double vcos(double) __asm__("cos") __attribute__((const, nothrow, simd("notinbranch")));
#else   // clang: -fveclib=libmvec
#define vsin sin
#define vcos cos
#endif

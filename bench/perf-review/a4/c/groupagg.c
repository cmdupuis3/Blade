/* groupagg, expert C: one pass, the three states of a group side by side (one cache line per group).
 * -DDYN: groupagg_dyn, keys behind an open-addressing map of the (key, group) pairs. */
#include "common.h"
enum { n = 1000003, G = 1009 };
typedef struct { double s, q; int64_t c, pad; } st;
#ifdef DYN
enum { BITS = G <= 2048 ? 12 : 18, CAP = 1 << BITS };   /* sized for G up front; the Fortran expert grows its table */
static int64_t hkey[CAP]; static int32_t hgrp[CAP];
#endif
int main(void) {
    double t0 = now();
    int64_t* key = mem(8UL * n); double* x = mem(8UL * n);
#ifdef DYN
    for (int64_t k = 0; k < n; k++) key[k] = 7919 * (int64_t)floor(lcg(k, 10000019, 0, 1) * G) + 13;
#else
    for (int64_t k = 0; k < n; k++) key[k] = (int64_t)floor(lcg(k, 10000019, 0, 1) * G);
#endif
    for (int64_t k = 0; k < n; k++) x[k] = lcg(k, 20000038, 0, 2);
    double t1 = now();
    st* a = mem(sizeof(st) * (G + 1));
    size_t ng = 0;
#ifdef DYN
    memset(hgrp, -1, sizeof hgrp);
    for (int64_t k = 0; k < n; k++) {
        size_t h = ((uint64_t)key[k] * 0x9E3779B97F4A7C15ull) >> (64 - BITS);
        while (hgrp[h] >= 0 && hkey[h] != key[k]) h = (h + 1) & (CAP - 1);
        if (hgrp[h] < 0) { hkey[h] = key[k]; hgrp[h] = ng; a[ng] = (st){0, 0, 0, 0}; ng++; }
        st* g = a + hgrp[h]; double v = x[k];
        g->s += v; g->q += v * v; g->c++;
    }
#else
    ng = G; memset(a, 0, sizeof(st) * G);
    for (int64_t k = 0; k < n; k++) { st* g = a + key[k]; double v = x[k]; g->s += v; g->q += v * v; g->c++; }
#endif
    double* s = mem(8 * ng), *q = mem(8 * ng); int64_t* c = mem(8 * ng);
    for (size_t g = 0; g < ng; g++) { s[g] = a[g].s; q[g] = a[g].q; c[g] = a[g].c; }
    int64_t cc = 0; for (size_t g = 0; g < ng; g++) cc += c[g] * c[g];
    double cs = sumsq(s, ng) + sum(q, ng) + (double)cc;
    KEEP(s); KEEP(q); KEEP(c);
    double t2 = now();
#ifdef DYN
    int64_t ks = 0; for (int64_t k = 0; k < n; k++) ks += key[k];
    double ics = sum(x, n) + (double)ks;
#else
    double ks = 0;
#pragma omp simd reduction(+:ks)
    for (int64_t k = 0; k < n; k++) ks += (double)key[k];
    double ics = sum(x, n) + ks;
#endif
    double t3 = now();
    report("groupagg", t0, t2 - t1, t3, cs, ics);
}

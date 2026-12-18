/* American put on a binomial tree. -DN=steps; -DTRI: each level computes only its own nodes
   (r >= t), the triangle; without it every level computes all N+1 positions, as a fixed-length
   row does. gcc -O3 -march=native */
#include <stdio.h>
#include <stdlib.h>
#include <math.h>
int main(void) {
    const int nodes = N + 1;
    const double spot = 100.0, strike = 100.0, rate = 0.05, sigma = 0.2;
    const double dt = 1.0 / (double)N, lu = sigma * sqrt(dt), up = exp(lu);
    const double pu = (exp(rate * dt) - 1.0 / up) / (up - 1.0 / up), pd = 1.0 - pu, disc = exp(0.0 - rate * dt);
    double *base = malloc(sizeof(double) * nodes), *prev = malloc(sizeof(double) * (nodes + 1)), *cur = malloc(sizeof(double) * (nodes + 1));
    prev[0] = cur[0] = 0.0; prev++; cur++;                 /* position -1 reads zero */
    for (int r = 0; r < nodes; r++) { base[r] = spot * exp(lu * ((double)N - 2.0 * (double)r)); double ex = strike - base[r]; prev[r] = ex > 0.0 ? ex : 0.0; }
    for (int t = 1; t <= N; t++) {
        const double grow = exp(lu * (double)t);
#ifdef TRI
        const int lo = t;
#else
        const int lo = 0;
#endif
        const double *restrict p = prev; double *restrict c = cur;
        for (int r = lo; r < nodes; r++) {
            double cont = disc * (pu * p[r - 1] + pd * p[r]);
            double ex = strike - base[r] * grow;
            c[r] = ex > cont ? ex : cont;
        }
        double *s = prev; prev = cur; cur = s;
    }
    printf("v = %.12f\n", prev[N]);
    return 0;
}

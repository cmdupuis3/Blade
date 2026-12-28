// Five consecutive threaded maps, as Blade writes them: one parallel region a map, or one region for all with a
// static loop each (same thread, same cells) and no barrier between them.   chain <cells>
#include <omp.h>
#include <chrono>
#include <cstdio>
#include <cstdlib>
#include <vector>
#include <algorithm>
#include <cstring>
using clk = std::chrono::steady_clock;
#define L(e) for (size_t i = 0; i < n; i++) { e; }
__attribute__((noinline)) static void regions(size_t n, const double* __restrict x, double* __restrict a, double* __restrict b, double* __restrict c, double* __restrict d, double* __restrict e) {
#pragma omp parallel for simd
    L(a[i] = x[i] * 1.5 + 0.25)
#pragma omp parallel for simd
    L(b[i] = a[i] / (1.0 + a[i] * a[i]))
#pragma omp parallel for simd
    L(c[i] = a[i] * b[i] - 1.0)
#pragma omp parallel for simd
    L(d[i] = b[i] - c[i] * 0.5)
#pragma omp parallel for simd
    L(e[i] = d[i] * c[i])
}
__attribute__((noinline)) static void one(size_t n, const double* __restrict x, double* __restrict a, double* __restrict b, double* __restrict c, double* __restrict d, double* __restrict e) {
#pragma omp parallel
    {
#pragma omp for simd schedule(static) nowait
    L(a[i] = x[i] * 1.5 + 0.25)
#pragma omp for simd schedule(static) nowait
    L(b[i] = a[i] / (1.0 + a[i] * a[i]))
#pragma omp for simd schedule(static) nowait
    L(c[i] = a[i] * b[i] - 1.0)
#pragma omp for simd schedule(static) nowait
    L(d[i] = b[i] - c[i] * 0.5)
#pragma omp for simd schedule(static) nowait
    L(e[i] = d[i] * c[i])
    }
}
int main(int argc, char** argv) {
    size_t n = argc > 1 ? strtoull(argv[1], 0, 10) : 500009; int R = n > 1000000 ? 41 : 201;
    std::vector<double> v[6]; for (auto& w : v) w.assign(n, 1.25);
    std::vector<double> t[2];
    for (int r = 0; r < R; r++) for (int k = 0; k < 2; k++) {
        auto s = clk::now(); (k ? one : regions)(n, v[0].data(), v[1].data(), v[2].data(), v[3].data(), v[4].data(), v[5].data());
        t[k].push_back(std::chrono::duration<double, std::micro>(clk::now() - s).count());
    }
    for (auto& w : t) std::sort(w.begin(), w.end());
    printf("%8zu cells, %d threads: a region a map %8.1f us (min %8.1f), one region %8.1f (min %8.1f), ratio of medians %.3f, of minima %.3f\n",
           n, omp_get_max_threads(), t[0][R/2], t[0][0], t[1][R/2], t[1][0], t[1][R/2] / t[0][R/2], t[1][0] / t[0][0]);
}

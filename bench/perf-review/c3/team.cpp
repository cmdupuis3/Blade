// What a libgomp team costs, and from which length a threaded map pays.
// team <gap_us>: for each length, the median time of a serial and of a threaded sweep
// b = a * 0.999 + 1.0, with <gap_us> of serial work between two sweeps (0 = back to back).
#include <omp.h>
#include <chrono>
#include <cstdio>
#include <cstdlib>
#include <vector>
#include <algorithm>
using clk = std::chrono::steady_clock;
static double us(clk::time_point a, clk::time_point b) { return std::chrono::duration<double, std::micro>(b - a).count(); }
__attribute__((noinline)) static void serial(const double* __restrict a, double* __restrict b, size_t n) {
#pragma omp simd
    for (size_t i = 0; i < n; i++) b[i] = a[i] * 0.999 + 1.0;
}
__attribute__((noinline)) static void team(const double* __restrict a, double* __restrict b, size_t n) {
#pragma omp parallel for simd
    for (size_t i = 0; i < n; i++) b[i] = a[i] * 0.999 + 1.0;
}
static void gap(double g) { if (g <= 0) return; auto t = clk::now(); while (us(t, clk::now()) < g) {} }
int main(int argc, char** argv) {
    const double g = argc > 1 ? atof(argv[1]) : 0;
    std::vector<double> a(2000003, 1.5), b(2000003, 0.0);
    printf("threads %d gap %.0f us\n", omp_get_max_threads(), g);
    { std::vector<double> v; for (int k = 0; k < 2001; k++) { gap(g); auto t = clk::now();
#pragma omp parallel
        { __asm__ volatile(""); }
        v.push_back(us(t, clk::now())); } std::sort(v.begin(), v.end()); printf("empty region: median %.2f us, p90 %.2f\n", v[1000], v[1800]); }
    for (size_t n : {5003, 10007, 20011, 50021, 100003, 200003, 500009, 1000003, 2000003}) {
        int R = n > 400000 ? 101 : 401; std::vector<double> s, p;
        for (int k = 0; k < R; k++) { gap(g); auto t = clk::now(); serial(a.data(), b.data(), n); s.push_back(us(t, clk::now())); }
        for (int k = 0; k < R; k++) { gap(g); auto t = clk::now(); team(a.data(), b.data(), n); p.push_back(us(t, clk::now())); }
        std::sort(s.begin(), s.end()); std::sort(p.begin(), p.end());
        printf("%8zu cells: serial %8.1f us  team %8.1f us  ratio %.2f\n", n, s[R/2], p[R/2], p[R/2] / s[R/2]);
    }
}

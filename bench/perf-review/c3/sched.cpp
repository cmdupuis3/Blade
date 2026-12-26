// Schedules for the two shapes Blade threads with one: a triangle of dot products (work falls with the row) and
// rows of random length. sched <rows>: median time of static, dynamic by single rows, dynamic by Blade's runs
// (rows / (64 T)), guided. At one thread the differences are the cost of handing out work.
#include <omp.h>
#include <chrono>
#include <cstdio>
#include <cstdlib>
#include <vector>
#include <algorithm>
using clk = std::chrono::steady_clock;
static size_t run_of(size_t rows) { size_t r = rows / (64 * (size_t)omp_get_max_threads()); return r > 1 ? r : 1; }
template <class F> static double med(int R, F f) { std::vector<double> t; for (int r = 0; r < R; r++) { auto s = clk::now(); f(); t.push_back(std::chrono::duration<double, std::micro>(clk::now() - s).count()); } std::sort(t.begin(), t.end()); return t[R / 2]; }
int main(int argc, char** argv) {
    const size_t m = argc > 1 ? strtoull(argv[1], 0, 10) : 1201; const int R = 31;
    std::vector<double> x(m, 1.5), out(m * (m + 1) / 2), len(m + 1), cells, res(m); std::vector<size_t> off(m + 1, 0);
    unsigned long long s = 12345; for (size_t i = 0; i < m; i++) { s = s * 6364136223846793005ULL + 1442695040888963407ULL; off[i + 1] = off[i] + (s >> 33) % (2 * m > 400 ? 400 : 2 * m) + 1; }
    cells.assign(off[m], 0.5);
    auto tri = [&](size_t i) { double* __restrict o = &out[i * (2 * m - i + 1) / 2]; const double xi = x[i];
#pragma GCC ivdep
        for (size_t j = i; j < m; j++) o[j - i] = xi * x[j] + xi; };
    auto row = [&](size_t i) { double a = 0;
#pragma omp simd reduction(+:a)
        for (size_t k = off[i]; k < off[i + 1]; k++) a += cells[k];
        res[i] = a; };
#define T(body, clause) med(R, [&] { _Pragma(clause) for (size_t i = 0; i < m; i++) body(i); })
    const size_t c = run_of(m);
    double a[2][4] = {
      { T(tri, "omp parallel for schedule(static)"), T(tri, "omp parallel for schedule(dynamic)"), T(tri, "omp parallel for schedule(dynamic, c)"), T(tri, "omp parallel for schedule(guided)") },
      { T(row, "omp parallel for schedule(static)"), T(row, "omp parallel for schedule(dynamic)"), T(row, "omp parallel for schedule(dynamic, c)"), T(row, "omp parallel for schedule(guided)") } };
    for (int k = 0; k < 2; k++) printf("%-9s %7zu rows, %d threads, run %5zu: static %9.1f us  dynamic,1 %9.1f (%.2f)  dynamic,run %9.1f (%.2f)  guided %9.1f (%.2f)\n", k ? "random" : "triangle", m, omp_get_max_threads(), c, a[k][0], a[k][1], a[k][1] / a[k][0], a[k][2], a[k][2] / a[k][0], a[k][3], a[k][3] / a[k][0]);
}

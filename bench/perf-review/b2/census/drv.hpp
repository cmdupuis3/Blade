// The census driver: times each kernel on the same inputs. See run.py.
#include <cstdio>
#include <cstdint>
#include <cstdlib>
#include <cmath>
#include <chrono>
#include <vector>
#include <algorithm>
#include <regex>
#include <tuple>
#include <complex>
#include <string>
/*EXTRA*/
static double gen(int64_t k, int64_t seed) {
    int64_t m = 2147483648LL, h1 = ((k + seed) * 1103515245 + 12345) % m, h2 = (h1 * (h1 / 4096 + 1)) % m, h3 = (h2 * 1103515245 + 12345) % m,
            h4 = (h3 * h3 / 65536) % m, h5 = (h4 * 1103515245 + 12345) % m;
    return (double)h5 / 2147483648.0;
}
static double seen(const double* p, size_t n) { // a cheap digest: the ends and the middle; +100 marks int64 cells
    if (n == R + 100) { const int64_t* q = (const int64_t*)p; return (double)(q[0] + q[R / 2] + q[R - 1]); }
    asm volatile("" : : "r"(p) : "memory");
    if (n <= 4) { double s = 0; for (size_t i = 0; i < n; i++) s += p[i]; return s; }
    return p[0] + p[n / 2] + p[n - 1];
}
#ifdef LANE_BLADE
static double eat(double v) { return v; } static double eat(float v) { return v; } static double eat(int64_t v) { return (double)v; }
static double eat(int32_t v) { return v; } static double eat(bool v) { return v; }
static double eat(std::complex<double> v) { return v.real() + v.imag(); }
template <typename... T> static double eat(const std::tuple<T...>& t) { return std::apply([](auto... v) { return (0.0 + ... + (double)v); }, t); }
template <typename T> static double eat(Array<T, 1> a) {
    size_t n = a.extents[0]; asm volatile("" : : "r"(a.data) : "memory");
    double v = (double)a.data[0] + (double)a.data[n / 2] + (double)a.data[n - 1];
    deallocate<typename promote<T, 1>::type, nullptr>(a.data, a.extents); return v;
}
#endif
#ifdef LANE_LLVM
extern "C" void blade_free(void*);
static double eatp(double* p, size_t n) { double v = seen(p, n); blade_free(p); return v; }
#endif
static std::string only;
template <typename F> static void T(const char* name, F f) {
    if (!only.empty() && !std::regex_search(name, std::regex(only))) return;
    using clk = std::chrono::steady_clock; volatile double sink = 0;
    auto batch = [&](long n) { auto t0 = clk::now(); for (long i = 0; i < n; i++) { asm volatile("" : : : "memory"); sink = f(); } return std::chrono::duration<double, std::nano>(clk::now() - t0).count(); };
    batch(1); long n = 1; double t; while ((t = batch(n)) < 1e6) n = t < 1e4 ? n * 10 : (long)(n * 1.2e6 / t) + 1;
    std::vector<double> v; for (int i = 0; i < 9; i++) v.push_back(batch(n) / n);
    std::sort(v.begin(), v.end()); printf("%s %.1f %.17g\n", name, v[4], (double)sink); fflush(stdout);
}
template <typename T_> static T_* mk(size_t n) { void* p = aligned_alloc(64, (n * sizeof(T_) + 127) / 64 * 64); asm volatile("" : "+r"(p)); return (T_*)p; }
int main(int argc, char** argv) {
    if (argc > 1) only = argv[1];
    double *x = mk<double>(N), *y = mk<double>(N), *xz = mk<double>(2 * (size_t)N), *ma = mk<double>((size_t)R * C), *mb = mk<double>((size_t)R * C), *vr = mk<double>(R), *vc = mk<double>(C);
    float* xf = mk<float>(N); int32_t* xi = mk<int32_t>(N); int64_t* xl = mk<int64_t>(N); double* out = mk<double>((size_t)N + R + C);
    for (size_t i = 0; i < N; i++) { x[i] = gen(i, 10000019); y[i] = gen(i, 20000038); xf[i] = (float)x[i]; xi[i] = (int32_t)(x[i] * 1000003); xl[i] = (int64_t)(y[i] * 1000003); xz[2 * i] = x[i]; xz[2 * i + 1] = y[i]; }
    for (size_t i = 0; i < (size_t)R * C; i++) { ma[i] = gen(i, 30000057); mb[i] = gen(i, 40000076); }
    for (size_t i = 0; i < R; i++) vr[i] = gen(i, 50000095);
    for (size_t i = 0; i < C; i++) vc[i] = gen(i, 60000114);
#ifdef LANE_BLADE
    static const size_t eN[1] = { N }, eR[1] = { R }, eC[1] = { C }, eM[2] = { R, C };
    double **ra = mk<double*>(R), **rb = mk<double*>(R); for (size_t i = 0; i < R; i++) { ra[i] = ma + i * C; rb[i] = mb + i * C; }
    Array<double, 1> A_x{ x, eN }, A_y{ y, eN }, A_vr{ vr, eR }, A_vc{ vc, eC }; Array<double, 2> A_ma{ ra, eM }, A_mb{ rb, eM };
    Array<float, 1> A_xf{ xf, eN }; Array<int32_t, 1> A_xi{ xi, eN }; Array<int64_t, 1> A_xl{ xl, eN }; Array<std::complex<double>, 1> A_xz{ (std::complex<double>*)xz, eN };
#endif
    (void)out;
    /*KERNELS*/
}

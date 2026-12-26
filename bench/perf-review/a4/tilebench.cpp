// tilebench.cpp -- Blade's tile drivers against OpenBLAS, one thread, kernels alone.
// Built once per header tree (-I <tree>/src/cpp); prints ns per MAC, median of the repetitions.
//   tilebench gemm m k n | syrk p k | anti p n | sym3 p n     [-l: OpenBLAS instead of the tile]
#include "blade_packed_gemm.hpp"
#include <cblas.h>
#include <chrono>
#include <cstdio>
#include <cstdlib>
#include <string>
#include <vector>
using namespace std;
typedef double D;
static double now() { return chrono::duration<double>(chrono::steady_clock::now().time_since_epoch()).count(); }
struct Mat { D* p; vector<D*> r; size_t n;
    Mat(size_t m, size_t n_, int seed) : r(m), n(n_) {
        p = (D*)aligned_alloc(64, (m * n * 8 + 127) / 64 * 64);
        for (size_t i = 0; i < m; i++) { r[i] = p + i * n; for (size_t j = 0; j < n; j++) r[i][j] = seed ? ((i * 7919 + j * 104729 + seed) % 10007) / 10007.0 : 0; }
    } };
template <class F> static double timeit(F f) {
    f(); double t0 = now(); f(); double one = now() - t0;
    int inner = one < 2e-4 ? int(2e-4 / one) + 1 : 1, reps = max(7, min(41, int(0.25 / (one * inner))));
    vector<double> t;
    for (int r = 0; r < reps; r++) { double a = now(); for (int i = 0; i < inner; i++) f(); t.push_back((now() - a) / inner); }
    sort(t.begin(), t.end()); return t[t.size() / 2];
}
int main(int c, char** v) {
    bool lib = c > 1 && string(v[c - 1]) == "-l"; if (lib) c--;
    string w = v[1]; auto A = [&](int i) { return (size_t)atol(v[i]); };
    double t = 0, macs = 0, chk = 0;
    if (w == "gemm") {
        size_t m = A(2), k = A(3), n = A(4); Mat a(m, k, 1), b(k, n, 2), o(m, n, 0); macs = double(m) * k * n;
        t = timeit([&] { if (lib) cblas_dgemm(CblasRowMajor, CblasNoTrans, CblasNoTrans, m, n, k, 1, a.p, k, b.p, n, 0, o.p, n);
                         else blade_pgemm::dgemm_nn(m, k, n, a.r.data(), b.r.data(), o.r.data(), false); });
        for (size_t i = 0; i < m * n; i++) chk += o.p[i] * (i % 13);
    } else if (w == "syrk") {
        size_t p = A(2), k = A(3), g = c > 4 ? A(4) : 4; Mat a(p, k, 1), o(p, p, 0); vector<D*> tri(p); macs = double(p) * (p + 1) / 2 * k;
        size_t off = 0; for (size_t i = 0; i < p; i++) { tri[i] = o.p + off; off += p - i; }
        t = timeit([&] { if (lib) cblas_dsyrk(CblasRowMajor, CblasUpper, CblasNoTrans, p, k, 1, a.p, k, 0, o.p, p);
                         else blade_pgemm::dsyrk_tri(p, k, a.r.data(), tri.data(), 0, false, 336, 0, 0, g, 1); });
        for (size_t i = 0; i < p; i++) for (size_t j = i; j < p; j++) chk += (lib ? o.p[i * p + j] : tri[i][j - i]) * ((i + j) % 13);
    } else if (w == "anti") {
        size_t p = A(2), n = A(3), g = c > 4 ? A(4) : 1; Mat x(p, n, 1), y(p, n, 2), o(p, p, 0), l(p, p, 0); macs = double(p) * (p - 1) * n;
        vector<D*> z2(2 * p); vector<D**> z(p); for (size_t i = 0; i < p; i++) { z2[2 * i] = x.r[i]; z2[2 * i + 1] = y.r[i]; z[i] = &z2[2 * i]; }
        t = timeit([&] {
            if (lib) { cblas_dgemm(CblasRowMajor, CblasNoTrans, CblasTrans, p, p, n, 1, x.p, n, y.p, n, 0, o.p, p);
                size_t B = 32; for (size_t ib = 0; ib < p; ib += B) for (size_t jb = ib; jb < p; jb += B) for (size_t i = ib; i < min(p, ib + B); i++) {
                    D* r = l.p + (i * (2 * p - i - 1)) / 2 - i - 1;
                    for (size_t j = max(jb, i + 1); j < min(p, jb + B); j++) r[j] = o.p[i * p + j] - o.p[j * p + i]; } }
            else blade_pgemm::dantisym_tri(p, n, z.data(), 0, 1, l.p, 0, 0, false, 0, 0, 0, g); });
        for (size_t i = 0; i < p * (p - 1) / 2; i++) chk += l.p[i] * (i % 13);
    } else if (w == "sym3") {
        size_t p = A(2), n = A(3); Mat a(p, n, 1); size_t cells = p * (p + 1) * (p + 2) / 6; Mat o(1, cells, 0); macs = double(cells) * n;
        t = timeit([&] { blade_pgemm::dsym3_tri(p, n, a.r.data(), o.p, 0, 0, false, 256, 1); });
        for (size_t i = 0; i < cells; i++) chk += o.p[i] * (i % 13);
    }
    printf("%s ns/MAC = %.5f  ms = %.4f  sum = %.17g\n", lib ? "openblas" : "tile", t / macs * 1e9, t * 1e3, chk);
}

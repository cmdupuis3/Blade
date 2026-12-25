// shipped_folds.cpp -- two header families Blade programs really run, included read-only:
// the K-lane fold trees (src/cpp/blade_fold_lanes.hpp) and the ordered orbit scatter
// (src/cpp/blade_orbit_scatter.hpp), against the plain loops they replace.
//
//   shipped_folds double|float N ...   [opts]  sum, sq, dot, dot3:  serial | simd | K4 | K8
//   shipped_folds scatter2 N ...       [opts]  packed SymIdx<2, N> pool:  walk | G and B grid (shipped: g4-b64)
//   shipped_folds scatter3 P ...       [opts]  packed SymIdx<3, P> pool
//   opts: rounds=5  ms=2  kinds=dot,sum
//
//   serial  the ascending chain          simd  `omp simd reduction(+)`, build with -fopenmp-simd
//   K4, K8  blade_fold::<kind><T, K>: K accumulators of 32 bytes, each product rounded before its add,
//           so the chain is FADD, never FMA. K8 is what Blade emits (CodeGenExprSupport.foldVecLanes).
//
// One line per arm:  ROW arm=.. sub=.. per=elem|cell ns=.. bits=.. note=..
// ns is the median over the rounds. Folds: per element. Scatter: per LOGICAL cell (N * N, P * P * P).
// bits: K4 / K8 against the scalar model of the same tree; the scatter against the walk (a
// contracting build may differ there: the header says so). Other arms are checked by value.
#include "blade_fold_lanes.hpp"
#include "blade_orbit_scatter.hpp"
#include "mk_port.h"
#include <algorithm>
#include <cmath>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <functional>
#include <string>
#include <vector>

#define NOINLINE __attribute__((noinline))
#define FENCE() __asm__ __volatile__("" ::: "memory")

static double g_sum = 0, g_ms = 2.0;
static int g_rounds = 5;
static std::string g_kinds;

static unsigned long long g_seed = 0x5EED;
static double rnd() {                       // splitmix64: 53 random bits in (-1, 1)
    unsigned long long z = (g_seed += 0x9E3779B97F4A7C15ULL);
    z = (z ^ (z >> 30)) * 0xBF58476D1CE4E5B9ULL;
    z = (z ^ (z >> 27)) * 0x94D049BB133111EBULL;
    return (double)((z ^ (z >> 31)) >> 11) * (2.0 / 9007199254740992.0) - 1.0;
}

struct Arm { std::string name; std::function<double()> f; std::string bits; };
static double once(const std::function<double()>& f, long reps) {
    double s = 0;
    FENCE();
    const double t0 = mk_now();
    for (long r = 0; r < reps; r++) { s += f(); FENCE(); }
    const double t = (mk_now() - t0) / (double)reps;
    g_sum += s;
    return t;
}
static void time_arms(std::vector<Arm>& arms, const std::string& sub, const char* per, double units) {
    std::vector<std::vector<double>> t(arms.size());
    std::vector<long> reps;
    for (auto& a : arms) {
        const double e = std::min(once(a.f, 1), once(a.f, 1));      // warm-up too
        reps.push_back(e > g_ms * 1e-3 ? 1 : std::min(1000000L, (long)(g_ms * 1e-3 / std::max(e, 1e-8)) + 1));
    }
    for (int r = 0; r < g_rounds; r++)
        for (size_t i = 0; i < arms.size(); i++) {
            const size_t a = (i + (size_t)r) % arms.size();
            t[a].push_back(once(arms[a].f, reps[a]));
        }
    for (size_t a = 0; a < arms.size(); a++) {
        std::sort(t[a].begin(), t[a].end());
        std::printf("ROW arm=%s sub=%s per=%s ns=%.6g bits=%s note=\n", arms[a].name.c_str(), sub.c_str(), per,
                    t[a][t[a].size() / 2] * 1e9 / units, arms[a].bits.c_str());
    }
}

// ---- folds -----------------------------------------------------------------------------
#define FOLD_PAIR(name, args, term)                                             \
    template <class T> NOINLINE static T serial_##name args {                   \
        T s = 0;                                                                \
        for (size_t i = 0; i < n; i++) s += term;                               \
        return s;                                                               \
    }                                                                           \
    template <class T> NOINLINE static T simd_##name args {                     \
        T s = 0;                                                                \
        _Pragma("omp simd reduction(+:s)")                                      \
        for (size_t i = 0; i < n; i++) s += term;                               \
        return s;                                                               \
    }
FOLD_PAIR(sum, (const T* a, const T*, const T*, size_t n), a[i])
FOLD_PAIR(sq, (const T* a, const T*, const T*, size_t n), a[i] * a[i])
FOLD_PAIR(dot, (const T* a, const T* b, const T*, size_t n), a[i] * b[i])
FOLD_PAIR(dot3, (const T* a, const T* b, const T* c, size_t n), a[i] * b[i] * c[i])

template <class T, class F, class M>
static void lane_arm(std::vector<Arm>& v, const char* name, F f, M model) {
    const T x = f(), y = model();
    const bool same = std::memcmp(&x, &y, sizeof(T)) == 0;
    if (!same) std::printf("MISMATCH %s: %a, the model says %a\n", name, (double)x, (double)y);
    v.push_back({name, [=] { return (double)f(); }, same ? "yes" : "NO"});
}
template <class T> static void do_folds(size_t n) {
    T* a = new T[n]; T* b = new T[n]; T* c = new T[n];      // as Blade's pools: no alignment asked for
    for (T* p : {a, b, c}) for (size_t i = 0; i < n; i++) p[i] = (T)rnd();
    namespace bf = blade_fold;
#define KIND(kind, call)                                                                              \
    if (g_kinds.empty() || ("," + g_kinds + ",").find("," #kind ",") != std::string::npos) {          \
        std::vector<Arm> v;                                                                           \
        v.push_back({"serial", [=] { return (double)serial_##kind<T>(a, b, c, n); }, "-"});            \
        v.push_back({"simd", [=] { return (double)simd_##kind<T>(a, b, c, n); }, "-"});                \
        lane_arm<T>(v, "K4", [=] { return bf::kind<T, 4> call; }, [=] { return bf::model::kind<T, 4> call; }); \
        lane_arm<T>(v, "K8", [=] { return bf::kind<T, 8> call; }, [=] { return bf::model::kind<T, 8> call; }); \
        const double tol = 4.0 * std::sqrt((double)n) * (double)n * (sizeof(T) == 8 ? 1.2e-16 : 6e-8); \
        for (auto& x : v) if (!(std::fabs(x.f() - v[3].f()) <= tol)) std::printf("MISMATCH %s: wrong value\n", x.name.c_str()); \
        time_arms(v, std::string(#kind) + "-n" + std::to_string(n), "elem", (double)n);                \
    }
    KIND(sum, (a, n)) KIND(sq, (a, n)) KIND(dot, (a, b, n)) KIND(dot3, (a, b, c, n))
    delete[] a; delete[] b; delete[] c;
}

// ---- scatter -----------------------------------------------------------------------------
using blade_scatter::tri_row;
struct Sq { double operator()(double x) const { return x * x; } };
struct Add { double operator()(double x, double y) const { return x + y; } };

/// The source's walk with the mirrored read split off, as the nest is emitted: column cells, then the row run.
NOINLINE static double walk2(const double* S, size_t n) {
    double out = 0;
    for (size_t i = 0; i < n; i++) {
        double r = 0;
        size_t o = i;                                         // cell (0, i); the next row is n - j - 1 further
        for (size_t j = 0; j < i; j++) { r += S[o] * S[o]; o += n - j - 1; }
        const double* row = S + tri_row(n, i);
        for (size_t j = i; j < n; j++) r += row[j - i] * row[j - i];
        out += r;
    }
    return out;
}
NOINLINE static double walk3(const double* S, size_t p, const size_t* slice) {
    double out = 0;
    for (size_t i = 0; i < p; i++) {
        double mid = 0;
        for (size_t j = 0; j < p; j++) {
            const size_t lo = std::min(i, j), hi = std::max(i, j);
            double leaf = 0;
            for (size_t k = 0; k < lo; k++) { const double x = S[slice[k] + tri_row(p - k, lo - k) + (hi - lo)]; leaf += x * x; }
            for (size_t k = lo; k < hi; k++) { const double x = S[slice[lo] + tri_row(p - lo, k - lo) + (hi - k)]; leaf += x * x; }
            const double* run = S + slice[lo] + tri_row(p - lo, hi - lo);
            for (size_t k = hi; k < p; k++) leaf += run[k - hi] * run[k - hi];
            mid += leaf;
        }
        out += mid;
    }
    return out;
}
template <int G, int B> NOINLINE static double sc2(const double* S, size_t n) {
    return blade_scatter::scatter2<G, B, G % 4 == 0>(S, n, 0.0, 0.0, Sq(), Add(), Add());
}
template <int G, int B> NOINLINE static double sc3(const double* S, size_t p) {
    return blade_scatter::scatter3<G, B, G % 4 == 0, G % 4 == 0>(S, p, 0.0, 0.0, 0.0, Sq(), Add(), Add(), Add());
}
static void do_scatter(int rank, size_t n) {
    std::vector<size_t> slice(n + 1, 0);
    for (size_t i = 0; i < n; i++) slice[i + 1] = slice[i] + (n - i) * (n - i + 1) / 2;
    const size_t cells = rank == 2 ? n * (n + 1) / 2 : slice[n];
    double* S = new double[cells];
    for (size_t i = 0; i < cells; i++) S[i] = rnd();
    const size_t* sl = slice.data();
    std::vector<Arm> v;
    if (rank == 2) v.push_back({"walk", [=] { return walk2(S, n); }, "-"});
    else v.push_back({"walk", [=] { return walk3(S, n, sl); }, "-"});
#define SC(G, B) v.push_back({"g" #G "-b" #B, [=] { return rank == 2 ? sc2<G, B>(S, n) : sc3<G, B>(S, n); }, ""});
    SC(1, 64) SC(4, 16) SC(4, 64) SC(4, 256) SC(8, 64)
    const double want = v[0].f();
    for (size_t a = 1; a < v.size(); a++) {
        const double x = v[a].f();
        v[a].bits = std::memcmp(&x, &want, 8) == 0 ? "yes" : "NO";
        if (!(std::fabs(x - want) <= 1e-10 * want)) std::printf("MISMATCH %s: wrong value\n", v[a].name.c_str());
    }
    time_arms(v, "n" + std::to_string(n), "cell", std::pow((double)n, rank));
    delete[] S;
}

int main(int argc, char** argv) {
    if (argc < 3) return 2;
    setvbuf(stdout, nullptr, _IOLBF, 0);
    const std::string mode = argv[1];
    for (int i = 2; i < argc; i++) {
        const std::string s = argv[i];
        if (s.rfind("rounds=", 0) == 0) g_rounds = std::atoi(s.c_str() + 7);
        else if (s.rfind("ms=", 0) == 0) g_ms = std::atof(s.c_str() + 3);
        else if (s.rfind("kinds=", 0) == 0) g_kinds = s.substr(6);
        else {
            const size_t n = std::strtoull(s.c_str(), nullptr, 10);
            if (mode == "double") do_folds<double>(n);
            else if (mode == "float") do_folds<float>(n);
            else if (mode == "scatter2") do_scatter(2, n);
            else if (mode == "scatter3") do_scatter(3, n);
            else return 2;
        }
    }
    std::printf("DONE checksum %.17g\n", g_sum);
    return 0;
}

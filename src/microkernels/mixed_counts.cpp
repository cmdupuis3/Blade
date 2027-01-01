// Count columns for a full squared norm on SymIdx<2,n> x AntisymIdx<2,m>.
// g++ -std=c++17 -O3 -march=native -fopenmp-simd -ffp-contract=fast mixed_counts.cpp -o mixed_counts
// Integer-valued doubles keep every intermediate exact for the shapes below.
// Timings are warm reductions only. This is an isolated experiment.
#include <algorithm>
#include <array>
#include <atomic>
#include <cstdint>
#include <cstdio>
#include <vector>
#include "mk_port.h"

struct Packed {
    int n, m, width;
    std::vector<double> value, wide;
    std::vector<uint8_t> narrow, outer;

    Packed(int a, int b) : n(a), m(b), width(m * (m - 1) / 2) {
        for (int i = 0; i < n; ++i)
            for (int j = i; j < n; ++j)
                outer.push_back(i == j ? 1 : 2);
        value.resize(outer.size() * width);
        wide.resize(value.size());
        narrow.resize(value.size());
        for (size_t r = 0; r < value.size(); ++r) {
            value[r] = int((r * 37 + r / 17) % 31) - 15;
            narrow[r] = uint8_t(2 * outer[r / width]);
            wide[r] = narrow[r];
        }
    }
};

// No multiplicities here. Visit both orientations and every collision.
static double logical(const Packed &p) {
    double sum = 0;
    for (int i = 0; i < p.n; ++i)
        for (int j = 0; j < p.n; ++j) {
            const int a = std::min(i, j), b = std::max(i, j);
            const int row = a * (2 * p.n - a + 1) / 2 + (b - a);
            for (int k = 0; k < p.m; ++k)
                for (int l = 0; l < p.m; ++l) {
                    if (k == l) continue; // f(0) = 0
                    const int c = std::min(k, l), d = std::max(k, l);
                    const int col = c * (2 * p.m - c - 1) / 2 + (d - c - 1);
                    const double x = (k < l ? 1 : -1) * p.value[row * p.width + col];
                    sum += x * x;
                }
        }
    return sum;
}

template<bool Wide>
static double column(const Packed &p) {
    const auto *w = [&]() {
        if constexpr (Wide) return p.wide.data();
        else return p.narrow.data();
    }();
    double sum = 0;
    const auto size = p.value.size();
    #pragma omp simd reduction(+:sum)
    for (size_t r = 0; r < size; ++r)
        sum += w[r] * (p.value[r] * p.value[r]);
    return sum;
}

static double factored(const Packed &p) {
    double sum = 0;
    for (size_t i = 0; i < p.outer.size(); ++i) {
        double row = 0;
        const auto *x = p.value.data() + i * p.width;
        #pragma omp simd reduction(+:row)
        for (int j = 0; j < p.width; ++j)
            row += x[j] * x[j];
        sum += p.outer[i] * row;
    }
    return 2 * sum;
}

// Within each symmetric row the diagonal is followed by one contiguous
// off-diagonal run. The strict block has constant total weight two.
static double runs(const Packed &p) {
    double diag = 0, other = 0;
    const auto *x = p.value.data();
    for (int i = 0; i < p.n; ++i) {
        #pragma omp simd reduction(+:diag)
        for (int j = 0; j < p.width; ++j)
            diag += x[j] * x[j];
        x += p.width;
        const int len = (p.n - 1 - i) * p.width;
        #pragma omp simd reduction(+:other)
        for (int j = 0; j < len; ++j)
            other += x[j] * x[j];
        x += len;
    }
    return 2 * diag + 4 * other;
}

static bool check(int n, int m) {
    Packed p(n,m);
    const double ref = logical(p);
    using Kernel = double (*)(const Packed &);
    constexpr Kernel methods[] = {column<true>, column<false>, factored, runs};
    constexpr const char *names[] = {"f64", "u8", "outer", "runs"};
    constexpr int rounds = 9;
    std::array<double, rounds> samples[4];
    const int reps = int(std::max(size_t(2), 3000000 / p.value.size()));
    for (int run = 0; run < rounds; ++run)
        for (int k = 0; k < 4; ++k) {
            const int i = (run + k) % 4;
            double result = 0;
            const double start = mk_now();
            for (int t = 0; t < reps; ++t) {
                std::atomic_signal_fence(std::memory_order_seq_cst);
                result += methods[i](p);
            }
            samples[i][run] = (mk_now() - start) * 1e9 / (reps * p.value.size());
            if (result != ref * reps) {
                std::fprintf(stderr, "%s mismatch for %d x %d, %.0f vs %.0f\n",
                             names[i], n, m, result, ref * reps);
                return false;
            }
        }
    std::printf("n=%d m=%d cells=%zu exact=%.0f median ns/cell", n, m, p.value.size(), ref);
    for (int i = 0; i < 4; ++i) {
        std::sort(samples[i].begin(), samples[i].end());
        std::printf("  %s=%.3f", names[i], samples[i][rounds / 2]);
    }
    std::puts("");
    return true;
}

int main() {
    return check(32, 3) && check(32, 16) && check(64, 32) && check(96, 64) ? 0 : 1;
}

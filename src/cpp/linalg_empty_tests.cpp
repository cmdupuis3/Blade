// linalg_empty_tests.cpp
// ============================================================================
// Standalone runtime tests for the EMPTY extents of the BLAS / LAPACK adapters
// (`blade_linalg.hpp`, `blade_lapack.hpp`): a contraction over zero terms must
// return zeros, and an order-0 solve must succeed, without calling the library.
//
// THE DEFECT THESE PIN. `gram(A, A)` over an A with zero columns printed the
// contents of an uninitialized staging buffer and exited 0. The leading
// dimension is the trailing extent, so the call passed lda = 0; BLAS asks for
// at least 1, reports the argument and leaves the output unwritten. `?gemv`
// additionally returns without writing y whenever either dimension is 0.
//
// TWO BUILDS OF THIS ONE SOURCE, both made by tests/LinAlgTests.fs
// (runLinAlgEmptyTests, `blade test linalg`):
//   * the RECORDING build (default): every cblas_* / LAPACKE_* name below is a
//     stub that counts its call and writes nothing, the least a library may do
//     with an empty or illegal argument. Needs no BLAS, so it always runs. The
//     harness puts an empty cblas.h and lapacke.h first on the include path.
//   * -DBLADE_TEST_REAL_BLAS: the installed library, when there is one.
//
// OUTPUT CONTRACT: "  [PASS]: <name>" / "  [FAIL]: <name>" per check, then
// "LINALG EMPTY TESTS: <p>/<n> passed". Exit code 0 iff all pass.
// ============================================================================

#include <complex>
#include <cstddef>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <new>
#include <string>
#include <vector>

static int g_calls = 0;   // library calls made (recording build only)

#ifndef BLADE_TEST_REAL_BLAS
typedef int blasint;
typedef int lapack_int;
#define lapack_complex_float std::complex<float>
#define lapack_complex_double std::complex<double>
enum { CblasRowMajor = 101, LAPACK_COL_MAJOR = 102, CblasNoTrans = 111, CblasTrans = 112,
       CblasConjTrans = 113, CblasUpper = 121 };

#define BLAS_STUB(name) template <typename... Args> inline void name(Args...) { g_calls++; }
#define LAPACK_STUB(name) template <typename... Args> inline lapack_int name(Args...) { g_calls++; return -1; }
BLAS_STUB(cblas_sgemv) BLAS_STUB(cblas_dgemv) BLAS_STUB(cblas_cgemv) BLAS_STUB(cblas_zgemv)
BLAS_STUB(cblas_sgemm) BLAS_STUB(cblas_dgemm) BLAS_STUB(cblas_cgemm) BLAS_STUB(cblas_zgemm)
BLAS_STUB(cblas_ssyrk) BLAS_STUB(cblas_dsyrk) BLAS_STUB(cblas_cherk) BLAS_STUB(cblas_zherk)
BLAS_STUB(cblas_sspmv) BLAS_STUB(cblas_dspmv)
BLAS_STUB(cblas_cdotu_sub) BLAS_STUB(cblas_zdotu_sub)
inline float  cblas_sdot(blasint, const float*, blasint, const float*, blasint) { return 0.0f; }
inline double cblas_ddot(blasint, const double*, blasint, const double*, blasint) { return 0.0; }
LAPACK_STUB(LAPACKE_sspev) LAPACK_STUB(LAPACKE_dspev) LAPACK_STUB(LAPACKE_chpev) LAPACK_STUB(LAPACKE_zhpev)
LAPACK_STUB(LAPACKE_ssyev) LAPACK_STUB(LAPACKE_dsyev) LAPACK_STUB(LAPACKE_cheev) LAPACK_STUB(LAPACKE_zheev)
LAPACK_STUB(LAPACKE_sgesv) LAPACK_STUB(LAPACKE_dgesv)
LAPACK_STUB(LAPACKE_sgetrf) LAPACK_STUB(LAPACKE_dgetrf)
LAPACK_STUB(LAPACKE_sgetrs) LAPACK_STUB(LAPACKE_dgetrs)
#endif

// A fresh `new T[n]` is never zero by luck: the staging buffer the defect
// copied out came from here.
void* operator new[](std::size_t n) {
    void* p = std::malloc(n ? n : 1);
    if (!p) throw std::bad_alloc();
    std::memset(p, 0xA5, n);
    return p;
}
void operator delete[](void* p) noexcept { std::free(p); }
void operator delete[](void* p, std::size_t) noexcept { std::free(p); }

#include "blade_linalg.hpp"
#ifdef BLADE_HAS_LAPACK
#include "blade_lapack.hpp"
#endif

static int g_pass = 0, g_total = 0;
static void check(const std::string& name, bool ok) {
    g_total++;
    if (ok) { g_pass++; std::printf("  [PASS]: %s\n", name.c_str()); }
    else    {           std::printf("  [FAIL]: %s\n", name.c_str()); }
}

// ---------------------------------------------------------------------------
// The entry points by element type.
// ---------------------------------------------------------------------------
template <typename T> struct ops;
#define BLAS_OPS(T, p)                                                                                          \
    template <> struct ops<T> {                                                                                 \
        static const char* letter() { return #p; }                                                              \
        static void gemv(size_t m, size_t n, T** A, const T* x, T* y)                                           \
        { blade_linalg::blade_gemv_##p(m, n, A, m * n, x, y); }                                                 \
        static void gemv_t(size_t m, size_t n, T** A, const T* x, T* t)                                         \
        { blade_linalg::blade_gemv_t_##p(m, n, A, m * n, x, t); }                                               \
        static void gram_same(size_t m, size_t n, T** A, T** C, bool threaded)                                  \
        { blade_linalg::blade_gram_same_##p(m, n, A, m * n, C, threaded); }                                     \
        static void gram_distinct(size_t m, size_t n, size_t q, T** A, T** B, T** C)                            \
        { blade_linalg::blade_gram_distinct_##p(m, n, q, A, m * n, B, q * n, C, m * q); }                       \
        static void matmul(size_t m, size_t k, size_t n, T** A, T** B, T** C)                                   \
        { blade_linalg::blade_matmul_##p(m, k, n, A, m * k, B, k * n, C, m * n); }                              \
    };
BLAS_OPS(float, s)
BLAS_OPS(double, d)
BLAS_OPS(std::complex<float>, c)
BLAS_OPS(std::complex<double>, z)

// ---------------------------------------------------------------------------
// Pools, each with four guard cells after the last one an adapter may write.
// ---------------------------------------------------------------------------
static const size_t kGuard = 4;
template <typename T> static T guard() { return T(-777); }

template <typename T>
struct Vec {
    size_t cells;
    std::vector<T> pool;
    Vec(size_t n, T v) : cells(n), pool(n + kGuard, guard<T>()) { for (size_t i = 0; i < n; i++) pool[i] = v; }
    T* data() { return pool.data(); }
    bool holds(T v) const {
        for (size_t i = 0; i < cells; i++) if (pool[i] != v) return false;
        for (size_t i = cells; i < pool.size(); i++) if (pool[i] != guard<T>()) return false;
        return true;
    }
};

template <typename T>
struct Dense : Vec<T> {
    std::vector<T*> skeleton;
    Dense(size_t m, size_t n, T v) : Vec<T>(m * n, v), skeleton(m) {
        for (size_t i = 0; i < m; i++) skeleton[i] = this->pool.data() + i * n;
    }
    T** rows() { return skeleton.data(); }
};

/// Blade's packed upper triangle: row i holds m - i cells.
template <typename T>
struct Packed : Vec<T> {
    std::vector<T*> skeleton;
    Packed(size_t m, T v) : Vec<T>(m * (m + 1) / 2, v), skeleton(m) {
        size_t at = 0;
        for (size_t i = 0; i < m; i++) { skeleton[i] = this->pool.data() + at; at += m - i; }
    }
    T** rows() { return skeleton.data(); }
};

static std::string shape(const char* route, const char* letter, size_t a, size_t b) {
    return std::string(route) + "_" + letter + " " + std::to_string(a) + "x" + std::to_string(b);
}
static std::string shape(const char* route, const char* letter, size_t a, size_t b, size_t c) {
    return shape(route, letter, a, b) + "x" + std::to_string(c);
}

template <typename T>
static void empty_blas() {
    typedef ops<T> op;
    const char* p = op::letter();
    const T one = T(1), zero = T(0), stale = T(5);
    // 70 rows: past the repack's threading threshold (64).
    const size_t two[][2] = { {3, 0}, {0, 3}, {0, 0}, {70, 0} };
    for (const auto& d : two) {
        const size_t m = d[0], n = d[1];
        Dense<T> A(m, n, one);
        g_calls = 0;
        Packed<T> C(m, stale);
        op::gram_same(m, n, A.rows(), C.rows(), true);
        check(shape("gram_same", p, m, n) + " is zero, no library call", C.holds(zero) && g_calls == 0);
        g_calls = 0;
        Vec<T> x(n, one), y(m, stale);
        op::gemv(m, n, A.rows(), x.data(), y.data());
        check(shape("gemv", p, m, n) + " is zero, no library call", y.holds(zero) && g_calls == 0);
        g_calls = 0;
        Vec<T> u(m, one), t(n, stale);
        op::gemv_t(m, n, A.rows(), u.data(), t.data());
        check(shape("gemv_t", p, m, n) + " is zero, no library call", t.holds(zero) && g_calls == 0);
    }
    const size_t three[][3] = { {3, 0, 2}, {0, 2, 3}, {3, 2, 0}, {0, 0, 0} };
    for (const auto& d : three) {
        const size_t m = d[0], k = d[1], q = d[2];
        Dense<T> A(m, k, one), Bgram(q, k, one), Bmul(k, q, one);
        g_calls = 0;
        Dense<T> G(m, q, stale);
        op::gram_distinct(m, k, q, A.rows(), Bgram.rows(), G.rows());
        check(shape("gram_distinct", p, m, k, q) + " is zero, no library call", G.holds(zero) && g_calls == 0);
        g_calls = 0;
        Dense<T> M(m, q, stale);
        op::matmul(m, k, q, A.rows(), Bmul.rows(), M.rows());
        check(shape("matmul", p, m, k, q) + " is zero, no library call", M.holds(zero) && g_calls == 0);
    }
}

/// The guards must not swallow a real call: exactly one library call at
/// non-empty extents (recording build), the right value (real build).
template <typename T>
static bool ran(const Vec<T>& out, T value) {
#ifdef BLADE_TEST_REAL_BLAS
    return out.holds(value);
#else
    (void)out; (void)value;
    return g_calls == 1;
#endif
}

template <typename T>
static void nonempty_blas() {
    typedef ops<T> op;
    const char* p = op::letter();
    const T one = T(1), stale = T(5);
    Dense<T> A(3, 2, one), Bgram(4, 2, one), Bmul(2, 4, one);
    g_calls = 0;
    Packed<T> C(3, stale);
    op::gram_same(3, 2, A.rows(), C.rows(), false);
    check(shape("gram_same", p, 3, 2) + " reaches the library", ran<T>(C, T(2)));
    g_calls = 0;
    Vec<T> x(2, one), y(3, stale);
    op::gemv(3, 2, A.rows(), x.data(), y.data());
    check(shape("gemv", p, 3, 2) + " reaches the library", ran<T>(y, T(2)));
    g_calls = 0;
    Vec<T> u(3, one), t(2, stale);
    op::gemv_t(3, 2, A.rows(), u.data(), t.data());
    check(shape("gemv_t", p, 3, 2) + " reaches the library", ran<T>(t, T(3)));
    g_calls = 0;
    Dense<T> G(3, 4, stale);
    op::gram_distinct(3, 2, 4, A.rows(), Bgram.rows(), G.rows());
    check(shape("gram_distinct", p, 3, 2, 4) + " reaches the library", ran<T>(G, T(2)));
    g_calls = 0;
    Dense<T> M(3, 4, stale);
    op::matmul(3, 2, 4, A.rows(), Bmul.rows(), M.rows());
    check(shape("matmul", p, 3, 2, 4) + " reaches the library", ran<T>(M, T(2)));
}

#ifdef BLADE_HAS_LAPACK
template <typename T, typename R>
static void eigh_orders(const char* p,
                        int (*packed)(size_t, const T*, R*, T**),
                        int (*dense)(size_t, T**, R*, T**)) {
    Vec<T> none(0, T(0));
    Vec<R> lam(0, R(0));
    g_calls = 0;
    check(std::string("eigh_packed_") + p + " order 0 succeeds, no library call",
          packed(0, none.data(), lam.data(), nullptr) == 0 && lam.holds(R(0)) && g_calls == 0);
    g_calls = 0;
    check(std::string("eigh_dense_") + p + " order 0 succeeds, no library call",
          dense(0, nullptr, lam.data(), nullptr) == 0 && lam.holds(R(0)) && g_calls == 0);
    // Order 1, the 1 x 1 matrix [2]: one library call, eigenvalue 2.
    Dense<T> A(1, 1, T(2)), V(1, 1, T(5));
    Vec<R> l1(1, R(5));
    g_calls = 0;
    const int info = dense(1, A.rows(), l1.data(), V.rows());
#ifdef BLADE_TEST_REAL_BLAS
    const bool ok = info == 0 && std::abs(l1.pool[0] - R(2)) < R(1e-5);
#else
    const bool ok = info != 0 && g_calls == 1;
#endif
    check(std::string("eigh_dense_") + p + " order 1 reaches the library", ok);
}

template <typename T>
static void solve_orders(const char* p) {
    const std::string s = std::string("_") + p;
    Vec<T> b(0, T(1)), x(0, T(5));
    Vec<int64_t> piv(0, 0);
    g_calls = 0;
    check("solve" + s + " order 0 succeeds, no library call",
          blade_lapack::blade_solve_t<T>(0, nullptr, b.data(), x.data()) == 0 && x.holds(T(0)) && g_calls == 0);
    check("lu" + s + " order 0 succeeds, no library call",
          blade_lapack::blade_lu_t<T>(0, nullptr, nullptr, piv.data()) == 0 && piv.holds(0) && g_calls == 0);
    check("lu_solve" + s + " order 0 succeeds, no library call",
          blade_lapack::blade_lu_solve_t<T>(0, nullptr, piv.data(), b.data(), x.data(), 0) == 0 && x.holds(T(0)) && g_calls == 0);
    blade_lapack::blade_lu_cm_t<T> cm;
    check("lu_keep" + s + " order 0 succeeds, no library call",
          blade_lapack::blade_lu_keep_t<T>(0, nullptr, nullptr, piv.data(), cm) == 0 && piv.holds(0) && g_calls == 0);
    check("lu_solve_cm" + s + " order 0 succeeds, no library call",
          blade_lapack::blade_lu_solve_cm_t<T>(0, cm, nullptr, piv.data(), b.data(), x.data(), 1) == 0 && x.holds(T(0)) && g_calls == 0);
    // Order 1: 2 x = 4.
    Dense<T> A(1, 1, T(2));
    Vec<T> b1(1, T(4)), x1(1, T(5));
    g_calls = 0;
    const int info = blade_lapack::blade_solve_t<T>(1, A.rows(), b1.data(), x1.data());
#ifdef BLADE_TEST_REAL_BLAS
    const bool ok = info == 0 && x1.holds(T(2));
#else
    const bool ok = info != 0 && g_calls == 1;
#endif
    check("solve" + s + " order 1 reaches the library", ok);
    // Order 2, NOT symmetric, so a transposed copy shows: A = [[0, 2], [4, 1]], x = [1, 2], A x = [4, 6], A^T x = [8, 4].
    Dense<T> A2(2, 2, T(0)), F(2, 2, T(5)), K(2, 2, T(5));
    A2.rows()[0][1] = T(2); A2.rows()[1][0] = T(4); A2.rows()[1][1] = T(1);
    Vec<int64_t> pf(2, 5), pk(2, 5);
    const int kept = blade_lapack::blade_lu_keep_t<T>(2, A2.rows(), K.rows(), pk.data(), cm);
#ifdef BLADE_TEST_REAL_BLAS
    const int made = blade_lapack::blade_lu_t<T>(2, A2.rows(), F.rows(), pf.data());
    auto solves = [&](int trans, bool companion) {
        Vec<T> r(2, trans ? T(4) : T(6)), y(2, T(5));
        r.data()[0] = trans ? T(8) : T(4);
        const int rc = companion ? blade_lapack::blade_lu_solve_cm_t<T>(2, cm, K.rows(), pk.data(), r.data(), y.data(), trans)
                                 : blade_lapack::blade_lu_solve_t<T>(2, F.rows(), pf.data(), r.data(), y.data(), trans);
        return rc == 0 && y.data()[0] == T(1) && y.data()[1] == T(2);
    };
    check("lu_solve" + s + " order 2 solves A x = b and A^T x = b", made == 0 && solves(0, false) && solves(1, false));
    check("lu_solve_cm" + s + " order 2 solves A x = b and A^T x = b", kept == 0 && solves(0, true) && solves(1, true));
#else
    // The stub factors nothing, so the companion must still hold A, column-major.
    check("lu_keep" + s + " order 2 hands the library A in column-major order",
          kept != 0 && cm.a == std::vector<T>({ T(0), T(4), T(2), T(1) }) && K.pool == A2.pool);
#endif
}
#endif

int main() {
    empty_blas<float>();
    empty_blas<double>();
    empty_blas<std::complex<float>>();
    empty_blas<std::complex<double>>();
    nonempty_blas<float>();
    nonempty_blas<double>();
    nonempty_blas<std::complex<float>>();
    nonempty_blas<std::complex<double>>();
#ifdef BLADE_HAS_LAPACK
    eigh_orders<float, float>("s", &blade_lapack::blade_eigh_packed_s, &blade_lapack::blade_eigh_dense_s);
    eigh_orders<double, double>("d", &blade_lapack::blade_eigh_packed_d, &blade_lapack::blade_eigh_dense_d);
    eigh_orders<std::complex<float>, float>("c", &blade_lapack::blade_eigh_packed_c, &blade_lapack::blade_eigh_dense_c);
    eigh_orders<std::complex<double>, double>("z", &blade_lapack::blade_eigh_packed_z, &blade_lapack::blade_eigh_dense_z);
    solve_orders<float>("s");
    solve_orders<double>("d");
#endif
    std::printf("LINALG EMPTY TESTS: %d/%d passed\n", g_pass, g_total);
    return g_pass == g_total ? 0 : 1;
}

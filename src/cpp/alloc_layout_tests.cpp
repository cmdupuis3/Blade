// alloc_layout_tests.cpp
// ============================================================================
// Standalone runtime-layout tests for the contiguous-backing allocate<>.
//
// WHY THESE EXIST: the Blade test harness checks computed VALUES (read back
// through arr[i][j][k]). Those pass identically whether the backing store is
// one contiguous pool or many piecewise allocations -- so they cannot detect a
// layout regression. These tests check the layout invariants directly:
//
//   (1) CARDINALITY   -- count_leaves matches the closed form per index type
//   (2) CONTIGUITY     -- every leaf element lives in ONE pool, addresses
//                        strictly increasing in DFS order with no gaps/overlaps
//   (3) ROUND-TRIP     -- values written in iteration order read back correctly
//
// These are the properties the CUDA streaming design depends on (a leaf span
// must be a contiguous, cudaMemcpy-able slice). Run via `blade test alloc`,
// which compiles and executes this file against the runtime headers.
//
// OUTPUT CONTRACT: prints one line per check as "  [PASS]: <name>" or
// "  [FAIL]: <name>", then a final "ALLOC TESTS: <p>/<n> passed". Exit code 0
// iff all pass. The
// harness parses the final line and the exit code.
// ============================================================================

#include <cstdio>
#include <cstddef>
#include <cstdint>
#include <new>
#include <thread>
#include <vector>
// The retained-block cache's counters (run_pool_cache_tests reads them).
#define BLADE_POOL_CACHE_STATS 1
// The balance tests count new[] and delete[]; so they replace
// both. The placement of blocks (gap G1311) replaces them too, and has a build of its own, BLADE_POOL_TEST_PLACED.
#if !defined(BLADE_POOL_TEST_PLACED)
#  define BLADE_POOL_ALIGN_MIN 0
#  define BLADE_POOL_HUGE_MIN 0
#  define BLADE_POOL_MID_MIN 0
#endif
#include "nested_array_utilities.hpp"
#include "nested_array_types.hpp"
#include "linearized_storage.hpp"

using namespace nested_array_utilities;

// ---------------------------------------------------------------------------
// Array-allocation accounting (for the deallocate<> balance tests)
// ---------------------------------------------------------------------------
//
// Replacing the global array operators is legal here because this is a
// standalone binary. It gives the one property the teardown tests need and that
// values cannot show: that every heap block allocate<> made -- the pool AND the
// one block of its pointer rows, whose length depends on the per-level span
// formula -- is handed back exactly once.
//
// Counting is TU-WIDE: any new[]/delete[] anywhere in the program moves these,
// including test scaffolding. So the assertions never read the counter as an
// absolute; each snapshots the live count immediately before its allocate and
// compares after the paired deallocate. The total only ever grows, and is used
// to prove an allocation really happened (so a "no leak" verdict cannot be
// vacuously true).
//
// Tests read both counters through live_arrays() / total_arrays() below, NEVER
// through these variables directly -- see the note there.
//
// We delegate to the SINGLE-object operators (which we do not replace) rather
// than to malloc/free: that is precisely what the default operator new[] does,
// so the blocks stay in the heap the default would have used and no cross-
// library new[]/delete[] pairing can be mismatched. BOTH the sized and unsized
// operator delete[] must be replaced -- for trivially-destructible element types
// g++ emits the C++14 SIZED form, so replacing only the unsized one would drop
// decrements and every balance test would report a phantom leak.
//
// That deliberate array-to-object delegation is also why building this file
// with -Wall raises -Wmismatched-new-delete ("operator delete called on pointer
// returned from operator new[]") wherever the optimizer can inline a whole
// new[]/delete[] pair into one place -- currently the ragged teardowns, whose
// call graph is a straight line. It is a false positive about the scaffolding,
// not about the runtime under test. The harness compiles with plain
// `-std=c++17 -O2` (tests/AllocTests.fs), so the gate never sees it.
static size_t g_live_arrays = 0;
static size_t g_total_arrays = 0;

#if defined(BLADE_POOL_TEST_PLACED)
BLADE_POOL_NEW_OPERATORS
#else
void* operator new[](std::size_t sz) {
    void* p = ::operator new(sz);   // throws std::bad_alloc on failure
    g_live_arrays++;
    g_total_arrays++;
    return p;
}
void operator delete[](void* p) noexcept {
    if (p) g_live_arrays--;
    ::operator delete(p);
}
void operator delete[](void* p, std::size_t) noexcept {
    if (p) g_live_arrays--;
    ::operator delete(p);
}
#endif

// READ THE COUNTERS ONLY THROUGH THESE. A call through a volatile function
// pointer is opaque: the optimizer cannot inline it, cannot prove what it
// touches, and therefore cannot move allocation traffic across it.
//
// That matters because GCC treats `operator new[]` / `operator delete[]` as
// malloc-like -- free to sink, hoist, coalesce, or omit the call entirely
// (C++14 grants the omission explicitly, as a carve-out from the as-if rule).
// Sound for the DEFAULT operators; not for these replaced ones, whose counter
// updates are the whole point. Reading `g_live_arrays` directly, the increments
// for three `new size_t[...]` in a row were observed AFTER a later statement
// that should have followed them: at -O2 the block-boundary balance still came
// out right (which is why the dense tests above never needed this) but every
// "+N still live" assertion read short. The ragged/compound tests below must
// assert exactly that -- "the teardown freed the owned blocks and left the
// borrowed ones alive" is not expressible as a net balance -- so they pin the
// allocation traffic with these instead. Verified 56/56 at -O0/-O1/-O2/-O3;
// without them, -O1 and -O2 fail.
static size_t live_arrays_impl()  { return g_live_arrays; }
static size_t total_arrays_impl() { return g_total_arrays; }
static size_t (* volatile live_arrays_fp)()  = &live_arrays_impl;
static size_t (* volatile total_arrays_fp)() = &total_arrays_impl;
static size_t live_arrays()  { return live_arrays_fp(); }
static size_t total_arrays() { return total_arrays_fp(); }

static int g_pass = 0;
static int g_total = 0;

static void check(const char* name, bool ok) {
    g_total++;
    if (ok) { g_pass++; printf("  [PASS]: %s\n", name); }
    else    {           printf("  [FAIL]: %s\n", name); }
}

// ---------------------------------------------------------------------------
// compound_index_t destruction accounting (for the deallocate_compound tests)
// ---------------------------------------------------------------------------
//
// The array counters above cannot see the index: `new compound_index_t<R>(...)`
// is a SINGLE-object new, and its internal tables
// go through std::allocator, i.e. plain `::operator new` too. So the property
// "deallocate_compound really ran `delete idx`, and it dispatched to the derived
// destructor" needs its own witness.
//
// This subclass is that witness, and it is also the exact scenario the runtime
// relies on: the Compound wrapper holds a `compound_index_t<RANK>*`, teardown
// deletes through THAT static type, and the derived destructor must still run --
// which it does only because abstract_idx_t declares its destructor virtual. If
// that `virtual` were ever dropped, g_live_cidx would not return to its
// snapshot here (and the real index's tables would leak silently). Reclamation
// of the tables themselves is the ordinary member-destructor chain and is not
// separately observable without replacing global operator new, which is not
// worth the cross-library new/delete pairing hazard on this platform.
static size_t g_live_cidx = 0;

template<size_t R>
struct counted_cidx : compound_index_t<R> {
    counted_cidx(std::string n, std::array<size_t, R> e, std::vector<bool> m)
        : compound_index_t<R>(std::move(n), e, std::move(m)) { g_live_cidx++; }
    ~counted_cidx() override { g_live_cidx--; }
};

// Same witness for sparse_index_t: the Sparse wrapper deletes through a
// `sparse_index_t<RANK>*`, and the derived destructor must run for the same
// virtual-destructor reason documented on counted_cidx. Shares g_live_cidx --
// the tests only ever snapshot/compare, never read an absolute, and one
// counter keeps the balance checks uniform across both index families.
template<size_t R>
struct counted_sidx : sparse_index_t<R> {
    counted_sidx(std::string n, std::vector<std::array<size_t, R>> keys)
        : sparse_index_t<R>(std::move(n), std::move(keys)) { g_live_cidx++; }
    ~counted_sidx() override { g_live_cidx--; }
};

// Closed-form binomial C(a, b) for cardinality expectations.
static size_t binom(size_t a, size_t b) {
    if (b > a) return 0;
    size_t r = 1;
    for (size_t i = 0; i < b; i++) { r = r * (a - i) / (i + 1); }
    return r;
}

// ---------------------------------------------------------------------------
// Contiguity walker: collect leaf-row (base,len) pairs in DFS iteration order
// and assert they tile a single pool with no gaps or overlaps. We compute the
// expected leaf rows directly from the index-type rule, then read the actual
// base addresses from the built array and check adjacency.
// ---------------------------------------------------------------------------

// Rectangular: rows are arr[i][j] for all i,j; each length extents[2].
static bool check_contiguous_rect3(double*** a, const size_t ext[3]) {
    double* prev = nullptr; size_t prevLen = 0; bool ok = true;
    for (size_t i = 0; i < ext[0]; i++)
        for (size_t j = 0; j < ext[1]; j++) {
            double* base = &a[i][j][0];
            size_t len = ext[2];
            if (prev && base != prev + prevLen) ok = false;
            prev = base; prevLen = len;
        }
    return ok;
}

// Symmetric {1,1,1}: rows arr[i][j], i in [0,n), j in [0,n-i), len = n-i-j.
static bool check_contiguous_sym3(double*** a, size_t n) {
    double* prev = nullptr; size_t prevLen = 0; bool ok = true;
    for (size_t i = 0; i < n; i++)
        for (size_t j = 0; j < n - i; j++) {
            double* base = &a[i][j][0];
            size_t len = n - i - j;
            if (prev && base != prev + prevLen) ok = false;
            prev = base; prevLen = len;
        }
    return ok;
}

// Mixed {1,1,2}: rows arr[i][j], i in [0,n), j in [0,n-i), len = n (free dim).
static bool check_contiguous_mixed3(double*** a, size_t n) {
    double* prev = nullptr; size_t prevLen = 0; bool ok = true;
    for (size_t i = 0; i < n; i++)
        for (size_t j = 0; j < n - i; j++) {
            double* base = &a[i][j][0];
            size_t len = n;
            if (prev && base != prev + prevLen) ok = false;
            prev = base; prevLen = len;
        }
    return ok;
}

// ---------------------------------------------------------------------------
// blade_pool: the retained-block cache behind allocate<> / deallocate<>
// (nested_array_utilities.hpp; bench/notes/microkernel-sketches-review.md M1).
//
// Values cannot see the cache (a hit hands back a live block, nothing else
// changes), so these read its counters (BLADE_POOL_CACHE_STATS, defined at the
// top of this file) and the array operators' live count. Every check that
// wants a clean slate calls blade_pool::flush() first, which also keeps the
// balance tests above untouched by blocks an earlier test left retained.
// ---------------------------------------------------------------------------
// ---------------------------------------------------------------------------
// canon_fold's rank-2/3 compare-exchange network and the flat canonical offsets
// (bench/notes/microkernel-sketches-review.md M2). Exhaustive over EVERY
// coordinate tuple at extents n = 0..9: the network's sorted tuple, parity and
// strict-zero flag equal the generic inversion-count + std::sort fold
// (reproduced verbatim below as the reference), and the flat offset of every
// canonical cell is exactly that cell's address in allocate<>'s pool, as the
// nested walk t[c0][c1][c2] reaches it.
// ---------------------------------------------------------------------------
template<size_t R>
static int ref_fold(std::array<size_t, R>& idx, bool strict, bool& zero) {
    zero = false;
    if (strict) {
        for (size_t a = 0; a < R; a++)
            for (size_t b = a + 1; b < R; b++)
                if (idx[a] == idx[b]) { zero = true; return 0; }
    }
    int inv = 0;
    for (size_t a = 0; a < R; a++)
        for (size_t b = a + 1; b < R; b++)
            if (idx[a] > idx[b]) inv++;
    std::sort(idx.begin(), idx.end());
    return inv & 1;
}

static void run_canon_offset_tests() {
    static constexpr const size_t m2[2] = {1, 1};
    static constexpr const size_t m3[3] = {1, 1, 1};
    using T2 = promote<double, 2>::type;
    using T3 = promote<double, 3>::type;
    bool foldOk = true, off2 = true, off3 = true;
    long long cells = 0;
    for (size_t n = 0; n <= 9; n++) {
        for (int strict = 0; strict <= 1; strict++) {
            for (size_t i = 0; i < n; i++)
                for (size_t j = 0; j < n; j++) {
                    std::array<size_t, 2> g = { i, j }, r = { i, j };
                    bool zg, zr;
                    int pg = canon_fold<2>(g, strict != 0, zg), pr = ref_fold<2>(r, strict != 0, zr);
                    if (zg != zr || (!zr && (pg != pr || g != r))) foldOk = false;
                    for (size_t k = 0; k < n; k++) {
                        std::array<size_t, 3> g3 = { i, j, k }, r3 = { i, j, k };
                        bool z3, zr3;
                        int p3 = canon_fold<3>(g3, strict != 0, z3), q3 = ref_fold<3>(r3, strict != 0, zr3);
                        if (z3 != zr3 || (!zr3 && (p3 != q3 || g3 != r3))) foldOk = false;
                    }
                }
        }
        const size_t ext2[2] = { n, n }, ext3[3] = { n, n, n };
        // inclusive rank 2
        if (n > 0) {
            T2 a = allocate<T2, m2>(ext2);
            double* base = pool_base(a);
            for (size_t i = 0; i < n; i++)
                for (size_t j = i; j < n; j++, cells++)
                    if (&a[i][j - i] != base + canon_off2<false>(i, j, n)) off2 = false;
            deallocate<T2, m2>(a, ext2);
        }
        // strict rank 2 (n >= 2 has cells)
        if (n >= 2) {
            T2 a = allocate<T2, m2, false>(ext2);
            double* base = pool_base(a);
            for (size_t i = 0; i < n; i++)
                for (size_t j = i + 1; j < n; j++, cells++)
                    if (&a[i][j - i - 1] != base + canon_off2<true>(i, j, n)) off2 = false;
            deallocate<T2, m2, false>(a, ext2);
        }
        // inclusive rank 3
        if (n > 0) {
            T3 a = allocate<T3, m3>(ext3);
            double* base = pool_base(a);
            for (size_t i = 0; i < n; i++)
                for (size_t j = i; j < n; j++)
                    for (size_t k = j; k < n; k++, cells++)
                        if (&a[i][j - i][k - j] != base + canon_off3<false>(i, j, k, n)) off3 = false;
            deallocate<T3, m3>(a, ext3);
        }
        // strict rank 3 (n >= 3 has cells)
        if (n >= 3) {
            T3 a = allocate<T3, m3, false>(ext3);
            double* base = pool_base(a);
            for (size_t i = 0; i < n; i++)
                for (size_t j = i + 1; j < n; j++)
                    for (size_t k = j + 1; k < n; k++, cells++)
                        if (&a[i][j - i - 1][k - j - 1] != base + canon_off3<true>(i, j, k, n)) off3 = false;
            deallocate<T3, m3, false>(a, ext3);
        }
    }
    printf("  [info]: canonical offsets checked over %lld cells\n", cells);
    check("canon_fold_network_matches_generic_r2_r3", foldOk);
    check("canon_flat_offsets_rank2", off2);
    check("canon_flat_offsets_rank3", off3);
    // Large legal extents: the offset arithmetic stays exact far past any
    // allocatable array (the helpers' precondition bound is n <= 2,000,000).
    {
        const size_t n = 2000000;
        bool ok = canon_off3<false>(n - 1, n - 1, n - 1, n) == canon_t3(n) - 1
               && canon_off2<false>(n - 1, n - 1, n) == canon_t2(n) - 1
               && canon_off3<true>(n - 3, n - 2, n - 1, n) == canon_t3(n - 2) - 1
               && canon_off2<true>(n - 2, n - 1, n) == canon_t2(n - 1) - 1;
        check("canon_flat_offsets_last_cell_at_n_2e6", ok);
    }
}

#if !(defined(BLADE_POOL_CACHE_OFF) && BLADE_POOL_CACHE_OFF)
static long long pool_fresh()    { return blade_pool::g_stats.fresh.load(); }
static long long pool_reused()   { return blade_pool::g_stats.reused.load(); }
static long long pool_retained() { return blade_pool::g_stats.retained.load(); }
static long long pool_evicted()  { return blade_pool::g_stats.evicted.load(); }

static const size_t k_ext3000[1] = { 3000 };       // 24 KB of doubles: eligible
static const size_t k_ext100[1]  = { 100 };        // 800 B: below the band
static const size_t k_ext3001[1] = { 3001 };
static const size_t k_big[1]     = { 600000 };     // 4.8 MB: above the PRE-WAVE-6 4 MB block cap (`0`)
// 3/8 of the budget (exactly 3 MB of doubles under the default 8 MB budget):
// two fit, the third evicts the oldest -- under either retention policy.
static const size_t k_3mb[1]     = { blade_pool::kBudget * 3 / 8 / sizeof(double) };
static const size_t k_rec[1]     = { 20011 };      // the bench recur row (160,088 B)
static const size_t k_2d[2]      = { 50, 60 };     // rank 2, 3000 cells
static const size_t k_traj[1]    = { 301 * 20011 }; // the bench recur trajectory: 48,186,488 B

// BLADE_POOL_RETAIN (round-3 A4, gap G52): tests/AllocTests.fs compiles this
// file once per policy -- the default (no define), the arm, and an explicit
// pair whose block cap is below the 48 MB trajectory -- passing the defines
// the compiler writes into a generated program plus BLADE_POOL_TEST_MAX /
// BLADE_POOL_TEST_BUDGET (the bytes it expects the header to have read).
static void run_pool_policy_tests() {
    using P1 = promote<double, 1>::type;
#if defined(BLADE_POOL_TEST_MAX)
    check("pool_policy_reads_the_arm_defines", blade_pool::kRetainArm
          && blade_pool::kMaxBlock == size_t(BLADE_POOL_TEST_MAX) && blade_pool::kBudget == size_t(BLADE_POOL_TEST_BUDGET));
#else
    check("pool_policy_default_is_32mb_64mb", !blade_pool::kRetainArm
          && blade_pool::kMaxBlock == (size_t(32) << 20) && blade_pool::kBudget == (size_t(64) << 20));
#endif
    const bool trajKept = k_traj[0] * sizeof(double) <= blade_pool::kMaxBlock;
    printf("  [info]: pool policy: max block %zu B, budget %zu B per thread; a 48 MB release is %s\n",
           blade_pool::kMaxBlock, blade_pool::kBudget, trajKept ? "RETAINED" : "freed at once");
    // The 48 MB trajectory released on this thread: retained (and handed back
    // to the next request of its size) under the arm; freed at once otherwise.
    {
        blade_pool::flush();
        size_t live0 = live_arrays();
        long long t0 = pool_retained(), r0 = pool_reused();
        double* tr = allocate<P1>(k_traj);
        tr[k_traj[0] - 1] = 1.0;
        deallocate<P1>(tr, k_traj);
        if (trajKept) {
            bool kept = pool_retained() == t0 + 1 && live_arrays() == live0 + 1;
            double* tr2 = allocate<P1>(k_traj);
            check("pool_arm_48mb_release_retained_then_reused", kept && tr2 == tr && pool_reused() == r0 + 1);
            deallocate<P1>(tr2, k_traj);
        } else {
            check("pool_48mb_release_freed_inside", pool_retained() == t0 && live_arrays() == live0);
        }
        blade_pool::flush();
        check("pool_48mb_flush_balances", live_arrays() == live0);
    }
    // ... and a retained block is EVICTED at thread exit (the Reaper), not held
    // to process exit: a worker's 48 MB release comes back when it ends.
    {
        size_t live0 = live_arrays();
        long long t0 = pool_retained(), e0 = pool_evicted();
        std::thread t([] {
            double* a = allocate<P1>(k_traj);
            a[0] = 2.0;
            deallocate<P1>(a, k_traj);
        });
        t.join();
        if (trajKept)
            check("pool_arm_48mb_evicted_at_thread_exit", pool_retained() == t0 + 1 && pool_evicted() == e0 + 1 && live_arrays() == live0);
        else
            check("pool_48mb_worker_release_freed_inside", pool_retained() == t0 && pool_evicted() == e0 && live_arrays() == live0);
    }
}

static void run_pool_cache_tests() {
    using P1 = promote<double, 1>::type;
    using P2 = promote<double, 2>::type;
    blade_pool::flush();

    // Exact-size reuse: the second allocation of the same type and count gets
    // the block the first one released, and it is counted as a hit.
    {
        double* a = allocate<P1>(k_ext3000);
        long long f0 = pool_fresh(), r0 = pool_reused();
        deallocate<P1>(a, k_ext3000);
        double* b = allocate<P1>(k_ext3000);
        check("pool_reuse_same_size_returns_released_block", b == a && pool_reused() == r0 + 1 && pool_fresh() == f0);
        deallocate<P1>(b, k_ext3000);
        blade_pool::flush();
    }
    // A different cell count, or a different element type of the SAME byte
    // size, is a miss: reuse is exact-size and typed.
    {
        double* a = allocate<P1>(k_ext3000);
        deallocate<P1>(a, k_ext3000);
        long long f0 = pool_fresh(), r0 = pool_reused();
        double* b = allocate<P1>(k_ext3001);
        int64_t* c = allocate<promote<int64_t, 1>::type>(k_ext3000);
        check("pool_miss_on_other_count_or_type", pool_reused() == r0 && pool_fresh() == f0 + 2
                                                  && (void*)c != (void*)a && b != a);
        deallocate<P1>(b, k_ext3001);
        deallocate<promote<int64_t, 1>::type>(c, k_ext3000);
        blade_pool::flush();
    }
    // std::complex<double> pools are cached too (examples/09's 64 KB spectral
    // temporaries): a reused complex block comes back as it was left, like
    // one of double (gap G1312), and is never handed to a double request of the
    // same byte size.
    {
        using C1 = promote<std::complex<double>, 1>::type;
        static const size_t k_c1500[1] = { 1500 };   // 24 KB of complex<double>: eligible
        blade_pool::flush();
        std::complex<double>* a = allocate<C1>(k_c1500);
        for (size_t i = 0; i < 1500; i++) a[i] = std::complex<double>(double(i) + 1.0, -2.0);
        long long r0 = pool_reused(), t0 = pool_retained();
        deallocate<C1>(a, k_c1500);
        bool kept = pool_retained() == t0 + 1;
        double* d = allocate<P1>(k_ext3000);           // same 24 KB, other type: a miss
        std::complex<double>* b = allocate<C1>(k_c1500);
        bool untouched = true;
        for (size_t i = 0; i < 1500; i++) untouched = untouched && b[i] == std::complex<double>(double(i) + 1.0, -2.0);
        check("pool_complex_reused_untouched_and_typed", kept && b == a && (void*)d != (void*)a
                                                         && pool_reused() == r0 + 1 && untouched);
        deallocate<C1>(b, k_c1500);
        deallocate<P1>(d, k_ext3000);
        blade_pool::flush();
    }
    // Outside the size band nothing is retained: a small pool and a pool above
    // the 4 MB block cap both go straight back to delete[]. (Under a
    // BLADE_POOL_RETAIN arm whose cap admits 4.8 MB, that pool IS retained.)
    {
        blade_pool::flush();
        const bool bigKept = k_big[0] * sizeof(double) <= blade_pool::kMaxBlock;
        long long t0 = pool_retained();
        size_t live0 = live_arrays();
        double* s = allocate<P1>(k_ext100);
        double* g = allocate<P1>(k_big);
        deallocate<P1>(s, k_ext100);
        deallocate<P1>(g, k_big);
        if (bigKept)
            check("pool_small_not_retained_big_retained_under_arm", pool_retained() == t0 + 1 && live_arrays() == live0 + 1);
        else
            check("pool_small_and_huge_not_retained", pool_retained() == t0 && live_arrays() == live0);
        blade_pool::flush();
    }
    // The per-thread budget (8 MB, all types together): a third 3 MB block
    // evicts the oldest one rather than growing past it.
    {
        double* x = allocate<P1>(k_3mb);
        double* y = allocate<P1>(k_3mb);
        double* z = allocate<P1>(k_3mb);
        long long e0 = pool_evicted();
        deallocate<P1>(x, k_3mb);
        deallocate<P1>(y, k_3mb);
        bool twoKept = (pool_evicted() == e0);
        deallocate<P1>(z, k_3mb);
        check("pool_budget_evicts_oldest", twoKept && pool_evicted() == e0 + 1
                                           && blade_pool::tl_cache.bytes <= blade_pool::kBudget);
        blade_pool::flush();
    }
    // The slot cap: seventeen eligible releases keep sixteen.
    {
        double* xs[17];
        for (int k = 0; k < 17; k++) xs[k] = allocate<P1>(k_ext3000);
        long long e0 = pool_evicted();
        for (int k = 0; k < 17; k++) deallocate<P1>(xs[k], k_ext3000);
        check("pool_slot_cap_16", blade_pool::tl_cache.n == blade_pool::kSlots && pool_evicted() == e0 + 1);
        blade_pool::flush();
    }
    // A rank-2 pool is released with allocate's own count (the skeleton rows
    // are NOT cached: only the scalar pool is).
    {
        double** m = allocate<P2>(k_2d);
        double* base = pool_base(m);
        deallocate<P2>(m, k_2d);
        double** m2 = allocate<P2>(k_2d);
        check("pool_rank2_pool_reused", pool_base(m2) == base);
        deallocate<P2>(m2, k_2d);
        blade_pool::flush();
    }
    // flush() returns every retained block: the live count is back where it was.
    {
        size_t live0 = live_arrays();
        double* a = allocate<P1>(k_ext3000);
        deallocate<P1>(a, k_ext3000);
        bool held = (live_arrays() == live0 + 1);
        blade_pool::flush();
        check("pool_flush_frees_retained", held && live_arrays() == live0 && blade_pool::tl_cache.n == 0);
    }
    // Thread exit frees that thread's cache.
    {
        size_t live0 = live_arrays();
        std::thread t([] {
            double* a = allocate<P1>(k_ext3000);
            deallocate<P1>(a, k_ext3000);
        });
        t.join();
        check("pool_thread_exit_frees_cache", live_arrays() == live0);
    }
    // TRIPWIRE, the recur shape (bench G6): 300 time steps, each allocating 8
    // row temporaries of 20011 doubles and freeing them at the end of the step.
    // Without the cache that is 2400 fresh heap blocks of 160 KB, each one
    // re-faulting its pages; with it, only the first step's 8 are fresh.
    {
        blade_pool::flush();
        long long f0 = pool_fresh(), r0 = pool_reused();
        double checksum = 0.0;
        for (int step = 0; step < 300; step++) {
            double* tmp[8];
            for (int k = 0; k < 8; k++) {
                tmp[k] = allocate<P1>(k_rec);
                for (size_t i = 0; i < 20011; i++) tmp[k][i] = double(step + k);
            }
            for (int k = 0; k < 8; k++) { checksum += tmp[k][20010]; deallocate<P1>(tmp[k], k_rec); }
        }
        long long fresh = pool_fresh() - f0, reused = pool_reused() - r0;
        printf("  [info]: recur-shaped tripwire: fresh=%lld reused=%lld (of 2400 allocations)\n", fresh, reused);
        // sum over steps s and slots k of (s + k) = 8 * (0 + .. + 299) + 300 * (0 + .. + 7)
        check("pool_recur_tripwire_fresh_le_8", fresh <= 8 && reused >= 2392
                                                && checksum == double(8 * (299 * 300 / 2) + 300 * 28));
        blade_pool::flush();
    }
    run_pool_policy_tests();
}
#else
static void run_pool_cache_tests() {
    check("pool_cache_compiled_off (BLADE_POOL_CACHE_OFF)", true);
}
#endif

#if defined(BLADE_POOL_SMALL) && BLADE_POOL_SMALL && !(defined(BLADE_POOL_CACHE_OFF) && BLADE_POOL_CACHE_OFF)
// ---------------------------------------------------------------------------
// The small-block cache (BLADE_POOL_RETAIN=small, gap G677). A build under it
// runs these checks ONLY: the balance tests of main() read "every block came
// back" as "every block was deleted", and here a freed small block is kept.
// Each part that counts blocks runs on a thread of its own, whose caches start
// empty and are freed when it ends.
// ---------------------------------------------------------------------------
static long long small_reused()   { return blade_pool::g_stats.small_reused.load(); }
static long long small_retained() { return blade_pool::g_stats.small_retained.load(); }

static void run_small_pool_tests() {
    using P1 = promote<double, 1>::type;
    using P2 = promote<double, 2>::type;
    using I1 = promote<int64_t, 1>::type;
    using C1 = promote<std::complex<double>, 1>::type;
    static const size_t e33[2] = { 3, 3 }, e44[2] = { 4, 4 };
    static const size_t e0[1] = { 0 }, e1[1] = { 1 }, e2[1] = { 2 }, e9[1] = { 9 }, e64[1] = { 64 }, e65[1] = { 65 };
    check("small_policy_is_compiled_in", blade_pool::kSmallBytes == 512
          && blade_pool::small_cells<double>() == 64 && blade_pool::small_cells<std::complex<double>>() == 32);
    const size_t live0 = live_arrays();
    // A 4 x 4 array released and asked for again: both blocks come back.
    std::thread([&] {
        double** a = allocate<P2>(e44);
        double* cells = pool_base(a);
        const size_t held = live_arrays();
        const long long r0 = small_reused();
        deallocate<P2>(a, e44);
        const bool kept = live_arrays() == held;
        double** b = allocate<P2>(e44);
        check("small_4x4_reuses_cells_and_rows", kept && b == a && pool_base(b) == cells
              && small_reused() == r0 + 2 && live_arrays() == held);
        bool rows = true;
        for (size_t i = 0; i < 4; i++) rows = rows && b[i] == cells + 4 * i;
        check("small_4x4_row_table_rebuilt", rows);
        deallocate<P2>(b, e44);
    }).join();
    check("small_thread_exit_frees_its_blocks", live_arrays() == live0);
    // Twenty live at once, all different; at most eight of a length are kept.
    std::thread([&] {
        double** m[20];
        bool distinct = true, values = true;
        for (int pass = 0; pass < 2; pass++) {
            for (int k = 0; k < 20; k++) {
                m[k] = allocate<P2>(e33);
                for (size_t i = 0; i < 3; i++) for (size_t j = 0; j < 3; j++) m[k][i][j] = 100.0 * k + double(3 * i + j);
            }
            for (int k = 0; k < 20; k++) {
                for (int l = 0; l < k; l++) distinct = distinct && m[k] != m[l] && pool_base(m[k]) != pool_base(m[l]);
                for (size_t i = 0; i < 3; i++) for (size_t j = 0; j < 3; j++) values = values && m[k][i][j] == 100.0 * k + double(3 * i + j);
            }
            for (int k = 0; k < 20; k++) deallocate<P2>(m[k], e33);
        }
        check("small_live_blocks_are_never_shared", distinct && values);
        check("small_keeps_eight_a_length", live_arrays() == live0 + 2 * blade_pool::kSmallDepth);
    }).join();
    check("small_thread_exit_frees_a_full_length", live_arrays() == live0);
    // Another length or another type of the same byte size is a miss.
    std::thread([&] {
        double* a = allocate<P1>(e9);
        deallocate<P1>(a, e9);
        const long long r0 = small_reused();
        int64_t* i = allocate<I1>(e9);
        double* d = allocate<P1>(e2);
        check("small_miss_on_other_type_or_length", small_reused() == r0 && (void*)i != (void*)a && d != a);
        deallocate<I1>(i, e9);
        deallocate<P1>(d, e2);
    }).join();
    // A reused complex block is not written, as one of double is not.
    std::thread([&] {
        std::complex<double>* a = allocate<C1>(e9);
        for (size_t k = 0; k < 9; k++) a[k] = std::complex<double>(double(k) + 1.0, -1.0);
        deallocate<C1>(a, e9);
        std::complex<double>* b = allocate<C1>(e9);
        bool untouched = true;
        for (size_t k = 0; k < 9; k++) untouched = untouched && b[k] == std::complex<double>(double(k) + 1.0, -1.0);
        check("small_complex_reused_untouched", b == a && untouched);
        deallocate<C1>(b, e9);
    }).join();
    // The band: lengths 2 to 64. An empty array is released as length 1.
    std::thread([&] {
        const long long t0 = small_retained();
        double* z = allocate<P1>(e0);
        double* o = allocate<P1>(e1);
        double* over = allocate<P1>(e65);
        deallocate<P1>(z, e0);
        deallocate<P1>(o, e1);
        deallocate<P1>(over, e65);
        const bool none = small_retained() == t0 && live_arrays() == live0;
        double* top = allocate<P1>(e64);
        deallocate<P1>(top, e64);
        check("small_band_is_2_to_64", none && small_retained() == t0 + 1 && live_arrays() == live0 + 1);
    }).join();
    check("small_all_threads_balance", live_arrays() == live0);
    // LAST, values only: four threads at once (the block counters above are
    // plain integers and mean nothing after it).
    {
        bool ok[4] = { true, true, true, true };
        std::vector<std::thread> team;
        for (int w = 0; w < 4; w++)
            team.emplace_back([w, &ok] {
                for (int step = 0; step < 2000; step++) {
                    double** a = allocate<P2>(e33);
                    double** b = allocate<P2>(e44);
                    for (size_t i = 0; i < 3; i++) for (size_t j = 0; j < 3; j++) a[i][j] = double(w * 10000 + step);
                    for (size_t i = 0; i < 4; i++) for (size_t j = 0; j < 4; j++) b[i][j] = -double(w * 10000 + step);
                    for (size_t i = 0; i < 3; i++) for (size_t j = 0; j < 3; j++) ok[w] = ok[w] && a[i][j] == double(w * 10000 + step);
                    deallocate<P2>(a, e33);
                    deallocate<P2>(b, e44);
                }
            });
        for (auto& t : team) t.join();
        check("small_threads_keep_their_own_blocks", ok[0] && ok[1] && ok[2] && ok[3]);
    }
}
#define BLADE_SMALL_POOL_TESTS_ONLY 1
#endif

#if defined(BLADE_POOL_TEST_PLACED)
// ---------------------------------------------------------------------------
// Where a fresh block lies (gap G1311). Checked on glibc; elsewhere the pool is new[]'s.
// ---------------------------------------------------------------------------
template<class T> static bool placed(size_t cells) {
    const size_t e[1] = { cells };
    using P = typename promote<T, 1>::type;
    T* a = allocate<P>(e);
    const bool line = ((uintptr_t)a & 63) == 0;
    a[0] = T(1); a[cells - 1] = T(2);
    const bool held = a[0] == T(1) && a[cells - 1] == T(2);
    deallocate<P>(a, e);
    return line && held;
}
static void run_placement_tests() {
#if BLADE_POOL_PLACED
    check("placed_from_4_KB_on", placed<double>(512) && placed<double>(1003) && placed<float>(1024) && placed<bool>(4096));
    check("placed_retained_band", placed<double>(5003) && placed<double>(5003) && placed<int64_t>(300007));
    check("placed_complex", placed<std::complex<double>>(257) && placed<std::complex<float>>(70001));
    check("placed_huge_and_beyond_the_cache", placed<double>(700001) && placed<double>(6000011));
    // Every length around the first aligned one, and around the first that asks for huge pages.
    bool all = true;
    for (size_t n = 512; n < 640; n++) all = all && placed<double>(n);
    for (size_t n = 4194304 - 3; n < 4194304 + 4; n++) all = all && placed<unsigned char>(n);
    check("placed_at_every_length", all);
    // ... and pools freed by a plain delete[], as emitted code does.
    for (int k = 0; k < 100; k++) delete[] blade_pool::alloc<double>(3003);
    // ... as are the raw buffers of emitted code
    double* raw = new double[5000];
    check("placed_raw_buffers_too", ((uintptr_t)raw & 63) == 0);
    delete[] raw;
#else
    check("placement_is_new_off_glibc", true);
#endif
    // The middle band (gap G1316): 1 KB up to 16 KB, slots of its own.
    using P1 = promote<double, 1>::type;
    using I1 = promote<int64_t, 1>::type;
    auto reused = [] { return blade_pool::g_stats.mid_reused.load(); };
    auto kept = [] { return blade_pool::g_stats.mid_retained.load(); };
    std::thread([&] {
        static const size_t lo[1] = { 128 }, below[1] = { 127 }, hi[1] = { 2047 }, above[1] = { 2048 };
        const long long k0 = kept(), r0 = reused();
        double* a = allocate<P1>(lo); deallocate<P1>(a, lo);
        double* b = allocate<P1>(hi); deallocate<P1>(b, hi);
        const bool in = kept() == k0 + 2;
        double* c = allocate<P1>(below); deallocate<P1>(c, below);
        double* d = allocate<P1>(above); deallocate<P1>(d, above);
        check("mid_band_is_1_to_16_KB", in && kept() == k0 + 2 && blade_pool::tl_cache.n == 1 && blade_pool::tl_mid.n == 2);
        double* a2 = allocate<P1>(lo);
        int64_t* i = allocate<I1>(hi);
        check("mid_reuses_type_and_length_only", a2 == a && (void*)i != (void*)b && reused() == r0 + 1);
        deallocate<P1>(a2, lo); deallocate<I1>(i, hi);
        // forty lengths: sixteen stay, and the large block is not pushed out
        double* m[40];
        size_t e[40][1];
        for (int k = 0; k < 40; k++) { e[k][0] = 200 + size_t(k); m[k] = allocate<P1>(e[k]); m[k][0] = k; m[k][199] = -k; }
        bool own = true;
        for (int k = 0; k < 40; k++) { own = own && m[k][0] == k && m[k][199] == -k; deallocate<P1>(m[k], e[k]); }
        check("mid_keeps_sixteen_and_leaves_the_large_ones", own && blade_pool::tl_mid.n == blade_pool::kSlots && blade_pool::tl_cache.n == 1
                                                             && blade_pool::tl_mid.bytes <= (size_t(256) << 10));
        blade_pool::flush();
        check("mid_flush_empties_both", blade_pool::tl_mid.n == 0 && blade_pool::tl_mid.bytes == 0 && blade_pool::tl_cache.n == 0);
    }).join();
}
#endif

int main() {
#if defined(BLADE_POOL_TEST_PLACED)
    printf("Allocation placement tests (blade_pool::fresh_block)\n");
    run_placement_tests();
    printf("ALLOC TESTS: %d/%d passed\n", g_pass, g_total);
    return (g_pass == g_total) ? 0 : 1;
#elif defined(BLADE_SMALL_POOL_TESTS_ONLY)
    run_small_pool_tests();
    printf("ALLOC TESTS: %d/%d passed\n", g_pass, g_total);
    return (g_pass == g_total) ? 0 : 1;
#endif
    // ----- Rectangular 3x3x3 -----
    {
        static const size_t ext[3] = {3, 3, 3};
        using T3 = promote<double, 3>::type;
        size_t card = count_leaves<T3, nullptr>(ext);
        check("rect3_cardinality", card == 27);
        T3 a = allocate<T3, nullptr>(ext);
        double c = 0;
        for (size_t i=0;i<3;i++) for(size_t j=0;j<3;j++) for(size_t k=0;k<3;k++) a[i][j][k]=c++;
        bool rt = true;
        c = 0;
        for (size_t i=0;i<3;i++) for(size_t j=0;j<3;j++) for(size_t k=0;k<3;k++) if(a[i][j][k]!=c++) rt=false;
        check("rect3_roundtrip", rt);
        check("rect3_contiguous", check_contiguous_rect3(a, ext));
    }

    // ----- Non-cube rectangular 2x3x4 -----
    {
        static const size_t ext[3] = {2, 3, 4};
        using T3 = promote<double, 3>::type;
        size_t card = count_leaves<T3, nullptr>(ext);
        check("rect_noncube_cardinality", card == 24);
        T3 a = allocate<T3, nullptr>(ext);
        check("rect_noncube_contiguous", check_contiguous_rect3(a, ext));
    }

    // ----- Dense arrays without a row table (flat_rows, decision G1285) -----
    {
        static const size_t ext[3] = {2, 3, 4};
        using T3 = promote<double, 3>::type;
        auto a = allocate_flat<double, 3>(ext);
        T3 t = allocate<T3, nullptr>(ext);
        double c = 0;
        for (size_t i = 0; i < 2; i++) for (size_t j = 0; j < 3; j++) for (size_t k = 0; k < 4; k++) { a[i][j][k] = c; t[i][j][k] = c; c++; }
        const double* p = pool_base(a);
        const double* q = pool_base(t);
        bool same = true;
        for (size_t k = 0; k < 24; k++) same = same && p[k] == q[k] && p[k] == (double)k;
        check("flat3_row_major", same);
        // a rank-2 row of it keeps the steps of its own axes
        auto row = a[1];
        check("flat3_row_view", row[2][3] == 23 && pool_base(row) == p + 12 && row[1] == p + 16);
        DenseArray<double, 3> w{ a, ext };
        check("flat3_sub_view", sub_view(w, 1, 2)[0] == 20 && sub_view(w, 1).extents[1] == 4 && w[0][2][1] == 9 && w.data[1][0][0] == 12);
        double** table = nullptr;
        auto rows = row_table(row, ext + 1);
        table = rows;
        check("flat3_row_table", table[0] == p + 12 && table[2][3] == 23);
        double one[2] = { 0, 0 }, other[2] = { 5, 6 }; const size_t two[1] = { 2 };
        fallback_copy<double, 1>(one, nullptr, other, two);
        check("fallback_rank1", one[0] == 5 && one[1] == 6);
        auto blocks = row_table(a, ext);
        double*** tables = blocks;
        check("flat3_tables", tables[1][2] == p + 20 && tables[0][0][0] == 0);
        deallocate_flat<double, 3>(a, ext);
        deallocate<T3, nullptr>(t, ext);
        static const size_t none[2] = {3, 0};
        auto e = allocate_flat<float, 2>(none);
        check("flat2_empty", e[0] == e[2]);
        deallocate_flat<float, 2>(e, none);
        blade_flat_cells<int64_t, 2, 3> cells;
        auto f = cells.rows();
        for (size_t i = 0; i < 2; i++) for (size_t j = 0; j < 3; j++) f[i][j] = (int64_t)(10 * i + j);
        check("flat_cells", cells.cells[5] == 12 && pool_base(f) == cells.cells && sizeof(cells) == 6 * sizeof(int64_t));
        blade_flat_cells<float, 5> line;
        line.rows()[4] = 2.5f;
        check("flat_cells_rank1", line.cells[4] == 2.5f);
    }

    // ----- Symmetric {1,1,1} n=3 : C(5,3)=10 -----
    {
        static const size_t ext[3] = {3, 3, 3};
        static constexpr const size_t symm[3] = {1, 1, 1};
        using T3 = promote<double, 3>::type;
        size_t card = count_leaves<T3, symm>(ext);
        check("sym3_cardinality", card == binom(3+3-1, 3) && card == 10);
        T3 a = allocate<T3, symm>(ext);
        double c = 0;
        for (size_t i=0;i<3;i++) for(size_t j=0;j<3-i;j++) for(size_t k=0;k<3-i-j;k++) a[i][j][k]=c++;
        bool rt = true; c = 0;
        for (size_t i=0;i<3;i++) for(size_t j=0;j<3-i;j++) for(size_t k=0;k<3-i-j;k++) if(a[i][j][k]!=c++) rt=false;
        check("sym3_roundtrip", rt);
        check("sym3_contiguous", check_contiguous_sym3(a, 3));
    }

    // ----- Symmetric {1,1,1} n=5 : C(7,3)=35 (larger, exercises deeper shrink)
    {
        static const size_t ext[3] = {5, 5, 5};
        static constexpr const size_t symm[3] = {1, 1, 1};
        using T3 = promote<double, 3>::type;
        size_t card = count_leaves<T3, symm>(ext);
        check("sym3_n5_cardinality", card == binom(5+3-1, 3) && card == 35);
        T3 a = allocate<T3, symm>(ext);
        check("sym3_n5_contiguous", check_contiguous_sym3(a, 5));
    }

    // ----- Symmetric rank-2 {1,1} n=4 : C(5,2)=10 -----
    {
        static const size_t ext[2] = {4, 4};
        static constexpr const size_t symm[2] = {1, 1};
        using T2 = promote<double, 2>::type;
        size_t card = count_leaves<T2, symm>(ext);
        check("sym2_cardinality", card == binom(4+2-1, 2) && card == 10);
        T2 a = allocate<T2, symm>(ext);
        // rank-2 contiguity: rows arr[i], i in [0,n), len = n-i
        double* prev = nullptr; size_t prevLen = 0; bool ok = true;
        for (size_t i=0;i<4;i++) { double* base=&a[i][0]; size_t len=4-i;
            if (prev && base != prev+prevLen) ok=false; prev=base; prevLen=len; }
        check("sym2_contiguous", ok);
    }

    // ----- Symmetric rank-4 {1,1,1,1} n=3 : C(6,4)=15 (factorial-savings case)
    {
        static const size_t ext[4] = {3, 3, 3, 3};
        static constexpr const size_t symm[4] = {1, 1, 1, 1};
        using T4 = promote<double, 4>::type;
        size_t card = count_leaves<T4, symm>(ext);
        check("sym4_cardinality", card == binom(3+4-1, 4) && card == 15);
    }

    // ----- Mixed {1,1,2} n=3 : C(4,2)*3 = 18 -----
    {
        static const size_t ext[3] = {3, 3, 3};
        static constexpr const size_t symm[3] = {1, 1, 2};
        using T3 = promote<double, 3>::type;
        size_t card = count_leaves<T3, symm>(ext);
        check("mixed3_cardinality", card == binom(3+2-1, 2) * 3 && card == 18);
        T3 a = allocate<T3, symm>(ext);
        double c = 0;
        for (size_t i=0;i<3;i++) for(size_t j=0;j<3-i;j++) for(size_t k=0;k<3;k++) a[i][j][k]=c++;
        bool rt = true; c = 0;
        for (size_t i=0;i<3;i++) for(size_t j=0;j<3-i;j++) for(size_t k=0;k<3;k++) if(a[i][j][k]!=c++) rt=false;
        check("mixed3_roundtrip", rt);
        check("mixed3_contiguous", check_contiguous_mixed3(a, 3));
    }

    // ----- Antisymmetric: strict i<j<...<k, cardinality C(n,r) -----
    // Antisym is now the unified recurrence with an all-ones SYMM mask and
    // DIAGONALS=false (the former count_antisym/allocate_antisym were retired).
    // Guards the rank>=3 correctness (strict count gives C(n,r), not the
    // symmetric over-count). Contiguity checked at rank 2.
    {
        static const size_t ext[2] = {4, 4};
        static constexpr const size_t aMask2[2] = {1, 1};
        using T2 = promote<double, 2>::type;
        size_t card = count_leaves<T2, aMask2, false>(ext);
        check("antisym2_n4_cardinality", card == binom(4, 2) && card == 6);
        T2 a = allocate<T2, aMask2, false>(ext);
        // rows arr[i], i in [0,n), strict row length n-(i+1)
        double v = 0;
        for (size_t i=0;i<4;i++){ size_t len=4-(i+1); for(size_t j=0;j<len;j++) a[i][j]=v++; }
        bool rt = true; v = 0;
        for (size_t i=0;i<4;i++){ size_t len=4-(i+1); for(size_t j=0;j<len;j++) if(a[i][j]!=v++) rt=false; }
        check("antisym2_n4_roundtrip", rt);
        double* prev=nullptr; size_t pl=0; bool ok=true;
        for (size_t i=0;i<4;i++){ size_t len=4-(i+1); if(len==0) continue;
            double* base=&a[i][0]; if(prev && base!=prev+pl) ok=false; prev=base; pl=len; }
        check("antisym2_n4_contiguous", ok);
    }
    {
        static const size_t ext[3] = {4, 4, 4};
        static constexpr const size_t aMask3[3] = {1, 1, 1};
        using T3 = promote<double, 3>::type;
        size_t card = count_leaves<T3, aMask3, false>(ext);
        check("antisym3_n4_cardinality", card == binom(4, 3) && card == 4);
    }
    {
        static const size_t ext[3] = {5, 5, 5};
        static constexpr const size_t aMask3[3] = {1, 1, 1};
        using T3 = promote<double, 3>::type;
        size_t card = count_leaves<T3, aMask3, false>(ext);
        check("antisym3_n5_cardinality", card == binom(5, 3) && card == 10);
    }
    {
        static const size_t ext[4] = {5, 5, 5, 5};
        static constexpr const size_t aMask4[4] = {1, 1, 1, 1};
        using T4 = promote<double, 4>::type;
        size_t card = count_leaves<T4, aMask4, false>(ext);
        check("antisym4_n5_cardinality", card == binom(5, 4) && card == 5);
    }

    // ----- Array<T,N> wrapper path (the form codegen actually emits) -----
    {
        static const size_t ext[2] = {2, 4};
        using T2 = promote<double, 2>::type;
        Array<double, 2> m = { allocate<T2, nullptr>(ext), ext };
        for (size_t i=0;i<2;i++) for(size_t j=0;j<4;j++) m[i][j]=(double)(i*10+j);
        check("wrapper_indexing", m[1][3]==13 && m[0][0]==0 && m[1][0]==10);
        // wrapper-path contiguity: the flat block underlying m
        bool ok = (&m[1][0] == &m[0][0] + 4);
        check("wrapper_contiguous", ok);
    }

    // ----- Linearized storage: linearize/unlinearize bijection -----
    // Guards the flat device-oriented addressing scheme. Three properties:
    //   (a) symmetric linearize matches the nested allocator's DFS storage order
    //   (b) round-trip unlinearize . linearize == id (both symmetry classes)
    //   (c) antisymmetric cardinality and order match strict-tuple enumeration
    {
        using namespace linearized_storage;
        // (a) symmetric linearize == DFS order, r=3 n=4
        {
            size_t expected = 0; bool ok = true;
            for (size_t i=0;i<4;i++) for(size_t j=i;j<4;j++) for(size_t k=j;k<4;k++){
                std::array<size_t,3> t={i,j,k};
                if (symmetric::linearize<3>(t,4) != expected) ok=false;
                expected++;
            }
            check("lin_sym3_matches_dfs", ok && expected==20);
        }
        // (b) symmetric round-trip, a few ranks
        {
            bool ok=true;
            for(size_t i=0;i<8;i++)for(size_t j=i;j<8;j++)for(size_t k=j;k<8;k++){
                std::array<size_t,3> t={i,j,k};
                if(symmetric::unlinearize<3>(symmetric::linearize<3>(t,8),8)!=t) ok=false;
            }
            check("lin_sym3_roundtrip", ok);
        }
        {
            bool ok=true;
            for(size_t i=0;i<6;i++)for(size_t j=i;j<6;j++)for(size_t k=j;k<6;k++)for(size_t l=k;l<6;l++){
                std::array<size_t,4> t={i,j,k,l};
                if(symmetric::unlinearize<4>(symmetric::linearize<4>(t,6),6)!=t) ok=false;
            }
            check("lin_sym4_roundtrip", ok);
        }
        // (b') symmetric forward sweep linearize(unlinearize(tid))==tid
        {
            size_t card = symmetric::cardinality(16,3); bool ok=true;
            for(size_t tid=0; tid<card; tid++)
                if(symmetric::linearize<3>(symmetric::unlinearize<3>(tid,16),16)!=tid) ok=false;
            check("lin_sym3_forward_sweep", ok);
        }
        // (c) antisymmetric linearize == strict-DFS order + round-trip + cardinality
        {
            size_t expected=0; bool ok=true;
            for(size_t i=0;i<8;i++)for(size_t j=i+1;j<8;j++)for(size_t k=j+1;k<8;k++){
                std::array<size_t,3> t={i,j,k};
                if(antisymmetric::linearize<3>(t,8)!=expected) ok=false;
                if(antisymmetric::unlinearize<3>(expected,8)!=t) ok=false;
                expected++;
            }
            check("lin_anti3_dfs_roundtrip", ok && expected==antisymmetric::cardinality(8,3) && expected==56);
        }
        {
            size_t expected=0; bool ok=true;
            for(size_t i=0;i<10;i++)for(size_t j=i+1;j<10;j++)for(size_t k=j+1;k<10;k++)for(size_t l=k+1;l<10;l++){
                std::array<size_t,4> t={i,j,k,l};
                if(antisymmetric::linearize<4>(t,10)!=expected) ok=false;
                if(antisymmetric::unlinearize<4>(expected,10)!=t) ok=false;
                expected++;
            }
            check("lin_anti4_dfs_roundtrip", ok && expected==antisymmetric::cardinality(10,4) && expected==210);
        }
    }

    // pool_base: flat backing-pool extraction from a skeleton (CUDA streaming
    // forward/inverse transform primitive). The pool is contiguous in DFS order;
    // pool_base(skeleton) must reach pool+0 and the flat walk must match nested.
    {
        size_t e1[] = {5};
        auto a1 = nested_array_utilities::allocate<double*>(e1);
        for (size_t i = 0; i < 5; i++) a1[i] = (double)(i + 1);
        double* p1 = nested_array_utilities::pool_base(a1);
        bool ok = true;
        for (size_t i = 0; i < 5; i++) if (p1[i] != a1[i]) ok = false;
        check("pool_base_rank1_flat_matches_nested", ok);
    }
    {
        size_t e2[] = {3, 4};
        auto a2 = nested_array_utilities::allocate<double**>(e2);
        double v = 1.0;
        for (size_t i = 0; i < 3; i++) for (size_t j = 0; j < 4; j++) a2[i][j] = v++;
        double* p2 = nested_array_utilities::pool_base(a2);
        bool ok = true; size_t k = 0;
        for (size_t i = 0; i < 3; i++) for (size_t j = 0; j < 4; j++) if (p2[k++] != a2[i][j]) ok = false;
        // also: pool contiguous 1..12 in DFS order
        for (size_t i = 0; i < 12; i++) if (p2[i] != (double)(i + 1)) ok = false;
        check("pool_base_rank2_dfs_contiguous", ok);
    }

    // =======================================================================
    // Teardown: deallocate<> / deallocate_strict<> balance
    // =======================================================================
    //
    // (4) BALANCE -- every block allocate<> made is freed exactly once.
    //
    // An array of rank >= 2 is two blocks whatever its extents: the pool, and
    // every pointer row in one block (gap G1155). Neither a leaf row nor an
    // interior one is a block of its own -- the classic error is to free them, so
    // the round-trips below also write and read back the elements, then
    // reallocate, which is where an interior/double free shows up.
    //
    // Each block: snapshot -> allocate -> write+verify -> deallocate -> the
    // counter is back where it started.

    // ----- Dense rank 1: no skeleton at all (data IS the pool) -----
    {
        static const size_t ext[1] = {5};
        using T1 = promote<double, 1>::type;
        size_t snap = live_arrays();
        T1 a = allocate<T1, nullptr>(ext);
        bool rt = true;
        for (size_t i=0;i<5;i++) a[i] = (double)(i+1);
        for (size_t i=0;i<5;i++) if (a[i] != (double)(i+1)) rt = false;
        deallocate<T1, nullptr>(a, ext);
        check("dealloc_rank1_balanced", rt && live_arrays() == snap);
    }

    // ----- Dense rank 2 -----
    {
        static const size_t ext[2] = {3, 4};
        using T2 = promote<double, 2>::type;
        size_t snap = live_arrays();
        T2 a = allocate<T2, nullptr>(ext);
        double c = 0; bool rt = true;
        for (size_t i=0;i<3;i++) for(size_t j=0;j<4;j++) a[i][j]=c++;
        c = 0;
        for (size_t i=0;i<3;i++) for(size_t j=0;j<4;j++) if(a[i][j]!=c++) rt=false;
        deallocate<T2, nullptr>(a, ext);
        check("dealloc_rank2_balanced", rt && live_arrays() == snap);
    }

    // ----- Dense rank 3 (non-cube: two interior levels) -----
    {
        static const size_t ext[3] = {2, 3, 4};
        using T3 = promote<double, 3>::type;
        size_t snap = live_arrays();
        T3 a = allocate<T3, nullptr>(ext);
        double c = 0; bool rt = true;
        for (size_t i=0;i<2;i++) for(size_t j=0;j<3;j++) for(size_t k=0;k<4;k++) a[i][j][k]=c++;
        c = 0;
        for (size_t i=0;i<2;i++) for(size_t j=0;j<3;j++) for(size_t k=0;k<4;k++) if(a[i][j][k]!=c++) rt=false;
        deallocate<T3, nullptr>(a, ext);
        check("dealloc_rank3_balanced", rt && live_arrays() == snap);
    }

    // ----- Dense rank 4 (three interior levels) -----
    {
        static const size_t ext[4] = {2, 2, 3, 3};
        using T4 = promote<double, 4>::type;
        size_t snap = live_arrays();
        T4 a = allocate<T4, nullptr>(ext);
        double c = 0; bool rt = true;
        for (size_t i=0;i<2;i++) for(size_t j=0;j<2;j++) for(size_t k=0;k<3;k++) for(size_t l=0;l<3;l++) a[i][j][k][l]=c++;
        c = 0;
        for (size_t i=0;i<2;i++) for(size_t j=0;j<2;j++) for(size_t k=0;k<3;k++) for(size_t l=0;l<3;l++) if(a[i][j][k][l]!=c++) rt=false;
        deallocate<T4, nullptr>(a, ext);
        check("dealloc_rank4_balanced", rt && live_arrays() == snap);
    }

    // ----- Symmetric {1,1} n=4 (shrinking rows, diagonal kept) -----
    {
        static const size_t ext[2] = {4, 4};
        static constexpr const size_t symm[2] = {1, 1};
        using T2 = promote<double, 2>::type;
        size_t snap = live_arrays();
        T2 a = allocate<T2, symm>(ext);
        double c = 0; bool rt = true;
        for (size_t i=0;i<4;i++) for(size_t j=0;j<4-i;j++) a[i][j]=c++;
        c = 0;
        for (size_t i=0;i<4;i++) for(size_t j=0;j<4-i;j++) if(a[i][j]!=c++) rt=false;
        deallocate<T2, symm>(a, ext);
        check("dealloc_sym2_balanced", rt && live_arrays() == snap);
    }

    // ----- Symmetric {1,1,1} n=3: the interior rows themselves shrink -----
    {
        static const size_t ext[3] = {3, 3, 3};
        static constexpr const size_t symm[3] = {1, 1, 1};
        using T3 = promote<double, 3>::type;
        size_t snap = live_arrays();
        T3 a = allocate<T3, symm>(ext);
        double c = 0; bool rt = true;
        for (size_t i=0;i<3;i++) for(size_t j=0;j<3-i;j++) for(size_t k=0;k<3-i-j;k++) a[i][j][k]=c++;
        c = 0;
        for (size_t i=0;i<3;i++) for(size_t j=0;j<3-i;j++) for(size_t k=0;k<3-i-j;k++) if(a[i][j][k]!=c++) rt=false;
        deallocate<T3, symm>(a, ext);
        check("dealloc_sym3_balanced", rt && live_arrays() == snap);
    }

    // ----- Antisymmetric rank 2 (DIAGONALS=false: strict seed, shorter rows) --
    {
        static const size_t ext[2] = {4, 4};
        static constexpr const size_t aMask2[2] = {1, 1};
        using T2 = promote<double, 2>::type;
        size_t snap = live_arrays();
        T2 a = allocate<T2, aMask2, false>(ext);
        double v = 0; bool rt = true;
        for (size_t i=0;i<4;i++){ size_t len=4-(i+1); for(size_t j=0;j<len;j++) a[i][j]=v++; }
        v = 0;
        for (size_t i=0;i<4;i++){ size_t len=4-(i+1); for(size_t j=0;j<len;j++) if(a[i][j]!=v++) rt=false; }
        deallocate<T2, aMask2, false>(a, ext);
        check("dealloc_antisym2_balanced", rt && live_arrays() == snap);
    }

    // ----- Antisymmetric rank 3 n=5: C(5,3)=10, and the interior level ends in
    // a ZERO-LENGTH row (i=4), which takes no slot of the block of rows.
    {
        static const size_t ext[3] = {5, 5, 5};
        static constexpr const size_t aMask3[3] = {1, 1, 1};
        using T3 = promote<double, 3>::type;
        size_t snap = live_arrays();
        T3 a = allocate<T3, aMask3, false>(ext);
        double v = 0; bool rt = true;
        for (size_t i=0;i<5;i++) for(size_t j=0;j<5-(i+1);j++) for(size_t k=0;k<5-(i+j+2);k++) a[i][j][k]=v++;
        bool cardOk = (v == 10);
        v = 0;
        for (size_t i=0;i<5;i++) for(size_t j=0;j<5-(i+1);j++) for(size_t k=0;k<5-(i+j+2);k++) if(a[i][j][k]!=v++) rt=false;
        deallocate<T3, aMask3, false>(a, ext);
        check("dealloc_antisym3_balanced", rt && cardOk && live_arrays() == snap);
    }

    // ----- Per-group strict: SYMM={1,2,2} STRICT={0,1,1} (the compact-residual
    // shape -- dense freed axis, strict residual pair). total = 2*(3+2+1+0) = 12.
    {
        static const size_t ext[3] = {2, 4, 4};
        static constexpr const size_t symm[3]   = {1, 2, 2};
        static constexpr const size_t strict[3] = {0, 1, 1};
        using T3 = promote<double, 3>::type;
        size_t snap = live_arrays();
        size_t card = count_leaves_strict<T3, symm, strict>(ext);
        T3 a = allocate_strict<T3, symm, strict>(ext);
        double v = 0; bool rt = true;
        for (size_t i=0;i<2;i++) for(size_t j=0;j<4;j++) for(size_t k=0;k<4-(j+1);k++) a[i][j][k]=v++;
        bool cardOk = (card == 12 && v == 12);
        v = 0;
        for (size_t i=0;i<2;i++) for(size_t j=0;j<4;j++) for(size_t k=0;k<4-(j+1);k++) if(a[i][j][k]!=v++) rt=false;
        deallocate_strict<T3, symm, strict>(a, ext);
        check("dealloc_strict_mixed_balanced", rt && cardOk && live_arrays() == snap);
    }

    // ----- Degenerate total==0: strict rank 3 with extent < rank (C(2,3)=0).
    // allocate still makes a 1-element sentinel pool, but with no leaves there is
    // no [0] spine to walk, so deallocate frees the skeleton rows and leaks that
    // one element BY DESIGN. Requirement: no crash, and the leak is exactly the
    // sentinel (not any skeleton row).
    {
        static const size_t ext[3] = {2, 2, 2};
        static constexpr const size_t aMask3[3] = {1, 1, 1};
        using T3 = promote<double, 3>::type;
        size_t snap = live_arrays();
        size_t tsnap = total_arrays();
        size_t card = count_leaves<T3, aMask3, false>(ext);
        T3 a = allocate<T3, aMask3, false>(ext);
        deallocate<T3, aMask3, false>(a, ext);
        size_t leaked = live_arrays() - snap;
        // total_arrays() proves blocks were really allocated, so "leaked <= 1"
        // cannot pass vacuously.
        check("dealloc_degenerate_zero_total", card == 0 && total_arrays() > tsnap && leaked <= 1);
    }

    // ----- ONE block of pointer rows (gap G1155): from rank 2 an array is two
    // heap blocks, and that block holds exactly the pointers of the rows, depth
    // first: a row starts where the previous one ended, and the last ends at
    // count_rows. `span(d, seed)` is a row's length, `next(d, i, seed)` its
    // child's seed -- written out here per layout, not read from the header.
    {
        size_t blocks = 0;
        const size_t snap = live_arrays();
        auto two = [&](const char* name, bool rowsOk) { check(name, rowsOk && blocks == 2 && live_arrays() == snap); };
        {
            static const size_t ext[3] = {50, 4, 4};   // 6.4 KB: under what the pool cache keeps
            using T3 = promote<double, 3>::type;
            const size_t t0 = total_arrays();
            T3 a = allocate<T3, nullptr>(ext);
            blocks = total_arrays() - t0;
            double* const* at = reinterpret_cast<double* const*>(a + 50);
            bool ok = count_rows<T3, nullptr, nullptr, true>(ext) == 50 + 200;
            for (size_t i=0;i<50;i++) { if (a[i] != at + 4*i) ok = false; for (size_t j=0;j<4;j++) if (a[i][j] != &a[0][0][0] + 16*i + 4*j) ok = false; }
            deallocate<T3, nullptr>(a, ext);
            two("rows_dense3_one_block", ok);
        }
        {
            static const size_t ext[4] = {3, 2, 5, 2};
            using T4 = promote<int64_t, 4>::type;
            const size_t t0 = total_arrays();
            T4 a = allocate<T4, nullptr>(ext);
            blocks = total_arrays() - t0;
            bool ok = count_rows<T4, nullptr, nullptr, true>(ext) == 3 + 6 + 30;
            const char* at = reinterpret_cast<const char*>(a + 3);
            for (size_t i=0;i<3;i++) {
                if (reinterpret_cast<const char*>(a[i]) != at) ok = false;
                at += 2 * sizeof(void*);
                for (size_t j=0;j<2;j++) { if (reinterpret_cast<const char*>(a[i][j]) != at) ok = false; at += 5 * sizeof(void*); }
            }
            deallocate<T4, nullptr>(a, ext);
            two("rows_dense4_one_block", ok && at == reinterpret_cast<const char*>(a) + 39 * sizeof(void*));
        }
        {
            static const size_t ext[3] = {4, 4, 4};
            static constexpr const size_t symm[3] = {1, 1, 1};
            using T3 = promote<double, 3>::type;
            const size_t t0 = total_arrays();
            T3 a = allocate<T3, symm>(ext);
            blocks = total_arrays() - t0;
            double* const* at = reinterpret_cast<double* const*>(a + 4);
            bool ok = count_rows<T3, symm, nullptr, true>(ext) == 4 + (4 + 3 + 2 + 1);
            for (size_t i=0;i<4;i++) { if (a[i] != at) ok = false; at += 4 - i; }
            deallocate<T3, symm>(a, ext);
            two("rows_sym3_one_block", ok);
        }
        {
            static const size_t ext[3] = {5, 5, 5};
            static constexpr const size_t mask[3] = {1, 1, 1};
            using T3 = promote<double, 3>::type;
            const size_t t0 = total_arrays();
            T3 a = allocate<T3, mask, false>(ext);
            blocks = total_arrays() - t0;
            double* const* at = reinterpret_cast<double* const*>(a + 5);
            bool ok = count_rows<T3, mask, nullptr, false>(ext) == 5 + (4 + 3 + 2 + 1 + 0);
            for (size_t i=0;i<5;i++) { if (a[i] != at) ok = false; at += 4 - i; }
            deallocate<T3, mask, false>(a, ext);
            two("rows_antisym3_one_block", ok);
        }
        {
            // a strict pair, then a dense axis; and a dense axis, then a strict pair
            static const size_t ext[3] = {4, 4, 3}, ext2[3] = {2, 4, 4};
            static constexpr const size_t symm[3] = {1, 1, 2}, strict[3] = {1, 1, 0};
            static constexpr const size_t symm2[3] = {1, 2, 2}, strict2[3] = {0, 1, 1};
            using T3 = promote<double, 3>::type;
            size_t t0 = total_arrays();
            T3 a = allocate_strict<T3, symm, strict>(ext);
            blocks = total_arrays() - t0;
            double* const* at = reinterpret_cast<double* const*>(a + 4);
            bool ok = count_rows<T3, symm, strict, true>(ext) == 4 + (3 + 2 + 1 + 0);
            for (size_t i=0;i<4;i++) { if (a[i] != at) ok = false; at += 3 - i; }
            deallocate_strict<T3, symm, strict>(a, ext);
            two("rows_strict_pair_then_dense_one_block", ok);
            t0 = total_arrays();
            T3 b = allocate_strict<T3, symm2, strict2>(ext2);
            blocks = total_arrays() - t0;
            ok = count_rows<T3, symm2, strict2, true>(ext2) == 2 + 8
                 && b[0] == reinterpret_cast<double* const*>(b + 2) && b[1] == b[0] + 4;
            deallocate_strict<T3, symm2, strict2>(b, ext2);
            two("rows_dense_then_strict_pair_one_block", ok);
        }
        {
            // an axis of length 0 in the middle, or first, has no rows below it
            static const size_t mid[3] = {3, 0, 4}, first[3] = {0, 3, 4}, last[3] = {3, 4, 0};
            using T3 = promote<double, 3>::type;
            check("rows_empty_axis_counts", count_rows<T3, nullptr, nullptr, true>(mid) == 3
                  && count_rows<T3, nullptr, nullptr, true>(first) == 0 && count_rows<T3, nullptr, nullptr, true>(last) == 15);
        }
    }

    // ----- Aliasing guard: allocate, free, allocate the SAME shape again. If the
    // teardown had freed the leaf rows (pool slices), the heap would be corrupt
    // and the second skeleton would alias live blocks; a full write/read sweep of
    // the reused array is what catches it.
    {
        static const size_t ext[2] = {4, 5};
        using T2 = promote<double, 2>::type;
        size_t snap = live_arrays();
        T2 a = allocate<T2, nullptr>(ext);
        for (size_t i=0;i<4;i++) for(size_t j=0;j<5;j++) a[i][j]=(double)(i*5+j);
        deallocate<T2, nullptr>(a, ext);
        T2 b = allocate<T2, nullptr>(ext);
        bool rt = true;
        for (size_t i=0;i<4;i++) for(size_t j=0;j<5;j++) b[i][j]=(double)(100+i*5+j);
        for (size_t i=0;i<4;i++) for(size_t j=0;j<5;j++) if(b[i][j]!=(double)(100+i*5+j)) rt=false;
        // the reused pool must still be one contiguous span
        bool contig = (&b[1][0] == &b[0][0] + 5) && (&b[3][0] == &b[0][0] + 15);
        deallocate<T2, nullptr>(b, ext);
        check("dealloc_realloc_heap_intact", rt && contig && live_arrays() == snap);
    }

    // =======================================================================
    // Teardown: ragged / compound (the NON-dense layouts)
    // =======================================================================
    //
    // (5) OWNERSHIP -- each routine frees exactly the blocks its documented
    // producer allocated, and NOTHING it borrowed.
    //
    // The dense tests above could assert "the counter returns to its snapshot"
    // because allocate<> owns everything it touches. Here that assertion would
    // be actively WRONG for most shapes: a shape-preserving ragged map borrows
    // its input's lens/offsets/extents, a compound map borrows its input's
    // index, and every prefix view borrows the parent's data buffer. So each
    // block below allocates the borrowed part DELIBERATELY on the heap, frees
    // only the owned part, and asserts the counter lands on
    // `snapshot + <borrowed blocks>` -- a plain return-to-snapshot would mean
    // the teardown over-freed. The borrowed part is then released explicitly to
    // bring the counter home, which also proves it was still a live block.

    // ----- Owning ragged storage: fresh pool + fresh row table over BORROWED
    // lens/offsets/extents (the shape-preserving elementwise-map output).
    {
        const size_t nrows = 4;
        const size_t rowLens[4] = {3, 1, 4, 2};
        size_t snap = live_arrays();
        // The three tables stand in for metadata the producer SHARES with its
        // input. On the heap here only so the counter can witness that the
        // storage teardown leaves them alone.
        size_t* lens = new size_t[nrows];
        size_t* offs = new size_t[nrows + 1];
        size_t* ext  = new size_t[1];
        ext[0] = nrows; offs[0] = 0;
        for (size_t i = 0; i < nrows; i++) { lens[i] = rowLens[i]; offs[i + 1] = offs[i] + rowLens[i]; }
        const size_t total = offs[nrows];

        double* pool  = new double[total];
        double** rows = new double*[nrows];
        for (size_t g = 0; g < nrows; g++) rows[g] = pool + offs[g];
        Ragged<double> r = { rows, ext, lens, offs };
        double v = 0; bool rt = true;
        for (size_t g = 0; g < nrows; g++) for (size_t k = 0; k < lens[g]; k++) r[g][k] = v++;
        v = 0;
        for (size_t g = 0; g < nrows; g++) for (size_t k = 0; k < r.lens[g]; k++) if (r[g][k] != v++) rt = false;
        bool rowsContig = (&r[1][0] == &r[0][0] + 3) && (&r[3][0] == &r[0][0] + 8);

        deallocate_ragged(r, pool);
        // Exactly the three borrowed tables survive, still readable and correct.
        bool kept = (live_arrays() == snap + 3);
        bool tablesIntact = (ext[0] == nrows && lens[2] == 4 && offs[nrows] == total && total == 10);
        check("dealloc_ragged_storage_shared_tables_kept",
              rt && rowsContig && kept && tablesIntact && r.data == nullptr);

        deallocate_ragged_tables(lens, offs, ext);
        check("dealloc_ragged_tables_balanced", live_arrays() == snap);
    }

    // ----- Ragged aliasing guard: free, then rebuild the SAME shape and sweep
    // it. If the teardown had freed the ROWS individually (they are pool
    // slices, not blocks) the heap would be corrupt and the second pool would
    // alias live storage -- the write/read sweep is what surfaces it.
    {
        static const size_t lens2[3]  = {2, 3, 1};
        static const size_t offs2[4]  = {0, 2, 5, 6};
        static const size_t ext2[1]   = {3};
        size_t snap = live_arrays();
        for (int pass = 0; pass < 2; pass++) {
            double* pool  = new double[6];
            double** rows = new double*[3];
            for (size_t g = 0; g < 3; g++) rows[g] = pool + offs2[g];
            Ragged<double> r = { rows, ext2, lens2, offs2 };
            for (size_t g = 0; g < 3; g++) for (size_t k = 0; k < lens2[g]; k++) r[g][k] = (double)(pass * 100 + offs2[g] + k);
            bool ok = true;
            for (size_t g = 0; g < 3; g++) for (size_t k = 0; k < lens2[g]; k++)
                if (r[g][k] != (double)(pass * 100 + offs2[g] + k)) ok = false;
            if (!ok) { check("dealloc_ragged_realloc_heap_intact", false); break; }
            deallocate_ragged(r, pool);
            if (pass == 1) check("dealloc_ragged_realloc_heap_intact", live_arrays() == snap);
        }
    }

    // ----- Per-row-owned jagged rows (the group_by layout): each row its own
    // block, so the table alone is not enough. Includes a zero-length row,
    // which is a real `new double[0]` block the walk must still visit.
    {
        const size_t ng = 3;
        const size_t sz[3] = {2, 0, 5};
        size_t snap = live_arrays();
        double** rows = new double*[ng];
        for (size_t g = 0; g < ng; g++) rows[g] = new double[sz[g]];
        double v = 0; bool rt = true;
        for (size_t g = 0; g < ng; g++) for (size_t k = 0; k < sz[g]; k++) rows[g][k] = v++;
        v = 0;
        for (size_t g = 0; g < ng; g++) for (size_t k = 0; k < sz[g]; k++) if (rows[g][k] != v++) rt = false;
        bool allocated = (live_arrays() == snap + 4);   // table + 3 rows
        deallocate_ragged_rows_owned(rows, ng);
        check("dealloc_ragged_rows_owned_balanced", rt && allocated && live_arrays() == snap);
    }

    // ----- Owning compound: fresh compact buffer AND a freshly built index
    // (`compound(dense, mask)` / the provider compound read). Both must go,
    // and the index must go through its VIRTUAL destructor.
    //
    // Mask over a 3x4 grid, present cells (0,0) (0,3) (1,1) (1,2) (2,0), so
    // cardinality 5 and the lex-sorted rank order is exactly that listing.
    {
        std::array<size_t, 2> ext = {3, 4};
        std::vector<bool> mask(12, false);
        mask[0] = mask[3] = mask[5] = mask[6] = mask[8] = true;
        size_t snap = live_arrays();
        size_t csnap = g_live_cidx;
        auto* idx = new counted_cidx<2>("owning", ext, mask);
        bool cardOk = (idx->cardinality == 5);
        Compound<double, 2> c = { new double[idx->cardinality], idx, 1 };
        for (size_t r = 0; r < idx->cardinality; r++) c.data[r] = (double)(r + 1);
        bool rt = (c({0,0}) == 1 && c({0,3}) == 2 && c({1,1}) == 3 && c({1,2}) == 4 && c({2,0}) == 5);
        bool live = (g_live_cidx == csnap + 1);
        deallocate_compound(c);
        check("dealloc_compound_balanced",
              cardOk && rt && live && live_arrays() == snap && g_live_cidx == csnap
              && c.data == nullptr && c.idx == nullptr);
    }

    // ----- Compound map output: owns its buffer, SHARES the input's index.
    // Freeing the index here would leave the input holding a dangler, so the
    // counter must land on snapshot + the still-live input.
    {
        std::array<size_t, 2> ext = {3, 4};
        std::vector<bool> mask(12, false);
        mask[0] = mask[3] = mask[5] = mask[6] = mask[8] = true;
        size_t snap = live_arrays();
        size_t csnap = g_live_cidx;
        auto* idx = new counted_cidx<2>("shared", ext, mask);
        Compound<double, 2> in = { new double[idx->cardinality], idx, 1 };
        for (size_t r = 0; r < idx->cardinality; r++) in.data[r] = (double)(r + 1);
        // The map output: fresh buffer, borrowed idx + trailing_stride.
        Compound<double, 2> out = { new double[in.idx->cardinality * in.trailing_stride], in.idx, in.trailing_stride };
        for (size_t r = 0; r < out.idx->cardinality; r++) out.data[r] = in.data[r] * 10;
        bool rt = (out({1,2}) == 40 && out({2,0}) == 50);
        deallocate_compound_shared_index(out);
        // Input untouched: its buffer AND its index are still live.
        bool inputAlive = (live_arrays() == snap + 1) && (g_live_cidx == csnap + 1)
                          && in({1,1}) == 3 && in.idx->cardinality == 5;
        deallocate_compound(in);
        check("dealloc_compound_shared_index_keeps_input",
              rt && inputAlive && out.data == nullptr && out.idx == idx
              && live_arrays() == snap && g_live_cidx == csnap);
    }

    // =======================================================================
    // Sparse (explicit key enumeration): construction order, hash lookups,
    // duplicate rejection, the gather trio, and teardown balance.
    // =======================================================================

    // ----- Given-order preservation + linearize/unhash round-trip. The keys
    // are deliberately NOT in lex order: a sorted implementation would rank
    // them differently, so every check below pins insertion-order semantics.
    {
        size_t snap = live_arrays();
        size_t csnap = g_live_cidx;
        std::vector<std::array<size_t, 2>> keys = { {5,1}, {0,3}, {2,2}, {0,0} };
        auto* idx = new counted_sidx<2>("order", keys);
        bool cardOk = (idx->cardinality == 4);
        bool orderOk = true;
        for (size_t r = 0; r < keys.size(); r++)
            if (idx->unhash(r) != keys[r] || idx->linearize(keys[r]) != r) orderOk = false;
        bool presentOk = idx->present({2,2}) && !idx->present({1,1});
        // Missing key: unordered_map::at throws -- the runtime contract for a
        // full-tuple read of an absent key.
        bool throws = false;
        try { (void)idx->linearize({9,9}); } catch (const std::out_of_range&) { throws = true; }
        Sparse<double, 2> s = { new double[idx->cardinality], idx, 1 };
        for (size_t r = 0; r < idx->cardinality; r++) s.data[r] = (double)(r + 1);
        bool rt = (s({5,1}) == 1 && s({0,3}) == 2 && s({2,2}) == 3 && s({0,0}) == 4);
        deallocate_sparse(s);
        check("sparse_given_order_and_lookup",
              cardOk && orderOk && presentOk && throws && rt
              && s.data == nullptr && s.idx == nullptr
              && live_arrays() == snap && g_live_cidx == csnap);
    }

    // ----- Duplicate key: the rank<->tuple bijection would be ill-defined, so
    // construction must throw rather than silently drop the second entry.
    {
        bool threw = false;
        try {
            std::vector<std::array<size_t, 2>> dup = { {1,2}, {0,0}, {1,2} };
            sparse_index_t<2> bad("dup", std::move(dup));
        } catch (const std::runtime_error&) { threw = true; }
        check("sparse_duplicate_key_throws", threw);
    }

    // ----- Sparse map output: owns its buffer, SHARES the input's index
    // (identical key set by construction) -- mirror of the compound case.
    {
        size_t snap = live_arrays();
        size_t csnap = g_live_cidx;
        std::vector<std::array<size_t, 2>> keys = { {3,0}, {1,1}, {0,2} };
        auto* idx = new counted_sidx<2>("sshared", keys);
        Sparse<double, 2> in = { new double[idx->cardinality], idx, 1 };
        for (size_t r = 0; r < idx->cardinality; r++) in.data[r] = (double)(r + 1);
        Sparse<double, 2> out = { new double[in.idx->cardinality * in.trailing_stride], in.idx, in.trailing_stride };
        for (size_t r = 0; r < out.idx->cardinality; r++) out.data[r] = in.data[r] * 10;
        bool rt = (out({1,1}) == 20 && out({0,2}) == 30);
        deallocate_sparse_shared_index(out);
        bool inputAlive = (live_arrays() == snap + 1) && (g_live_cidx == csnap + 1)
                          && in({3,0}) == 1 && in.idx->cardinality == 3;
        deallocate_sparse(in);
        check("dealloc_sparse_shared_index_keeps_input",
              rt && inputAlive && out.data == nullptr && out.idx == idx
              && live_arrays() == snap && g_live_cidx == csnap);
    }

    // ----- Gather, residual rank >= 2: pin the MIDDLE axis of a rank-3 key
    // set (never a prefix). Matches must come out in parent KEY order (which
    // is not lex order here), each keeping its free-axis coordinates, and the
    // residual owns buffer + sub-index (full deallocate_sparse).
    {
        size_t snap = live_arrays();
        size_t csnap = g_live_cidx;
        std::vector<std::array<size_t, 3>> keys = {
            {4,7,1}, {0,7,2}, {4,0,1}, {1,7,0}, {0,0,0}
        };
        auto* pidx = new counted_sidx<3>("sgparent", keys);
        Sparse<double, 3> P = { new double[pidx->cardinality], pidx, 1 };
        for (size_t r = 0; r < pidx->cardinality; r++) P.data[r] = (double)(r + 10);
        // Pin axis 1 == 7: survivors are ranks 0, 1, 3 in that order.
        auto R = make_partial_sparse_gather<double, 3, 1>(
                     P, std::array<size_t, 1>{7}, std::array<size_t, 1>{1});
        bool gathered = (R.idx->cardinality == 3)
                        && R.idx->unhash(0) == std::array<size_t,2>{4,1}
                        && R.idx->unhash(1) == std::array<size_t,2>{0,2}
                        && R.idx->unhash(2) == std::array<size_t,2>{1,0}
                        && R({4,1}) == 10 && R({0,2}) == 11 && R({1,0}) == 13
                        && R.data != P.data;
        R({4,1}) = 99;                              // a copy: parent must not move
        bool isCopy = (P.data[0] == 10);
        deallocate_sparse(R);
        bool parentIntact = (live_arrays() == snap + 1) && P({0,0,0}) == 14;
        deallocate_sparse(P);
        check("dealloc_sparse_gather_balanced",
              gathered && isCopy && parentIntact
              && live_arrays() == snap && g_live_cidx == csnap);
    }

    // ----- Gather, residual rank == 1: values of the matching entries in key
    // order; owns buffer + extent (two blocks).
    {
        size_t snap = live_arrays();
        size_t csnap = g_live_cidx;
        std::vector<std::array<size_t, 2>> keys = { {5,1}, {0,3}, {2,1}, {0,0} };
        auto* idx = new counted_sidx<2>("sgd", keys);
        Sparse<double, 2> S = { new double[idx->cardinality], idx, 1 };
        for (size_t r = 0; r < idx->cardinality; r++) S.data[r] = (double)(r + 1);
        size_t vsnap = live_arrays();
        // Pin axis 1 == 1: survivors are ranks 0 and 2 -> values 1, 3.
        Array<double, 1> gd = make_sparse_gather_dense<double, 2, 1>(
                                  S, std::array<size_t, 1>{1}, std::array<size_t, 1>{1});
        bool copied = (gd.extents[0] == 2) && gd[0] == 1 && gd[1] == 3
                      && (gd.data != S.data) && (live_arrays() == vsnap + 2);
        deallocate_gather_dense(gd);
        bool parentIntact = (live_arrays() == vsnap) && S({2,1}) == 3;
        deallocate_sparse(S);
        check("dealloc_sparse_gather_dense_balanced",
              copied && parentIntact && gd.data == nullptr
              && live_arrays() == snap && g_live_cidx == csnap);
    }

    // ----- Gather, residual rank == 1 WITH a trailing dim: each match copies
    // its whole trailing block; pool + row table + extents (three blocks),
    // torn down by the same deallocate_gather_dense_trail as the compound
    // twin (identical result shape).
    {
        size_t snap = live_arrays();
        size_t csnap = g_live_cidx;
        std::vector<std::array<size_t, 2>> keys = { {5,1}, {0,3}, {2,1}, {0,0} };
        auto* idx = new counted_sidx<2>("sgdt", keys);
        const size_t trail = 3;
        Sparse<double, 2> S = { new double[idx->cardinality * trail], idx, trail };
        for (size_t r = 0; r < idx->cardinality * trail; r++) S.data[r] = (double)r;
        size_t vsnap = live_arrays();
        Array<double, 2> gt = make_sparse_gather_dense_trail<double, 2, 1>(
                                  S, std::array<size_t, 1>{1}, std::array<size_t, 1>{1});
        // Survivors are ranks 0 and 2; trailing blocks [0,1,2] and [6,7,8].
        bool copied = (gt.extents[0] == 2 && gt.extents[1] == trail)
                      && gt[0][0] == 0 && gt[0][2] == 2 && gt[1][0] == 6 && gt[1][2] == 8
                      && (&gt[1][0] == &gt[0][0] + trail)
                      && (live_arrays() == vsnap + 3);
        deallocate_gather_dense_trail(gt);
        bool parentIntact = (live_arrays() == vsnap) && S.data[6] == 6;
        deallocate_sparse(S);
        check("dealloc_sparse_gather_dense_trail_balanced",
              copied && parentIntact && gt.data == nullptr
              && live_arrays() == snap && g_live_cidx == csnap);
    }

    // ----- Empty gather (no key matches the pin): sentinel-buffer behavior
    // must match the compound gathers -- extent 0, no crash, balanced teardown
    // for the RR>=2 case (its 1-slot sentinel buffer IS handed to
    // deallocate_sparse, unlike the trail case's unrecoverable pool).
    {
        size_t snap = live_arrays();
        size_t csnap = g_live_cidx;
        std::vector<std::array<size_t, 3>> keys = { {0,0,0}, {1,1,1} };
        auto* pidx = new counted_sidx<3>("sempty", keys);
        Sparse<double, 3> P = { new double[pidx->cardinality], pidx, 1 };
        P.data[0] = 7; P.data[1] = 8;
        auto R = make_partial_sparse_gather<double, 3, 1>(
                     P, std::array<size_t, 1>{9}, std::array<size_t, 1>{1});
        bool empty = (R.idx->cardinality == 0);
        deallocate_sparse(R);
        bool parentIntact = (P.data[0] == 7 && P.data[1] == 8) && (live_arrays() == snap + 1);
        deallocate_sparse(P);
        check("dealloc_sparse_gather_empty_balanced",
              empty && parentIntact
              && live_arrays() == snap && g_live_cidx == csnap);
    }

    run_canon_offset_tests();
    run_pool_cache_tests();

    printf("ALLOC TESTS: %d/%d passed\n", g_pass, g_total);
    return (g_pass == g_total) ? 0 : 1;
}

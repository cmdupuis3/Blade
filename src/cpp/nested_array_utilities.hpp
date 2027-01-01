#pragma once
// nested_array_utilities.hpp
// Blade DSL Runtime Support Library

#include <algorithm>
#include <complex>     // for std::complex / std::conj (conj_scalar, conjugate_pool)
#include <cstddef>
#include <functional>
#include <memory>  // row_table
#include <tuple>
#include <type_traits>
#include <utility>  // for std::index_sequence_for
// BLADE_RESTRICT / BLADE_IVDEP. Included from here (rather than left to the
// generated program's include list) because EVERY generated .cpp reaches this
// header, through one include list or the other, before any emitted loop nest
// -- and so do the standalone cpp/*_tests.cpp harnesses.
#include "blade_portability.hpp"
#include <cstdio>
// A library build (blade_library.hpp, included ahead of this header) keeps a ledger of each call's
// array blocks; one that outlives its call leaves the ledger here. A program has no ledger.
#ifndef BLADE_LIB_PARK
#define BLADE_LIB_PARK(p) ((void)0)
#define BLADE_LIB_UNPARK(p) ((void)0)
#endif
#include <new>
#if defined(BLADE_POOL_CAPACITY_DIAGNOSTICS) && BLADE_POOL_CAPACITY_DIAGNOSTICS
#include "blade_pool_capacity.hpp"
#endif

// ---------------------------------------------------------------------------
// blade_pool -- the retained-block cache behind every scalar pool allocate<>
// makes (bench/notes/microkernel-sketches-review.md M1; plan S7 / 4.5a).
//
// WHY. The UCRT/NT heap hands a freed block of a few hundred KB back to the
// OS, so the next allocation of the same size demand-faults every page again.
// A time-stepping recursive array allocates and frees the same handful of
// row-sized temporaries on every step (bench recur: 8 x 160 KB per step, ~29.5
// faults per allocation, ~91k faults, most of the 117-134 ms), and an isolated
// probe with the buffers kept was 6x faster. Keeping a few freed pools
// COMMITTED and handing one back to the next allocation of the SAME element
// type and cell count removes those faults without changing what any program
// computes.
//
// CONTRACT (what keeps it exact-arithmetic and ownership-neutral):
//   * exact-size reuse only: a pool is handed back to a request for the same
//     element type and the same cell count it was released with. The released
//     count is the one allocate<> passed (`total > 0 ? total : 1`), recomputed
//     by deallocate<> from the same extents, so a hit is never smaller than
//     the request;
//   * contents are NOT cleared, of a fresh block or a kept one, and neither
//     are std::complex cells (fresh_block, below; gap G1312): every cell the language promises a
//     value for is an explicit store in the emitted code (the same contract
//     the LLVM lane's blade_alloc_cells lives by);
//   * new[] / delete[] pairing is kept per type: a cached block is a live
//     `new T[cells]` array, handed out again as that T, and finally released
//     with that T's delete[] (a typed deleter rides each slot);
//   * arithmetic element types and std::complex of a floating type only
//     (`cacheable<T>` below); other class types are never cached. Complex
//     pools are cached because leaving them to the heap is what made
//     examples/09_qg_atmosphere SLOWER with the cache: its 64 KB complex
//     temporaries went to the UCRT heap (~10 us per new/free above 16 KB, 40%
//     of the run without any cache), and the real blocks the cache pinned
//     between them fragmented that heap (60% of the run) -- 6.6 s uncached,
//     9.8 s caching reals only, 3.6 s caching both;
//   * blocks of 16 KB .. 32 MB; at most 16 slots and 64 MB per THREAD, one
//     budget across all element types (oldest slot evicted first). Both
//     numbers are measured policy (review section 4.4), not semantics -- the
//     DEFAULT; the opt-in BLADE_POOL_RETAIN arm raises both (see kMaxBlock);
//   * per-thread (thread_local): no locking, and a block freed on another
//     thread simply lands in that thread's cache (any thread may delete[] a
//     new[] block). A thread's cache is freed at thread exit; after that the
//     thread's releases go straight to delete[];
//   * OFF under BLADE_POOL_CACHE_OFF (Build.fs passes it to every memcheck
//     compile: a cached free is invisible to the leak counter) and under any
//     AddressSanitizer build (a cached free would hide a use-after-free).
//
// BLADE_POOL_CACHE_STATS=1 (test builds only) counts fresh / reused / retained
// blocks process-wide and prints one `[blade-pool] ...` line on stderr at exit.
//
// SMALL BLOCKS (gap G677; opt-in: BLADE_POOL_RETAIN=small or <policy>+small
// writes `#define BLADE_POOL_SMALL 1`). A 3 x 3 result costs two heap blocks,
// its cells and its row table, and the band above never holds either. Under
// this arm a second per-thread cache keeps freed blocks of 2 to 64 elements
// (512 B at most), pools and row tables alike, eight per length. The contract
// is the one above: exact length, one cache per element type (`T*` is a type
// of its own), a block is a live `new T[n]`, no cell is cleared.
// Lengths 0 and 1 stay out: deallocate<> releases an EMPTY rank-1 array with
// count 1, so a count of 1 does not prove that the block holds a cell. OFF
// wherever the cache is off, and under the capacity diagnostics, which count
// native allocations.
//
// WHERE A FRESH BLOCK LIES (gap G1311). glibc's new[] answers an address at 16
// modulo 64, so every second 32-byte access of a loop over the block crosses a
// cache line: 1.4x the time in L1, 1.2x in L2. A block of BLADE_POOL_ALIGN_MIN
// bytes and more therefore starts on a line. (aligned_alloc costs about 17 ns
// more a call; at 4 KB one pass over the cells has earned it, and from 1 KB on a
// kept block earns it over its uses, so that is where it starts with the middle
// band.) A block of
// BLADE_POOL_HUGE_MIN bytes and more also asks for huge pages: writing a fresh
// 5 to 12 MB block takes 0.8x the time, below 2 MB it takes longer. The
// kernel honours that where /sys/kernel/mm/transparent_hugepage/enabled reads
// `madvise` or `always`; under `never` the call does nothing. Only pages the
// program touches become resident.
//
// HOW. Pools and the raw buffers of emitted code are released by a plain
// delete[] in many places, some of which do not know the size. So nothing here
// is special about a pool: a generated program REPLACES the global operator
// new[] and delete[] (BLADE_POOL_NEW_OPERATORS, which blade_run_record.hpp
// expands once a program), as the standard lets it, with malloc or
// aligned_alloc on one side and free on the other. Every array of the program
// is placed by it. Linux only: on Windows free() does not take an aligned block
// back, so every array there would have to come from _aligned_malloc. The
// compiler writes the two numbers when BLADE_POOL_ALIGN / BLADE_POOL_HUGE say
// other than the default; 0 = off. Off under the capacity diagnostics, and
// wherever the cache is off: those builds watch new[].
// ---------------------------------------------------------------------------
#if defined(__SANITIZE_ADDRESS__)
#  ifndef BLADE_POOL_CACHE_OFF
#    define BLADE_POOL_CACHE_OFF 1
#  endif
#elif defined(__has_feature)
#  if __has_feature(address_sanitizer)
#    ifndef BLADE_POOL_CACHE_OFF
#      define BLADE_POOL_CACHE_OFF 1
#    endif
#  endif
#endif
#if defined(BLADE_POOL_SMALL) && BLADE_POOL_SMALL \
    && !(defined(BLADE_POOL_CACHE_OFF) && BLADE_POOL_CACHE_OFF) \
    && !(defined(BLADE_POOL_CAPACITY_DIAGNOSTICS) && BLADE_POOL_CAPACITY_DIAGNOSTICS)
#  define BLADE_POOL_SMALL_ON 1
#else
#  define BLADE_POOL_SMALL_ON 0
#endif
// THE MIDDLE BAND (gap G1316): freed blocks of 1 KB up to the 16 KB where the band above begins are kept too, in slots of
// their own, so that small temporaries never push out a large one: at most 16 blocks, 256 KB, a thread. glibc's malloc and
// free cost 18 to 35 ns a pair there, as much as the loop that fills such a block. The same contract, and off wherever the
// cache is off, and under the capacity diagnostics. BLADE_POOL_MID=0 writes the define that turns it off.
#ifndef BLADE_POOL_MID_MIN
#  define BLADE_POOL_MID_MIN 1024
#endif
#if BLADE_POOL_MID_MIN && !(defined(BLADE_POOL_CACHE_OFF) && BLADE_POOL_CACHE_OFF) \
    && !(defined(BLADE_POOL_CAPACITY_DIAGNOSTICS) && BLADE_POOL_CAPACITY_DIAGNOSTICS)
#  define BLADE_POOL_MID_ON 1
#else
#  define BLADE_POOL_MID_ON 0
#endif
// (a kept block earns its alignment over its uses, so the middle band is aligned from its start)
#ifndef BLADE_POOL_ALIGN_MIN
#  if BLADE_POOL_MID_ON
#    define BLADE_POOL_ALIGN_MIN 1024
#  else
#    define BLADE_POOL_ALIGN_MIN 4096
#  endif
#endif
#ifndef BLADE_POOL_HUGE_MIN
#  define BLADE_POOL_HUGE_MIN 4194304
#endif
#if defined(__linux__) && !defined(__CUDACC__) && (BLADE_POOL_ALIGN_MIN || BLADE_POOL_HUGE_MIN) \
    && !(defined(BLADE_POOL_CACHE_OFF) && BLADE_POOL_CACHE_OFF) \
    && !(defined(BLADE_POOL_CAPACITY_DIAGNOSTICS) && BLADE_POOL_CAPACITY_DIAGNOSTICS)
#  define BLADE_POOL_PLACED 1
#include <cstdint>
#include <cstdlib>
// madvise under a name of our own: <sys/mman.h> would put its names beside the program's functions.
extern "C" int blade_sys_madvise(void*, size_t, int) noexcept __asm__("madvise");
// The sized and the nothrow forms of the library call these.
#  define BLADE_POOL_NEW_OPERATORS \
    void* operator new[](std::size_t bytes) { return ::blade_pool::new_block(bytes); } \
    void operator delete[](void* p) noexcept { std::free(p); } \
    void operator delete[](void* p, std::size_t) noexcept { std::free(p); }
#else
#  define BLADE_POOL_PLACED 0
#  define BLADE_POOL_NEW_OPERATORS
#endif
#if defined(BLADE_POOL_CACHE_STATS) && BLADE_POOL_CACHE_STATS
#include <atomic>
#endif

// THE PER-WORKER WORKSPACE CENSUS (round 4 wave 3 A4, plan PM06), compiled
// in only when the program defines BLADE_WS_CENSUS (the compiler writes it
// under BLADE_WORKSPACE_CENSUS=1; the default build has no counter and no
// cost). While a threaded site is OPEN (blade_rr::ws_site_begin/_end, around
// the team), every pool this allocator hands out or takes back is counted
// against the calling OpenMP thread: allocations, bytes, live bytes and the
// thread's live high-water mark -- the scratch a worker holds at once. The
// run record (blade_run_record.hpp, `workspace`) reports it per site.
#if defined(BLADE_WS_CENSUS) && BLADE_WS_CENSUS
#include <atomic>
#if defined(_OPENMP)
#include <omp.h>
#endif
namespace blade_ws {
    constexpr int kMaxWorkers = 256;
    struct alignas(64) Worker { long long allocs; long long bytes; long long live; long long peak; };
    inline Worker workers[kMaxWorkers] = {};
    inline std::atomic<bool> open{false};
    inline int worker_id() {
#if defined(_OPENMP)
        return omp_get_thread_num();
#else
        return 0;
#endif
    }
    inline void on_alloc(size_t b) {
        if (!open.load(std::memory_order_relaxed)) return;
        const int w = worker_id();
        if (w < 0 || w >= kMaxWorkers) return;
        Worker& k = workers[w];
        k.allocs++; k.bytes += (long long)b; k.live += (long long)b;
        if (k.live > k.peak) k.peak = k.live;
    }
    inline void on_release(size_t b) {
        if (!open.load(std::memory_order_relaxed)) return;
        const int w = worker_id();
        if (w < 0 || w >= kMaxWorkers) return;
        workers[w].live -= (long long)b;
    }
}
#define BLADE_WS_ALLOC(b) ::blade_ws::on_alloc(b)
#define BLADE_WS_RELEASE(b) ::blade_ws::on_release(b)
#else
#define BLADE_WS_ALLOC(b) ((void)0)
#define BLADE_WS_RELEASE(b) ((void)0)
#endif
namespace blade_pool {

    // A request no address space holds: its cell count or its byte count does not fit. Found before the allocator is
    // asked, and said in the LLVM lane's words (blade_llvm_shim.c, blade_pool_bytes): BL8005.
    struct size_overflow : std::bad_alloc {
        const char* what() const noexcept override { return "allocation size overflow"; }
    };
    template<class T> inline void require_bytes_fit(size_t cells) {
        if (cells > ((size_t)-1 / 2) / sizeof(T)) throw size_overflow();
    }

    // Element types the cache may hold (see the CONTRACT above): arithmetic
    // types, and std::complex of a floating type.
    template<class T> struct cacheable : std::is_arithmetic<T> {};
    template<class F> struct cacheable<std::complex<F>> : std::is_floating_point<F> {};

#if BLADE_POOL_PLACED
    // What the program's operator new[] does (BLADE_POOL_NEW_OPERATORS, below): malloc for a small block; a large one starts
    // on a cache line, and a very large one asks for huge pages. free() takes each of them back, by the C standard.
    inline void* new_block(size_t bytes) {
        const bool huge = BLADE_POOL_HUGE_MIN && bytes >= size_t(BLADE_POOL_HUGE_MIN);
        void* p;
        if (huge || (BLADE_POOL_ALIGN_MIN && bytes >= size_t(BLADE_POOL_ALIGN_MIN))) {
            const size_t whole = (bytes + 63) & ~size_t(63);
            p = whole < bytes ? nullptr : std::aligned_alloc(64, whole);
        }
        else p = std::malloc(bytes ? bytes : 1);
        if (!p) throw std::bad_alloc();
        if (huge) {
            const uintptr_t page = 4096;   // a multiple of a larger page size is refused, and nothing is lost
            const uintptr_t lo = ((uintptr_t)p + page - 1) & ~(page - 1), hi = ((uintptr_t)p + bytes) & ~(page - 1);
            (void)blade_sys_madvise((void*)lo, hi - lo, 14 /* MADV_HUGEPAGE */);
        }
        return p;
    }
#endif
    // BLADE_POOL_POISON (a test instrument): each block is filled with NaN bytes before it is handed out, fresh or kept, so a
    // cell that the program reads and never wrote shows in its values.
#if defined(BLADE_POOL_POISON) && BLADE_POOL_POISON
    template<class T> inline T* handed_out(T* p, size_t cells) {
        if constexpr (cacheable<T>::value) {
            volatile unsigned char* b = reinterpret_cast<volatile unsigned char*>(p);
            for (size_t i = 0; i < cells * sizeof(T); i++) b[i] = 0xFF;
        }
        return p;
    }
#else
    template<class T> inline T* handed_out(T* p, size_t) { return p; }
#endif
    // A fresh pool, released by delete[]. No cell is initialized: `new std::complex<F>[n]` would
    // write zeros over the whole block, a pass the program's own stores repeat (gap G1312).
    template<class T> inline T* fresh_block(size_t cells) {
        if constexpr (std::is_arithmetic<T>::value || !cacheable<T>::value) return handed_out(new T[cells], cells);
        else return handed_out(static_cast<T*>(::operator new[](cells * sizeof(T))), cells);
    }

#if defined(BLADE_POOL_CACHE_STATS) && BLADE_POOL_CACHE_STATS
    // Process-wide counters (atomics: OpenMP workers allocate too).
    //   fresh    -- eligible-size allocations served by new[] (a miss)
    //   reused   -- eligible-size allocations served from the cache (a hit)
    //   retained -- releases kept in the cache instead of delete[]
    //   evicted  -- cached blocks delete[]d to make room or at thread exit
    struct Stats {
        std::atomic<long long> fresh{0}, reused{0}, retained{0}, evicted{0};
#if BLADE_POOL_MID_ON
        // the same four events for the middle band
        std::atomic<long long> mid_fresh{0}, mid_reused{0}, mid_retained{0}, mid_evicted{0};
#endif
#if BLADE_POOL_SMALL_ON
        // the same four events for the small-block cache, row tables included
        std::atomic<long long> small_fresh{0}, small_reused{0}, small_retained{0}, small_evicted{0};
#endif
        ~Stats() {
            std::fprintf(stderr, "[blade-pool] cache=%s fresh=%lld reused=%lld retained=%lld evicted=%lld\n",
#if defined(BLADE_POOL_CACHE_OFF) && BLADE_POOL_CACHE_OFF
                         "off",
#else
                         "on",
#endif
                         fresh.load(), reused.load(), retained.load(), evicted.load());
#if BLADE_POOL_MID_ON
            std::fprintf(stderr, "[blade-pool] mid fresh=%lld reused=%lld retained=%lld evicted=%lld\n",
                         mid_fresh.load(), mid_reused.load(), mid_retained.load(), mid_evicted.load());
#endif
#if BLADE_POOL_SMALL_ON
            std::fprintf(stderr, "[blade-pool] small fresh=%lld reused=%lld retained=%lld evicted=%lld\n",
                         small_fresh.load(), small_reused.load(), small_retained.load(), small_evicted.load());
#endif
        }
    };
    inline Stats g_stats;
#  define BLADE_POOL_COUNT(field) (::blade_pool::g_stats.field.fetch_add(1, std::memory_order_relaxed))
#else
#  define BLADE_POOL_COUNT(field) ((void)0)
#endif

    // Policy constants (bytes). kMaxBlock <= kBudget, so a block that passes
    // the size test always fits once the oldest slots are evicted.
    //
    // BLADE_POOL_RETAIN (round-3 A4, bench gap G52; default raised in round 4
    // wave 6, G185 (a)): the compiler writes `#define BLADE_POOL_MAX_BLOCK
    // <bytes>` / `BLADE_POOL_BUDGET <bytes>` at the top of the generated program
    // when it is set to anything but the default (1 / on = 64 MB / 96 MB, 0 / off
    // = the pre-wave-6 4 MB / 8 MB, or an explicit <maxMB>:<budgetMB> pair).
    // Without them the policy below (32 MB / 64 MB) is the default. Under the arm a released
    // pool up to the larger cap (recur's 48 MB trajectory, stencil's 24 MB
    // `lap`) stays committed until reuse, eviction or THREAD EXIT, so its
    // release leaves the timed region -- it is not less work, the budget is per
    // thread (T threads may retain T x kBudget), and the peak working set can
    // rise. BLADE_POOL_CACHE_OFF (memcheck / ASan) disables the cache under
    // either policy.
    constexpr size_t kMinBytes = size_t(16) << 10;   // below this the heap's front end keeps pages warm anyway
#if defined(BLADE_POOL_MAX_BLOCK) || defined(BLADE_POOL_BUDGET)
#  if !defined(BLADE_POOL_MAX_BLOCK) || !defined(BLADE_POOL_BUDGET)
#    error "BLADE_POOL_RETAIN: BLADE_POOL_MAX_BLOCK and BLADE_POOL_BUDGET are defined together"
#  endif
    constexpr size_t kMaxBlock = size_t(BLADE_POOL_MAX_BLOCK);
    constexpr size_t kBudget   = size_t(BLADE_POOL_BUDGET);
    constexpr bool kRetainArm  = true;
#else
    // default since round 4 wave 6 (G185 (a), the user's decision of
    // 2026-11-08, measured: bench pm08_churn, a 24 MB per-call temporary,
    // 0.199 -> 0.10 s; stencil mt8 peak WS 51.4 -> 51.6 MiB): a 32 MB block
    // is retained, 64 MB per thread; BLADE_POOL_RETAIN=0 restates the
    // pre-wave-6 4 MB / 8 MB as defines
    constexpr size_t kMaxBlock = size_t(32) << 20;   // a whole trajectory (48 MB) is still never retained
    constexpr size_t kBudget   = size_t(64) << 20;   // per thread, ALL element types together
    constexpr bool kRetainArm  = false;
#endif
    static_assert(kMaxBlock <= kBudget, "blade_pool: the largest retained block must fit the budget");
    constexpr size_t kSlots    = 16;
#if defined(BLADE_POOL_CAPACITY_DIAGNOSTICS) && BLADE_POOL_CAPACITY_DIAGNOSTICS
#if defined(BLADE_POOL_CACHE_OFF) && BLADE_POOL_CACHE_OFF
    constexpr bool kCapacityPolicySupported = true;
#else
    constexpr bool kCapacityPolicySupported = kBudget <= (std::numeric_limits<size_t>::max)() - kMaxBlock;
#endif
#endif

    // Is a pool of `cells` T's in the retained size band? (Overflow-safe: a
    // product that would overflow is far above kMaxBlock.)
    template<class T>
    constexpr bool eligible(size_t cells) {
        return cells >= kMinBytes / sizeof(T) && cells <= kMaxBlock / sizeof(T);
    }

    // The middle band: its first byte count (0 = off), and is a pool of `cells` T's in it?
    constexpr size_t kMidBytes = BLADE_POOL_MID_ON ? size_t(BLADE_POOL_MID_MIN) : 0;
    static_assert(kMidBytes < kMinBytes, "blade_pool: the middle band lies below the other");
    template<class T>
    constexpr bool mid_eligible(size_t cells) {
        return kMidBytes != 0 && cells >= (kMidBytes + sizeof(T) - 1) / sizeof(T) && cells < kMinBytes / sizeof(T);
    }

    // The largest block the small-block cache keeps, 0 when it is off (the run
    // record reports it).
    constexpr size_t kSmallBytes = BLADE_POOL_SMALL_ON ? 512 : 0;
#if BLADE_POOL_SMALL_ON
    static_assert(kSmallBytes < kMinBytes && (kMidBytes == 0 || kSmallBytes < kMidBytes), "blade_pool: the two retained size bands are disjoint");
    constexpr size_t kSmallDepth = 8;    // blocks kept per type and length
    // Elements of the longest block kept: 64, or 32 of a 16-byte type.
    template<class T> constexpr size_t small_cells() {
        return kSmallBytes / sizeof(T) < 64 ? kSmallBytes / sizeof(T) : size_t(64);
    }
    // One thread's freed blocks of one element type, by length (n[k] of length
    // k + 2). At most 133 KB for an 8-byte type, if every length is in use.
    // Trivially destructible and zero-initialized, so it is usable at any point
    // of the thread's life, like `tl_cache`.
    template<class T> struct SmallCache {
        T* block[small_cells<T>() - 1][kSmallDepth];
        unsigned char n[small_cells<T>() - 1];
        unsigned char state;             // 0 = no reaper yet, 1 = live, 2 = the thread is ending
    };
    template<class T> inline SmallCache<T>& small_cache() {
        static thread_local SmallCache<T> c{};
        return c;
    }
    // Lengths 2 .. small_cells (a smaller length wraps to a huge number).
    template<class T> constexpr bool small_eligible(size_t cells) { return cells - 2 < small_cells<T>() - 1; }
    // Frees the thread's blocks of this type when the thread ends; what is
    // released after that goes to delete[].
    template<class T> struct SmallReaper {
        ~SmallReaper() {
            SmallCache<T>& c = small_cache<T>();
            c.state = 2;
            for (size_t k = 0; k < small_cells<T>() - 1; k++)
                while (c.n[k] > 0) { delete[] c.block[k][--c.n[k]]; BLADE_POOL_COUNT(small_evicted); }
        }
    };
    template<class T> inline void small_register(SmallCache<T>& c) {
        static thread_local SmallReaper<T> reaper;       // constructed (and its destructor registered) once per thread
        (void)reaper;
        c.state = 1;
    }
    // A kept block of exactly `cells` elements, or null. Taking it removes it,
    // so no block is handed out twice.
    template<class T> inline T* small_take(size_t cells) {
        if (!small_eligible<T>(cells)) return nullptr;
        SmallCache<T>& c = small_cache<T>();
        const size_t k = cells - 2;
        if (c.n[k] == 0) { BLADE_POOL_COUNT(small_fresh); return nullptr; }
        BLADE_POOL_COUNT(small_reused);
        T* kept = c.block[k][--c.n[k]];
        BLADE_LIB_UNPARK(kept);
        return kept;
    }
    // Keep a freed block; false = the caller still owns it and deletes it.
    template<class T> inline bool small_keep(T* p, size_t cells) {
        if (!p || !small_eligible<T>(cells)) return false;
        SmallCache<T>& c = small_cache<T>();
        if (c.state != 1) {
            if (c.state == 2) return false;
            small_register(c);
        }
        const size_t k = cells - 2;
        if (c.n[k] == kSmallDepth) return false;
        BLADE_LIB_PARK(p);
        c.block[k][c.n[k]++] = p;
        BLADE_POOL_COUNT(small_retained);
        return true;
    }
#endif

    // The pointer rows of a skeleton (alloc #2), all of them in one block: a
    // plain new[] / delete[] pair, through the small-block cache when it is on.
    // `n` is count_rows of the array, recomputed by deallocate<> from the same extents.
    template<class P> inline P* alloc_rows(size_t n) {
        require_bytes_fit<P>(n);
#if BLADE_POOL_SMALL_ON
        if (P* kept = small_take<P>(n)) return kept;
#endif
        return new P[n];
    }
    template<class P> inline void release_rows(P* rows, size_t n) {
#if BLADE_POOL_SMALL_ON
        if (small_keep<P>(rows, n)) return;
#endif
        (void)n;
        delete[] rows;
    }

#if defined(BLADE_POOL_CACHE_OFF) && BLADE_POOL_CACHE_OFF
    template<class T> inline T* alloc(size_t cells) {
        require_bytes_fit<T>(cells);
        BLADE_WS_ALLOC(cells * sizeof(T));
#if defined(BLADE_POOL_CAPACITY_DIAGNOSTICS) && BLADE_POOL_CAPACITY_DIAGNOSTICS
        capacity_detail::Operation operation(capacity_detail::OperationKind::allocate, kCapacityPolicySupported);
#endif
        if constexpr (cacheable<T>::value) { if (eligible<T>(cells)) BLADE_POOL_COUNT(fresh); }
#if defined(BLADE_POOL_CAPACITY_DIAGNOSTICS) && BLADE_POOL_CAPACITY_DIAGNOSTICS
        T* result = capacity_detail::native_new<T>(cells);
        operation.success();
        return result;
#else
        return fresh_block<T>(cells);
#endif
    }
    template<class T> inline void release(T* p, size_t cells) {
        if (p) BLADE_WS_RELEASE(cells * sizeof(T));
#if defined(BLADE_POOL_CAPACITY_DIAGNOSTICS) && BLADE_POOL_CAPACITY_DIAGNOSTICS
        capacity_detail::Operation operation(capacity_detail::OperationKind::release);
        capacity_detail::native_delete(p, cells);
#else
        (void)cells;
        delete[] p;
#endif
    }
    inline void flush() {
#if defined(BLADE_POOL_CAPACITY_DIAGNOSTICS) && BLADE_POOL_CAPACITY_DIAGNOSTICS
        capacity_detail::Operation operation(capacity_detail::OperationKind::flush);
#endif
    }
#else
    // One type tag per element type: the address of a per-type variable.
    template<class T> struct TypeTag { static inline const char id = 0; };
    template<class T> inline void delete_block(void* p) { delete[] static_cast<T*>(p); }

    struct Slot { void* p; size_t cells; size_t bytes; const char* type; void (*del)(void*); };
    // Trivially destructible and constant-initialized, so it is usable at any
    // point of the thread's life -- including after the Reaper below ran
    // (`dead` then routes every release to delete[]).
    struct Cache { Slot s[kSlots]; size_t n; size_t bytes; bool dead; };
    inline thread_local Cache tl_cache{};
#if BLADE_POOL_MID_ON
    inline thread_local Cache tl_mid{};
#endif

    inline void evict_oldest(Cache& c) {
#if defined(BLADE_POOL_CAPACITY_DIAGNOSTICS) && BLADE_POOL_CAPACITY_DIAGNOSTICS
        const size_t bytes = c.s[0].bytes;
        capacity_detail::begin_delete();
        try { c.s[0].del(c.s[0].p); }
        catch (...) { capacity_detail::invalidate(capacity_detail::Invalid::native_delete_exception); throw; }
        capacity_detail::Guard guard;
#else
        c.s[0].del(c.s[0].p);
#endif
        c.bytes -= c.s[0].bytes;
        for (size_t m = 1; m < c.n; m++) c.s[m - 1] = c.s[m];
        c.n--;
#if defined(BLADE_POOL_CAPACITY_DIAGNOSTICS) && BLADE_POOL_CAPACITY_DIAGNOSTICS
        capacity_detail::evict_locked(bytes);
#endif
        if (&c == &tl_cache) BLADE_POOL_COUNT(evicted);
    }
    // Free every block this thread retains (out-of-memory retry; thread exit).
    inline void flush() {
#if defined(BLADE_POOL_CAPACITY_DIAGNOSTICS) && BLADE_POOL_CAPACITY_DIAGNOSTICS
        capacity_detail::Operation operation(capacity_detail::OperationKind::flush);
#endif
        Cache& c = tl_cache;
        while (c.n > 0) evict_oldest(c);
#if BLADE_POOL_MID_ON
        while (tl_mid.n > 0) { evict_oldest(tl_mid); BLADE_POOL_COUNT(mid_evicted); }
#endif
    }
    // Registered on the first retain of each thread: frees the thread's cache
    // when the thread ends (the main thread's runs at exit, before statics).
    struct Reaper {
        ~Reaper() {
            flush();
            tl_cache.dead = true;
#if BLADE_POOL_MID_ON
            tl_mid.dead = true;
#endif
        }
    };
#if BLADE_POOL_MID_ON
    // A kept block of the middle band, or null; and keep a freed one (false = the caller deletes it).
    template<class T> inline T* mid_take(size_t cells) {
        Cache& c = tl_mid;
        const char* type = &TypeTag<T>::id;
        for (size_t k = c.n; k-- > 0; )
            if (c.s[k].cells == cells && c.s[k].type == type) {
                T* r = static_cast<T*>(c.s[k].p);
                c.bytes -= c.s[k].bytes;
                for (size_t m = k + 1; m < c.n; m++) c.s[m - 1] = c.s[m];
                c.n--;
                BLADE_POOL_COUNT(mid_reused);
                BLADE_LIB_UNPARK(r);
                return r;
            }
        BLADE_POOL_COUNT(mid_fresh);
        return nullptr;
    }
    template<class T> inline bool mid_keep(T* p, size_t cells) {
        Cache& c = tl_mid;
        if (!p || c.dead) return false;
        static thread_local Reaper reaper;       // (a second one a thread is harmless: its flush finds nothing)
        (void)reaper;
        if (c.n == kSlots) { evict_oldest(c); BLADE_POOL_COUNT(mid_evicted); }
        BLADE_LIB_PARK(p);
        c.s[c.n++] = Slot{ p, cells, cells * sizeof(T), &TypeTag<T>::id, &delete_block<T> };
        c.bytes += cells * sizeof(T);
        BLADE_POOL_COUNT(mid_retained);
        return true;
    }
#endif

    template<class T> inline T* alloc_any(size_t cells) {
        require_bytes_fit<T>(cells);
        BLADE_WS_ALLOC(cells * sizeof(T));
#if defined(BLADE_POOL_CAPACITY_DIAGNOSTICS) && BLADE_POOL_CAPACITY_DIAGNOSTICS
        capacity_detail::Operation operation(capacity_detail::OperationKind::allocate, kCapacityPolicySupported);
#endif
        if constexpr (cacheable<T>::value) {
#if BLADE_POOL_SMALL_ON
            if (T* kept = small_take<T>(cells)) return handed_out(kept, cells);
#endif
#if BLADE_POOL_MID_ON
            if (mid_eligible<T>(cells)) {
                if (T* kept = mid_take<T>(cells)) return handed_out(kept, cells);
                if (tl_cache.n + tl_mid.n > 0) {
                    try { return fresh_block<T>(cells); }
                    catch (const std::bad_alloc&) { flush(); }
                }
                return fresh_block<T>(cells);
            }
#endif
            if (eligible<T>(cells)) {
                Cache& c = tl_cache;
                const char* type = &TypeTag<T>::id;
                for (size_t k = c.n; k-- > 0; ) {            // newest first: the hottest pages
                    if (c.s[k].type == type && c.s[k].cells == cells) {
                        T* r = static_cast<T*>(c.s[k].p);
                        {
#if defined(BLADE_POOL_CAPACITY_DIAGNOSTICS) && BLADE_POOL_CAPACITY_DIAGNOSTICS
                        const size_t bytes = c.s[k].bytes;
                        capacity_detail::Guard guard;
#endif
                        c.bytes -= c.s[k].bytes;
                        for (size_t m = k + 1; m < c.n; m++) c.s[m - 1] = c.s[m];
                        c.n--;
#if defined(BLADE_POOL_CAPACITY_DIAGNOSTICS) && BLADE_POOL_CAPACITY_DIAGNOSTICS
                        capacity_detail::reuse_locked(bytes);
#endif
                        }
                        BLADE_POOL_COUNT(reused);
                        BLADE_LIB_UNPARK(r);
#if defined(BLADE_POOL_CAPACITY_DIAGNOSTICS) && BLADE_POOL_CAPACITY_DIAGNOSTICS
                        operation.success();
#endif
                        return handed_out(r, cells);
                    }
                }
                BLADE_POOL_COUNT(fresh);
                if (c.n > 0) {
                    // Out of memory with blocks still retained: give them back
                    // and try once more before letting bad_alloc propagate.
                    try {
#if defined(BLADE_POOL_CAPACITY_DIAGNOSTICS) && BLADE_POOL_CAPACITY_DIAGNOSTICS
                        T* result = capacity_detail::native_new<T>(cells);
                        operation.success();
                        return result;
#else
                        return fresh_block<T>(cells);
#endif
                    }
                    catch (const std::bad_alloc&) {
                        flush();
#if defined(BLADE_POOL_CAPACITY_DIAGNOSTICS) && BLADE_POOL_CAPACITY_DIAGNOSTICS
                        capacity_detail::retry();
#endif
                    }
                }
            }
        }
#if defined(BLADE_POOL_CAPACITY_DIAGNOSTICS) && BLADE_POOL_CAPACITY_DIAGNOSTICS
        T* result = capacity_detail::native_new<T>(cells);
        operation.success();
        return result;
#else
        return fresh_block<T>(cells);
#endif
    }

    // A block of the retained band, by a call the compiler knows to answer storage nothing else names. Inline, it sees
    // a pointer loaded from the cache, which may alias anything, and reloads across the stores of a loop: twofir's
    // kernel took 3.9 ms, 3.5 with this. Smaller blocks come from new[], of which it knows as much.
#if defined(__GNUC__)
    __attribute__((noinline, malloc))
#endif
    inline void* alloc_band_bytes(void* (*make)(size_t), size_t cells) { return make(cells); }
    template<class T> inline T* alloc(size_t cells) {
        if constexpr (cacheable<T>::value)
            if (eligible<T>(cells) || mid_eligible<T>(cells))
                return static_cast<T*>(alloc_band_bytes([](size_t n) -> void* { return alloc_any<T>(n); }, cells));
        return alloc_any<T>(cells);
    }

    template<class T> inline void release(T* p, size_t cells) {
        if (p) BLADE_WS_RELEASE(cells * sizeof(T));
#if defined(BLADE_POOL_CAPACITY_DIAGNOSTICS) && BLADE_POOL_CAPACITY_DIAGNOSTICS
        capacity_detail::Operation operation(capacity_detail::OperationKind::release);
#endif
        if constexpr (cacheable<T>::value) {
#if BLADE_POOL_SMALL_ON
            if (small_keep<T>(p, cells)) return;
#endif
#if BLADE_POOL_MID_ON
            if (mid_eligible<T>(cells) && mid_keep<T>(p, cells)) return;
#endif
            if (p && eligible<T>(cells)) {
                Cache& c = tl_cache;
                if (!c.dead) {
                    static thread_local Reaper reaper;   // constructed (and its destructor registered) once per thread
                    (void)reaper;
                    const size_t b = cells * sizeof(T);
                    while (c.n > 0 && (c.n == kSlots || c.bytes + b > kBudget)) evict_oldest(c);
#if defined(BLADE_POOL_CAPACITY_DIAGNOSTICS) && BLADE_POOL_CAPACITY_DIAGNOSTICS
                    capacity_detail::Guard guard;
#endif
                    BLADE_LIB_PARK(p);
                    c.s[c.n++] = Slot{ p, cells, b, &TypeTag<T>::id, &delete_block<T> };
                    c.bytes += b;
#if defined(BLADE_POOL_CAPACITY_DIAGNOSTICS) && BLADE_POOL_CAPACITY_DIAGNOSTICS
                    capacity_detail::retain_locked(b);
#endif
                    BLADE_POOL_COUNT(retained);
                    return;
                }
            }
        }
#if defined(BLADE_POOL_CAPACITY_DIAGNOSTICS) && BLADE_POOL_CAPACITY_DIAGNOSTICS
        capacity_detail::native_delete(p, cells);
#else
        delete[] p;
#endif
    }
#endif
} // namespace blade_pool
// The run record (blade_run_record.hpp) reports blade_pool's policy when the
// program includes this header first, as every generated program does.
#define BLADE_POOL_POLICY_DECLARED 1

namespace nested_array_utilities {

    template<typename TYPE>
    constexpr const size_t get_rank() {
        if constexpr (std::is_pointer<TYPE>::value) {
            return 1 + get_rank<typename std::remove_pointer<TYPE>::type>();
        } else {
            return 0;
        }
    }

    template<typename TYPE, const size_t rank, const size_t depth = 0>
    constexpr auto promote_impl() {
        if constexpr (depth < rank) {
            return promote_impl<typename std::add_pointer<TYPE>::type, rank, depth + 1>();
        } else if constexpr (depth == rank) {
            TYPE dummy = {0};
            return dummy;
        } else {
            return;
        }
    }

    template<typename TYPE, const size_t rank, const size_t depth = 0>
    class promote {
    public:
        typedef decltype(promote_impl<TYPE, rank>()) type;
    };

    // strip_ptr<T>: peel all pointer levels to the underlying scalar element type (T*** -> T). Used by the contiguous allocator to type the single backing pool.
    template<typename TYPE, bool IsPtr = std::is_pointer<TYPE>::value>
    struct strip_ptr;
    template<typename TYPE>
    struct strip_ptr<TYPE, false> { using type = TYPE; };
    template<typename TYPE>
    struct strip_ptr<TYPE, true> {
        using type = typename strip_ptr<typename std::remove_pointer<TYPE>::type>::type;
    };

    // pool_base<TYPE>: recover the contiguous backing-pool base pointer from a promote<T,N>::type skeleton. allocate<>
    // places ALL scalars in one pool in DFS order; the first leaf row sits at pool + 0, and interior rows are just
    // pointer arrays into that pool. Descending [0] to the first scalar and taking its address therefore yields the pool
    // base, from which the whole array is contiguous (cardinality elements, DFS order). This is the forward-transform
    // primitive for CUDA streaming: cudaMemcpy(d_buf, pool_base(arr), cardinality * sizeof(T), H2D) copies the entire
    // pool; the inverse uses it as the D2H destination. Rank-generic (compile-time recursion on pointer depth) so
    // generated code calls pool_base(arr.data) regardless of rank.
    //
    // Relies on allocate<>'s single-contiguous-pool invariant; all Blade arrays go through allocate<>, so it holds.
    //
    // FUTURE / RaggedIdx: correct ONLY for closed, contiguously-allocated arrays. A RaggedIdx array is OPEN (per-row
    // materialization via IRRaggedLookup, GC-tracked) and is NOT guaranteed to be one contiguous pool in DFS order, so
    // pool_base must NOT be used for ragged backing. Ragged GPU streaming will need a different forward transform:
    // gather the rows into a contiguous staging buffer first, and carry the per-row lengths across the extern "C"
    // boundary as a separate `const size_t*`.
    template<typename PTR>
    typename strip_ptr<PTR>::type* pool_base(PTR skeleton) {
        if constexpr (std::is_pointer<typename std::remove_pointer<PTR>::type>::value) {
            // Interior level: descend into row 0 (which points at the pool base).
            return pool_base(skeleton[0]);
        } else {
            // Leaf level: skeleton is T*, &skeleton[0] is the pool base.
            return &skeleton[0];
        }
    }

    // FLAT ROWS (decision G1285): the rows of a dense array of rank N >= 2 without a table of pointers. Every cell of
    // such an array stands in one block in row-major order, so a row is an address computed from its number, not loaded.
    // `step[d]` is how many cells one step along axis d moves; the view of a leading index keeps the steps of the axes
    // that are left, so a rank-2 row of a rank-3 array needs nothing but this value. At rank 1 the rows are the cells.
    //
    // Only for storage of allocate_flat<> or of a block that is a whole dense array. NOT for a packed, orbit, ragged or
    // grouped array, whose rows have lengths of their own. The window of a streamed array has flat_window.
    template<typename T, size_t N>
    struct flat_rows {
        static_assert(N >= 2, "flat_rows: rank 2 and more");
        T* base;
        size_t step[N - 1];
        constexpr auto operator[](size_t i) const {
            if constexpr (N == 2) return base + i * step[0];
            else {
                flat_rows<T, N - 1> row{ base + i * step[0], {} };
                for (size_t d = 0; d + 2 < N; d++) row.step[d] = step[d + 1];
                return row;
            }
        }
        // the same cells? (an array's address is where its cells begin)
        friend constexpr bool operator==(const flat_rows& a, const flat_rows& b) { return a.base == b.base; }
        friend constexpr bool operator!=(const flat_rows& a, const flat_rows& b) { return a.base != b.base; }
        explicit constexpr operator bool() const { return base != nullptr; }
        friend constexpr bool operator==(const flat_rows& a, std::nullptr_t) { return a.base == nullptr; }
        friend constexpr bool operator!=(const flat_rows& a, std::nullptr_t) { return a.base != nullptr; }
    };
    template<typename T, size_t N>
    struct dense_rows { using type = flat_rows<T, N>; };
    template<typename T>
    struct dense_rows<T, 1> { using type = T*; };

    template<typename T, size_t N>
    T* pool_base(flat_rows<T, N> rows) { return rows.base; }

    // The rows of the dense block at `cells`, whose lengths are extents[0 .. N-1].
    template<typename T, size_t N>
    constexpr typename dense_rows<T, N>::type flat_over(T* cells, const size_t extents[]) {
        if constexpr (N == 1) return cells;
        else {
            flat_rows<T, N> rows{ cells, {} };
            size_t below = 1;
            for (size_t d = N - 1; d > 0; d--) {
                below *= extents[d];
                rows.step[d - 1] = below;
            }
            return rows;
        }
    }

    // What an array's rows are known by: the table, or the cells of an array that has none.
    template<typename T>
    constexpr const void* rows_address(T* rows) { return rows; }
    template<typename T, size_t N>
    constexpr const void* rows_address(const flat_rows<T, N>& rows) { return rows.base; }

    // The rows of a window of a dense array of rank 2: `cells` holds the rows from `first` on, and a row is asked for by
    // its number in the whole array. Only rows of the window may be read.
    template<typename T>
    flat_rows<T, 2> flat_window(T* cells, size_t first, size_t step) {
        // (The base is an address ahead of the block, made as a number. A row is still pointer arithmetic from it, which
        // C++ does not define outside the block: g++ gives the row's address, and no cell outside the window is read. A
        // view that keeps `first` and subtracts it at each read would be the clean form, a third type of rows.)
        return { reinterpret_cast<T*>(reinterpret_cast<uintptr_t>(cells) - first * step * sizeof(T)), { step } };
    }

    // Tables of pointers for a callee that wants them (the BLAS views and the tiles take a `T**`, one of them a `T***`),
    // as long as this object lives. For an array that has tables they are those.
    template<typename T>
    struct borrowed_table {
        std::unique_ptr<T*[]> rows;
        operator T**() const { return rows.get(); }
    };
    template<typename T>
    struct borrowed_tables {
        borrowed_table<T> rows;
        std::unique_ptr<T**[]> blocks;
        operator T***() const { return blocks.get(); }
    };
    template<typename T>
    borrowed_table<T> row_table(flat_rows<T, 2> a, const size_t* extents) {
        borrowed_table<T> t{ std::unique_ptr<T*[]>(new T*[extents[0] > 0 ? extents[0] : 1]) };
        for (size_t i = 0; i < extents[0]; i++) t.rows[i] = a[i];
        return t;
    }
    template<typename T>
    borrowed_tables<T> row_table(flat_rows<T, 3> a, const size_t* extents) {
        const size_t rows = extents[0] * extents[1];
        borrowed_tables<T> t{ { std::unique_ptr<T*[]>(new T*[rows > 0 ? rows : 1]) }, std::unique_ptr<T**[]>(new T**[extents[0] > 0 ? extents[0] : 1]) };
        for (size_t i = 0; i < extents[0]; i++) {
            t.blocks[i] = t.rows.rows.get() + i * extents[1];
            for (size_t j = 0; j < extents[1]; j++) t.blocks[i][j] = a[i][j];
        }
        return t;
    }
    // ... of the rows of an array that has tables, and of cells in one row, which need none.
    template<typename T>
    T* row_table(T* a, const size_t*) { return a; }

    // ... of an array without a table: every cell is there (an array that is absent has no cells at all).
    // (enable_if: at rank 1 `flat_rows` does not exist, and the call names T and N)
    template<typename T, size_t N>
    std::enable_if_t<(N >= 2)> fallback_copy(flat_rows<T, N> dst, flat_rows<T, N> a, flat_rows<T, N> b, const size_t* ext) {
        size_t cells = 1;
        for (size_t d = 0; d < N; d++) cells *= ext[d];
        const T* from = a.base != nullptr ? a.base : b.base;
        for (size_t i = 0; i < cells; i++) dst.base[i] = from[i];
    }

    // fallback_copy<>: the <|:> allocated-fallback read (formalism 2.6).
    //
    // dst[i...] = a[i...] where a's pointer chain to the cell is fully non-null, else b[i...]. The allocation check runs
    // PER CURRY LEVEL while descending, so a missing subtree (nullptr at any interior level, or a null leaf row) falls
    // back to b's whole corresponding subtree.
    //
    // Compiler-built arrays are fully allocated (allocate<> never leaves a null row), for which this degenerates to a
    // copy of `a`; partially-allocated arrays enter from the C++-level partial-depth allocation API (user-managed
    // sparsity -- Blade is not a sparse-tensor system, formalism Sec 9). dst and b must be fully allocated over the shared
    // extents.
    //
    // T and N are explicit at the call site (promote<> in a parameter position is non-deducible):
    // fallback_copy<double, 2>(dst, a, b, ext).
    template<typename T, size_t N>
    void fallback_copy(typename promote<T, N>::type dst,
                       typename promote<T, N>::type a,   // may be null at any level
                       typename promote<T, N>::type b,
                       const size_t* ext) {
        if constexpr (N == 1) {
            for (size_t i = 0; i < ext[0]; i++)
                dst[i] = a ? a[i] : b[i];
        } else {
            for (size_t i = 0; i < ext[0]; i++)
                fallback_copy<T, N - 1>(dst[i],
                                        a ? a[i] : (typename promote<T, N - 1>::type) nullptr,
                                        b[i], ext + 1);
        }
    }

    // allocate<>: contiguous-backing allocation. This is the index metamorphism of formalism Sec 2.7 (double metamorphism
    // with feedback) with the DATA phases (3-5) elided: we run the INDEX loop purely to discover the array's shape,
    // allocating one slot per emitted leaf. index-cata structures the remaining space (the per-level bound shrink);
    // index-ana emits each child slot; the feedback `i + lastIndex` threads the current index to condition the next level.
    //
    // LAYOUT: a single contiguous data pool (alloc #1) holds every scalar element in depth-first iteration order; a
    // pointer skeleton (alloc #2) is laid over it so the nested `arr[i][j][k]` interface is unchanged. The leaf data
    // rows point into `pool + offset`; interior rows are slices of the ONE block of alloc #2, which holds every pointer of
    // the array in the same depth-first order, the root row first (gap G1155). An array of rank >= 2 is two heap blocks,
    // whatever its extents.
    //
    // PER-LEVEL SPAN: the child count at each level is computed by FORMULA from the prefix indices -- `extents[DEPTH]`
    // (free) or `extents[DEPTH]-lastIndex` (in symmetry group). Valid for rectangular, symmetric, and (via the sibling
    // allocate_antisym) antisymmetric index types. SEAM: tree/graph/compound index types (extensions Sec 2.3-2.4) do NOT
    // have formula-computable per-level spans -- they supply a precomputed subtree-size / offset table and route
    // through a separate placement path. The pool-and-skeleton substrate itself is universal; only this span
    // computation forks.
    //
    // TEARDOWN CONTRACT (see deallocate / deallocate_strict below): the pool is ONE `delete[]` and the pointer rows are
    // another. No row, leaf or interior, is a heap block of its own, so `delete[]`-ing one is a HEAP-CORRUPTION bug (an
    // interior free, and a double free once its block is released).

    // A cell count that overflows size_t would allocate a small pool and let every write run off its end (gap G736:
    // `Idx<4>` beside `Idx<2^62>` is 2^64 cells, a count of 0). Such an array fits no machine: it ends as any
    // allocation that cannot be satisfied does (BL8005).
    constexpr size_t mul_cells(size_t a, size_t b) {
#if defined(__GNUC__) || defined(__clang__)
        size_t r = 0;
        if (__builtin_mul_overflow(a, b, &r)) throw blade_pool::size_overflow();
        return r;
#else
        if (a != 0 && b > (size_t)-1 / a) throw blade_pool::size_overflow();
        return a * b;
#endif
    }

    // The same for storage with grouped axes, whose rows have different lengths and are summed: the cells of a group of
    // r axes over n are C(n+r-1, r), or C(n, r) without the diagonal, here in floating point. Called by the
    // allocators only, ahead of the count.
    template<typename TYPE, const size_t SYMM[], const size_t STRICT[], bool DIAGONALS>
    inline void require_grouped_cells_fit(const size_t extents[]) {
        constexpr size_t RANK = get_rank<TYPE>();
        double cells = 1.0;
        for (size_t d = 0; d < RANK; ) {
            size_t r = 1;
            while (d + r < RANK && SYMM[d + r] == SYMM[d]) r++;
            bool strict = !DIAGONALS;
            if constexpr (STRICT != nullptr) strict = STRICT[d] != 0;
            const double n = (double)extents[d];
            for (size_t j = 0; j < r; j++) {
                const double f = strict ? n - (double)j : n + (double)j;
                if (f <= 0.0) return;   // an empty group: no cells
                cells = cells * f / (double)(j + 1);
            }
            d += r;
        }
        if (cells >= 9.2e18) throw blade_pool::size_overflow();
    }

    // Phase A -- count_leaves: total SCALAR element count under this subtree. Same recursion shape as the skeleton
    // walk, so the count provably matches the allocation traversal (no formula-vs-traversal drift).
    //
    // DIAGONALS (default true): whether a symmetric group keeps its diagonal.
    //   true  -> inclusive (i <= j): symmetric / Hermitian storage.
    //   false -> strict   (i <  j): antisymmetric storage (no diagonal, each row one shorter). The single difference
    //            from the inclusive recurrence is the child SEED within a group: inclusive passes `i + lastIndex`
    //            (child may equal parent), strict passes `i + lastIndex + 1` (child must exceed parent). The shorter
    //            rows then fall out automatically from the larger incoming lastIndex at the next level (bound stays
    //            extents-lastIndex).
    template<typename TYPE, const size_t SYMM[] = nullptr, bool DIAGONALS = true, const size_t DEPTH = 0>
    constexpr size_t count_leaves(const size_t extents[], const size_t lastIndex = 0) {
        typedef typename std::remove_pointer<TYPE>::type DTYPE;

        size_t n;
        // MSVC portability: must NOT write `(bool)SYMM` directly in an `if constexpr` when SYMM is the address of a
        // function-local `static constexpr` array -- MSVC refuses to treat that pointer as a core-constant-expression
        // (error C2131) even when nullptr. Capturing "is there a symmetry array" in a local `constexpr bool` first lets
        // MSVC evaluate the branch without demanding the pointer itself be a constant. g++ accepts the direct form too.
        constexpr bool hasSymm = (SYMM != nullptr);
        // Strict offset: 0 for inclusive (diagonal kept), 1 for strict (dropped).
        constexpr size_t strictOff = DIAGONALS ? 0 : 1;
        if constexpr (hasSymm && DEPTH > 0 && SYMM[DEPTH-1] == SYMM[DEPTH]) {
            n = extents[DEPTH] - lastIndex;
        } else {
            n = extents[DEPTH];
        }

        if constexpr (!std::is_pointer<DTYPE>::value) {
            return n;  // leaf data row contributes n scalars
        } else if constexpr (!hasSymm) {
            // plain axes: every row holds the same count
            return n == 0 ? 0 : mul_cells(n, count_leaves<DTYPE, SYMM, DIAGONALS, DEPTH + 1>(extents, 0));
        } else {
            size_t total = 0;
            for (size_t i = 0; i < n; i++) {
                if constexpr (hasSymm && SYMM[DEPTH] == SYMM[DEPTH + 1]) {
                    if constexpr (hasSymm && DEPTH > 0 && SYMM[DEPTH-1] == SYMM[DEPTH])
                        total += count_leaves<DTYPE, SYMM, DIAGONALS, DEPTH + 1>(extents, i + lastIndex + strictOff);
                    else
                        total += count_leaves<DTYPE, SYMM, DIAGONALS, DEPTH + 1>(extents, i + strictOff);
                } else {
                    total += count_leaves<DTYPE, SYMM, DIAGONALS, DEPTH + 1>(extents, 0);
                }
            }
            return total;
        }
    }

    // Phase B -- count_rows: how many pointers the interior rows under this subtree hold, this row's own included: the
    // length of alloc #2. Same recursion shape as count_leaves, one level short. It serves both allocation families: a
    // group drops its diagonal when DIAGONALS is false, or where STRICT[] says so (allocate_strict, below).
    template<typename TYPE, const size_t SYMM[], const size_t STRICT[], bool DIAGONALS, const size_t DEPTH = 0>
    constexpr size_t count_rows(const size_t extents[], const size_t lastIndex = 0) {
        typedef typename std::remove_pointer<TYPE>::type DTYPE;
        if constexpr (!std::is_pointer<DTYPE>::value) {
            (void)extents; (void)lastIndex;
            return 0;   // a leaf row is a slice of the pool
        } else {
            constexpr bool hasSymm = (SYMM != nullptr);   // MSVC portability: see count_leaves
            constexpr bool hasStrict = (STRICT != nullptr);
            size_t strictOff = DIAGONALS ? 0 : 1;
            if constexpr (hasStrict) strictOff = STRICT[DEPTH] ? 1 : 0;
            size_t seed = 0;
            if constexpr (hasSymm && DEPTH > 0 && SYMM[DEPTH-1] == SYMM[DEPTH]) seed = lastIndex;
            const size_t n = extents[DEPTH] - seed;
            size_t below = 0;
            if constexpr (hasSymm && SYMM[DEPTH] == SYMM[DEPTH + 1]) {
                for (size_t i = 0; i < n; i++)
                    below += count_rows<DTYPE, SYMM, STRICT, DIAGONALS, DEPTH + 1>(extents, i + seed + strictOff);
            } else if (n != 0) {
                // the next axis starts afresh: every row below holds the same count
                below = mul_cells(n, count_rows<DTYPE, SYMM, STRICT, DIAGONALS, DEPTH + 1>(extents, 0));
            }
            if (below > (size_t)-1 - n) throw blade_pool::size_overflow();
            return n + below;
        }
    }

    // Phase C -- build_skeleton: build pointer rows (alloc #2); leaf data rows point into `pool`. `rows` is the next free
    // slot of the block of count_rows pointers: a row takes its span there before its children take theirs. `offset` is
    // threaded by reference so leaf placement order equals the DFS traversal order (the canonical storage coordinate system
    // that linearize/unlinearize will later have to agree with).
    //
    // DIAGONALS: see count_leaves. false = strict (antisym, diagonal dropped); the only change is the child seed (+1
    // within a group).
    template<typename TYPE, const size_t SYMM[] = nullptr, bool DIAGONALS = true, const size_t DEPTH = 0>
    TYPE build_skeleton(const size_t extents[],
                        typename strip_ptr<TYPE>::type* pool,
                        size_t& offset,
                        void**& rows,
                        const size_t lastIndex = 0) {
        typedef typename std::remove_pointer<TYPE>::type DTYPE;

        size_t n;
        // MSVC portability: see the note in count_leaves.
        constexpr bool hasSymm = (SYMM != nullptr);
        constexpr size_t strictOff = DIAGONALS ? 0 : 1;
        if constexpr (hasSymm && DEPTH > 0 && SYMM[DEPTH-1] == SYMM[DEPTH]) {
            n = extents[DEPTH] - lastIndex;
        } else {
            n = extents[DEPTH];
        }

        if constexpr (!std::is_pointer<DTYPE>::value) {
            // Leaf data row: point into the contiguous pool, advance offset.
            TYPE row = pool + offset;
            offset += n;
            return row;
        } else {
            // Interior pointer row: the next n slots of alloc #2.
            TYPE row = reinterpret_cast<TYPE>(rows);
            rows += n;
            for (size_t i = 0; i < n; i++) {
                if constexpr (hasSymm && SYMM[DEPTH] == SYMM[DEPTH + 1]) {
                    if constexpr (hasSymm && DEPTH > 0 && SYMM[DEPTH-1] == SYMM[DEPTH])
                        row[i] = build_skeleton<DTYPE, SYMM, DIAGONALS, DEPTH + 1>(extents, pool, offset, rows, i + lastIndex + strictOff);
                    else
                        row[i] = build_skeleton<DTYPE, SYMM, DIAGONALS, DEPTH + 1>(extents, pool, offset, rows, i + strictOff);
                } else {
                    row[i] = build_skeleton<DTYPE, SYMM, DIAGONALS, DEPTH + 1>(extents, pool, offset, rows, 0);
                }
            }
            return row;
        }
    }

    // Alloc #2 and its release: the block of every pointer row, typed as the root row's `new DTYPE[count_rows]`. The root
    // row is its head, so the array's own pointer is what is released. Rank 1 has no rows and no block.
    template<typename TYPE, const size_t SYMM[], const size_t STRICT[], bool DIAGONALS>
    inline void** alloc_skeleton(const size_t extents[]) {
        typedef typename std::remove_pointer<TYPE>::type DTYPE;
        if constexpr (!std::is_pointer<DTYPE>::value) { (void)extents; return nullptr; }
        else return reinterpret_cast<void**>(blade_pool::alloc_rows<DTYPE>(count_rows<TYPE, SYMM, STRICT, DIAGONALS>(extents)));
    }
    template<typename TYPE, const size_t SYMM[], const size_t STRICT[], bool DIAGONALS>
    inline void release_skeleton(TYPE skeleton, const size_t extents[]) {
        typedef typename std::remove_pointer<TYPE>::type DTYPE;
        size_t n = 0;
#if BLADE_POOL_SMALL_ON
        n = count_rows<TYPE, SYMM, STRICT, DIAGONALS>(extents);   // only the small-block cache asks how long the block is
#endif
        (void)extents;
        blade_pool::release_rows<DTYPE>(skeleton, n);
    }

    // Top-level entry. Signature compatible with the prior allocate<> (the optional trailing lastIndex is accepted and
    // ignored at the top level; internal recursion threads it).
    //
    // DIAGONALS (default true): false selects strict (antisymmetric) storage -- a single all-grouped SYMM mask
    // {1,1,...} plus DIAGONALS=false reproduces the former allocate_antisym byte-for-byte. Blade always emits a single
    // symmetry group per storage block (the multi-group SYMM machinery is vestigial from Blade's POV but retained for
    // standalone C++ testing).
    template<typename TYPE, const size_t SYMM[] = nullptr, bool DIAGONALS = true, const size_t DEPTH = 0>
    TYPE allocate(const size_t extents[], const size_t /*lastIndex*/ = 0) {
        using SCALAR = typename strip_ptr<TYPE>::type;
        constexpr bool hasSymm = (SYMM != nullptr);
        if constexpr (hasSymm)
            require_grouped_cells_fit<TYPE, SYMM, nullptr, DIAGONALS>(extents);
        size_t total = count_leaves<TYPE, SYMM, DIAGONALS, 0>(extents, 0);
        // Degenerate total==0 (e.g. strict storage with rank > n): allocate a 1-element pool so a later deref is never on a zero-length buffer.
        // Through the retained-block cache (blade_pool, above); deallocate<> recomputes this same count.
        SCALAR* pool = blade_pool::alloc<SCALAR>(total > 0 ? total : 1);   // alloc #1
        size_t offset = 0;
        void** rows = alloc_skeleton<TYPE, SYMM, nullptr, DIAGONALS>(extents);       // alloc #2
        return build_skeleton<TYPE, SYMM, DIAGONALS, 0>(extents, pool, offset, rows, 0);
    }

    // PER-GROUP-STRICT allocation (mixed strictness across groups).
    //
    // The global `DIAGONALS` flag above is all-or-nothing: every symmetry group in the storage is strict, or none is.
    // That cannot express a layout that is strict in SOME groups and inclusive/dense in others -- e.g. the
    // compact-residual decompaction shape
    //     Idx<n> -> AntisymIdx<2,n>      (freed dense axis, strict residual pair)
    //     SYMM = {1,2,2}, per-group strict = {dense, strict}
    // which arises when an antisymmetric group is fissioned and a residual antisymmetric sub-group survives.
    //
    // These overloads take a companion STRICT[] array parallel to SYMM[]: STRICT[d] != 0 means the group at depth d
    // drops its diagonal (i<j); 0 means inclusive (i<=j) or dense. The strict offset is keyed at the CURRENT depth's
    // group, so each group's strictness is independent. Strictness only affects the child SEED within a group (the +1
    // that makes the next coordinate exceed, not equal, the parent); at a group boundary the seed is 0 regardless, so a
    // STRICT flag on a non-grouped (dense / freed) axis is a harmless no-op.
    //
    // Relationship to the global flag (verified): STRICT all-zero reproduces the inclusive (symmetric) count; STRICT
    // all-one on a single all-grouped mask reproduces the global-antisym count -- a strict generalization; existing
    // single-class call sites keep using the DIAGONALS overload above.
    //
    // Sign is NOT handled here -- it lives entirely in the read path (canon_* transform) / the transpose primitive.
    // This allocator is storage-only.

    template<typename TYPE, const size_t SYMM[], const size_t STRICT[], const size_t DEPTH = 0>
    constexpr size_t count_leaves_strict(const size_t extents[], const size_t lastIndex = 0) {
        typedef typename std::remove_pointer<TYPE>::type DTYPE;
        constexpr bool hasSymm = (SYMM != nullptr);
        constexpr size_t strictOff = (STRICT != nullptr && STRICT[DEPTH]) ? 1 : 0;
        size_t n;
        if constexpr (hasSymm && DEPTH > 0 && SYMM[DEPTH-1] == SYMM[DEPTH]) {
            n = extents[DEPTH] - lastIndex;
        } else {
            n = extents[DEPTH];
        }
        if constexpr (!std::is_pointer<DTYPE>::value) {
            return n;
        } else {
            size_t total = 0;
            for (size_t i = 0; i < n; i++) {
                if constexpr (hasSymm && SYMM[DEPTH] == SYMM[DEPTH + 1]) {
                    if constexpr (hasSymm && DEPTH > 0 && SYMM[DEPTH-1] == SYMM[DEPTH])
                        total += count_leaves_strict<DTYPE, SYMM, STRICT, DEPTH + 1>(extents, i + lastIndex + strictOff);
                    else
                        total += count_leaves_strict<DTYPE, SYMM, STRICT, DEPTH + 1>(extents, i + strictOff);
                } else {
                    total += count_leaves_strict<DTYPE, SYMM, STRICT, DEPTH + 1>(extents, 0);
                }
            }
            return total;
        }
    }

    template<typename TYPE, const size_t SYMM[], const size_t STRICT[], const size_t DEPTH = 0>
    TYPE build_skeleton_strict(const size_t extents[],
                               typename strip_ptr<TYPE>::type* pool,
                               size_t& offset,
                               void**& rows,
                               const size_t lastIndex = 0) {
        typedef typename std::remove_pointer<TYPE>::type DTYPE;
        constexpr bool hasSymm = (SYMM != nullptr);
        constexpr size_t strictOff = (STRICT != nullptr && STRICT[DEPTH]) ? 1 : 0;
        size_t n;
        if constexpr (hasSymm && DEPTH > 0 && SYMM[DEPTH-1] == SYMM[DEPTH]) {
            n = extents[DEPTH] - lastIndex;
        } else {
            n = extents[DEPTH];
        }
        if constexpr (!std::is_pointer<DTYPE>::value) {
            TYPE row = pool + offset;
            offset += n;
            return row;
        } else {
            TYPE row = reinterpret_cast<TYPE>(rows);
            rows += n;
            for (size_t i = 0; i < n; i++) {
                if constexpr (hasSymm && SYMM[DEPTH] == SYMM[DEPTH + 1]) {
                    if constexpr (hasSymm && DEPTH > 0 && SYMM[DEPTH-1] == SYMM[DEPTH])
                        row[i] = build_skeleton_strict<DTYPE, SYMM, STRICT, DEPTH + 1>(extents, pool, offset, rows, i + lastIndex + strictOff);
                    else
                        row[i] = build_skeleton_strict<DTYPE, SYMM, STRICT, DEPTH + 1>(extents, pool, offset, rows, i + strictOff);
                } else {
                    row[i] = build_skeleton_strict<DTYPE, SYMM, STRICT, DEPTH + 1>(extents, pool, offset, rows, 0);
                }
            }
            return row;
        }
    }

    template<typename TYPE, const size_t SYMM[], const size_t STRICT[]>
    TYPE allocate_strict(const size_t extents[]) {
        using SCALAR = typename strip_ptr<TYPE>::type;
        constexpr bool hasSymm = (SYMM != nullptr);
        if constexpr (hasSymm) require_grouped_cells_fit<TYPE, SYMM, STRICT, true>(extents);
        size_t total = count_leaves_strict<TYPE, SYMM, STRICT, 0>(extents, 0);
        SCALAR* pool = blade_pool::alloc<SCALAR>(total > 0 ? total : 1);
        size_t offset = 0;
        void** rows = alloc_skeleton<TYPE, SYMM, STRICT, true>(extents);
        return build_skeleton_strict<TYPE, SYMM, STRICT, 0>(extents, pool, offset, rows, 0);
    }

    // deallocate<> / deallocate_strict<> -- the teardown of allocate<>.
    //
    // The exact inverse of the two allocation families, and ONLY those two: one `delete[]` for the contiguous scalar
    // pool (alloc #1) and one for the block of pointer rows (alloc #2). `pool_base` must run BEFORE the rows are released,
    // since it recovers the pool by walking the [0] spine.

    // Top-level teardown. Mirror of allocate<>: same TYPE / SYMM / DIAGONALS, and the same `extents` the allocation was given (the pool's cell count is recomputed from them).
    template<typename TYPE, const size_t SYMM[] = nullptr, bool DIAGONALS = true>
    void deallocate(TYPE data, const size_t extents[]) {
        typedef typename std::remove_pointer<TYPE>::type DTYPE;
        using SCALAR = typename strip_ptr<TYPE>::type;

        if constexpr (!std::is_pointer<DTYPE>::value) {
            // Rank 1: there is no skeleton -- build_skeleton returned `pool + 0`, so `data` IS the pool base. One release
            // and we are done (also covers the degenerate extent-0 case); the count is allocate's `total > 0 ? total : 1`.
            if (extents) blade_pool::release(data, extents[0] > 0 ? extents[0] : size_t(1));
            else {
#if defined(BLADE_POOL_CAPACITY_DIAGNOSTICS) && BLADE_POOL_CAPACITY_DIAGNOSTICS
                if (data) blade_pool::capacity_detail::unknown_release();
#endif
                delete[] data;
            }
        } else {
            size_t total = count_leaves<TYPE, SYMM, DIAGONALS, 0>(extents, 0);
            // Recover the pool BEFORE the rows are released: pool_base walks the [0] spine. The leftmost spine carries
            // the smallest seed and therefore the largest span at every level, so total > 0 guarantees it is walkable
            // and its leaf sits at pool + 0.
            SCALAR* pool = (total > 0) ? pool_base(data) : nullptr;
            release_skeleton<TYPE, SYMM, nullptr, DIAGONALS>(data, extents);
            if (pool) blade_pool::release(pool, total);   // the count allocate<> passed (total > 0 here)
            // BOUNDED LEAK, total == 0 (e.g. strict storage with rank > extent): allocate still made a 1-element
            // sentinel pool so a stray deref is never on a zero-length buffer, but with no leaves there is no [0]
            // spine to walk (skeleton[0] would be out of bounds) and the sentinel's address is unrecoverable from the
            // skeleton alone. We free the pointer rows and intentionally leak that one element rather than read out
            // of bounds to find it. Bound: one sizeof(SCALAR) block per empty array, once.
        }
    }

    // Top-level teardown for allocate_strict. Same total == 0 sentinel-leak semantics as deallocate (see there).
    template<typename TYPE, const size_t SYMM[], const size_t STRICT[]>
    void deallocate_strict(TYPE data, const size_t extents[]) {
        typedef typename std::remove_pointer<TYPE>::type DTYPE;
        using SCALAR = typename strip_ptr<TYPE>::type;

        if constexpr (!std::is_pointer<DTYPE>::value) {
            // rank 1: data IS the pool
            if (extents) blade_pool::release(data, extents[0] > 0 ? extents[0] : size_t(1));
            else {
#if defined(BLADE_POOL_CAPACITY_DIAGNOSTICS) && BLADE_POOL_CAPACITY_DIAGNOSTICS
                if (data) blade_pool::capacity_detail::unknown_release();
#endif
                delete[] data;
            }
        } else {
            size_t total = count_leaves_strict<TYPE, SYMM, STRICT, 0>(extents, 0);
            SCALAR* pool = (total > 0) ? pool_base(data) : nullptr;
            release_skeleton<TYPE, SYMM, STRICT, true>(data, extents);
            if (pool) blade_pool::release(pool, total);
        }
    }

    // allocate_flat / deallocate_flat: allocate<> and deallocate<> of a dense array without its table (flat_rows). One
    // block, from the same pool, with the same rule for an array without cells (a block of one).
    template<typename T, size_t N>
    typename dense_rows<T, N>::type allocate_flat(const size_t extents[]) {
        size_t total = 1;
        for (size_t d = 0; d < N; d++) total *= extents[d];
        return flat_over<T, N>(blade_pool::alloc<T>(total > 0 ? total : 1), extents);
    }
    template<typename T, size_t N>
    void deallocate_flat(typename dense_rows<T, N>::type rows, const size_t extents[]) {
        size_t total = 1;
        for (size_t d = 0; d < N; d++) total *= extents[d];
        T* cells;
        if constexpr (N == 1) cells = rows; else cells = rows.base;
        blade_pool::release(cells, total > 0 ? total : 1);
    }

    // SMALL STORAGE (BLADE_STACK_CELLS; the compiler's CodeGenSmallStorage.fs): the cells and row tables of one dense
    // array of fixed shape, as automatic storage. rows() links the tables and returns what allocate<> returns for that
    // shape: the row table at rank >= 2, the cells at rank 1. The cells are ONE contiguous block in the pool's order, so
    // pool_base and every flat reader work unchanged. Uninitialized, as a pool is; never passed to deallocate<>.
    // BLOCKS is how many arrays of shape N x M.. stand side by side at this level (1 for the declared array).
    template<typename T, size_t BLOCKS, size_t N, size_t... M>
    struct blade_fixed_level {
        using below_t = blade_fixed_level<T, BLOCKS * N, M...>;
        using ptr = typename below_t::ptr*;
        below_t below;
        typename below_t::ptr table[BLOCKS * N];
        ptr block(size_t k) { return table + k * N; }
        void link() {
            below.link();
            for (size_t i = 0; i < BLOCKS * N; i++) table[i] = below.block(i);
        }
    };
    template<typename T, size_t BLOCKS, size_t N>
    struct blade_fixed_level<T, BLOCKS, N> {
        using ptr = T*;
        T cells[BLOCKS * N];
        ptr block(size_t k) { return cells + k * N; }
        void link() {}
    };
    template<typename T, size_t... N>
    struct blade_fixed_cells {
        blade_fixed_level<T, 1, N...> level;
        typename blade_fixed_level<T, 1, N...>::ptr rows() { level.link(); return level.block(0); }
    };
    // ... and the cells alone, for an array without a table.
    template<typename T, size_t... N>
    struct blade_flat_cells {
        T cells[(N * ...)];
        typename dense_rows<T, sizeof...(N)>::type rows() {
            constexpr size_t extents[] = { N... };
            return flat_over<T, sizeof...(N)>(cells, extents);
        }
    };

    // deallocate_ragged* / deallocate_compound* -- teardown for the NON-dense layouts (CSR-ish ragged, masked-product
    // compound). Pointer-level primitives, deliberately NOT one "free this wrapper" entry point: a Ragged<T> or
    // Compound<T,RANK> VALUE says nothing about which of its members it owns (the identical wrapper shape is produced
    // by an owning constructor, a shape-preserving map with BORROWED side tables, or a pure view with everything
    // borrowed). Ownership is knowledge the PRODUCER has and the value does not carry, so the producer names the
    // routine and each routine frees exactly what its name says -- nothing is inferred at runtime.
    //
    // Same doctrine as deallocate<> above: unproven stays leaked. A leak is a bug we already have; a double free -- or
    // a free of storage another wrapper still reads -- is a crash or, worse, silently changed numbers.
    //
    // The wrapper-shaped convenience layer (deallocate_ragged / deallocate_compound / the six view-and-gather
    // routines) lives in nested_array_types.hpp, which is where Ragged / Compound / Array are declared; it delegates
    // to these.

    // Owning-ragged storage: one contiguous element pool plus its row-pointer table, and NOTHING else. This is the
    // shape a shape-preserving ragged producer emits (`<n>__pool = new T[offsets[nrows]]`, `<n>__rows = new
    // T*[nrows]`), whose Ragged<T> wrapper then BORROWS the input's extents / lens / offsets -- freeing those here
    // would kill the input's shape metadata while the input is still live.
    //
    // The rows are pool SLICES (`pool + offsets[g]`), so a per-row `delete[]` would be an interior free and then a
    // double free once the pool goes -- the same hazard deallocate<> avoids for dense rows. For the opposite
    // layout (each row its own block) use deallocate_ragged_rows_owned.
    //
    // `pool` is passed EXPLICITLY rather than recovered from `rows[0]`: a zero-row ragged leaves `rows[0]`
    // uninitialized, and a producer that filled its rows in some non-DFS order would leave a different slice there.
    template<typename T>
    void deallocate_ragged_storage(T** rows, T* pool) {
        delete[] pool;   // delete[] nullptr is a no-op
        delete[] rows;
    }

    // Per-row-owned jagged rows: each row is its OWN `new T[len]` block (the group_by layout -- `out[g] = new T[sz]`
    // under a `new T*[ngroups]` table), NOT a slice of a shared pool. Exactly the opposite hazard to
    // deallocate_ragged_storage: here, freeing only the table leaks every row.
    //
    // `nrows` must be the count the producer sized the table with -- the table itself carries no length, so a short
    // count leaks the tail and a long one reads past the end. A null row entry is skipped (`delete[] nullptr`).
    template<typename T>
    void deallocate_ragged_rows_owned(T** rows, size_t nrows) {
        if (!rows) return;
        for (size_t i = 0; i < nrows; i++) delete[] rows[i];
        delete[] rows;
    }

    // Ragged SIDE TABLES, for the producer that heap-allocates them. Opt-in and separate on purpose: every ragged
    // producer in Blade today either SHARES its input's tables or emits them as `static constexpr` / stack arrays, and
    // handing a borrowed or static table to a `delete[]` is a heap abort, not a diagnosable error. Any argument may be
    // null (skipped).
    inline void deallocate_ragged_tables(const size_t* lens,
                                         const size_t* offsets,
                                         const size_t* extents) {
        delete[] lens;
        delete[] offsets;
        delete[] extents;
    }

    // Compound storage: the flat compact buffer plus the index that gives it meaning. IDXT is a template parameter so
    // this layer needs no knowledge of compound_index_t -- that type lives in index_types.h, which sits ABOVE this
    // header; IDXT is deduced at the call site, where it is complete.
    //
    // `delete idx` -- the SINGLE-object form -- is the correct teardown precisely because abstract_idx_t declares a
    // virtual destructor: the derived index's own tables are reclaimed by the
    // ordinary member-destructor chain even when the static type here is a base pointer. `delete[] idx` would be UB.
    //
    // ONLY for a compound that owns BOTH. A partial/window view aliases its parent's data (see
    // deallocate_compound_index_only); a map output shares its input's index (see deallocate_compound_data_only).
    template<typename T, typename IDXT>
    void deallocate_compound_storage(T* data, IDXT* idx) {
        delete[] data;
        delete idx;
    }

    // Compound data only -- the map-output shape: a fresh compact buffer over an index BORROWED from the input
    // compound (same mask, so the output cannot own it). Freeing the index here would leave the input holding a dangling `.idx`.
    template<typename T>
    void deallocate_compound_data_only(T* data) {
        delete[] data;
    }

    // Compound index only -- the view shape: a residual/window whose DATA is a slice of its parent's buffer (no copy)
    // but whose sub-index was freshly materialized over the free-axis sub-mask. Freeing the data here would be an
    // interior free of the parent's buffer.
    template<typename IDXT>
    void deallocate_compound_index_only(IDXT* idx) {
        delete idx;
    }

    template<typename TYPE, const size_t SYMM[] = nullptr, const size_t DEPTH = 0>
    constexpr void fill_random(TYPE array_in, const size_t extents[], int mod_in, size_t lastIndex = 0) {
        typedef typename std::remove_pointer<TYPE>::type DTYPE;
        constexpr bool hasSymm = (SYMM != nullptr);  // MSVC portability (see count_leaves)

        if constexpr (hasSymm && DEPTH > 0 && SYMM[DEPTH - 1] == SYMM[DEPTH]) {
            if constexpr (std::is_pointer<DTYPE>::value) {
                for (size_t i = 0; i < extents[DEPTH] - lastIndex; i++) {
                    if constexpr (hasSymm && SYMM[DEPTH] == SYMM[DEPTH + 1]) {
                        fill_random<DTYPE, SYMM, DEPTH + 1>(array_in[i], extents, mod_in, i + lastIndex);
                    } else {
                        fill_random<DTYPE, SYMM, DEPTH + 1>(array_in[i], extents, mod_in);
                    }
                }
            } else {
                for (size_t i = 0; i < extents[DEPTH] - lastIndex; i++) {
                    array_in[i] = rand() % mod_in;
                }
            }
        } else {
            if constexpr (std::is_pointer<DTYPE>::value) {
                for (size_t i = 0; i < extents[DEPTH]; i++) {
                    if constexpr (hasSymm && SYMM[DEPTH] == SYMM[DEPTH + 1]) {
                        fill_random<DTYPE, SYMM, DEPTH + 1>(array_in[i], extents, mod_in, i);
                    } else {
                        fill_random<DTYPE, SYMM, DEPTH + 1>(array_in[i], extents, mod_in);
                    }
                }
            } else {
                for (size_t i = 0; i < extents[DEPTH]; i++) {
                    array_in[i] = rand() % mod_in;
                }
            }
        }
    }

    template<typename TYPE, const size_t SYMM[] = nullptr, const size_t DEPTH = 0>
    constexpr void fill_value(TYPE array_in, const size_t extents[], 
                              typename std::remove_pointer<TYPE>::type value, size_t lastIndex = 0) {
        typedef typename std::remove_pointer<TYPE>::type DTYPE;
        constexpr bool hasSymm = (SYMM != nullptr);  // MSVC portability (see count_leaves)

        if constexpr (hasSymm && DEPTH > 0 && SYMM[DEPTH - 1] == SYMM[DEPTH]) {
            if constexpr (std::is_pointer<DTYPE>::value) {
                for (size_t i = 0; i < extents[DEPTH] - lastIndex; i++) {
                    if constexpr (hasSymm && SYMM[DEPTH] == SYMM[DEPTH + 1]) {
                        fill_value<DTYPE, SYMM, DEPTH + 1>(array_in[i], extents, value, i + lastIndex);
                    } else {
                        fill_value<DTYPE, SYMM, DEPTH + 1>(array_in[i], extents, value);
                    }
                }
            } else {
                for (size_t i = 0; i < extents[DEPTH] - lastIndex; i++) {
                    array_in[i] = value;
                }
            }
        } else {
            if constexpr (std::is_pointer<DTYPE>::value) {
                for (size_t i = 0; i < extents[DEPTH]; i++) {
                    if constexpr (hasSymm && SYMM[DEPTH] == SYMM[DEPTH + 1]) {
                        fill_value<DTYPE, SYMM, DEPTH + 1>(array_in[i], extents, value, i);
                    } else {
                        fill_value<DTYPE, SYMM, DEPTH + 1>(array_in[i], extents, value);
                    }
                }
            } else {
                for (size_t i = 0; i < extents[DEPTH]; i++) {
                    array_in[i] = value;
                }
            }
        }
    }


    // Antisymmetric array support: allocate<TYPE, SYMM, false>. Antisymmetric storage is the same allocate<>/
    // count_leaves/build_skeleton recurrence driven with DIAGONALS = false (strict simplex: each level's index starts
    // at prev+1, dropping the diagonal) and a single all-grouped SYMM mask {1,1,...}, yielding the documented C(n,r)
    // cardinality:
    //
    //   allocate<promote<T,r>::type, MASK_all_ones, false>(extents)
    //
    // Antisym is thus "a symmetric grouping that happens to be strict" -- same contiguous pool + pointer skeleton,
    // same teardown.

    // Index canonicalization wrappers.

    // Symmetric canonicalization: (i,j) -> (min(i,j), max(i,j))
    inline void sym_canonical(size_t i, size_t j, size_t& ci, size_t& cj) {
        ci = (i <= j) ? i : j;
        cj = (i <= j) ? j : i;
    }

    // Antisymmetric canonicalization: (i,j) -> (min(i,j), max(i,j)), sign = +1 or -1. Returns -1 if swapped (odd permutation), +1 if not.
    inline int antisym_canonical(size_t i, size_t j, size_t& ci, size_t& cj) {
        if (i < j) { ci = i; cj = j; return 1; }
        else if (i > j) { ci = j; cj = i; return -1; }
        else { ci = i; cj = j; return 0; }  // diagonal: value is zero
    }

    // Hermitian canonicalization: (i,j) -> (min(i,j), max(i,j)), needs_conj flag. A(i,j) = conj(A(j,i)), so access with j<i needs conjugation.
    inline bool hermitian_canonical(size_t i, size_t j, size_t& ci, size_t& cj) {
        if (i <= j) { ci = i; cj = j; return false; }  // no conjugation needed
        else { ci = j; cj = i; return true; }           // needs conjugation
    }

    // Whole-array elementwise transforms (negate / conjugate). These realize the CHEAP intra-group transposes:
    // swapping two dimensions inside one symmetry group is, on storage, a uniform per-scalar transform --
    // antisymmetric -> global negation (any transposition is odd parity), Hermitian -> global conjugation. The
    // transform is STORAGE-SHAPE-INVARIANT: negating/conjugating the canonical element negates/conjugates each of its
    // logical images, so the symmetry relation is preserved without touching the skeleton. Because every array
    // reaching here has compact storage, it is one CONTIGUOUS scalar pool in DFS order, so the transform is a
    // straight flat loop over the pool -- no skeleton traversal, no per-class branching.
    //
    // Type-correctness (which SYMM, the resulting nested view) is handled by the CALLER: it allocates the destination
    // via the normal allocate path (same shape/SYMM as the source) and passes the two pool bases plus the element
    // count. These routines are dumb T*->T* loops with no storage knowledge.

    // conj_scalar: std::conj for complex element types; the identity for reals. (std::conj(double) would return std::complex<double>, breaking assignment back into a real pool.)
    template<typename T>
    inline T conj_scalar(const T& x) { return x; }                    // real: identity
    template<typename T>
    inline std::complex<T> conj_scalar(const std::complex<T>& x) { return std::conj(x); }

    // The negative of a cell: `-v` where T has one, member by member for a tuple. A cell with neither (a String, a
    // struct) reaches this only as the arm canon_transform instantiates and never runs: a SYMMETRIC table of them is
    // read through the same helper (gap G502), and the generator refuses an antisymmetric one.
    template<typename T, typename = void> struct has_negation : std::false_type {};
    template<typename T> struct has_negation<T, std::void_t<decltype(-std::declval<const T&>())>> : std::true_type {};
    template<typename T>
    inline T negate_cell(const T& v) {
        if constexpr (has_negation<T>::value) return T(-v);
        else return v;
    }
    template<typename... Ts>
    inline std::tuple<Ts...> negate_cell(const std::tuple<Ts...>& v) {
        return std::apply([](const Ts&... xs) { return std::tuple<Ts...>(negate_cell(xs)...); }, v);
    }

    // negate_pool: dst[i] = -src[i] over the contiguous pool. dst and src share shape (same cardinality n); n is supplied by the caller.
    template<typename T>
    void negate_pool(T* dst, const T* src, size_t n) {
        for (size_t i = 0; i < n; i++) dst[i] = negate_cell(src[i]);
    }

    // conjugate_pool: dst[i] = conj(src[i]) over the contiguous pool.
    template<typename T>
    void conjugate_pool(T* dst, const T* src, size_t n) {
        for (size_t i = 0; i < n; i++) dst[i] = conj_scalar(src[i]);
    }

    // canon_access: lazy canonicalize-and-transform read of one compact group. The runtime half of the
    // lazy-sign-on-read access path (formalism 4.16, 14.2-14.3). Reading a compact-group array at an ARBITRARY index
    // sub-tuple (not necessarily canonical) is three phases, per group:
    //
    //   (1) FOLD       sort the sub-tuple, tracking swap parity. For STRICT (antisymmetric) groups, a repeated index
    //                  means the value is not stored -> implicit zero.
    //   (2) LEFT-JUSTIFY  sorted tuple -> storage coords by cumulative subtraction; strict groups subtract an extra
    //                  +k at position k (each row one shorter).
    //   (3) TRANSFORM  apply to the fetched canonical value given the parity: symmetric -> identity, antisymmetric ->
    //                  negate on odd, Hermitian -> conjugate on odd (conj_scalar is identity on reals, so
    //                  Hermitian-of-real is symmetric automatically).
    //
    // The CALLER supplies the per-group strictness (STRICT) and a transform policy. The read path itself never
    // branches on symmetry class -- it folds, fetches, transforms.
    //
    // COST: the fold is O(R^2) inversion counting + a sort, paid only on RANDOM access. Iteration-context reads are
    // canonical by construction and bypass canon_access entirely, keeping the bulk-compute hot path zero-overhead.

    // Transform policies. Selected by the caller from the index type's ReadTransformBehavior; share one fold/fetch path.
    enum class ReadTransform { Identity, NegateOnSwap, ConjugateOnSwap };

    // Compare-exchange: order (a, b) ascending, return 1 iff it swapped. An exchange of an out-of-order ADJACENT pair
    // removes exactly one inversion, so the XOR of a sorting network's swap flags is the permutation's inversion
    // parity -- the parity the generic fold below counts -- and ties never swap, as that fold never counts them.
    inline int canon_cswap(size_t& a, size_t& b) {
        const int sw = a > b;
        const size_t lo = sw ? b : a, hi = sw ? a : b;   // selects, no branch
        a = lo; b = hi;
        return sw;
    }

    // Fold an R-tuple in place: sort ascending, return swap parity (0 even, 1 odd). For strict groups, set `zero` if any two entries are equal.
    //
    // Ranks 2 and 3 (every compact read the corpus and the bench make) run a fixed compare-exchange network -- one
    // exchange at r = 2, (0,1)(1,2)(0,1) at r = 3, the network the LLVM lane's canonRead emits -- so the read is
    // straight-line integer code with no out-of-line std::sort (bench G3b: the C++ checksum read was 4.9x the LLVM
    // lane's). Same sorted tuple, same parity, same zero flag as the generic path, which higher ranks keep.
    template<size_t R>
    inline int canon_fold(std::array<size_t, R>& idx, bool strict, bool& zero) {
        if constexpr (R == 2) {
            const int p = canon_cswap(idx[0], idx[1]);
            zero = strict && idx[0] == idx[1];
            return zero ? 0 : p;
        } else if constexpr (R == 3) {
            int p = canon_cswap(idx[0], idx[1]);
            p ^= canon_cswap(idx[1], idx[2]);
            p ^= canon_cswap(idx[0], idx[1]);
            zero = strict && (idx[0] == idx[1] || idx[1] == idx[2]);   // sorted: a repeat is adjacent
            return zero ? 0 : p;
        } else {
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
    }

    // FLAT canonical offsets into one packed pool (allocate<>'s DFS order; pool_base gives the base): the position
    // build_skeleton gives each canonical cell, checked exhaustively by cpp/alloc_layout_tests.cpp
    // ("canon_flat_offsets"). NOT the emitted random-access read: the lazy compact read keeps the nested walk
    // `t[c0][c1][c2]` after the network fold above, because the flat form measured SLOWER on the bench shapes
    // (review M2; CodeGenExpr.lazyCompactRead has the numbers) -- two L1-resident row-pointer loads are cheaper than
    // the binomial arithmetic per cell. Kept for code that walks a pool by offset (the planned packed tile drivers,
    // review M5/M8). Preconditions: the coordinates are sorted, and (n + 2)^3 fits a size_t, so no binomial
    // numerator below can overflow (n <= 2,000,000 on 64 bits).
    //
    //   inclusive rank 2, a <= b < n:      a(2n - a + 1)/2 + (b - a)
    //   strict    rank 2, a <  b < n:      a(2n - a - 1)/2 + (b - a - 1)
    //   inclusive rank 3, a <= b <= c < n: T3(n) - T3(n - a) + T2(n - a) - T2(n - b) + (c - b),
    //                                      T2(m) = m(m+1)/2, T3(m) = m(m+1)(m+2)/6
    //   strict    rank 3, a < b < c < n:   the inclusive rank-3 offset of (a, b-1, c-2) at extent n-2 -- the strict
    //                                      simplex IS the inclusive one two smaller (each level's seed is one higher)
    inline size_t canon_t2(size_t m) { return m * (m + 1) / 2; }
    inline size_t canon_t3(size_t m) { return m * (m + 1) * (m + 2) / 6; }
    template<bool STRICT>
    inline size_t canon_off2(size_t a, size_t b, size_t n) {
        if constexpr (STRICT) return a * (2 * n - a - 1) / 2 + (b - a - 1);
        else                  return a * (2 * n - a + 1) / 2 + (b - a);
    }
    inline size_t canon_off3_incl(size_t a, size_t b, size_t c, size_t n) {
        return canon_t3(n) - canon_t3(n - a) + canon_t2(n - a) - canon_t2(n - b) + (c - b);
    }
    template<bool STRICT>
    inline size_t canon_off3(size_t a, size_t b, size_t c, size_t n) {
        if constexpr (STRICT) return canon_off3_incl(a, b - 1, c - 2, n - 2);
        else                  return canon_off3_incl(a, b, c, n);
    }

    // canon_count(m, r, strict): canonical r-tuples over m values -- C(m, r) strict, C(m + r - 1, r) inclusive -- the
    // size of a packed pool, and (as total - canon_count(n - i, ...)) the pool offset where the canonical tuples with
    // leading coordinate i begin, which is how the threaded orbit-class fold (src/OrbitFold.fs, bench G32) hands each
    // thread its rows without walking the rows before them. Step k leaves c = C(top - r + k, k) exactly (so C(top, r)
    // at k = r), and the intermediate product is at most r times the final count.
    inline size_t canon_count(size_t m, size_t r, bool strict) {
        const size_t top = strict ? m : m + r - 1;
        if (top < r) return 0;
        size_t c = 1;
        for (size_t k = 1; k <= r; k++) c = c * (top - r + k) / k;
        return c;
    }

    // Left-justify a sorted R-tuple to storage coords. strict -> extra -k.
    template<size_t R>
    inline std::array<size_t, R> canon_left_justify(const std::array<size_t, R>& p, bool strict) {
        std::array<size_t, R> c{};
        c[0] = p[0];
        for (size_t k = 1; k < R; k++) c[k] = p[k] - p[k-1] - (strict ? 1u : 0u);
        return c;
    }

    // Apply the transform policy to a fetched value given the swap parity.
    template<typename T>
    inline T canon_transform(const T& val, int parity, ReadTransform tf) {
        switch (tf) {
            case ReadTransform::Identity:        return val;
            case ReadTransform::NegateOnSwap:    return parity ? negate_cell(val) : val;
            case ReadTransform::ConjugateOnSwap: return parity ? conj_scalar(val) : val;
        }
        return val;
    }

} // namespace nested_array_utilities

using namespace nested_array_utilities;

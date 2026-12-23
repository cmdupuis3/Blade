// Banded front-ring pipeline. Each tile owns one band's ring rows. Completion
// publishes its faces; the bounded lead prevents their reuse before readers finish.
#pragma once
#include <atomic>
#include <cstdint>
#include <cstddef>
#include <memory>
#include <thread>
#ifdef _OPENMP
#include <omp.h>
#endif

// Both contended atomics occupy their own cache line. C++17 aligned new is
// used by the array allocation, so alignment also holds for every array entry.
struct alignas(64) blade_band_state {
    alignas(64) std::atomic<int64_t> done{0};
    alignas(64) std::atomic<bool> busy{false};
};

// (The builtin, not <immintrin.h>: that header would put ten thousand intrinsic
// names into the set a user spelling must avoid, src/CppReservedNames.txt.)
inline void blade_band_pause() {
#if defined(__GNUC__) && (defined(__i386__) || defined(__x86_64__))
    __builtin_ia32_pause();
#else
    std::this_thread::yield();
#endif
}

// Bounds are the original half-open IR ranges, not assumed to start at zero.
// There are no barriers between tiles; only the implicit join at team exit.
// A tile that fails reports as any other omp body of this code base does: in a
// program, one diagnostic followed by process exit; in a library build, the
// first failure stops the team and is rethrown after the join. Never an
// exception across the team.
template<class Tile>
inline void blade_band_pipeline(int64_t block_lo, int64_t block_hi,
                                int64_t band_lo, int64_t band_hi,
                                int64_t lead, bool threaded, Tile&& tile) {
    if (block_hi <= block_lo || band_hi <= band_lo) return;
    const int64_t blocks = block_hi - block_lo;
    const int64_t bands = band_hi - band_lo;
    const auto serial = [&]() {
        for (int64_t j = block_lo; j < block_hi; ++j)
            for (int64_t a = band_lo; a < band_hi; ++a) tile(j, a);
    };
#ifndef _OPENMP
    (void)lead;
    (void)threaded;
    (void)blocks;
    (void)bands;
    serial();
#else
    if (!threaded || bands == 1 || omp_get_max_threads() <= 1) {
        serial();
        return;
    }
    // The compiler supplies lead = 1. Keeping the argument nonnegative also
    // makes the block-major fallback a valid order for any caller.
    if (lead < 0) lead = 0;
    const auto state = std::make_unique<blade_band_state[]>(static_cast<std::size_t>(bands));
#ifdef BLADE_LIBRARY
    blade_lib::TeamFailure failure;
#endif
    const auto ready = [&](int64_t a, int64_t j) {
        return j < blocks
            && (a == 0 || state[a-1].done.load(std::memory_order_acquire) > j)
            && (a + 1 == bands || j - state[a+1].done.load(std::memory_order_acquire) <= lead);
    };
    const auto try_tile = [&](int64_t a) {
        int64_t j = state[a].done.load(std::memory_order_acquire);
        if (!ready(a, j) || state[a].busy.exchange(true, std::memory_order_acq_rel)) return false;
        // A contender may have finished this band between the first load and
        // our claim. Re-read both its progress and its neighbours after claiming.
        j = state[a].done.load(std::memory_order_acquire);
        if (!ready(a, j)) {
            state[a].busy.store(false, std::memory_order_release);
            return false;
        }
#ifdef BLADE_LIBRARY
        try { tile(block_lo + j, band_lo + a); }
        catch (...) { failure.capture(); return false; }   // the band stays busy: the workers leave on failed()
#else
        tile(block_lo + j, band_lo + a);
#endif
        state[a].done.store(j + 1, std::memory_order_release);
        state[a].busy.store(false, std::memory_order_release);
        return true;
    };
    #pragma omp parallel
    {
        int64_t preferred = static_cast<int64_t>(omp_get_thread_num()) % bands;
        unsigned idle = 0;
        // The last band's completion implies all its predecessors finished too.
        while (state[bands-1].done.load(std::memory_order_acquire) < blocks) {
#ifdef BLADE_LIBRARY
            if (failure.failed()) break;
#endif
            bool ran = try_tile(preferred);
            if (!ran) {
                for (int64_t a = preferred + 1; a < bands; ++a) {
                    if (try_tile(a)) { preferred = a; ran = true; break; }
                }
            }
            if (!ran) {
                for (int64_t a = 0; a < preferred; ++a) {
                    if (try_tile(a)) { preferred = a; ran = true; break; }
                }
            }
            if (ran) { idle = 0; continue; } // same band first: keep its ring hot
            if (++idle < 64) blade_band_pause();
            else { idle = 0; std::this_thread::yield(); }
        }
    }
#ifdef BLADE_LIBRARY
    failure.rethrow();
#endif
#endif
}

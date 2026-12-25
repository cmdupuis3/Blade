/* mk_port.h -- the one place where these prototypes meet the operating system
 * and the core: a monotonic timer, aligned memory, and the core clock.
 * Windows (MSYS2 gcc and clang) and Linux.  Replaces clangtimer.h and the
 * per-file QueryPerformanceCounter / vaddsd-calibration copies. */
#ifndef MK_PORT_H
#define MK_PORT_H
#include <stddef.h>
#include <stdlib.h>
#include <time.h>

#if defined(_WIN32)
#ifndef NOMINMAX
#define NOMINMAX
#endif
#include <windows.h>
#include <malloc.h>
static inline double mk_now(void) {
    LARGE_INTEGER f, c;
    QueryPerformanceFrequency(&f);
    QueryPerformanceCounter(&c);
    return (double)c.QuadPart / (double)f.QuadPart;
}
static inline void* mk_aligned_malloc(size_t bytes, size_t align) { return _aligned_malloc(bytes, align); }
static inline void  mk_aligned_free(void* p) { _aligned_free(p); }
#if defined(__clang__)
/* clang64's mingw headers redirect clock_gettime to a clock_gettime64 symbol
 * that its CRT does not export. */
static inline int mk_clock_gettime(int id, struct timespec* ts) {
    LARGE_INTEGER f, c;
    (void)id;
    QueryPerformanceFrequency(&f);
    QueryPerformanceCounter(&c);
    ts->tv_sec  = (time_t)(c.QuadPart / f.QuadPart);
    ts->tv_nsec = (long)((c.QuadPart % f.QuadPart) * 1000000000LL / f.QuadPart);
    return 0;
}
#undef CLOCK_MONOTONIC
#define CLOCK_MONOTONIC 1
#define clock_gettime mk_clock_gettime
#endif
#else
static inline double mk_now(void) {
    struct timespec ts;
    clock_gettime(CLOCK_MONOTONIC, &ts);
    return (double)ts.tv_sec + 1e-9 * (double)ts.tv_nsec;
}
static inline void* mk_aligned_malloc(size_t bytes, size_t align) {
    void* p = NULL;
    return posix_memalign(&p, align, bytes ? bytes : align) ? NULL : p;
}
static inline void mk_aligned_free(void* p) { free(p); }
#endif

/* Core clock in Hz, from a dependent chain of 64-bit imul: 3 cycles on Zen 2-5
 * and on every Intel core since Nehalem.  NOT vaddsd: that is 3 cycles on Zen 3
 * but 2 on Golden Cove (FADD to FADD forwarding), so a "3 cycles per vaddsd"
 * calibration reads 1.5x high there.  NOT `add $imm`: Golden Cove removes it at
 * rename.  Best of 9 short chains, so that one preemption does not move it. */
static inline double mk_clock_hz(void) {
    const long iters = 4000000L;          /* 16 M imul = 48 M cycles, ~15 ms */
    double best = 1e30;
    unsigned long long x = 3;
    for (int r = 0; r < 9; ++r) {
        double t0 = mk_now();
        for (long i = 0; i < iters; ++i)
            __asm__ __volatile__("imulq $5, %0, %0\n\timulq $5, %0, %0\n\t"
                                 "imulq $5, %0, %0\n\timulq $5, %0, %0" : "+r"(x));
        double t = mk_now() - t0;
        if (t < best) best = t;
    }
    return 3.0 * 4.0 * (double)iters / best;
}
#endif

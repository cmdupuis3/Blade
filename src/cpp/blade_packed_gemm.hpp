// blade_packed_gemm.hpp -- the native (BLAS-off) matmul kernel, packed, for
// Float64 (`d...`) and Float32 (`s...`): one template over the element.
//
// C = A * B for dense row-skeleton operands (A: m x k, B: k x n, C: m x n),
// and C = A * B^T (gram over two arrays: B n x k, packed by rows instead).
// GotoBLAS-style: B is packed into NR-wide column panels and A into MR-tall
// row panels, K is blocked by KC, and an MR x NR register tile accumulates.
//
// BYTE-IDENTITY with the i-t-j loop it replaces (CodeGenExpr.fs,
// materializeMatmulForm) and with Interp/ArrayOps.matmulArray: every output
// cell starts at 0 and adds a[i][t] * b[t][j] for t ASCENDING. K-blocking
// stores the partial into C and reloads it for the next block, which changes
// no value; zero padding only feeds cells that are never stored. The tile is
// written with GCC vector extensions, NOT FMA intrinsics, so contraction
// follows -ffp-contract exactly as the loop's does: mul-then-add under the
// differential gates' `=off`, fused under the user default `=fast`.
// Measured bitwise against the loop under both, at every shape tested.
//
// Measured (Float64, Zen 3, single thread, cycles per MAC, loop vs packed):
//   61x2003x61  0.62 -> 0.30    203x157x211  0.48 -> 0.17
//   257x255x253 0.49 -> 0.17    1003x1001x997 0.62 -> 0.18   (~67% of FMA peak)
// and 1.4-2.4x over the threaded loop at 8 threads. Below the crossover the
// fixed costs (packing, edge tiles) lose to the loop, which then runs instead.
// WHETHER a shape is worth the packed path is decided at COMPILE time, on the
// literal extents, by ONE predicate: CodeGenExprSupport.packedGemmWorth (the
// emitter calls ?gemm_nn only above it and emits the loop otherwise). This header
// carries no copy of the rule to drift from it.
//
// Only GCC/Clang get the packed path (vector extensions); anything else --
// cl.exe as nvcc's host compiler -- gets a ?gemm_nn that IS the loop.
#pragma once
#include <cstddef>
#include <cstring>
#include <cstdint>
#include <algorithm>
#include "blade_tiles.h"
#ifndef BLADE_LIB_PARK
#define BLADE_LIB_PARK(p) ((void)0)   // see nested_array_utilities.hpp
#endif
#ifdef _OPENMP
#include <omp.h>
#endif

namespace blade_pgemm {

#if defined(__GNUC__) || defined(__clang__)

// The tile's shape is blade_tiles.h's, one for every packed kernel: 6 x 8, or
// 8 x 24 on an AVX-512 target; twice the columns for float. MR is the same for
// both types.
constexpr size_t MR = BLADE_TILE_MR;
constexpr size_t NR = BLADE_TILE_NR;    // double's, for the antisym and simplex drivers
constexpr size_t MC = 480;              // row block, whose A panels are packed once; a multiple of either MR

template <class R> struct TileVec;
template <> struct TileVec<double> { typedef blade_tile_vec type; };
template <> struct TileVec<float> { typedef blade_tile_vecf type; };
/// What depends on the element type R: lanes, tile columns, and the blocking.
template <class R> struct Tile {
    typedef typename TileVec<R>::type Vec;
    static constexpr size_t VL = BLADE_TILE_VBYTES / sizeof(R);
    static constexpr size_t NR = VL * BLADE_TILE_NV;
    /// The first `cnt` lanes, zero (load) or untouched (store) after them.
    template <size_t cnt> BLADE_TILE_INLINE Vec load_n(const R* p) {
        if constexpr (cnt == VL) return blade_tile_load(p);
#if BLADE_TILE_VBYTES == 64
        if constexpr (VL == 8) return (Vec)_mm512_maskz_loadu_pd((__mmask8)((1u << cnt) - 1u), p);
        else return (Vec)_mm512_maskz_loadu_ps((__mmask16)((1u << cnt) - 1u), p);
#else
        // lane by lane into the register: small stores and one wide load of them would stall
        if constexpr (VL == 4) return Vec{p[0], cnt > 1 ? p[1] : R(), cnt > 2 ? p[2] : R(), R()};
        else return Vec{p[0], cnt > 1 ? p[1] : R(), cnt > 2 ? p[2] : R(), cnt > 3 ? p[3] : R(),
                        cnt > 4 ? p[4] : R(), cnt > 5 ? p[5] : R(), cnt > 6 ? p[6] : R(), R()};
#endif
    }
    template <size_t cnt> BLADE_TILE_INLINE void store_n(R* p, Vec v) {
        if constexpr (cnt == VL) { blade_tile_store(p, v); return; }
#if BLADE_TILE_VBYTES == 64
        if constexpr (VL == 8) _mm512_mask_storeu_pd(p, (__mmask8)((1u << cnt) - 1u), (__m512d)v);
        else _mm512_mask_storeu_ps(p, (__mmask16)((1u << cnt) - 1u), (__m512)v);
#else
        for (size_t q = 0; q < cnt; q++) p[q] = v[q];
#endif
    }
    static constexpr size_t KC = 256;   // K block: an A micro-panel (12 / 16 KB, float half) in L1 beside the streaming B
    static constexpr size_t NC = (size_t(16384) / sizeof(R)) / NR * NR;   // column block: the packed B panel (4 MB) in L3
};
// log2 of the least MACs per thread. Measured per system: a fork costs more in
// MinGW's libgomp; on Linux 2^18 is up to twice as fast around 2^20 MACs.
#ifdef _WIN32
constexpr size_t GEMM_GRAIN = 20;
#else
constexpr size_t GEMM_GRAIN = 18;
#endif

/// Grow-only 64-byte-aligned scratch, one per thread (thread_local below):
/// reallocating per call measured as THE mid-size cost (65^3: 0.60x with a
/// fresh allocation, 1.68x reused). Held for the thread's lifetime.
struct Scratch {
    double* raw = nullptr;
    double* p = nullptr;
    size_t cap = 0;
    ~Scratch() { delete[] raw; }
    double* get(size_t need) {
        if (need > cap) {
            delete[] raw;
            raw = nullptr; cap = 0;   // the next line may throw
            raw = new double[need + 8];
            BLADE_LIB_PARK(raw);   // held for the thread, not for the call that grew it
            p = reinterpret_cast<double*>((reinterpret_cast<uintptr_t>(raw) + 63) & ~uintptr_t(63));
            cap = need;
        }
        return p;
    }
    /// The same bytes for `need` elements of R.
    template <class R> R* of(size_t need) { return reinterpret_cast<R*>(get((need * sizeof(R) + 7) / 8)); }
};

template <class R>
inline void pack_a(R* const* A, size_t ic, size_t mc, size_t pc, size_t kc, R* ap) {
    for (size_t ir = 0; ir < mc; ir += MR) {
        const size_t mr = std::min(MR, mc - ir);
        const R* src[MR];
        for (size_t r = 0; r < mr; r++) src[r] = &A[ic + ir + r][pc];
        blade_tile_pack_t(src, mr, MR, kc, ap + ir * kc);
    }
}

template <class R>
inline void pack_b_panel(R* const* B, size_t pc, size_t kc, size_t j0, size_t nr, R* dst) {
    constexpr size_t NR = Tile<R>::NR;
    for (size_t p = 0; p < kc; p++) {
        const R* src = &B[pc + p][j0];
        size_t q = 0;
        for (; q < nr; q++) dst[q] = src[q];
        for (; q < NR; q++) dst[q] = R();
        dst += NR;
    }
}

/// The same panel for C = A * B^T: B's ROWS j0.. are the output columns, so the
/// NR rows are read side by side and each p yields one packed lane group.
template <class R>
inline void pack_bt_panel(R* const* B, size_t pc, size_t kc, size_t j0, size_t nr, R* dst) {
    constexpr size_t NR = Tile<R>::NR;
    const R* src[NR];
    for (size_t q = 0; q < nr; q++) src[q] = &B[j0 + q][pc];
    blade_tile_pack_t(src, nr, NR, kc, dst);
}

/// One MR x NR tile over one K block, running the H column vectors that hold a
/// real lane (H < NV only in a ragged last column panel). `first` seeds from
/// zero (the loop's `T()`); later blocks continue from the partial stored in C.
template <size_t H, class R>
BLADE_TILE_INLINE
void tile_h(size_t kc, const R* ap, const R* bp, R* const* C,
            size_t i0, size_t j0, size_t mr, size_t nr, bool first) {
    typedef typename Tile<R>::Vec Vec;
    constexpr size_t VL = Tile<R>::VL, NR = Tile<R>::NR;
    Vec c[MR][H];
    const bool full = (mr == MR && nr == H * VL);
    if (first) {
        for (size_t r = 0; r < MR; r++) for (size_t h = 0; h < H; h++) c[r][h] = blade_tile_splat(R());
    } else if (full) {
        for (size_t r = 0; r < MR; r++) for (size_t h = 0; h < H; h++) c[r][h] = blade_tile_load(&C[i0 + r][j0 + h * VL]);
    } else {
        R t[MR][H * VL] = {};
        for (size_t r = 0; r < mr; r++) for (size_t q = 0; q < nr; q++) t[r][q] = C[i0 + r][j0 + q];
        std::memcpy(c, t, sizeof c);
    }
    for (size_t p = 0; p < kc; p++) {
        Vec b[H];
        for (size_t h = 0; h < H; h++) b[h] = blade_tile_load(bp + p * NR + h * VL);
        for (size_t r = 0; r < MR; r++) {
            const R a = ap[p * MR + r];
            const Vec av = blade_tile_splat(a);
            for (size_t h = 0; h < H; h++) c[r][h] += av * b[h];
        }
    }
    if (full) {
        for (size_t r = 0; r < MR; r++) for (size_t h = 0; h < H; h++) blade_tile_store(&C[i0 + r][j0 + h * VL], c[r][h]);
    } else {
        R t[MR][H * VL];
        std::memcpy(t, c, sizeof c);
        for (size_t r = 0; r < mr; r++) for (size_t q = 0; q < nr; q++) C[i0 + r][j0 + q] = t[r][q];
    }
}

template <class R>
BLADE_TILE_INLINE
void tile(size_t kc, const R* ap, const R* bp, R* const* C,
          size_t i0, size_t j0, size_t mr, size_t nr, bool first) {
    constexpr size_t VL = Tile<R>::VL;
#if BLADE_TILE_NV == 3
    if (nr > 2 * VL) tile_h<3>(kc, ap, bp, C, i0, j0, mr, nr, first);
    else
#endif
    if (nr > VL) tile_h<2>(kc, ap, bp, C, i0, j0, mr, nr, first);
    else tile_h<1>(kc, ap, bp, C, i0, j0, mr, nr, first);
}

// ---------------------------------------------------------------------------
// THE SAME PRODUCT WITH THE EXTENTS IN THE TYPE (one thread). A library learns
// the shape when it is called; here the compiler knows it, so:
//   * the rows are cut into tiles of 8 (6) and at most two shorter ones of about
//     equal height, each its own loop: no padding rows, and no short tile whose
//     few chains would wait on each other;
//   * the ragged last column panel has its own width;
//   * A is not packed: a tile reads its rows directly;
//   * B is packed only where that pays: always for B^T, else from 24 rows on
//     (a packed panel is aligned, and its rows lie next to each other).
// Every cell is the one ascending chain of the loop, as in the tile above.
// ---------------------------------------------------------------------------

/// Keep a product from being fused into the sum that follows it: the vector passes
/// through an empty asm, so the compiler cannot see that it is a product. For the
/// bodies of `where repro` functions, whose promise is separate rounding, whatever
/// -ffp-contract says for the rest of the program.
template <class V> BLADE_TILE_INLINE void tile_round(V& v) {
#if defined(__AVX512F__)
    __asm__("" : "+v"(v));
#elif defined(__x86_64__) || defined(__i386__)
#if defined(__AVX__)
    __asm__("" : "+x"(v));
#else
    typedef double H __attribute__((vector_size(16)));
    H h[sizeof(V) / 16];
    std::memcpy(h, &v, sizeof v);
    for (H& x : h) __asm__("" : "+x"(x));
    std::memcpy(&v, h, sizeof v);
#endif
#elif defined(__aarch64__)
    typedef double H __attribute__((vector_size(16)));
    H h[sizeof(V) / 16];
    std::memcpy(h, &v, sizeof v);
    for (H& x : h) __asm__("" : "+w"(x));
    std::memcpy(&v, h, sizeof v);
#else
    __asm__("" : "+m"(v));
#endif
}

/// RN rows x H vectors, the last one with LAST real lanes, over kc samples (KCT
/// of them when that is not 0: a product of one sample block has a literal count).
template <size_t RN, size_t H, size_t LAST, bool PACKED, bool NEG, bool SEP, size_t KCT, class R>
static inline BLADE_TILE_WIDE void fixed_tile(size_t kcRun, const R* const* a, R* const* B, const R* bp,
                                              size_t pc, size_t j0, R* const* C, bool first) {
    typedef Tile<R> T;
    constexpr size_t VL = T::VL, E = H - 1;                    // E: the last vector
    const size_t kc = KCT != 0 ? KCT : kcRun;
    typename T::Vec c[RN][H];
    const R* ar[RN];
    for (size_t r = 0; r < RN; r++) ar[r] = a[r] + pc;
    if (KCT != 0 || first) {
        for (size_t r = 0; r < RN; r++)
            for (size_t h = 0; h < H; h++) c[r][h] = blade_tile_splat(NEG ? -R() : R());
    } else {
        for (size_t r = 0; r < RN; r++) {
            for (size_t h = 0; h < E; h++) c[r][h] = blade_tile_load(C[r] + j0 + h * VL);
            c[r][E] = T::template load_n<LAST>(C[r] + j0 + E * VL);
        }
    }
    for (size_t p = 0; p < kc; p++) {
        typename T::Vec b[H];
        const R* const src = PACKED ? bp + p * H * VL : B[pc + p] + j0;
        for (size_t h = 0; h < E; h++) b[h] = blade_tile_load(src + h * VL);
        b[E] = T::template load_n<PACKED ? VL : LAST>(src + E * VL);
        for (size_t r = 0; r < RN; r++) {
            const typename T::Vec av = blade_tile_splat(ar[r][p]);
            for (size_t h = 0; h < H; h++) {
                if constexpr (SEP) {
                    typename T::Vec q = av * b[h];
                    tile_round(q);
                    c[r][h] += q;
                } else c[r][h] += av * b[h];
            }
        }
    }
    for (size_t r = 0; r < RN; r++) {
        for (size_t h = 0; h < E; h++) blade_tile_store(C[r] + j0 + h * VL, c[r][h]);
        T::template store_n<LAST>(C[r] + j0 + E * VL, c[r][E]);
    }
}

/// NEG: the chains start from -0.0, i.e. from their first term. SEP: every product is
/// rounded before it is added (tile_round).
template <size_t M, size_t K, size_t N, bool TRANS_B, class R, bool NEG = false, bool SEP = false>
struct FixedGemm {
    static constexpr size_t VL = Tile<R>::VL, NR = Tile<R>::NR, KC = Tile<R>::KC, KCT = K <= Tile<R>::KC ? K : 0;
    static constexpr size_t NCB = (size_t(240) * 8 / sizeof(R)) / NR * NR;    // columns whose packed K block stays in L2
    static constexpr size_t REM = N % NR, HR = (REM + VL - 1) / VL, LAST = REM == 0 ? VL : REM - (HR - 1) * VL;
    static constexpr size_t MREM = M % MR;
    static constexpr bool SPLIT = MREM != 0 && MREM < MR - 1 && M > MR;       // 8 + rem rows as two tiles
    static constexpr size_t FULL = SPLIT ? M / MR - 1 : M / MR;
    static constexpr size_t R2 = SPLIT ? (MR + MREM + 1) / 2 : MREM, R3 = SPLIT ? (MR + MREM) / 2 : 0;
    static constexpr bool PACKED = TRANS_B || M >= 24 || (BLADE_TILE_VBYTES != 64 && LAST != VL);

    static constexpr size_t ROW_TILES = FULL + (R2 != 0) + (R3 != 0);

    /// The RN rows from i0 across the columns j0 .. j1 of the block that starts at jb.
    template <size_t RN>
    static inline void rows(size_t i0, size_t pc, size_t kc, size_t jb, size_t j0, size_t j1, R* const* A, R* const* B, const R* bp, R* const* C) {
        size_t j = j0;
        for (; j + NR <= j1; j += NR)
            fixed_tile<RN, BLADE_TILE_NV, VL, PACKED, NEG, SEP, KCT, R>(kc, A + i0, B, bp + (j - jb) * kc, pc, j, C + i0, pc == 0);
        if constexpr (REM != 0)
            if (j < j1) fixed_tile<RN, HR, LAST, PACKED, NEG, SEP, KCT, R>(kc, A + i0, B, bp + (j - jb) * kc, pc, j, C + i0, pc == 0);
    }
    static inline void rowTile(size_t q, size_t pc, size_t kc, size_t jb, size_t j0, size_t j1, R* const* A, R* const* B, const R* bp, R* const* C) {
        if (q < FULL) { if constexpr (FULL != 0) rows<MR>(q * MR, pc, kc, jb, j0, j1, A, B, bp, C); }
        else if (q == FULL) { if constexpr (R2 != 0) rows<R2>(FULL * MR, pc, kc, jb, j0, j1, A, B, bp, C); }
        else { if constexpr (R3 != 0) rows<R3>(FULL * MR + R2, pc, kc, jb, j0, j1, A, B, bp, C); }
    }
    static inline void pack(size_t pc, size_t kc, size_t jb, size_t je, R* const* B, R* bp) {
        for (size_t j = jb; j < je; j += NR) {
            const size_t nr = std::min(NR, je - j), w = nr == NR ? NR : HR * VL;
            R* const dst = bp + (j - jb) * kc;
            if (TRANS_B) {
                const R* src[NR];
                for (size_t q = 0; q < nr; q++) src[q] = B[j + q] + pc;
                blade_tile_pack_t(src, nr, w, kc, dst);
            } else if (nr == NR) {
                for (size_t p = 0; p < kc; p++)
                    for (size_t h = 0; h < BLADE_TILE_NV; h++) blade_tile_store(dst + p * NR + h * VL, blade_tile_load(B[pc + p] + j + h * VL));
            } else {
                for (size_t p = 0; p < kc; p++)
                    for (size_t h = 0; h < HR; h++) {
                        const R* const src = B[pc + p] + j + h * VL;
                        blade_tile_store(dst + (p * HR + h) * VL, h + 1 == HR ? Tile<R>::template load_n<LAST>(src) : blade_tile_load(src));
                    }
            }
        }
    }
    /// T = 1: the calling thread, with no OpenMP call at all. Else a team of T: the
    /// column panels are packed by the team, then the row tiles are split over it, each
    /// cut in column parts when there are few of them. Cells are split, sums never.
    static __attribute__((noinline)) void run(R* const* A, R* const* B, R* const* C, size_t T = 1) {
        R* bp = nullptr;
        if constexpr (PACKED) {
            static thread_local Scratch bs;
            bp = bs.of<R>(std::min(KC, K) * std::min(NCB, (N + VL - 1) / VL * VL));
        }
#ifdef _OPENMP
        if (T > 1) {
#pragma omp parallel num_threads((int)T)
            for (size_t pc = 0; pc < K; pc += KC)
                for (size_t jb = 0; jb < N; jb += NCB) {
                    const size_t kc = std::min(KC, K - pc), je = std::min(N, jb + NCB), panels = (je - jb + NR - 1) / NR;
                    if constexpr (PACKED) {
#pragma omp for schedule(static)
                        for (size_t q = 0; q < panels; q++) pack(pc, kc, jb + q * NR, std::min(je, jb + (q + 1) * NR), B, bp + q * NR * kc);
                    }
                    const size_t parts = ROW_TILES >= 4 * T ? 1 : std::min(panels, (4 * T + ROW_TILES - 1) / ROW_TILES);
#pragma omp for schedule(static) collapse(2)
                    for (size_t w = 0; w < parts; w++)
                        for (size_t q = 0; q < ROW_TILES; q++)
                            rowTile(q, pc, kc, jb, jb + panels * w / parts * NR, std::min(je, jb + panels * (w + 1) / parts * NR), A, B, bp, C);
                }
            return;
        }
#else
        (void)T;
#endif
        for (size_t pc = 0; pc < K; pc += KC)
            for (size_t jb = 0; jb < N; jb += NCB) {
                const size_t kc = std::min(KC, K - pc), je = std::min(N, jb + NCB);
                if constexpr (PACKED) pack(pc, kc, jb, je, B, bp);
                for (size_t q = 0; q < ROW_TILES; q++) rowTile(q, pc, kc, jb, jb, je, A, B, bp, C);
            }
    }
};

/// The same two products with run-time extents, for src/microkernels and the tile
/// tests; an emitted call names its extents and takes FixedGemm above.
/// The driver both products share: C (m x n) = A (m x k) * op(B), where
/// TRANS_B says how B is packed and nothing else (B is k x n, or n x k when
/// transposed). `threaded` is the emitter's thread-emission knob
/// (BLADE_OMP_THREADS): false keeps the whole call on the calling thread.
/// Rows of C are split across threads; no cell's summation is, so the
/// result is the same for every team size.
template <bool TRANS_B, class R>
inline void gemm_driver(size_t m, size_t k, size_t n,
                        R* const* A, R* const* B, R* const* C, bool threaded) {
    constexpr size_t KC = Tile<R>::KC, NC = Tile<R>::NC, NR = Tile<R>::NR;
    constexpr size_t NL2 = size_t(2048) / sizeof(R) / NR * NR;   // columns whose packed K block (512 KB) stays in L2
    if (m == 0 || n == 0) return;
    if (k == 0) {
        for (size_t i = 0; i < m; i++) for (size_t j = 0; j < n; j++) C[i][j] = R();
        return;
    }
    static thread_local Scratch bscratch;
    const size_t npad = (std::min(NC, n) + NR - 1) / NR * NR;
    R* bp = bscratch.of<R>(std::min(KC, k) * npad);
    // Team: at least 2^GEMM_GRAIN MACs per thread -- below that fork/join
    // costs more than the split buys.
    size_t T = 1;
#ifdef _OPENMP
    if (threaded && !omp_in_parallel())
        T = std::max<size_t>(1, std::min<size_t>((size_t)omp_get_max_threads(), (m * n * k) >> GEMM_GRAIN));
#else
    (void)threaded;
#endif
    // Few row panels for the team: every thread takes column panels instead,
    // against one packed A that they share.
    const size_t rp = (m + MR - 1) / MR, cp = (std::min(NC, n) + NR - 1) / NR;
    const bool byCols = T > 1 && rp < 2 * T && cp > rp;
    static thread_local Scratch sharedA;
    R* const apAll = byCols ? sharedA.of<R>(rp * MR * std::min(KC, k)) : nullptr;
    // Row blocks: a multiple of T of them (balanced rounds), each <= MC rows.
    const size_t nblk = T * ((m + T * MC - 1) / (T * MC));
    const size_t mcEff = std::max(MR, ((m + nblk - 1) / nblk + MR - 1) / MR * MR);
    for (size_t jc = 0; jc < n; jc += NC) {
        const size_t nc = std::min(NC, n - jc);
        for (size_t pc = 0; pc < k; pc += KC) {
            const size_t kc = std::min(KC, k - pc);
            const bool first = (pc == 0);
#ifdef _OPENMP
#pragma omp parallel num_threads((int)T) if (T > 1)
#endif
            {
#ifdef _OPENMP
#pragma omp for schedule(static)
#endif
                for (size_t jr = 0; jr < nc; jr += NR) {
                    if (TRANS_B) pack_bt_panel(B, pc, kc, jc + jr, std::min(NR, nc - jr), bp + jr * kc);
                    else pack_b_panel(B, pc, kc, jc + jr, std::min(NR, nc - jr), bp + jr * kc);
                }
                if (byCols) {
#ifdef _OPENMP
#pragma omp for schedule(static)
#endif
                    for (size_t ir = 0; ir < m; ir += MR) pack_a(A, ir, std::min(MR, m - ir), pc, kc, apAll + ir * kc);
#ifdef _OPENMP
#pragma omp for schedule(static)
#endif
                    for (size_t jr = 0; jr < nc; jr += NR)
                        for (size_t ir = 0; ir < m; ir += MR)
                            tile(kc, apAll + ir * kc, bp + jr * kc, C, ir, jc + jr,
                                 std::min(MR, m - ir), std::min(NR, nc - jr), first);
                } else {
                static thread_local Scratch ascratch;
                R* ap = ascratch.of<R>((mcEff + MR) * kc);
#ifdef _OPENMP
#pragma omp for schedule(static)
#endif
                for (size_t ic = 0; ic < m; ic += mcEff) {
                    const size_t mc = std::min(mcEff, m - ic);
                    pack_a(A, ic, mc, pc, kc, ap);
                    for (size_t jb = 0; jb < nc; jb += NL2)
                        for (size_t ir = 0; ir < mc; ir += MR)
                            for (size_t jr = jb; jr < std::min(nc, jb + NL2); jr += NR)
                                tile(kc, ap + ir * kc, bp + jr * kc, C, ic + ir, jc + jr,
                                     std::min(MR, mc - ir), std::min(NR, nc - jr), first);
                }
                }
            }
        }
    }
}

/// The product with the extents in the type, on the calling thread or, above
/// the grain, on a team.
template <size_t M, size_t K, size_t N, bool TRANS_B, bool NEG, bool SEP, class R>
inline void gemm_fixed(R* const* A, R* const* B, R* const* C, bool threaded) {
    size_t T = 1;
#ifdef _OPENMP
    if (threaded && ((M * N * K) >> GEMM_GRAIN) > 1 && !omp_in_parallel())
        T = std::min<size_t>((size_t)omp_get_max_threads(), (M * N * K) >> GEMM_GRAIN);
#else
    (void)threaded;
#endif
    FixedGemm<M, K, N, TRANS_B, R, NEG, SEP>::run(A, B, C, T);
}

/// A table of COUNT entries: on the stack when small.
template <class T, size_t COUNT, bool SMALL = (COUNT <= 1024)> struct Table {
    T at[COUNT];
    T* get() { return at; }
};
template <class T, size_t COUNT> struct Table<T, COUNT, false> {
    T* at = new T[COUNT];
    Table() = default;
    Table(const Table&) = delete;
    Table& operator=(const Table&) = delete;
    ~Table() { delete[] at; }
    T* get() { return at; }
};

/// One output axis of a contraction: its extent and its stride in the operand
/// that is broadcast (U), in the one that is vectorized (V) and in the output.
struct ContractAxis { size_t n, u, v, c; };

/// A contraction of two dense operands,
///     c[batch, rows, col] = sum_t u[batch, rows, t] * v[batch, t, col],
/// on the register tile. `rows` are the output axes that only U has (M cells),
/// `col` is the innermost run of output axes, which only V has (N cells next to
/// each other), `batch` the rest. ku is t's stride in U; kv is the stride of
/// V's rows, which run over col (TRANS_V false: one row per t) or over t (one
/// row per col). Only pointers are gathered: no operand is transposed, but a U
/// whose t axis is not its last is copied, M x K cells at a time.
/// Per cell: the seed (+0.0; NEG: -0.0), then += u * v for t ascending, then
/// the scale once. Threads take batches, or rows inside the single batch.
template <size_t M, size_t K, size_t N, bool TRANS_V, bool NEG, bool SEP, class R, size_t NR_, size_t NB>
inline void contract(const R* u, const R* v, R* c, size_t ku, size_t kv,
                     const ContractAxis (&rows)[NR_], const ContractAxis (&batch)[NB],
                     int sk, R sc, bool threaded) {
    constexpr size_t VR = TRANS_V ? N : K;
    size_t nbatch = 1;
    for (size_t a = 0; a < NB; a++) nbatch *= batch[a].n;
    Table<size_t, M> ruT, rcT;                // the rows' offsets, last axis fastest
    size_t* const ru = ruT.get();
    size_t* const rc = rcT.get();
    {
        size_t len = 1;
        ru[0] = rc[0] = 0;
        for (size_t a = 0; a < NR_; a++) {
            const size_t n = rows[a].n;
            for (size_t i = len; i-- > 0;)
                for (size_t q = n; q-- > 0;) { ru[i * n + q] = ru[i] + q * rows[a].u; rc[i * n + q] = rc[i] + q * rows[a].c; }
            len *= n;
        }
    }
    auto one = [&](size_t b, bool team) {
        size_t ou = 0, ov = 0, oc = 0;
        for (size_t a = NB; a-- > 0;) {
            const size_t q = b % batch[a].n;
            b /= batch[a].n;
            ou += q * batch[a].u; ov += q * batch[a].v; oc += q * batch[a].c;
        }
        Table<R*, M> urT, crT;
        Table<R*, VR> vrT;
        R** const ur = urT.get();
        R** const vr = vrT.get();
        R** const cr = crT.get();
        for (size_t r = 0; r < M; r++) { ur[r] = const_cast<R*>(u) + ou + ru[r]; cr[r] = c + oc + rc[r]; }
        for (size_t t = 0; t < VR; t++) vr[t] = const_cast<R*>(v) + ov + t * kv;
        if (ku != 1) {
            static thread_local Scratch us;
            R* const p = us.of<R>(M * K);
            for (size_t r = 0; r < M; r++) {
                for (size_t t = 0; t < K; t++) p[r * K + t] = ur[r][t * ku];
                ur[r] = p + r * K;
            }
        }
        gemm_fixed<M, K, N, TRANS_V, NEG, SEP>(ur, vr, cr, team);
        if (sk != BLADE_TILE_SCALE_NONE)
            for (size_t r = 0; r < M; r++)
                for (size_t j = 0; j < N; j++) cr[r][j] = blade_tile_scale1(cr[r][j], sk, sc);
    };
#ifdef _OPENMP
    if (threaded && nbatch > 1 && !omp_in_parallel()) {
        const size_t T = std::min<size_t>(std::min<size_t>((size_t)omp_get_max_threads(), nbatch), (nbatch * M * N * K) >> GEMM_GRAIN);
        if (T > 1) {
#pragma omp parallel for num_threads((int)T) schedule(static)
            for (size_t b = 0; b < nbatch; b++) one(b, false);
            return;
        }
    }
#endif
    for (size_t b = 0; b < nbatch; b++) one(b, threaded && nbatch == 1);
}

// ---------------------------------------------------------------------------
// Packed-triangle SYRK: C(i, j) = sum_s X(i, s) X(j, s) over Blade's packed
// upper triangle (i + S <= j < p), the BLAS-off arm of the same-array `comm`
// row contraction (LinAlgPatterns.(|BlasL3|_|), dispatched by
// CodeGenLoopNest.tryGenSyrkDispatch). The arithmetic is blade_tiles.h's
// (shared with the LLVM lane's future driver); this is the C++ driver: the
// blocking, the packing scratch and the thread team.
//
// BITWISE the serial per-cell prodsum (`double __ps = 0; for t ascending:
// __ps += X[i][t] * X[j][t]`, float for float) under the same -ffp-contract: each cell is one
// ascending chain, K blocks store and reload the exact partial, cells are split
// across threads but sums never are (same bits for every team size). Proven
// under =off, verified under =fast by cpp/syrk_tile_tests.cpp.
//
// Blocking (Zen 3: 32 KB L1d, 512 KB L2 per core; L3 per CCD 16 MB on the
// bench box's Ryzen 7 5800HS -- 32 MB only on the desktop parts):
//   KC  the sample block, BALANCED: nkb = ceil(k / TRI_KC_MAX) blocks of
//       ceil(k / nkb) samples (k = 1001 -> 3 x 334, never 2 x 336 + 329), so the
//       last block is never a runt. The A micro-panel (MR x KC: 16 or 21 KB at 334)
//       stays in L1 for a whole row panel, beside the B lines streaming through.
//   NC  the column block packed as B: NC x KC (240 x 334: 640 KB) stays in L2.
//       It was 2048 columns, in L3; on the AVX-512 CPU of bench/notes/perf-review-2026-12-26.md (section 11)
//       the smaller block is 1.05x to 1.3x faster at 1601 x 1001, the same below p = 480.
// ORDER: a GROUP of G row panels (MR rows each; G = the emitter's rowGroup,
// BLADE_TILE_TUNE syrk_g) is OUTER and the column panels from the group's
// first diagonal rightward are INNER, so the A micro-panels stay in L1 (G = 1)
// or L2 while the column panels stream from L2. With this column block G = 1
// and G = 4 measured within 2% of each other.
// COLUMN PANELS are top-aligned (blade_tiles.h "PANEL ALIGNMENT"): the ragged
// panel is the first of each column block, under every diagonal but row 0's.
//
// WHETHER a shape is worth it is decided at COMPILE time on literal extents by
// CodeGenExprSupport.packedTriWorth; the header carries no copy of the rule.
// ---------------------------------------------------------------------------

constexpr size_t TRI_KC_MAX = 336;
constexpr size_t TRI_NC = 240;
constexpr size_t TRI_G_MAX = 8;     // row panels per group, cap (bounds the A scratch)

/// The balanced sample block for k samples under a cap of kcMax.
inline size_t tri_kc(size_t k, size_t kcMax) {
    const size_t nkb = (k + kcMax - 1) / kcMax;
    return (k + nkb - 1) / nkb;
}

/// C = X X^T over the packed triangle. X: p row pointers, each k contiguous
/// samples. C: p row pointers, C[i] pointing at cell (i, i + S) (Blade's
/// left-justified packed rows; C[i][jr] = cell (i, i + S + jr)). `threaded` is
/// the emitter's thread knob AND the source's omp licence: false keeps the
/// whole call on the calling thread. kcMax is the sample-block cap (the default
/// is the tuned value; the tests shrink it to force several K blocks).
///
/// sk / sc: the kernel's scalar tail (`/ d`, `* s`; blade_tiles.h's
/// BLADE_TILE_SCALE_* codes), applied by the LAST K block's tile to the
/// finished sum as it is stored -- the same one operation the separate
/// post-pass applied, without the pass.
///
/// rowGroup (G): row panels visited TOGETHER against each column panel --
/// G A micro-panels are packed (G x MR x KC: 64 or 86 KB at G = 4, L2), and the
/// column panels from the group's first diagonal rightward are each loaded
/// ONCE from L3 and reused G times from L1 (21 KB at KC = 334), instead of
/// once per row panel. G = 1 is the previous order (every B byte from L3 per
/// row panel). The output is G x 6 sequential row streams. Each cell is still
/// one owner's chain in one order: no bit depends on G.
///
/// edge: the edge tiles' kloop (blade_tiles.h blade_tri_tile_edge; BLADE_TILE_TUNE
/// tri_edge): 0 = the full MR x NR kloop, 1 = only the accumulators with a real
/// lane. Speed only: the same stored bits.
template <class R>
inline void syrk_tri(size_t p, size_t k, R* const* X, R* const* C, size_t S, bool threaded,
                     size_t kcMax, int sk, R sc, size_t rowGroup, int edge) {
    constexpr size_t NR = Tile<R>::NR;
    if (p <= S) return;
    if (k == 0) {
        // The empty sum: every cell is the seed, +0.0 (then the tail).
        for (size_t i = 0; i + S < p; i++)
            for (size_t jr = 0; jr < p - i - S; jr++) C[i][jr] = blade_tile_scale1(R(), sk, sc);
        return;
    }
    const size_t kcn = tri_kc(k, kcMax == 0 ? TRI_KC_MAX : kcMax);
    const size_t G = std::max<size_t>(1, std::min<size_t>(rowGroup, TRI_G_MAX));
    static thread_local Scratch bscratch;
    // Team: at least ~1M FMAs per thread.
    size_t T = 1;
#ifdef _OPENMP
    if (threaded && !omp_in_parallel())
        T = std::max<size_t>(1, std::min<size_t>((size_t)omp_get_max_threads(), (p * p / 2 * k) >> 20));
#else
    (void)threaded;
    (void)T;
#endif
    for (size_t jc = 0; jc < p; jc += TRI_NC) {
        const size_t nc = std::min(TRI_NC, p - jc);
        const size_t nq = blade_tile_npanels(nc, NR);     // column panels, the ragged one FIRST
        const size_t jEnd = jc + nc;
        // rows that meet this column block: i + S <= jEnd - 1
        const size_t iTop = std::min(p, jEnd - S);
        R* bp = bscratch.of<R>(kcn * nq * NR);
        for (size_t pc = 0; pc < k; pc += kcn) {      // ascending: the chain order
            const size_t kc = std::min(kcn, k - pc);
            const int first = (pc == 0);
            const int skb = (pc + kc >= k) ? sk : BLADE_TILE_SCALE_NONE;   // the tail: last block only
            auto packB = [&](size_t q) {
                const R* src[NR];
                const size_t lo = blade_tile_panel_lo(jc, nc, NR, q);
                const size_t rows = blade_tile_panel_hi(jc, nc, NR, q) - lo;
                for (size_t t = 0; t < rows; t++) src[t] = X[lo + t] + pc;
                blade_tile_pack_t(src, rows, NR, kc, bp + q * NR * kc);
            };
            // One GROUP of up to G row panels (MR rows each) across the column
            // block, from the group's first diagonal rightward: each column
            // panel against every row panel of the group that reaches it.
            // `ap` is the executing thread's own A scratch (G micro-panels).
            auto rowGroupVisit = [&](size_t i0g, R* ap) {
                const size_t ng = std::min(G, (iTop - i0g + MR - 1) / MR);
                R* crow[TRI_G_MAX][MR];
                size_t mrs[TRI_G_MAX];
                for (size_t g = 0; g < ng; g++) {
                    const size_t i0 = i0g + g * MR;
                    const size_t mr = std::min(MR, iTop - i0);
                    const R* src[MR];
                    for (size_t r = 0; r < mr; r++) src[r] = X[i0 + r] + pc;
                    blade_tile_pack_t(src, mr, MR, kc, ap + g * MR * kc);
                    for (size_t r = 0; r < MR; r++) crow[g][r] = (r < mr) ? C[i0 + r] : nullptr;
                    mrs[g] = mr;
                }
                // first column panel reaching the group's first diagonal (i0g + S)
                const size_t q0 = blade_tile_panel_first(jc, nc, NR, i0g + S);
                for (size_t q = q0; q < nq; q++) {
                    const size_t j0 = blade_tile_panel_lo(jc, nc, NR, q);
                    const size_t jhi = blade_tile_panel_hi(jc, nc, NR, q);
                    const size_t nr = jhi - j0;
                    const R* bq = bp + q * NR * kc;
                    for (size_t g = 0; g < ng; g++) {
                        const size_t i0 = i0g + g * MR, mr = mrs[g];
                        if (jhi <= i0 + S) continue;          // wholly left of this row panel's diagonal
                        if (mr == MR && nr == NR && j0 >= i0 + (MR - 1) + S)
                            blade_tri_tile_full(kc, ap + g * MR * kc, bq, crow[g], j0 - i0 - S, first, skb, sc);
                        else
                            blade_tri_tile_edge(kc, ap + g * MR * kc, bq, crow[g], i0, j0, mr, nr, S, first, skb, sc, edge);
                    }
                }
            };
            static thread_local Scratch ascratch;     // private per executing thread
#ifdef _OPENMP
            if (T > 1) {
                // Row groups under a team: dynamic (the triangle makes upper
                // groups longer). Each cell has ONE owner per K block and the K
                // blocks are sequential, so the bits never depend on T.
#pragma omp parallel num_threads((int)T)
                {
#pragma omp for schedule(static)
                    for (size_t q = 0; q < nq; q++) packB(q);
                    R* ap = ascratch.of<R>(G * MR * kc);
#pragma omp for schedule(dynamic, 1)
                    for (size_t i0g = 0; i0g < iTop; i0g += G * MR) rowGroupVisit(i0g, ap);
                }
                continue;
            }
#endif
            // Serial: no OpenMP runtime call at all (an `if(false)` parallel
            // region still costs ~17 us per K block -- measured to dominate
            // below ~50^2 x 50).
            for (size_t q = 0; q < nq; q++) packB(q);
            R* ap = ascratch.of<R>(G * MR * kc);
            for (size_t i0g = 0; i0g < iTop; i0g += G * MR) rowGroupVisit(i0g, ap);
        }
    }
}

// ---------------------------------------------------------------------------
// The antisym pair over Blade's STRICT packed triangle (review item M7):
//     L(i, j) = sum_s X(i,s) Y(j,s) - sum_s X(j,s) Y(i,s),  i < j < p,
// X(r, s) = Z[r][cx][s], Y(r, s) = Z[r][cy][s] (the stacked-inputs array
// Z(p, c, n) of `method_for(Z, Z) <@> lambda(a, b) where anticomm(a, b) ->
// prodsum(a(cx), b(cy)) - prodsum(b(cx), a(cy))`), then the kernel's scale.
// The arithmetic is blade_tiles.h's (blade_anti_tile_seq / _4x4); this is the
// C++ driver: packing, blocking and the thread team.
//
// BITWISE the serial per-cell form under the same -ffp-contract: each P and Q
// is one ascending chain run whole inside ONE tile visit, the subtraction once
// after both. No partial ever reaches the pool: the optional sample blocks
// (kcMax, blade_tiles.h blade_anti_kc) spill the exact P / Q partials to two
// 48-double arrays LOCAL to the visit and reload them, which adds no rounding.
// Cells are split across threads, sums never are, so every team size gives
// the same bits.
//
// Blocking: a column block of NC j-rows is packed as X(j) and Y(j) panels over
// the WHOLE sample range (2 * NC * n doubles, capped at ~8 MB -- half of the
// bench box's 16 MB L3, the other half left to the A side, the pool and the
// other cores; not retuned since the L3 figure was corrected); then GROUPS of
// G row panels (MR rows each, X(i) and Y(i) packed, G * 2 * MR * n doubles per
// thread, L2) visit the column tiles from the group's first diagonal rightward
// -- the syrk driver's rowGroupVisit order: each column panel's X(j) / Y(j)
// pair (2 * NR * n doubles) is visited by every member row panel that
// reaches it, back to back. Each member rereads the pair; the modeled
// lower-cache traffic assumes one fetch per group and residency across its
// visits (a cache model, not a guaranteed fetch count). The expert
// Fortran runs the same two-tile scheme with the whole n per tile
// (bench/kernels/antisym/expert.f90).
//
// ROW GROUPS ARE BITWISE-NEUTRAL: whole-call grouping visits exactly the same
// (i0, j0) tiles with the same (i0, j0, mr, nr, panels, kcMax) arguments as
// G = 1; each call runs its cells' chains to completion and stores them once
// (no reduction between stores, no stored diagonal, no scale pass), calls
// never interleave and the output never aliases an input. Only the GLOBAL
// store order changes, so the pool bytes are the same for every G; G = 1 is
// the previous visiting order exactly. G is chosen at COMPILE time
// (CodeGenExprSupport.antisymRowGroup): by default 1 for a serial call and
// the cache budget for a team-ELIGIBLE one -- `threaded` and the static cap
// (p * p * n) >> 20 below at least 2 (round 3); under BLADE_TILE_TUNE
// anti_g=0 the largest fitting G in {4, 2} -- G A-pairs plus the ACTIVE B pair
// within half of Zen 3's 512 KiB L2 -- otherwise 1 (which need not fit
// either); anti_g=1..8 forces it.
//
// pool: the strict packed pool base (row i starts at i (2p - i - 1) / 2).
// variant: 2 = blocked (the default, anti_blocked below); 0 = sequential MR x NR
// and 1 = paired 4 x 4 are the whole-chain visits described above, kept for A/B.
// ---------------------------------------------------------------------------

inline size_t anti_nc(size_t n, size_t W) {
    const size_t cap = (size_t(8) << 20) / sizeof(double) / 2;   // doubles per side
    size_t nc = (n == 0) ? 4096 : cap / n;
    nc = nc / W * W;
    return std::max(W, std::min<size_t>(nc, 4096));
}

/// One tile of the blocked antisym driver: the chains of `kc` samples into an
/// aligned MR x NR buffer that keeps the exact partials between sample blocks.
/// VB: the vector operand first (Q's source factor order).
template <bool VB>
BLADE_TILE_INLINE void anti_buf_tile(size_t kc, const double* ap, const double* bp, double* buf, bool first) {
    blade_tile_vec c[MR][BLADE_TILE_NV];
    constexpr size_t VL = NR / BLADE_TILE_NV;
    for (size_t r = 0; r < MR; r++)
        for (size_t h = 0; h < BLADE_TILE_NV; h++) c[r][h] = first ? blade_tile_splat(0.0) : blade_tile_load(buf + r * NR + h * VL);
    if (VB) blade_tri_kloop_vb(kc, ap, bp, c);
    else blade_tri_kloop(kc, ap, bp, c);
    for (size_t r = 0; r < MR; r++)
        for (size_t h = 0; h < BLADE_TILE_NV; h++) blade_tile_store(buf + r * NR + h * VL, c[r][h]);
}

constexpr size_t ANTI_KC = 256;       // samples per block: a row panel (16 KB) in L1
constexpr size_t ANTI_NCB = 240;      // columns per block: their packed sample block (480 KB) in L2
constexpr size_t ANTI_MCB = 96;       // rows per block: with the columns, 2 x 180 KB of partials

/// The blocked schedule: a block of rows meets a block of columns, and every
/// sample block runs the P chains and then the Q chains over the whole block.
/// The exact partials of P and Q wait in two local buffers (never in the pool),
/// and the difference is formed once per cell after both chains are complete.
/// So the panels a tile reads come from L1 and L2, where the whole-chain visit
/// (n samples a tile) read them from L3.
inline void anti_blocked(size_t p, size_t n, double* const* const* Z, size_t cx, size_t cy,
                         double* pool, int sk, double sc, size_t T) {
    auto rowStart = [&](size_t i) { return pool + i * (2 * p - i - 1) / 2; };
    const size_t kcn = std::max<size_t>(1, tri_kc(n, ANTI_KC));
    static thread_local Scratch bxs, bys;
    // Rows a block: small enough that a team can balance the triangle.
    const size_t mcb = T > 1 ? std::max(MR, std::min(ANTI_MCB, (p / (8 * T) + MR - 1) / MR * MR)) : ANTI_MCB;
    for (size_t jc = 0; jc < p; jc += ANTI_NCB) {
        const size_t nc = std::min(ANTI_NCB, p - jc), nq = blade_tile_npanels(nc, NR), iTop = std::min(p, jc + nc - 1);
        double* const bxp = bxs.get(n * nq * NR + 1);
        double* const byp = bys.get(n * nq * NR + 1);
        // Panel q of the sample block at pc: nq * NR * pc + q * NR * kc.
        auto packB = [&](size_t q) {
            const double *sx[NR], *sy[NR];
            const size_t lo = blade_tile_panel_lo(jc, nc, NR, q), rows = blade_tile_panel_hi(jc, nc, NR, q) - lo;
            for (size_t pc = 0; pc < n; pc += kcn) {
                const size_t kc = std::min(kcn, n - pc), at = nq * NR * pc + q * NR * kc;
                for (size_t t = 0; t < rows; t++) { sx[t] = Z[lo + t][cx] + pc; sy[t] = Z[lo + t][cy] + pc; }
                blade_tile_pack_t(sx, rows, NR, kc, bxp + at);
                blade_tile_pack_t(sy, rows, NR, kc, byp + at);
            }
        };
        auto rowBlock = [&](size_t ic, double* ap, double* buf) {
            const size_t mc = std::min(mcb, iTop - ic), np = (mc + MR - 1) / MR, cell = MR * NR;
            const double *sx[MR], *sy[MR];
            for (size_t pc = 0; pc < n; pc += kcn) {
                const size_t kc = std::min(kcn, n - pc);
                const double* const bx = bxp + nq * NR * pc;
                const double* const by = byp + nq * NR * pc;
                for (size_t g = 0; g < np; g++) {
                    const size_t i0 = ic + g * MR, mr = std::min(MR, ic + mc - i0);
                    for (size_t r = 0; r < mr; r++) { sx[r] = Z[i0 + r][cx] + pc; sy[r] = Z[i0 + r][cy] + pc; }
                    const size_t q0 = blade_tile_panel_first(jc, nc, NR, i0 + 1);
                    blade_tile_pack_t(sx, mr, MR, kc, ap);
                    for (size_t q = q0; q < nq; q++) anti_buf_tile<false>(kc, ap, by + q * NR * kc, buf + (g * nq + q) * 2 * cell, pc == 0);
                    blade_tile_pack_t(sy, mr, MR, kc, ap);
                    for (size_t q = q0; q < nq; q++) anti_buf_tile<true>(kc, ap, bx + q * NR * kc, buf + (g * nq + q) * 2 * cell + cell, pc == 0);
                }
            }
            for (size_t g = 0; g < np; g++) {
                const size_t i0 = ic + g * MR, mr = std::min(MR, ic + mc - i0);
                const size_t q0 = blade_tile_panel_first(jc, nc, NR, i0 + 1);
                for (size_t r = 0; r < mr; r++) {
                    double* const crow = rowStart(i0 + r);
                    for (size_t q = q0; q < nq; q++) {
                        const size_t j0 = blade_tile_panel_lo(jc, nc, NR, q), nr = blade_tile_panel_hi(jc, nc, NR, q) - j0;
                        const double* const P = buf + (g * nq + q) * 2 * cell + r * NR;
                        blade_anti_store_row(crow, i0 + r, j0, nr, NR, P, P + cell, sk, sc);
                    }
                }
            }
        };
        const size_t bufCells = ((mcb + MR - 1) / MR) * nq * 2 * MR * NR;
        static thread_local Scratch as, cs;
#ifdef _OPENMP
        if (T > 1) {
#pragma omp parallel num_threads((int)T)
            {
#pragma omp for schedule(static)
                for (size_t q = 0; q < nq; q++) packB(q);
                double* ap = as.get(MR * kcn);
                double* buf = cs.get(bufCells);
#pragma omp for schedule(dynamic, 1)
                for (size_t ic = 0; ic < iTop; ic += mcb) rowBlock(ic, ap, buf);
            }
            continue;
        }
#endif
        for (size_t q = 0; q < nq; q++) packB(q);
        double* ap = as.get(MR * kcn);
        double* buf = cs.get(bufCells);
        for (size_t ic = 0; ic < iTop; ic += mcb) rowBlock(ic, ap, buf);
    }
}

/// kcMax: the sample-block cap INSIDE a tile visit (blade_anti_kc: balanced
/// blocks, P and Q partials in the tile's own spill, never the pool); 0 = the
/// whole chain in one block. rowGroup (G, clamped to 1..TRI_G_MAX): row panels
/// visited together against each column panel. Speed only: no bit depends on
/// either.
inline void dantisym_tri(size_t p, size_t n, double* const* const* Z, size_t cx, size_t cy,
                         double* pool, int sk, double sc, bool threaded, int variant,
                         size_t ncMax = 0, size_t kcMax = 0, size_t rowGroup = 1) {
    if (p <= 1) return;                       // the strict triangle is empty
    const bool paired = (variant == 1);
    const size_t RM = paired ? (size_t)BLADE_ANTI4_MR : MR;
    const size_t RN = paired ? (size_t)BLADE_ANTI4_NR : NR;
    const size_t G = std::max<size_t>(1, std::min<size_t>(rowGroup, TRI_G_MAX));
    size_t NCb = anti_nc(n, RN);
    if (ncMax != 0) NCb = std::max(RN, std::min(NCb, ncMax / RN * RN));
    static thread_local Scratch bxs, bys;
    size_t T = 1;
#ifdef _OPENMP
    if (threaded && !omp_in_parallel())
        T = std::max<size_t>(1, std::min<size_t>((size_t)omp_get_max_threads(), (p * p * n) >> 20));
#else
    (void)threaded;
    (void)T;
#endif
    if (variant == 2 && n > 0) { anti_blocked(p, n, Z, cx, cy, pool, sk, sc, T); return; }
    auto rowStart = [&](size_t i) { return pool + i * (2 * p - i - 1) / 2; };
    for (size_t jc = 0; jc < p; jc += NCb) {
        const size_t nc = std::min(NCb, p - jc);
        const size_t nq = blade_tile_npanels(nc, RN);     // column panels, the ragged one FIRST
        const size_t jEnd = jc + nc;
        const size_t iTop = std::min(p, jEnd - 1);    // rows meeting the block: i + 1 <= jEnd - 1
        double* bxp = bxs.get(n * nq * RN + 1);
        double* byp = bys.get(n * nq * RN + 1);
        auto packB = [&](size_t q) {
            const double* sx[NR];
            const double* sy[NR];
            const size_t lo = blade_tile_panel_lo(jc, nc, RN, q);
            const size_t rows = blade_tile_panel_hi(jc, nc, RN, q) - lo;
            for (size_t t = 0; t < rows; t++) { sx[t] = Z[lo + t][cx]; sy[t] = Z[lo + t][cy]; }
            blade_tile_pack_t(sx, rows, RN, n, bxp + q * RN * n);
            blade_tile_pack_t(sy, rows, RN, n, byp + q * RN * n);
        };
        // One GROUP of up to G row panels (RM rows each) across the column
        // block, from the group's first diagonal rightward: each column panel
        // against every member row panel that reaches it, with that panel's
        // own (i0, j0, mr, nr) -- the call G = 1 makes. axp / ayp: the
        // executing thread's own A scratch, G panels of RM x n each.
        auto rowGroupVisit = [&](size_t i0g, double* axp, double* ayp) {
            const size_t ng = std::min(G, (iTop - i0g + RM - 1) / RM);
            double* crow[TRI_G_MAX][MR];
            size_t mrs[TRI_G_MAX];
            for (size_t g = 0; g < ng; g++) {
                const size_t i0 = i0g + g * RM;
                const size_t mr = std::min(RM, iTop - i0);
                const double* sx[MR];
                const double* sy[MR];
                for (size_t r = 0; r < mr; r++) { sx[r] = Z[i0 + r][cx]; sy[r] = Z[i0 + r][cy]; }
                blade_tile_pack_t(sx, mr, RM, n, axp + g * RM * n);
                blade_tile_pack_t(sy, mr, RM, n, ayp + g * RM * n);
                for (size_t r = 0; r < MR; r++) crow[g][r] = (r < mr) ? rowStart(i0 + r) : nullptr;
                mrs[g] = mr;
            }
            // first column panel reaching the group's first cell (i0g + 1)
            const size_t q0 = blade_tile_panel_first(jc, nc, RN, i0g + 1);
            for (size_t q = q0; q < nq; q++) {
                const size_t j0 = blade_tile_panel_lo(jc, nc, RN, q);
                const size_t jhi = blade_tile_panel_hi(jc, nc, RN, q);
                const size_t nr = jhi - j0;
                const double* bxq = bxp + q * RN * n;
                const double* byq = byp + q * RN * n;
                for (size_t g = 0; g < ng; g++) {
                    const size_t i0 = i0g + g * RM, mr = mrs[g];
                    if (jhi <= i0 + 1) continue;          // wholly left of this row panel's first cell
                    if (paired)
                        blade_anti_tile_4x4(n, axp + g * RM * n, ayp + g * RM * n, bxq, byq, crow[g], i0, j0, mr, nr, sk, sc, kcMax);
                    else
                        blade_anti_tile_seq(n, axp + g * RM * n, ayp + g * RM * n, bxq, byq, crow[g], i0, j0, mr, nr, sk, sc, kcMax);
                }
            }
        };
        static thread_local Scratch axs, ays;      // private per executing thread
#ifdef _OPENMP
        if (T > 1) {
#pragma omp parallel num_threads((int)T)
            {
#pragma omp for schedule(static)
                for (size_t q = 0; q < nq; q++) packB(q);
                double* axp = axs.get(G * RM * n + 1);
                double* ayp = ays.get(G * RM * n + 1);
#pragma omp for schedule(dynamic, 1)
                for (size_t i0g = 0; i0g < iTop; i0g += G * RM) rowGroupVisit(i0g, axp, ayp);
            }
            continue;
        }
#endif
        for (size_t q = 0; q < nq; q++) packB(q);
        double* axp = axs.get(G * RM * n + 1);
        double* ayp = ays.get(G * RM * n + 1);
        for (size_t i0g = 0; i0g < iTop; i0g += G * RM) rowGroupVisit(i0g, axp, ayp);
    }
}

// ---------------------------------------------------------------------------
// The rank-3 simplex over Blade's packed SymIdx<3, p> pool (review item M8):
//     T(i, j, k) = sum_s X(i,s) X(j,s) X(k,s),  i <= j <= k < p,
// then the kernel's scale, the `method_for(X, X, X) <@> lambda(a, b, c) where
// comm(a, b, c) -> prodsum(a, b, c) / d` nest. The serial chain's term is
// `(a*b)*c`, so W(i, j)(s) = round(X(i,s) X(j,s)) is formed once per (i, j)
// prefix (6 j rows at a time) and the gram tile runs over k with W as the
// broadcast panel: blade_tri_tile_full / _edge with row = j, column = k,
// S = 0, crow[r] = the packed (i, j0 + r) row (cell k at crow[r][k - j]).
//
// BITWISE the serial per-cell form under the same -ffp-contract: one
// ascending chain per cell, K blocks store and reload the exact UNSCALED
// partial, the scale is applied once per cell after the last block (over the
// prefix block's finished rows, which are hot). Cells split across threads
// (dynamic over i: the i = 0 sub-simplex is the largest), sums never.
//
// Packing: every X(k) row once into NR-wide s-major panels (ceil(p/8) * 8 * n
// doubles, L2 at the bench shape), shared by the team; W per thread (MR x KC).
// pool layout (the emitted nest's): (i, j) row base =
//   C(p+2, 3) - C(p+2-i, 3) + C(p+1-i, 2) - C(p+1-j, 2), C falling binomials.
// ---------------------------------------------------------------------------

inline size_t sym3_row_base(size_t p, size_t i, size_t j) {
    auto c3 = [](size_t e) { return e * (e - 1) * (e - 2) / 6; };
    auto c2 = [](size_t e) { return e * (e - 1) / 2; };
    return c3(p + 2) - c3(p + 2 - i) + c2(p + 1 - i) - c2(p + 1 - j);
}

/// edge: the edge tiles' kloop, as dsyrk_tri's (0 = full MR x NR, 1 = live
/// accumulators only; the same stored bits).
inline void dsym3_tri(size_t p, size_t n, double* const* X, double* pool, int sk, double sc,
                      bool threaded, size_t kcMax = TRI_KC_MAX, int edge = 0) {
    if (p == 0) return;
    const size_t kcn = (n == 0) ? 0 : tri_kc(n, kcMax == 0 ? TRI_KC_MAX : kcMax);
    const size_t nq = blade_tile_npanels(p, NR);       // k panels, the ragged one FIRST (k < p mod 8)
    static thread_local Scratch xks;
    double* xk = xks.get(nq * NR * n + 1);             // panel q: n x NR, s-major
    size_t T = 1;
#ifdef _OPENMP
    if (threaded && !omp_in_parallel())
        T = std::max<size_t>(1, std::min<size_t>((size_t)omp_get_max_threads(), (p * p * p / 6 * n) >> 20));
#else
    (void)threaded;
    (void)T;
#endif
    auto packK = [&](size_t q) {
        const double* src[NR];
        const size_t lo = blade_tile_panel_lo(0, p, NR, q);
        const size_t rows = blade_tile_panel_hi(0, p, NR, q) - lo;
        for (size_t l = 0; l < rows; l++) src[l] = X[lo + l];
        blade_tile_pack_t(src, rows, NR, n, xk + q * NR * n);
    };
    // One i: its whole sub-simplex, prefix blocks of MR j rows. The scale is
    // the last K block's tile store (no pass over the finished rows).
    auto doI = [&](size_t i, double* w) {
        for (size_t j0 = i; j0 < p; j0 += MR) {
            const size_t mr = std::min(MR, p - j0);
            double* crow[MR];
            const double* xj[MR];
            for (size_t r = 0; r < MR; r++) crow[r] = (r < mr) ? pool + sym3_row_base(p, i, j0 + r) : nullptr;
            const size_t qlo = blade_tile_panel_first(0, p, NR, j0);
            if (n == 0) {
                // The empty sum: every cell is the seed +0.0, then the scale.
                for (size_t r = 0; r < mr; r++)
                    for (size_t t = 0; t < p - (j0 + r); t++) crow[r][t] = blade_tile_scale1(0.0, sk, sc);
            }
            for (size_t pc = 0; pc < n; pc += kcn) {     // ascending: the chain order
                const size_t kc = std::min(kcn, n - pc);
                const int first = (pc == 0);
                const int skb = (pc + kc >= n) ? sk : BLADE_TILE_SCALE_NONE;
                for (size_t r = 0; r < mr; r++) xj[r] = X[j0 + r] + pc;
                blade_sym3_pack_w(X[i] + pc, xj, mr, kc, w);
                for (size_t q = qlo; q < nq; q++) {
                    const size_t k0 = blade_tile_panel_lo(0, p, NR, q);
                    const size_t nr = blade_tile_panel_hi(0, p, NR, q) - k0;
                    const double* bp = xk + q * NR * n + pc * NR;
                    if (mr == MR && nr == NR && k0 >= j0 + (MR - 1))
                        blade_tri_tile_full(kc, w, bp, crow, k0 - j0, first, skb, sc);
                    else
                        blade_tri_tile_edge(kc, w, bp, crow, j0, k0, mr, nr, 0, first, skb, sc, edge);
                }
            }
        }
    };
    static thread_local Scratch wscratch;
#ifdef _OPENMP
    if (T > 1) {
#pragma omp parallel num_threads((int)T)
        {
#pragma omp for schedule(static)
            for (size_t q = 0; q < nq; q++) packK(q);
            double* w = wscratch.get(MR * (kcn + 1));
#pragma omp for schedule(dynamic, 1)
            for (size_t i = 0; i < p; i++) doI(i, w);
        }
        return;
    }
#endif
    for (size_t q = 0; q < nq; q++) packK(q);
    double* w = wscratch.get(MR * (kcn + 1));
    for (size_t i = 0; i < p; i++) doI(i, w);
}


#else   // not GCC/Clang (cl.exe: the memcheck MSVC fallback, nvcc's host half)

// No vector extensions, but the emitter calls the kernels on the SHAPE, not the
// compiler, so this must still compute C: the emitted loops, verbatim in
// arithmetic (per cell: T() then ascending t), serial.
template <bool TRANS_B, class R>
inline void gemm_driver(size_t m, size_t k, size_t n,
                        R* const* A, R* const* B, R* const* C, bool) {
    for (size_t i = 0; i < m; i++) {
        R* c = C[i];
        for (size_t j = 0; j < n; j++) c[j] = R();
        for (size_t t = 0; t < k; t++) {
            const R a = A[i][t];
            for (size_t j = 0; j < n; j++) c[j] += a * (TRANS_B ? B[j][t] : B[t][j]);
        }
    }
}

template <class R>
inline R tile_scale1(R v, int sk, R sc) {
    return sk == 1 ? v / sc : sk == 2 ? v * sc : v;
}

// The packed-triangle SYRK, likewise the loop it replaces: per cell a +0.0
// seed then ascending s, the product in source factor order, serial.
constexpr size_t TRI_KC_MAX = 336;
template <class R>
inline void syrk_tri(size_t p, size_t k, R* const* X, R* const* C, size_t S, bool,
                     size_t, int sk, R sc, size_t, int) {
    for (size_t i = 0; i + S < p; i++)
        for (size_t jr = 0; jr < p - i - S; jr++) {
            const R* a = X[i];
            const R* b = X[i + S + jr];
            R acc = R();
            for (size_t s = 0; s < k; s++) acc += a[s] * b[s];
            C[i][jr] = tile_scale1(acc, sk, sc);
        }
}

// The antisym pair and the rank-3 simplex, likewise the loops they replace.
inline void dantisym_tri(size_t p, size_t n, double* const* const* Z, size_t cx, size_t cy,
                         double* pool, int sk, double sc, bool, int, size_t = 0, size_t = 0,
                         size_t = 0) {
    size_t off = 0;
    for (size_t i = 0; i + 1 < p; i++)
        for (size_t j = i + 1; j < p; j++) {
            double P = 0, Q = 0;
            for (size_t s = 0; s < n; s++) P += Z[i][cx][s] * Z[j][cy][s];
            for (size_t s = 0; s < n; s++) Q += Z[j][cx][s] * Z[i][cy][s];
            pool[off++] = tile_scale1(P - Q, sk, sc);
        }
}

inline void dsym3_tri(size_t p, size_t n, double* const* X, double* pool, int sk, double sc,
                      bool, size_t = 0, int = 0) {
    size_t off = 0;
    for (size_t i = 0; i < p; i++)
        for (size_t j = i; j < p; j++)
            for (size_t k = j; k < p; k++) {
                double acc = 0;
                for (size_t s = 0; s < n; s++) acc += X[i][s] * X[j][s] * X[k][s];
                pool[off++] = tile_scale1(acc, sk, sc);
            }
}

template <size_t M, size_t K, size_t N, bool TRANS_B, bool NEG, bool SEP, class R>
inline void gemm_fixed(R* const* A, R* const* B, R* const* C, bool) {
    for (size_t i = 0; i < M; i++)
        for (size_t j = 0; j < N; j++) {
            R acc = NEG ? -R() : R();
            for (size_t t = 0; t < K; t++) acc += A[i][t] * (TRANS_B ? B[j][t] : B[t][j]);
            C[i][j] = acc;
        }
}
struct ContractAxis { size_t n, u, v, c; };
template <size_t M, size_t K, size_t N, bool TRANS_V, bool NEG, bool SEP, class R, size_t NR_, size_t NB>
inline void contract(const R* u, const R* v, R* c, size_t ku, size_t kv,
                     const ContractAxis (&rows)[NR_], const ContractAxis (&batch)[NB],
                     int sk, R sc, bool) {
    size_t nbatch = 1;
    for (size_t a = 0; a < NB; a++) nbatch *= batch[a].n;
    for (size_t b0 = 0; b0 < nbatch; b0++)
        for (size_t r0 = 0; r0 < M; r0++)
            for (size_t j = 0; j < N; j++) {
                size_t ou = 0, ov = 0, oc = j;
                for (size_t a = NB, b = b0; a-- > 0; b /= batch[a].n) { const size_t q = b % batch[a].n; ou += q * batch[a].u; ov += q * batch[a].v; oc += q * batch[a].c; }
                for (size_t a = NR_, r = r0; a-- > 0; r /= rows[a].n) { const size_t q = r % rows[a].n; ou += q * rows[a].u; oc += q * rows[a].c; }
                R acc = NEG ? -R() : R();
                for (size_t t = 0; t < K; t++) acc += u[ou + t * ku] * (TRANS_V ? v[ov + j * kv + t] : v[ov + t * kv + j]);
                c[oc] = tile_scale1(acc, sk, sc);
            }
}

#endif

// The entry points, d = double and s = float.
#define BLADE_PGEMM_ENTRIES(P, R)                                                          \
/* C = A * B (matmul): A m x k, B k x n. */                                                \
inline void P##gemm_nn(size_t m, size_t k, size_t n, R* const* A, R* const* B,             \
                       R* const* C, bool threaded) {                                       \
    gemm_driver<false>(m, k, n, A, B, C, threaded);                                        \
}                                                                                          \
/* C = A * B^T (gram over two arrays): A m x k, B n x k. Per cell the jam's                \
 * chain, +0.0 then acc += A[i][t] * B[j][t] for t ascending. */                           \
inline void P##gemm_nt(size_t m, size_t k, size_t n, R* const* A, R* const* B,             \
                       R* const* C, bool threaded) {                                       \
    gemm_driver<true>(m, k, n, A, B, C, threaded);                                         \
}                                                                                          \
/* The two products with literal extents (the emitted calls). */                           \
template <size_t M, size_t K, size_t N, bool SEP = false>                                  \
inline void P##gemm_nn(R* const* A, R* const* B, R* const* C, bool threaded) {             \
    gemm_fixed<M, K, N, false, false, SEP>(A, B, C, threaded);                                  \
}                                                                                          \
template <size_t M, size_t K, size_t N, bool SEP = false>                                  \
inline void P##gemm_nt(R* const* A, R* const* B, R* const* C, bool threaded) {             \
    gemm_fixed<M, K, N, true, false, SEP>(A, B, C, threaded);                                   \
}                                                                                          \
/* C = X * X^T over the packed triangle; the arguments are syrk_tri's. */                  \
inline void P##syrk_tri(size_t p, size_t k, R* const* X, R* const* C, size_t S,            \
                        bool threaded, size_t kcMax = TRI_KC_MAX, int sk = 0,              \
                        R sc = 0, size_t rowGroup = 1, int edge = 0) {                     \
    syrk_tri<R>(p, k, X, C, S, threaded, kcMax, sk, sc, rowGroup, edge);                   \
}
BLADE_PGEMM_ENTRIES(d, double)
BLADE_PGEMM_ENTRIES(s, float)
#undef BLADE_PGEMM_ENTRIES

}  // namespace blade_pgemm

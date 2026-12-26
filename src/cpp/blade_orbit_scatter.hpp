// The ORDERED ORBIT SCATTER (src/OrbitFold.fs, planStrict; round-2 item A2).
//
// A logical walk over a packed symmetric pool -- r nested folds over range<I>
// whose innermost term is f(S(v_1, .., v_r)) -- computed in ONE pass over the
// pool while every chain of the source (each row's fold, each pair's leaf
// fold, the outer fold) receives EXACTLY its source operand sequence, in its
// source order, from its own seed, through its own kernel applied
// accumulator-first. Nothing is reassociated: lanes below are DISTINCT
// chains, never one chain split, so no reorder licence is consumed and no
// `omp simd` / reduction / ivdep pragma may ever be placed on these loops.
// Bitwise the walk under BLADE_FP_REPRO=1 BLADE_FP_CONTRACT=off (the corpus /
// `blade test orbit-scatter` pins it); under -ffp-contract=fast the compiler
// may contract differently in the two forms (the walk does so per context too).
//
// Pool layout (nested_array_utilities, lex order of canonical tuples): a
// SymIdx<2, m> triangle's row r starts at tri_row(m, r); a SymIdx<3, p> pool is
// p consecutive slices, slice i the SymIdx<2, p - i> triangle of (i, i + r,
// i + c), r <= c.
//
// G (row group) and B (column block) are SPEED-ONLY (BLADE_TILE_TUNE scatter_g
// / scatter_b): the order proof holds for any group sizes, so no bit depends
// on them.
//
// pull3 (round 3, D-P3) is rank 3's ROW-OWNED PULL form on a thread team (the
// C++ lane's, under an outer `omp` request in a threaded strict build): the
// same chains, the same per-chain sequences, a partition of the leaf chains by
// H row (see leaf3_pull). Its team is BLADE_OMP_PARALLEL_NUM_THREADS from
// blade_portability.hpp; on a requested OR actual team of one (without OpenMP
// too) it runs the serial slice form's leaf stage instead, and the form it
// executed goes to the runtime form census (blade_run_record.hpp note_form).
#ifndef BLADE_ORBIT_SCATTER_HPP
#define BLADE_ORBIT_SCATTER_HPP

#include <cstddef>
#include <cstring>
#include <algorithm>
#include <atomic>
#include <type_traits>
#include "blade_portability.hpp"
#include "blade_run_record.hpp"

namespace blade_scatter {

// First pool cell of row r of a packed SymIdx<2, m> triangle.
inline size_t tri_row(size_t m, size_t r) { return r * m - (r * (r - 1)) / 2; }

#if defined(__GNUC__) || defined(__clang__)
#define BLADE_SCATTER_VECTOR 1
typedef double v4d __attribute__((vector_size(32)));
#endif

// The G-row-group scatter over ONE packed triangle of extent m whose row r
// starts at S + tri_row(m, r): chains R[0 .. m) (seeded by the caller) are fed
//   * rows i0 .. i0+G-1 together: their G x G diagonal block in block-lex
//     order (cell (a, b) feeds R[i0+a] and, a != b, R[i0+b]); then per column
//     j >= i0+G ascending, in blocks of B columns: the G row chains each take
//     their own term z(i0+m, j), and column chain R[j] takes z(i0, j) ..
//     z(i0+G-1, j) in row order;
//   * a tail of fewer than G rows one row at a time (the G = 1 form).
// So R[r] receives rows 0..r-1's column-r terms ascending, then its own row's
// terms ascending: logical row r in order (any group sizes).
// THIRD (rank-3 slices): every term z(r, c) of a row r >= 1 is ALSO fed to the
// chain at H + tri_row(hn, hRow0 + r) + (c - r) -- the pair chain (hRow0 + r,
// hRow0 + c) -- from the SAME term (the pool is read once).
// VADD: the row chains' kernel is the builtin `+` on double and G % 4 == 0 --
// one vertical vector add per column for every 4 row chains (lane m is chain
// R[i0+m]; still one add per chain per column, in column order).
//
// tri is the ascending sequence of its GROUP BODIES (tri_group, rows i0 ..
// i0+G-1, i0 + G <= m) followed by its TAIL ROWS (tri_tail_row, one row each).
// Group i0 reads only pool rows i0 .. i0+G-1 and writes only chains
// R[i0 .. m) (and, THIRD, the pair chains of those rows); when it returns,
// R[i0 .. i0+G-1] are complete (no later group or tail row touches them). So
// any schedule that runs these same calls in the same ascending order, each
// on the values the previous calls left, feeds every chain the same sequence
// (the producer-fused commit prototype, bench/notes/round3/prototypes/
// p1-commit, calls them one interval at a time behind a ticket).
template <int G, int B, bool VADD, bool THIRD, class T, class E, class F, class K>
inline void tri_group(const E* S, size_t m, T* R, T* H, size_t hRow0, size_t hn, size_t i0, const F& f, const K& k) {
    alignas(64) T Z[G][B];
    {
        size_t rs[G];
        size_t hrs[G];
        for (int a = 0; a < G; a++) rs[a] = tri_row(m, i0 + a);
        if (THIRD) for (int a = 0; a < G; a++) hrs[a] = tri_row(hn, hRow0 + i0 + a);
        // (1) the diagonal block, block-lex
        for (int a = 0; a < G; a++)
            for (int b = a; b < G; b++) {
                const T z = f(S[rs[a] + (size_t)(b - a)]);
                R[i0 + a] = k(R[i0 + a], z);
                if (a != b) R[i0 + b] = k(R[i0 + b], z);
                if (THIRD && i0 + a >= 1) H[hrs[a] + (size_t)(b - a)] = k(H[hrs[a] + (size_t)(b - a)], z);
            }
        T rc[G];
        for (int a = 0; a < G; a++) rc[a] = R[i0 + a];
        for (size_t jb = i0 + G; jb < m; jb += B) {
            const size_t len = std::min<size_t>((size_t)B, m - jb);
            // (2a) the term map: G contiguous runs of the pool
            for (int a = 0; a < G; a++) {
                const E* src = S + rs[a] + (jb - (i0 + a));
                for (size_t jj = 0; jj < len; jj++) Z[a][jj] = f(src[jj]);
            }
            // (2b) the column chains: lane jj is the distinct chain R[jb + jj],
            // fed its G terms in row order
            for (size_t jj = 0; jj < len; jj++) {
                T c = R[jb + jj];
                for (int a = 0; a < G; a++) c = k(c, Z[a][jj]);
                R[jb + jj] = c;
            }
            // (2c) the row chains: one application per chain per column, in
            // column order
#ifdef BLADE_SCATTER_VECTOR
            if constexpr (VADD && G % 4 == 0 && std::is_same<T, double>::value) {
                v4d acc[G / 4];
                std::memcpy(acc, rc, sizeof acc);
                for (size_t jj = 0; jj < len; jj++)
                    for (int q = 0; q < G / 4; q++) {
                        v4d t = { Z[4 * q][jj], Z[4 * q + 1][jj], Z[4 * q + 2][jj], Z[4 * q + 3][jj] };
                        acc[q] = acc[q] + t;
                    }
                std::memcpy(rc, acc, sizeof acc);
            } else
#endif
            {
                for (size_t jj = 0; jj < len; jj++)
                    for (int a = 0; a < G; a++) rc[a] = k(rc[a], Z[a][jj]);
            }
            // (2d) the third event (rank-3 slices), from the same term block
            if (THIRD) {
                for (int a = 0; a < G; a++) {
                    if (i0 + a < 1) continue;
                    T* dst = H + hrs[a] + (jb - (i0 + a));
                    for (size_t jj = 0; jj < len; jj++) dst[jj] = k(dst[jj], Z[a][jj]);
                }
            }
        }
        for (int a = 0; a < G; a++) R[i0 + a] = rc[a];
    }
}

// One TAIL row i0 of tri (diagonal cell, then its columns ascending).
template <bool THIRD, class T, class E, class F, class K>
inline void tri_tail_row(const E* S, size_t m, T* R, T* H, size_t hRow0, size_t hn, size_t i0, const F& f, const K& k) {
    const E* row = S + tri_row(m, i0);
    T* hrow = THIRD ? H + tri_row(hn, hRow0 + i0) : nullptr;
    const bool third = THIRD && i0 >= 1;
    for (size_t j = i0; j < m; j++) {
        const T z = f(row[j - i0]);
        R[i0] = k(R[i0], z);
        if (j != i0) R[j] = k(R[j], z);
        if (third) hrow[j - i0] = k(hrow[j - i0], z);
    }
}

template <int G, int B, bool VADD, bool THIRD, class T, class E, class F, class K>
inline void tri(const E* S, size_t m, T* R, T* H, size_t hRow0, size_t hn, const F& f, const K& k) {
    size_t i0 = 0;
    for (; i0 + (size_t)G <= m; i0 += G) tri_group<G, B, VADD, THIRD>(S, m, R, H, hRow0, hn, i0, f, k);
    // the tail: one row at a time (diagonal cell, then its columns ascending)
    for (; i0 < m; i0++) tri_tail_row<THIRD>(S, m, R, H, hRow0, hn, i0, f, k);
}

// Rank 2: fold_out(so, [ fold_in(si, [ f(S(i, j)) for j ]) for i ]).
template <int G, int B, bool VADD, class T, class E, class F, class KI, class KO>
inline T scatter2(const E* S, size_t n, T si, T so, const F& f, const KI& ki, const KO& ko) {
    T* R = new T[n];
    for (size_t i = 0; i < n; i++) R[i] = si;
    tri<G, B, VADD, false>(S, n, R, (T*)nullptr, 0, 0, f, ki);
    T out = so;
    for (size_t i = 0; i < n; i++) out = ko(out, R[i]);
    delete[] R;
    return out;
}

// Rank 3: fold_out(so, [ fold_mid(sm, [ fold_leaf(sl, [ f(S(i, j, k)) for k ])
// for j ]) for i ]). The leaf chains are shared per unordered pair (H, packed
// SymIdx<2, p>): slice i's group scatter feeds H row i (chains H[i, i + r]) and,
// by the third event, H[j, k] for j > i. Then the middle and outer folds are
// the rank-2 scatter over the retained H with f = identity.
// Rank 3's LEAF stage, serial (the slice form): every pair chain of H (packed
// SymIdx<2, p>, seeded by the caller) receives its source sequence.
template <int G, int B, bool VADDL, class T, class E, class F, class KL>
inline void leaf3(const E* S, size_t p, T* H, const F& f, const KL& kl) {
    size_t slice = 0;
    for (size_t i = 0; i < p; i++) {
        const size_t m = p - i;
        tri<G, B, VADDL, true>(S + slice, m, H + tri_row(p, i), H, i, p, f, kl);
        slice += m * (m + 1) / 2;
    }
}

template <int G, int B, bool VADDL, bool VADDM, class T, class E, class F, class KL, class KM, class KO>
inline T scatter3(const E* S, size_t p, T sl, T sm, T so, const F& f, const KL& kl, const KM& km, const KO& ko) {
    const size_t hc = p * (p + 1) / 2;
    T* H = new T[hc];
    for (size_t c = 0; c < hc; c++) H[c] = sl;
    leaf3<G, B, VADDL>(S, p, H, f, kl);
    T out = scatter2<G, B, VADDM>(H, p, sm, so, [](T x) -> T { return x; }, km, ko);
    delete[] H;
    return out;
}

// THE ROW ORBIT ACTION (round 3, D-P2; src/OrbitFold.fs planAction): the
// rank-2 group scatter for a ROW ACTION u(i) = fold_k(s, [ g(S(i, j), V(i),
// V(j), ..) for j ]), whose term depends on WHICH endpoint's chain it feeds.
// Same schedule and same per-chain order as `tri` (its proof unchanged: chain
// R[r] receives rows 0..r-1's column-r terms ascending, then its own row's
// terms ascending -- j = 0 .. m-1), but each off-diagonal canonical cell
// (a, b), a < b, read ONCE, yields TWO terms -- the ROLE-TERM RULE:
//   * row chain a takes f(x, a, b)   (own = a, partner = b),
//   * row chain b takes f(x, b, a)   (own = b, partner = a),
// two evaluations with the own / partner roles swapped, never one weighted
// term at both endpoints (S01 = 2, V = [3, 5]: S(i, j) * V(i) is 6 at (0, 1)
// and 10 at (1, 0)); a diagonal cell yields one term f(x, a, a). f(x, own,
// partner) is the source's term with the pool read x and the weights read at
// those coordinates: bitwise the walk's term (g pure, the same stored cells).
// Zr holds the row role's terms of a column block, Zc the column role's.
// Lanes are DISTINCT chains (no `omp simd` / reduction pragma on any of these
// loops); VADD as in `tri` (the builtin `+` on double, G % 4 == 0: one vertical
// add per column for every 4 row chains). G and B are speed-only.
template <int G, int B, bool VADD, class T, class E, class F, class K>
inline void tri_action(const E* S, size_t m, T* R, const F& f, const K& k) {
    alignas(64) T Zr[G][B];
    alignas(64) T Zc[G][B];
    size_t i0 = 0;
    for (; i0 + (size_t)G <= m; i0 += G) {
        size_t rs[G];
        for (int a = 0; a < G; a++) rs[a] = tri_row(m, i0 + a);
        // (1) the diagonal block, block-lex: (a, b) feeds R[i0+a] its row-role
        // term and, a != b, R[i0+b] its own (the column role)
        for (int a = 0; a < G; a++)
            for (int b = a; b < G; b++) {
                const E x = S[rs[a] + (size_t)(b - a)];
                R[i0 + a] = k(R[i0 + a], f(x, i0 + a, i0 + b));
                if (a != b) R[i0 + b] = k(R[i0 + b], f(x, i0 + b, i0 + a));
            }
        T rc[G];
        for (int a = 0; a < G; a++) rc[a] = R[i0 + a];
        for (size_t jb = i0 + G; jb < m; jb += B) {
            const size_t len = std::min<size_t>((size_t)B, m - jb);
            // (2a) the term map: G contiguous runs of the pool, each cell read
            // once and its two role terms formed
            for (int a = 0; a < G; a++) {
                const E* src = S + rs[a] + (jb - (i0 + a));
                const size_t own = i0 + a;
                for (size_t jj = 0; jj < len; jj++) {
                    const E x = src[jj];
                    Zr[a][jj] = f(x, own, jb + jj);
                    Zc[a][jj] = f(x, jb + jj, own);
                }
            }
            // (2b) the column chains: lane jj is the distinct chain R[jb + jj],
            // fed its G column-role terms in row order
            for (size_t jj = 0; jj < len; jj++) {
                T c = R[jb + jj];
                for (int a = 0; a < G; a++) c = k(c, Zc[a][jj]);
                R[jb + jj] = c;
            }
            // (2c) the row chains: one application per chain per column, in
            // column order, of the row-role terms
#ifdef BLADE_SCATTER_VECTOR
            if constexpr (VADD && G % 4 == 0 && std::is_same<T, double>::value) {
                v4d acc[G / 4];
                std::memcpy(acc, rc, sizeof acc);
                for (size_t jj = 0; jj < len; jj++)
                    for (int q = 0; q < G / 4; q++) {
                        v4d t = { Zr[4 * q][jj], Zr[4 * q + 1][jj], Zr[4 * q + 2][jj], Zr[4 * q + 3][jj] };
                        acc[q] = acc[q] + t;
                    }
                std::memcpy(rc, acc, sizeof acc);
            } else
#endif
            {
                for (size_t jj = 0; jj < len; jj++)
                    for (int a = 0; a < G; a++) rc[a] = k(rc[a], Zr[a][jj]);
            }
        }
        for (int a = 0; a < G; a++) R[i0 + a] = rc[a];
    }
    // the tail: one row at a time (diagonal cell, then its columns ascending)
    for (; i0 < m; i0++) {
        const E* row = S + tri_row(m, i0);
        R[i0] = k(R[i0], f(row[0], i0, i0));
        for (size_t j = i0 + 1; j < m; j++) {
            const E x = row[j - i0];
            R[i0] = k(R[i0], f(x, i0, j));
            R[j] = k(R[j], f(x, j, i0));
        }
    }
}

// The row action's driver: every chain of the stored output R (n cells, the
// action's own named pool) seeded once with s, then tri_action over the pool.
template <int G, int B, bool VADD, class T, class E, class F, class K>
inline void action2(const E* S, size_t n, T s, T* R, const F& f, const K& k) {
    for (size_t i = 0; i < n; i++) R[i] = s;
    tri_action<G, B, VADD>(S, n, R, f, k);
}

// THE ROW ACTION IN LANES, for a licensed builtin `+`: action2 with every row's own
// part summed in lanes instead of one chain. Each stored cell S(i, j), i < j, is read
// once and gives two terms: f(x, j, i) for R[j], whose column terms arrive in row
// order as in action2, and f(x, i, j) for R[i], whose own row follows them. Four rows
// at a time: one load and one store of R[j] for four terms of its chain.
template <class T, class E, class F>
inline void action2_lanes(const E* S, size_t n, T seed, T* BLADE_RESTRICT R, const F& f) {
    for (size_t i = 0; i < n; i++) R[i] = seed;
    size_t i = 0;
    for (; i + 4 <= n; i += 4) {
        const E* r[4];                                // r[a][j] = S(i + a, j)
        for (size_t a = 0; a < 4; a++) r[a] = S + tri_row(n, i + a) - (i + a);
        for (size_t a = 0; a < 4; a++)
            for (size_t b = a; b < 4; b++) {
                R[i + a] += f(r[a][i + b], i + a, i + b);
                if (a != b) R[i + b] += f(r[a][i + b], i + b, i + a);
            }
        const E *r0 = r[0], *r1 = r[1], *r2 = r[2], *r3 = r[3];
        T s0 = 0, s1 = 0, s2 = 0, s3 = 0;
        BLADE_OMP_SIMD_REDUCTION(+ : s0, s1, s2, s3)
        for (size_t j = i + 4; j < n; j++) {
            const E x0 = r0[j], x1 = r1[j], x2 = r2[j], x3 = r3[j];
            R[j] = R[j] + f(x0, j, i) + f(x1, j, i + 1) + f(x2, j, i + 2) + f(x3, j, i + 3);
            s0 += f(x0, i, j); s1 += f(x1, i + 1, j); s2 += f(x2, i + 2, j); s3 += f(x3, i + 3, j);
        }
        R[i] += s0; R[i + 1] += s1; R[i + 2] += s2; R[i + 3] += s3;
    }
    for (; i < n; i++) {
        const E* row = S + tri_row(n, i) - i;
        R[i] += f(row[i], i, i);
        for (size_t j = i + 1; j < n; j++) { R[i] += f(row[j], i, j); R[j] += f(row[j], j, i); }
    }
}

// y = S x for a packed symmetric S and a dense x, every y(i) from `seed`, then the
// scale once (sk: 0 none, 1 divide, 2 multiply). LANES is the licensed form above;
// without it every y(i) is the written chain over j = 0 .. n-1 (action2).
// y is the map's own fresh result, so it aliases neither operand.
template <bool LANES, class T>
inline void spmv(const T* S, size_t n, const T* x, T* BLADE_RESTRICT y, T seed, int sk, T sc) {
    const auto term = [x](T s, size_t, size_t j) -> T { return s * x[j]; };
    if constexpr (LANES) action2_lanes(S, n, seed, y, term);
    else action2<4, 64, true>(S, n, seed, y, term, [](T a, T b) -> T { return a + b; });
    if (sk == 1) for (size_t i = 0; i < n; i++) y[i] = y[i] / sc;
    if (sk == 2) for (size_t i = 0; i < n; i++) y[i] = y[i] * sc;
}

// The pull form's team observer: called once by every team member with its
// thread number and the team size (the codegen's omp test mode passes one that
// records them for the [omp-coverage] census; everything else passes this).
struct no_observe {
    void operator()(int, int) const {}
};

// What one leaf stage EXECUTED (the runtime form census's row, also handed to
// the caller): the form (serial-leaf3 / row-pull), the team requested of
// the runtime (after the clamp to [1, p]; 1 = no team opened) and the ACTUAL
// team that ran it.
struct PullRun {
    const char* form = "serial-leaf3";
    int requested = 1;
    int actual = 1;
};

// Rank 3's LEAF stage, ROW-OWNED PULL (round 3, D-P3): the same chains with
// the same per-chain sequences as leaf3, partitioned by H row over a team.
//
// THE OWNERSHIP PROOF. Fix a <= b. In the serial slice form the pair chain
// H[a, b] = fold_leaf(sl, [ f(S(a, b, c)) for c ]) receives, in this order:
//   * c = 0 .. a-1: slice c's THIRD event for its local cell (a - c, b - c),
//     slices ascending -- one event per slice (at a = b the diagonal cell
//     (c, a, a), once);
//   * c = a .. p-1: slice a's own group scatter, where H[a, a + r] is row
//     chain R[r] and receives logical row r of the slice triangle in column
//     order: local columns 0 .. p-a-1, i.e. c = a .. p-1 ascending.
// So the OWNER of row a can reproduce every H[a, .] alone: seed each chain
// once, PULL slice c's local row (a - c) -- the contiguous run
// T(c, a, a .. p-1) -- for c = 0 .. a-1 ascending into chains H[a, a ..]
// (lane jj is the distinct chain H[a, a + jj], fed once per c), then run slice
// a's group scatter with NO third event (THIRD = false: the events it would
// place on rows > a are exactly those rows' owners' pulls). Every chain is fed
// from its own seed, through its own kernel applied accumulator-first, in its
// source order: one stored H[a, b] still serves both logical leaf chains
// (a, b) / (b, a) (CSE, as in the serial form), never split across owners.
// Owners write disjoint rows (each in a private buffer, stored back once) and
// only read the pool, so the team needs no synchronization; the region's end
// is the TEAM-COMPLETION BARRIER before any reader of H.
//
// WHAT IS NOT SHARED: the serial form's same-term third event (one f(x) per
// pool cell feeding up to three pair chains). Here f(T(c, a, b)), c < a < b,
// is evaluated by slice c's owner for H[c, a] / H[c, b] and again by row a's
// owner for H[a, b]: f runs C(p + 2, 3) + C(p + 1, 3) times instead of
// C(p + 2, 3) (pure, deterministic and coordinate-free -- the planner's
// admission -- so every evaluation is the same value). The gain is fewer,
// contiguous reads per thread than the threaded complete-row form's logical
// walk (G35), not fewer f evaluations.
//
// Rows are claimed one at a time in ASCENDING order (row a carries
// a (p - a) pulls + (p - a)(p - a + 1) / 2 slice cells: the work descends in
// a, so the claims are largest-first).
//
// THE EXECUTED FORM is chosen at run time, on the team that will do the work
// (Codex diff review of W2-3, finding 1), and returned (PullRun) for the
// runtime form census (blade_run_record.hpp note_form):
//   * `nthreads` (the team requested, clamped to [1, p]) of ONE opens no team
//     and runs the serial slice form `leaf3` -- form `serial-leaf3`;
//   * an opened region whose ACTUAL team is one (OMP_THREAD_LIMIT=1, an
//     inactive nested region, a dynamic runtime) also runs the seeded serial
//     `leaf3`, chosen inside the region BEFORE any pull work -- `serial-leaf3`
//     (the pull on one worker would only add the second f evaluations);
//   * an actual team of two or more runs the row-owned pull -- `row-pull`.
// Every form computes the same bits: the same chains, the same per-chain
// sequences, whoever owns a row and whenever it runs.
template <int G, int B, bool VADDL, class T, class E, class F, class KL, class OBS>
inline PullRun leaf3_pull(const E* S, size_t p, T* H, T sl, const F& f, const KL& kl, int nthreads, const OBS& observe) {
    PullRun run;
    const size_t hc = p * (p + 1) / 2;
    if (nthreads < 1) nthreads = 1;
    if (p > 0 && (size_t)nthreads > p) nthreads = (int)p;
    run.requested = nthreads;
    if (nthreads <= 1 || p == 0) {
        // the requested team of one: no team opened, the serial slice form
        observe(0, 1);
        for (size_t c = 0; c < hc; c++) H[c] = sl;
        leaf3<G, B, VADDL>(S, p, H, f, kl);
        return run;
    }
    // first pool cell of each slice (slice i: the SymIdx<2, p - i> triangle)
    size_t* ss = new size_t[p];
    {
        size_t acc = 0;
        for (size_t i = 0; i < p; i++) {
            ss[i] = acc;
            const size_t m = p - i;
            acc += m * (m + 1) / 2;
        }
    }
    std::atomic<size_t> next(0);
    int actual = 1;
    BLADE_OMP_PARALLEL_NUM_THREADS(nthreads)
    {
        const int nt = blade_omp_get_num_threads();
        const int tn = blade_omp_get_thread_num();
        observe(tn, nt);
        if (nt <= 1) {
            // an opened region the runtime made a team of ONE: the seeded
            // serial slice form, before any pull work
            for (size_t c = 0; c < hc; c++) H[c] = sl;
            leaf3<G, B, VADDL>(S, p, H, f, kl);
        } else {
            if (tn == 0) actual = nt;
            T* rb = new T[p];
            for (size_t a = next.fetch_add(1, std::memory_order_relaxed); a < p;
                 a = next.fetch_add(1, std::memory_order_relaxed)) {
                const size_t len = p - a;
                // every chain of row a seeded ONCE
                for (size_t jj = 0; jj < len; jj++) rb[jj] = sl;
                // (1) the pulls, c = 0 .. a-1 ascending: slice c's local row
                // (a - c) from its diagonal, T(c, a, a + jj)
                for (size_t c = 0; c < a; c++) {
                    const E* src = S + ss[c] + tri_row(p - c, a - c);
                    for (size_t jj = 0; jj < len; jj++) rb[jj] = kl(rb[jj], f(src[jj]));
                }
                // (2) slice a's group scatter, no third event: c = a .. p-1
                tri<G, B, VADDL, false>(S + ss[a], len, rb, (T*)nullptr, 0, 0, f, kl);
                T* hrow = H + tri_row(p, a);
                for (size_t jj = 0; jj < len; jj++) hrow[jj] = rb[jj];
            }
            delete[] rb;
        }
    }
    // (the region's end: the team-completion barrier; `actual` is published)
    delete[] ss;
    run.actual = actual;
    run.form = actual > 1 ? "row-pull" : "serial-leaf3";
    return run;
}

// Rank 3 through the pull form: the leaf stage (leaf3_pull: the row-owned
// pull on an actual team of two or more, else the serial slice form), then --
// after the team-completion barrier -- the middle and outer chains serial from
// their seeds, the rank-2 scatter over the retained H with f = identity
// (scatter3's own tail, unchanged). `site` (the binding's name; nullptr = no
// census row) gets one row in the runtime form census per distinct executed
// form and team; `run` (optional) receives the same facts.
template <int G, int B, bool VADDL, bool VADDM, class T, class E, class F, class KL, class KM, class KO, class OBS>
inline T pull3(const E* S, size_t p, T sl, T sm, T so, const F& f, const KL& kl, const KM& km, const KO& ko,
               int nthreads, const OBS& observe, const char* site = nullptr, PullRun* run = nullptr) {
    const size_t hc = p * (p + 1) / 2;
    T* H = new T[hc > 0 ? hc : 1];
    const PullRun r = leaf3_pull<G, B, VADDL>(S, p, H, sl, f, kl, nthreads, observe);
    if (site) blade_rr::note_form(site, r.form, r.requested, r.actual);
    if (run) *run = r;
    T out = scatter2<G, B, VADDM>(H, p, sm, so, [](T x) -> T { return x; }, km, ko);
    delete[] H;
    return out;
}
} // namespace blade_scatter

#endif // BLADE_ORBIT_SCATTER_HPP

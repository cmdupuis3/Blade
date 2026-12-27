// blade_library_entry.hpp -- the entry points of a library build: arguments in, results out, and the
// frame around one call. Included after the array types and blade_runtime.hpp (blade_library.hpp,
// which must come first, holds what needs neither).
#pragma once
#include "blade_library.hpp"
#include "nested_array_types.hpp"
#include "blade_runtime.hpp"

namespace blade_lib {

/// A dense argument as Blade's Array: a pointer skeleton over the caller's own cells, no copy.
/// The skeleton's rows are on the ledger, so nothing here frees them.
template <class T, std::size_t N> struct Arg {
    std::size_t extents[N];
    nested_array_utilities::Array<T, N> array;
    Arg(const blade_array& a, const char* name) {
        require_shape<T>(a, name, static_cast<int32_t>(N));
        refuse_missing<T>(a, name);
        for (std::size_t d = 0; d < N; ++d) extents[d] = static_cast<std::size_t>(a.extents[d]);
        std::size_t offset = 0;
        using P = typename nested_array_utilities::promote<T, N>::type;
        void** rows = nested_array_utilities::alloc_skeleton<P, nullptr, nullptr, true>(extents);
        array.data = nested_array_utilities::build_skeleton<P>(extents, static_cast<T*>(a.data), offset, rows);
        array.extents = extents;
    }
    Arg(const Arg&) = delete;
};

/// Where a row of axis `d` starts: inside a compact group at the previous index (one past it when strict).
inline std::int64_t row_start(const Group& g, int d, const std::int64_t* at) {
    return g.kind != '.' && d > g.first ? at[d - 1] + (g.kind == 'a' ? 1 : 0) : 0;
}

/// Visit the stored cells of an array whose axes form `groups`, in storage order. A compact group's row is
/// subscripted from its start.
template <class P, class F>
inline void visit(P node, int d, const std::size_t* extents, const Group* group_of, std::int64_t* at, F&& cell) {
    const std::int64_t lo = row_start(group_of[d], d, at);
    const std::int64_t n = static_cast<std::int64_t>(extents[d]);
    for (std::int64_t i = lo; i < n; ++i) {
        at[d] = i;
        if constexpr (std::is_pointer<typename std::remove_pointer<P>::type>::value)
            visit(node[i - lo], d + 1, extents, group_of, at, cell);
        else
            cell(node[i - lo]);
    }
}

/// The dense cells one stored cell stands for: every distinct reordering of each compact group's indices.
template <class T>
inline void spread(T* dense, const std::size_t* stride, const Group* groups, int ngroups, int k,
                   std::int64_t* at, std::size_t base, const T& v) {
    if (k == ngroups) { dense[base] = v; return; }
    const Group& g = groups[k];
    if (g.kind == '.') { spread(dense, stride, groups, ngroups, k + 1, at, base + static_cast<std::size_t>(at[g.first]) * stride[g.first], v); return; }
    int perm[BLADE_MAX_RANK];
    for (int i = 0; i < g.rank; ++i) perm[i] = i;
    do {
        std::size_t b = base;
        int inversions = 0;
        for (int i = 0; i < g.rank; ++i) {
            b += static_cast<std::size_t>(at[g.first + perm[i]]) * stride[g.first + i];
            for (int j = i + 1; j < g.rank; ++j) inversions += perm[i] > perm[j];
        }
        const bool odd = inversions & 1;
        const T w = (g.kind == 'a' && odd) ? T(-v) : (g.kind == 'h' && odd && at[g.first] != at[g.first + 1]) ? conjugated(v) : v;
        spread(dense, stride, groups, ngroups, k + 1, at, b, w);
    } while (std::next_permutation(perm, perm + g.rank));
}

/// The group each axis of a packed array belongs to, and whether that group is strict (no diagonal), as the
/// runtime's layout walkers want them: one number per axis, equal neighbours in one group.
constexpr std::size_t group_index(const Group* groups, std::size_t axis) {
    std::size_t k = 0;
    while (static_cast<std::size_t>(groups[k].first + groups[k].rank) <= axis) ++k;
    return k;
}
template <const Group* GROUPS, class Axes> struct Tables;
template <const Group* GROUPS, std::size_t... D> struct Tables<GROUPS, std::index_sequence<D...>> {
    static constexpr const std::size_t symm[sizeof...(D)] = { group_index(GROUPS, D)... };
    static constexpr const std::size_t strict[sizeof...(D)] = { (GROUPS[group_index(GROUPS, D)].kind == 'a' ? std::size_t(1) : std::size_t(0))... };
};

template <std::size_t N> inline void spread_groups(const Group* groups, int ngroups, Group (&group_of)[N]) {
    for (int k = 0; k < ngroups; ++k) for (int i = 0; i < groups[k].rank; ++i) group_of[groups[k].first + i] = groups[k];
}

/// A packed argument as Blade's Array: the pointer skeleton `allocate_strict` lays over its own pool, laid over the
/// caller's. No cell is copied; the rows are on the ledger, as Arg's are.
template <class T, std::size_t N, const Group* GROUPS, int NGROUPS> struct Packed {
    std::size_t extents[N];
    nested_array_utilities::Array<T, N> array;
    Packed(const blade_array& a, const char* name) {
        require_shape<T>(a, name, static_cast<int32_t>(N), true);
        for (std::size_t d = 0; d < N; ++d) extents[d] = static_cast<std::size_t>(a.extents[d]);
        for (int k = 0; k < NGROUPS; ++k)
            for (int i = 1; i < GROUPS[k].rank; ++i)
                if (extents[GROUPS[k].first + i] != extents[GROUPS[k].first])
                    refuse("BL8011", std::string("argument `") + name + "`: the axes of one packed group have different extents");
        const std::size_t want = pool_cells(extents, GROUPS, NGROUPS);
        if (a.cells < 0 || static_cast<std::size_t>(a.cells) != want)
            refuse("BL8011", std::string("argument `") + name + "` has a pool of " + std::to_string(a.cells)
                             + " cells where its extents need " + std::to_string(want));
        using P = typename nested_array_utilities::promote<T, N>::type;
        using At = Tables<GROUPS, std::make_index_sequence<N>>;
        std::size_t offset = 0;
        void** rows = nested_array_utilities::alloc_skeleton<P, At::symm, At::strict, true>(extents);
        array.data = nested_array_utilities::build_skeleton_strict<P, At::symm, At::strict>(extents, static_cast<T*>(a.data), offset, rows);
        array.extents = extents;
        refuse_missing<T>(a, name, [&](std::size_t flat) {
            Group group_of[N];
            spread_groups(GROUPS, NGROUPS, group_of);
            std::int64_t at[N];
            std::size_t seen = 0;
            std::string text;
            visit(array.data, 0, extents, group_of, at, [&](const T&) {
                if (seen++ != flat) return;
                for (std::size_t d = 0; d < N; ++d) text += (d ? ", " : " at [") + std::to_string(at[d]);
                text += "]";
            });
            return text;
        });
    }
    Packed(const Packed&) = delete;
};

class Results {
    const blade_array* in;
    int nin;
    unsigned long long mut_args;   // bit k: argument k is a `mut` parameter
public:
    Results(const blade_array* a, int n, unsigned long long m) : in(a), nin(n), mut_args(m) {}

    template <class T> void put_scalar(blade_array& out, const T& v) {
        T* p = new T[1];
        p[0] = v;
        block_of(p)->state = RESULT;
        out.data = p; out.rank = 0; out.dtype = dtype_of<T>::value; out.alias = 0; out.check_missing = 0; out.packed = 0; out.cells = 1;
    }

    /// One array result: its stored cells handed over as they lie (a dense array, or a packed one's pool when the
    /// caller asked for it), or a packed array written out in full.
    template <class T, std::size_t N>
    void put(blade_array& out, const nested_array_utilities::Array<T, N>& r, const Group* groups, int ngroups) {
        std::size_t extents[N], stride[N], cells = 1;
        for (std::size_t d = 0; d < N; ++d) { extents[d] = r.extents[d]; out.extents[d] = static_cast<std::int64_t>(extents[d]); }
        for (std::size_t d = N; d-- > 0; ) { stride[d] = cells; cells *= extents[d]; }
        out.rank = static_cast<int32_t>(N); out.dtype = dtype_of<T>::value; out.alias = 0; out.check_missing = 0;
        bool compact = false;
        for (int k = 0; k < ngroups; ++k) {
            compact = compact || groups[k].kind != '.';
            for (int i = 1; i < groups[k].rank; ++i)
                if (extents[groups[k].first + i] != extents[groups[k].first])
                    refuse("BL8011", "the axes of one packed group of the result have different extents");
        }
        const bool as_stored = !compact || out.packed;
        const std::size_t stored = compact ? pool_cells(extents, groups, ngroups) : cells;
        out.packed = compact && as_stored;
        out.cells = static_cast<std::int64_t>(as_stored ? stored : cells);
        Group group_of[N];
        spread_groups(groups, ngroups, group_of);
        std::int64_t at[N];
        if (as_stored && stored > 0) {
            // One contiguous run of cells: the caller's own array for a `mut` parameter handed back,
            // else the block itself. Anything else (a view, a parameter, rows of their own) is copied.
            const T* first = nullptr;
            std::size_t seen = 0;
            const bool runs = contiguous(r.data, extents, 0, group_of, at, first, seen);
            if (runs) {
                for (int k = 0; k < nin; ++k)
                    if ((mut_args >> k & 1u) && in[k].data == static_cast<const void*>(first) && same_shape(in[k], out)) {
                        out.data = in[k].data; out.alias = k + 1; return;
                    }
                if (Block* b = find(first)) { b->state = RESULT; out.data = b + 1; return; }
            }
        }
        const std::size_t size = as_stored ? stored : cells;
        T* dense = new T[size > 0 ? size : 1];
        block_of(dense)->state = RESULT;
        out.data = dense;
        if (size == 0) return;
        if (as_stored) {
            T* to = dense;
            visit(r.data, 0, extents, group_of, at, [&](const T& v) { *to++ = v; });
            return;
        }
        for (int k = 0; k < ngroups; ++k) if (groups[k].kind == 'a') { std::fill(dense, dense + cells, T()); break; }
        if constexpr (N == 2) {
            // One matrix: written in square blocks, so the mirrored half is not a cache miss per cell.
            const char kind = groups[0].kind;
            const std::size_t n = extents[0], B = 64, skip = kind == 'a' ? 1 : 0;
            for (std::size_t ib = 0; ib < n; ib += B)
                for (std::size_t jb = ib; jb < n; jb += B)
                    for (std::size_t i = ib; i < std::min(ib + B, n); ++i)
                        for (std::size_t j = std::max(jb, i + skip); j < std::min(jb + B, n); ++j) {
                            const T v = r.data[i][j - i - skip];
                            dense[i * n + j] = v;
                            if (i != j) dense[j * n + i] = kind == 'a' ? T(-v) : kind == 'h' ? conjugated(v) : v;
                        }
            return;
        }
        visit(r.data, 0, extents, group_of, at, [&](const T& v) { spread(dense, stride, groups, ngroups, 0, at, 0, v); });
    }

private:
    static bool same_shape(const blade_array& a, const blade_array& b) {
        if (a.rank != b.rank || a.dtype != b.dtype || (a.packed != 0) != (b.packed != 0)) return false;
        for (int d = 0; d < a.rank; ++d) if (a.extents[d] != b.extents[d]) return false;
        return true;
    }
    template <class P, class T>
    static bool contiguous(P node, const std::size_t* extents, int d, const Group* group_of, std::int64_t* at, const T*& first, std::size_t& seen) {
        const std::int64_t lo = row_start(group_of[d], d, at), n = static_cast<std::int64_t>(extents[d]);
        if constexpr (std::is_pointer<typename std::remove_pointer<P>::type>::value) {
            for (std::int64_t i = lo; i < n; ++i) {
                at[d] = i;
                if (!contiguous(node[i - lo], extents, d + 1, group_of, at, first, seen)) return false;
            }
            return true;
        } else {
            if (lo >= n) return true;
            const std::size_t row = static_cast<std::size_t>(n - lo);
            if (!first) first = node;
            const bool next = node == first + seen;
            seen += row;
            return next;
        }
    }
};

/// The exception being handled, as a Failure.
inline Failure caught() {
    try { throw; }
    catch (const Failure& f) { return f; }
    catch (const std::bad_alloc&) { return Failure{ "BL8005", "out of memory", "", "" }; }
    catch (const std::exception& e) {
        // A runtime header names its code in the text: "[BLnnnn] message".
        const std::string w = e.what();
        if (w.size() > 9 && w.compare(0, 3, "[BL") == 0 && w[7] == ']') return Failure{ w.substr(1, 6), w.substr(9), "", "" };
        return Failure{ "BL8005", w, "", "" };
    }
    catch (...) { return Failure{ "BL8005", "unknown C++ exception", "", "" }; }
}

/// Compute the module's values, once. A failure is this call's and every later call's: a program stops at a failing
/// statement, so nothing is tried again and no export runs against values that were never computed.
inline void ready_module() {
    static bool failed = false;
    static Failure why{ "BL8005", "a module value could not be computed", "", "" };
    if (!module_statements || module_ready) return;
    if (failed) throw why;
    try { module_statements(); }
    catch (...) {
        failed = true;
        why = caught();
        why.message += " (while computing the file's module values)";
        throw why;
    }
    to_module([](const Block*) { return true; });
    detail().str(std::string());
    module_ready = true;
}

/// The frame of one call: one at a time, failures caught, storage settled. 0 = ok, 1 = failed
/// (blade_failure_* read why, on the same thread).
template <class Body> inline int32_t call(Body&& body) noexcept {
    std::lock_guard<std::mutex> one(call_lock());
    blade_rt::depth = 0;
    try {
        ready_module();
        body();
        sweep(true);
        return 0;
    }
    catch (...) {
        try { const Failure f = caught(); fail(f.code, f.message, f.where, f.trace); }
        catch (...) { fail("BL8005", "out of memory", "", ""); }
    }
    sweep(false);
    return 1;
}

} // namespace blade_lib

BLADE_EXPORT const char* blade_failure_code() { return blade_lib::last_failure.code.c_str(); }
BLADE_EXPORT const char* blade_failure_message() { return blade_lib::last_failure.message.c_str(); }
BLADE_EXPORT const char* blade_failure_where() { return blade_lib::last_failure.where.c_str(); }
BLADE_EXPORT const char* blade_failure_trace() { return blade_lib::last_failure.trace.c_str(); }
BLADE_EXPORT void blade_release(void* p) { blade_lib::give_back(p); }
/// Blocks the module's own values hold: constant once they are computed.
BLADE_EXPORT int64_t blade_module_blocks() { return blade_lib::module_count.load(); }
/// Blocks on the ledger between calls: 0, always (the tests read it).
BLADE_EXPORT int64_t blade_live_blocks() { std::lock_guard<std::mutex> one(blade_lib::call_lock()); return blade_lib::live_blocks(); }

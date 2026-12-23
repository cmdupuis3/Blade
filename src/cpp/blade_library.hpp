// blade_library.hpp -- a Blade program built as a shared library (`blade build-lib`).
//
// Included FIRST, and only by a library translation unit: it defines BLADE_LIBRARY, which the
// other runtime headers read. A guest in another process may not end that process, so here
//   * a failure is a C++ exception (blade_lib::Failure), turned into a status at the entry point;
//   * every `new[]` block of a call is on a ledger, and whatever the call leaves behind -- after a
//     failure, or a temporary nothing freed -- is released before the entry returns;
//   * nothing prints, no run record is written, no process-wide handler is installed.
//
// THE LEDGER covers array new only: Blade's own storage (pools, pointer skeletons, extents) is
// allocated with `new T[n]` and freed by plain statements, which an exception skips. Objects made
// with scalar new belong to C++ containers and are released by their destructors as it unwinds.
// Blocks meant to outlive a call leave the ledger explicitly: blade_pool's retained blocks
// (BLADE_LIB_PARK / BLADE_LIB_UNPARK) and the packed-gemm scratch (BLADE_LIB_PARK).
// The storage of the module's own values (`let table = ...` that an export reads) leaves it as
// MODULE blocks, which live as long as the library and have their own count (settle_module, Keep).
// One call runs at a time (Library::lock), so a live block on the ledger is the current call's.
#pragma once
#define BLADE_LIBRARY 1
#ifndef BLADE_NO_STACK_REPORT
#define BLADE_NO_STACK_REPORT 1   // the vectored stack-overflow handler belongs to a program
#endif
#include <atomic>
#include <complex>
#include <cstddef>
#include <cstdint>
#include <cstdlib>
#include <cstring>
#include <exception>
#include <mutex>
#include <new>
#include <ostream>
#include <sstream>
#include <string>
#include <type_traits>

#if defined(_WIN32)
#define BLADE_EXPORT extern "C" __declspec(dllexport)
#else
#define BLADE_EXPORT extern "C" __attribute__((visibility("default")))
#endif

namespace blade_lib {

// ---- The allocation ledger ---------------------------------------------------

enum : std::uint32_t { LINKED = 0, FREE_STANDING = 1, RESULT = 2, MODULE = 3 };
struct Block {
    Block* prev; Block* next;
    std::uint32_t shard; std::uint32_t state;
    std::uint64_t keep;   // the Keep it was allocated under, 0: none
};
static_assert(sizeof(Block) == 32, "the header keeps malloc's 16-byte alignment");

// Zero-initialized (constant initialization): usable by an allocation made
// during another object's dynamic initialization.
struct Shard { std::atomic<bool> busy; Block* first; char apart[112]; };
inline Shard shards[64];
inline std::atomic<std::uint32_t> next_shard{0};
inline std::uint32_t my_shard() {
    static thread_local const std::uint32_t s = next_shard.fetch_add(1, std::memory_order_relaxed) & 63u;
    return s;
}
struct Hold {
    Shard& s;
    explicit Hold(Shard& x) : s(x) { while (s.busy.exchange(true, std::memory_order_acquire)) {} }
    ~Hold() { s.busy.store(false, std::memory_order_release); }
};
inline std::atomic<std::int64_t> module_count{0};   // MODULE blocks alive
inline std::atomic<int> keeps_open{0};
inline std::uint64_t& current_keep() { static thread_local std::uint64_t id = 0; return id; }
inline Block* block_of(void* p) { return static_cast<Block*>(p) - 1; }
inline void link(Block* b) {
    b->shard = my_shard();
    b->state = LINKED;
    b->keep = keeps_open.load(std::memory_order_relaxed) ? current_keep() : 0;
    Shard& s = shards[b->shard];
    Hold h(s);
    b->prev = nullptr;
    b->next = s.first;
    if (s.first) s.first->prev = b;
    s.first = b;
}
inline void unlink(Block* b) {
    if (b->state == FREE_STANDING) return;
    if (b->state == MODULE) { module_count.fetch_sub(1); b->state = FREE_STANDING; return; }
    Shard& s = shards[b->shard];
    Hold h(s);
    if (b->prev) b->prev->next = b->next; else s.first = b->next;
    if (b->next) b->next->prev = b->prev;
    b->state = FREE_STANDING;
}
inline void* take(std::size_t bytes) noexcept {
    if (bytes > SIZE_MAX - sizeof(Block)) return nullptr;
    Block* b = static_cast<Block*>(std::malloc(bytes + sizeof(Block)));
    if (!b) return nullptr;
    link(b);
    return b + 1;
}
inline void give_back(void* p) noexcept {
    if (!p) return;
    Block* b = block_of(p);
    unlink(b);
    std::free(b);
}
inline void park(void* p) { if (p) unlink(block_of(p)); }
inline void unpark(void* p) { if (p) link(block_of(p)); }

/// Free every block the call left. `keep_results`: blocks marked RESULT leave the ledger instead.
inline void sweep(bool keep_results) noexcept {
    for (Shard& s : shards) {
        Hold h(s);
        Block* b = s.first;
        s.first = nullptr;
        while (b) {
            Block* next = b->next;
            if (keep_results && b->state == RESULT) b->state = FREE_STANDING;
            else std::free(b);
            b = next;
        }
    }
}
/// The ledger block whose storage starts at `p`, if a live one does and no result owns it yet.
inline Block* find(const void* p) noexcept {
    for (Shard& s : shards) {
        Hold h(s);
        for (Block* b = s.first; b; b = b->next)
            if (static_cast<const void*>(b + 1) == p) return b->state == LINKED ? b : nullptr;
    }
    return nullptr;
}
inline std::int64_t live_blocks() noexcept {
    std::int64_t n = 0;
    for (Shard& s : shards) { Hold h(s); for (Block* b = s.first; b; b = b->next) ++n; }
    return n;
}

// ---- The module's own values ------------------------------------------------------

/// Take the blocks `mine` accepts off the ledger: they live as long as the library.
template <class F> inline void to_module(F&& mine) noexcept {
    for (Shard& s : shards) {
        Hold h(s);
        for (Block* b = s.first; b; ) {
            Block* next = b->next;
            if (mine(b)) {
                if (b->prev) b->prev->next = b->next; else s.first = b->next;
                if (b->next) b->next->prev = b->prev;
                b->state = MODULE;
                module_count.fetch_add(1);
            }
            b = next;
        }
    }
}

/// The module's statements (set by a library whose exports read a module value, else null). They run once, before
/// the first call's body (blade_library_entry.hpp, ready_module).
inline void (*module_statements)() = nullptr;
inline bool module_ready = false;

/// Storage a LATER call computes for a module value (an uncomputed map's memo slot, filled at its first use): what
/// is allocated under a Keep and still alive at `done` stays with the module. A fill that fails keeps nothing.
/// While the module's statements run there is nothing to do: all they leave is settled together at their end.
class Keep {
    std::uint64_t id, outer;
    static std::uint64_t fresh() { static std::atomic<std::uint64_t> n{0}; return n.fetch_add(1) + 1; }
public:
    Keep() : id(fresh()), outer(current_keep()) { current_keep() = id; keeps_open.fetch_add(1); }
    ~Keep() { keeps_open.fetch_sub(1); current_keep() = outer; }
    Keep(const Keep&) = delete;
    void done() noexcept { if (module_ready) to_module([this](const Block* b) { return b->state == LINKED && b->keep == id; }); }
};

/// Where a library's module statements print: nowhere.
inline std::ostream& silent() { static std::ostream none(nullptr); return none; }

// ---- Failure -------------------------------------------------------------------

struct Failure {
    std::string code, message, where, trace;
};

/// The failure of one parallel construct: a worker stores the first exception, the thread that
/// opened the team rethrows it after the join (an exception may not leave a worker).
class TeamFailure {
    std::atomic<bool> any{false};
    std::exception_ptr first;
public:
    bool failed() const { return any.load(std::memory_order_relaxed); }
    void capture() noexcept { if (!any.exchange(true, std::memory_order_acq_rel)) first = std::current_exception(); }
    void rethrow() { if (any.load(std::memory_order_acquire)) std::rethrow_exception(first); }
};

} // namespace blade_lib

#define BLADE_LIB_PARK(p)   blade_lib::park(const_cast<void*>(static_cast<const void*>(p)))
#define BLADE_LIB_UNPARK(p) blade_lib::unpark(const_cast<void*>(static_cast<const void*>(p)))

// Replacement array new / delete. Not `inline` (the standard forbids it), so this
// header belongs to exactly one translation unit: the library's.
void* operator new[](std::size_t n) {
    if (void* p = blade_lib::take(n)) return p;
    throw std::bad_alloc();
}
void* operator new[](std::size_t n, const std::nothrow_t&) noexcept { return blade_lib::take(n); }
void operator delete[](void* p) noexcept { blade_lib::give_back(p); }
void operator delete[](void* p, std::size_t) noexcept { blade_lib::give_back(p); }
void operator delete[](void* p, const std::nothrow_t&) noexcept { blade_lib::give_back(p); }

// ---- The C interface --------------------------------------------------------------

extern "C" {
enum { BLADE_MAX_RANK = 16 };
enum { BLADE_I32 = 0, BLADE_I64 = 1, BLADE_F32 = 2, BLADE_F64 = 3, BLADE_C64 = 4, BLADE_C128 = 5, BLADE_BOOL = 6 };
/// One argument or result. An argument's `data` is C-contiguous and aligned, a scalar's points at
/// its value. A result's `data` belongs to the caller (blade_release), except when `alias` = k + 1:
/// it is then argument k's own storage.
///
/// PACKED ARRAYS. An array type with a symmetric, antisymmetric or Hermitian group of axes crosses as
/// its POOL: one contiguous run of the stored cells, never a dense copy. The manifest lists the groups
/// of every parameter and result, in axis order ("dense" groups are one axis each); `rank` and
/// `extents` are the logical ones (a group of r axes over n positions is r extents of n).
///   * Stored cells: the indices (i1, ..., ir) of a symmetric or Hermitian group with i1 <= ... <= ir,
///     n(n+1)/2 of them for r = 2; of an antisymmetric group with i1 < ... < ir, n(n-1)/2 for r = 2,
///     so it has no diagonal and is empty for n < r. In general C(n+r-1, r) and C(n, r).
///   * Order: as nested loops over the axes would meet them, the last axis fastest. The matrix cell
///     (i, j), i <= j, is at i(2n-i+1)/2 + (j-i); strictly, (i, j), i < j, at i(2n-i-1)/2 + (j-i-1).
///     Groups are independent: with several, the position is p1 * cells2 + p2 (and so on), p the
///     position inside each group and cells its number of stored cells.
///   * The other cells: symmetric, the same value; antisymmetric, the value negated when the
///     reordering is odd, and zero where two indices agree; Hermitian, the pool holds the UPPER
///     triangle, and cell (j, i), i < j, is the conjugate of the stored (i, j).
/// An argument whose type is packed sets `packed` = 1 and `cells` to the pool's length, which is
/// checked against the extents (BL8011). For a result the CALLER sets `packed` before the call: 1 asks
/// for the pool, 0 for the array written out in full. On return `packed` says which one `data` is (a
/// result with no packed group is dense whatever was asked) and `cells` how many cells it has.
typedef struct {
    void* data;
    int32_t rank;
    int32_t dtype;
    int32_t check_missing;   // argument: refuse NaN and infinities (BL8015)
    int32_t alias;           // result: see above
    int32_t packed;          // see above
    int32_t reserved;
    int64_t cells;           // read for a packed argument, written for every array result
    int64_t extents[BLADE_MAX_RANK];
} blade_array;
}

namespace blade_lib {

template <class T> struct dtype_of;
template <> struct dtype_of<int32_t> { static constexpr int32_t value = BLADE_I32; };
template <> struct dtype_of<int64_t> { static constexpr int32_t value = BLADE_I64; };
template <> struct dtype_of<float>   { static constexpr int32_t value = BLADE_F32; };
template <> struct dtype_of<double>  { static constexpr int32_t value = BLADE_F64; };
template <> struct dtype_of<std::complex<float>>  { static constexpr int32_t value = BLADE_C64; };
template <> struct dtype_of<std::complex<double>> { static constexpr int32_t value = BLADE_C128; };
template <> struct dtype_of<bool>    { static constexpr int32_t value = BLADE_BOOL; };

inline std::mutex& call_lock() { static std::mutex m; return m; }
inline thread_local Failure last_failure;

/// What generated code says just before a panic (the names and extents that disagree). A program prints it to
/// stderr; a library puts it in the failure's message (CodeGen.genSelfContainedProgram sends it here).
inline std::ostringstream& detail() { thread_local std::ostringstream text; return text; }
inline std::string take_detail(const char* otherwise) {
    std::string t = detail().str();
    detail().str(std::string());
    while (!t.empty() && (t.back() == '\n' || t.back() == ' ')) t.pop_back();
    const std::string lead = "Blade runtime: ";
    if (t.compare(0, lead.size(), lead) == 0) t.erase(0, lead.size());
    return t.empty() ? std::string(otherwise) : t;
}

/// Record a failure for this thread's blade_failure_* readers.
inline void fail(const std::string& code, const std::string& message, const std::string& where, const std::string& trace) noexcept {
    try { last_failure = Failure{ code, message, where, trace }; }
    catch (...) { last_failure.code.clear(); }   // no memory even for the text: the status still says it failed
}

[[noreturn]] inline void refuse(const char* code, const std::string& message) {
    throw Failure{ code, message, "", "" };
}

inline std::string cell_text(const blade_array& a, std::size_t flat) {
    if (a.rank == 0) return "";
    if (a.packed) return " at stored cell " + std::to_string(flat);
    std::int64_t at[BLADE_MAX_RANK];
    for (int d = a.rank - 1; d >= 0; --d) {
        at[d] = static_cast<std::int64_t>(flat % static_cast<std::size_t>(a.extents[d]));
        flat /= static_cast<std::size_t>(a.extents[d]);
    }
    std::ostringstream os;
    os << " at [";
    for (int d = 0; d < a.rank; ++d) os << (d ? ", " : "") << at[d];
    os << "]";
    return os.str();
}

inline std::size_t cells_of(const blade_array& a) {
    if (a.packed) return static_cast<std::size_t>(a.cells);   // checked against the extents (Packed)
    std::size_t n = 1;
    for (int d = 0; d < a.rank; ++d) n *= static_cast<std::size_t>(a.extents[d]);
    return n;
}

// NaN and the infinities are exactly the values whose exponent bits are all set. Tested on the
// bits: a float comparison could be folded away under a relaxed floating-point flag.
inline std::uint32_t nonfinite(const float& x) { std::uint32_t b; std::memcpy(&b, &x, 4); return (b & 0x7f800000u) == 0x7f800000u; }
inline std::uint64_t nonfinite(const double& x) { std::uint64_t b; std::memcpy(&b, &x, 8); return (b & 0x7ff0000000000000ull) == 0x7ff0000000000000ull; }

template <class T> struct real_of { using type = T; static constexpr std::size_t parts = 1; };
template <class T> struct real_of<std::complex<T>> { using type = T; static constexpr std::size_t parts = 2; };

/// B7: a missing value does not cross the boundary (BL8015), the rule every provider read keeps.
/// `text` spells the place of the cell at a flat position.
template <class T, class Text> inline void refuse_missing(const blade_array& a, const char* name, Text&& text) {
    using R = typename real_of<T>::type;
    if constexpr (std::is_floating_point<R>::value) {
        if (!a.check_missing) return;
        const R* p = static_cast<const R*>(a.data);
        const std::size_t parts = real_of<T>::parts, n = cells_of(a) * parts;
        auto any = nonfinite(R(0));
        for (std::size_t lo = 0; lo < n; lo += 4096) {
            const std::size_t hi = lo + 4096 < n ? lo + 4096 : n;
            for (std::size_t i = lo; i < hi; ++i) any |= nonfinite(p[i]);
            if (any) {
                std::size_t i = lo;
                while (!nonfinite(p[i])) ++i;
                refuse("BL8015", std::string("argument `") + name + "` holds a missing value (NaN or infinity)"
                                 + text(i / parts));
            }
        }
    }
}
template <class T> inline void refuse_missing(const blade_array& a, const char* name) {
    refuse_missing<T>(a, name, [&](std::size_t flat) { return cell_text(a, flat); });
}

template <class T> inline void require_shape(const blade_array& a, const char* name, int32_t rank, bool packed = false) {
    if (a.dtype != dtype_of<T>::value || a.rank != rank)
        refuse("BL8011", std::string("argument `") + name + "` does not have the declared element type and rank");
    if ((a.packed != 0) != packed)
        refuse("BL8011", std::string("argument `") + name + (packed ? "` is a packed array in Blade, and dense cells were passed"
                                                                    : "` is a dense array in Blade, and a packed pool was passed"));
    for (int d = 0; d < rank; ++d)
        if (a.extents[d] < 0) refuse("BL8011", std::string("argument `") + name + "` has a negative extent");
}

template <class T> inline T scalar(const blade_array& a, const char* name) {
    require_shape<T>(a, name, 0);
    refuse_missing<T>(a, name);
    T v;
    std::memcpy(&v, a.data, sizeof(T));
    return v;
}

/// B2: a compiled extent, and one extent per axis name.
inline void require_extent(const blade_array& a, const char* name, int axis, std::int64_t want, const char* axis_name) {
    if (a.extents[axis] == want) return;
    std::ostringstream os;
    os << "argument `" << name << "`, axis " << axis << " (" << axis_name << "), has extent " << a.extents[axis]
       << " where the compiled extent is " << want;
    refuse("BL8011", os.str());
}
inline void require_same(const blade_array& a, const char* a_name, int a_axis,
                         const blade_array& b, const char* b_name, int b_axis, const char* axis_name) {
    if (a.extents[a_axis] == b.extents[b_axis]) return;
    std::ostringstream os;
    os << "axis `" << axis_name << "` has two extents: " << a.extents[a_axis] << " (argument `" << a_name << "`, axis " << a_axis
       << ") and " << b.extents[b_axis] << " (argument `" << b_name << "`, axis " << b_axis << ")";
    refuse("BL8011", os.str());
}
/// B3: every index value is a position of its axis.
template <class T> inline void require_index(const blade_array& a, const char* name, std::int64_t extent) {
    const T* p = static_cast<const T*>(a.data);
    const std::size_t n = cells_of(a);
    for (std::size_t i = 0; i < n; ++i)
        if (p[i] < 0 || static_cast<std::int64_t>(p[i]) >= extent) {
            std::ostringstream os;
            os << "argument `" << name << "`" << cell_text(a, i) << " is index " << p[i] << ", outside 0.." << extent;
            refuse("BL8006", os.str());
        }
}
/// B5: storage a `mut` parameter writes is no other argument's.
inline std::size_t item_bytes(int32_t dtype) {
    switch (dtype) {
        case BLADE_I32: case BLADE_F32: return 4;
        case BLADE_C128: return 16;
        case BLADE_BOOL: return 1;
        default: return 8;
    }
}
inline void require_apart(const blade_array& m, const char* m_name, const blade_array& b, const char* b_name) {
    const char* a0 = static_cast<const char*>(m.data);
    const char* b0 = static_cast<const char*>(b.data);
    const std::size_t an = cells_of(m) * item_bytes(m.dtype), bn = cells_of(b) * item_bytes(b.dtype);
    if (an == 0 || bn == 0 || a0 + an <= b0 || b0 + bn <= a0) return;
    refuse("BL4005", std::string("argument `") + m_name + "` is written (`mut`) and shares memory with argument `" + b_name + "`");
}

/// One group of an array's axes, `rank` axes starting at `first`.
struct Group { int first; int rank; char kind; };   // kind: '.' dense, 's' symmetric, 'a' antisymmetric, 'h' Hermitian

/// The number of stored cells of a packed array; SIZE_MAX when that does not fit.
inline std::size_t pool_cells(const std::size_t* extents, const Group* groups, int ngroups) {
    const std::size_t most = static_cast<std::size_t>(-1);
    std::size_t total = 1;
    bool over = false;
    for (int k = 0; k < ngroups; ++k) {
        const std::size_t r = static_cast<std::size_t>(groups[k].rank), n = extents[groups[k].first];
        const std::size_t top = groups[k].kind == 'a' ? n : n + r - 1;   // C(top, r); r = 1: n
        if (top < r) return 0;
        std::size_t c = 1;
        for (std::size_t j = 1; j <= r && !over; ++j) {
            const std::size_t f = top - r + j;
            if (c > most / f) over = true; else c = c * f / j;
        }
        if (over || total > most / c) over = true; else total *= c;
    }
    return over ? most : total;
}

/// B8: a result's axis has the length its name has among the arguments (or its compiled length).
inline void require_result(std::size_t got, std::int64_t want, int axis, const char* axis_name) {
    if (static_cast<std::int64_t>(got) == want) return;
    std::ostringstream os;
    os << "the result's axis " << axis << " is `" << axis_name << "`, which has extent " << want
       << " in this call, and the result has extent " << got << " there: its declared or deduced type names the wrong axis";
    refuse("BL8011", os.str());
}

template <class T> inline T conjugated(const T& v) { return v; }
template <class T> inline std::complex<T> conjugated(const std::complex<T>& v) { return std::conj(v); }

} // namespace blade_lib

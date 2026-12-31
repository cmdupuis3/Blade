#pragma once

#include <string>
#include <vector>
#include <array>
#include <utility>
#include <stdexcept>
#include <atomic>
#include <cstdint>
#include <limits>
#include <algorithm>
#include <cstring>
#include "blade_first_index.hpp"

/* A read of a tuple outside a hashed index type's key set. Runtime headers
 * may not call the runtime panic (shadow-frame elision, tests/
 * Test_Diagnostics.fs), so this throws; the "[BL8006] " prefix tells the
 * generated main's exception handler (panic_exception) which code to report. */
#define BLADE_OUT_OF_KEY_SET "[BL8006] index out of bounds: a key outside the sparse key set"

/* Abstract base class for all index types.
 */
template<size_t NDIM>
struct abstract_idx_t {
	using IDX = std::array<size_t, NDIM>;
	std::string name;
	size_t size;
	size_t cardinality;

	virtual void hash() = 0;
	virtual IDX unhash(size_t index) = 0;
	virtual ~abstract_idx_t() = default;

	abstract_idx_t(std::string name_in, size_t size_in) {
		this->name = name_in;
		this->size = size_in;
	}

};

/* Abstract simple index types.
 *
 * Any index type that would inherit from this isn't strictly needed,
 * because the iteration patterns can be inlined at code-generation.
 * This is here mainly for comparison with the code generation and 
 * index types where hashing is needed.
 */
template<size_t ARITY>
struct abstract_simple_idx_t : abstract_idx_t<ARITY> {
	using IDX = typename abstract_idx_t<ARITY>::IDX;
	std::vector<IDX> table;

	abstract_simple_idx_t(std::string name_in, size_t size_in)
		: abstract_idx_t<ARITY>(name_in, size_in) {
		// Deferred build: the derived class calls hash() from its OWN
		// constructor, after its members are established. Calling a pure-virtual
		// hash() from HERE (during base-subobject construction) dispatches to the
		// base vtable, not the derived override -- "pure virtual method called".
		// This is the same reason compound_index_t builds in its own constructor.
	}

	IDX unhash(size_t index) {
		return this->table[index];
	}
};

/* Compound index type: a masked product space (formalism section 4.5).
 *
 * Models the "rectangular-minus-holes" regime -- a k-dimensional array whose
 * valid coordinates are a subset of the full product space, selected by a
 * boolean mask. Storing only the valid combinations (contiguously, in canonical
 * lex order) avoids the NaN/sentinel cells a dense rectangular layout carries
 * for the holes, while keeping prefix slices contiguous (cache-friendly).
 *
 * THE MASK IS THE INDEX. The kept set is one bit per dense cell (row-major), and
 * the rank of a kept cell is the number of kept cells before it in that order:
 *
 *   rank(t) = before_[w] + popcount(bits_[w] below bit b),  64 w + b = offset(t)
 *
 * so linearize and present are two loads and a popcount, and the index costs
 * 2 bits a dense cell. (Before, a tuple -> rank unordered_map held one hash node
 * a kept cell: 60 times the cost of the selection itself at 6 million cells.)
 *
 * The rank -> tuple table (`unhash`, `prefix_range`) is the large part, RANK words
 * a kept cell, and most programs never read it: a map, a fold, `extents` and
 * a keyed read do not. So it is built on the first use, once; an
 * index a loop walks (range<CompoundIdx<m>>) asks for it at construction
 * (`walked`) and its reads then are plain table reads.
 *
 * prefix_range gives the half-open rank range of valid tuples sharing a leading
 * coordinate prefix -- a contiguous range because ranks are lex-ordered: it is
 * the number of kept cells before the first and after the last cell of the
 * prefix's dense block.
 *
 * Mask layout: a flat row-major boolean buffer over prod(extents).
 */
template<size_t RANK>
struct compound_index_t : abstract_idx_t<RANK> {
	// Wrappers that own a share of this index (nested_array_types.hpp, share_compound_index /
	// deallocate_compound): the last one frees it.
	std::atomic<size_t> holders{1};
	using base = abstract_idx_t<RANK>;
	using IDX = typename base::IDX;

	IDX extents;

	/* A CARDINALITY-ONLY index (the hash equijoin, round 3 W3-2,
	 * Blade.Optimize.planEquiJoin): the compiler's demand census proved no
	 * consumer reads anything but the compact buffer and the cardinality, so
	 * no mask and no table is built. Extents and cardinality
	 * are those of every other form; `unhash`, `linearize`, `present`,
	 * `prefix_range` and `hash` refuse the absent mask (BL9002, an internal
	 * error) -- never a read through it. */
	bool tuples_elided_ = false;
	struct cardinality_only_t {};
	static constexpr cardinality_only_t cardinality_only{};
	[[noreturn]] static void tuples_absent() {
		throw std::logic_error("[BL9002] internal codegen invariant violated: a lookup through a cardinality-only compound index (the hash equijoin's demand census missed a consumer)");
	}
	/* The tag of an index a loop walks: its tuple table is built here. */
	struct walked_t {};
	static constexpr walked_t walked{};

	// `keep` is the flat row-major bool buffer over prod(extents).
	compound_index_t(std::string name_in, IDX extents_in, const bool* keep)
		: base(std::move(name_in), product(extents_in)), extents(extents_in) {
		build([keep](size_t c) { return keep[c]; }, keep);
	}
	compound_index_t(std::string name_in, IDX extents_in, const bool* keep, walked_t)
		: compound_index_t(std::move(name_in), extents_in, keep) { tuples_ = make_tuples(); }

	// The same index from a bit vector (statically known masks, stores).
	compound_index_t(std::string name_in, IDX extents_in, const std::vector<bool>& mask_in)
		: base(std::move(name_in), product(extents_in)), extents(extents_in) {
		build([&mask_in](size_t c) { return (bool)mask_in[c]; }, nullptr);
	}
	compound_index_t(std::string name_in, IDX extents_in, const std::vector<bool>& mask_in, walked_t)
		: compound_index_t(std::move(name_in), extents_in, mask_in) { tuples_ = make_tuples(); }

	compound_index_t(std::string name_in, IDX extents_in, size_t cardinality_in, cardinality_only_t)
		: base(std::move(name_in), product(extents_in)), extents(extents_in) {
		this->cardinality = cardinality_in;
		tuples_elided_ = true;
	}
	compound_index_t(const compound_index_t&) = delete;
	compound_index_t& operator=(const compound_index_t&) = delete;
	~compound_index_t() override { delete[] tuples_; delete[] late_.load(std::memory_order_relaxed); }

	void hash() override { if (tuples_elided_) tuples_absent(); } // Complete at construction.

	// rank -> tuple.
	IDX unhash(size_t index) final {
		return (tuples_ ? tuples_ : late_tuples())[index];
	}

	// Does another index keep the same cells? (An index without its mask answers by the
	// number of cells alone.)
	bool same_cells(const compound_index_t& o) const {
		if (this == &o) return true;
		if (this->cardinality != o.cardinality || extents != o.extents) return false;
		return tuples_elided_ || o.tuples_elided_ || bits_ == o.bits_;
	}

	// tuple -> rank. A key outside the set, or outside the extents, is an
	// out-of-domain read: BL8006, matching the interpreter.
	size_t linearize(const IDX& t) const {
		size_t c;
		if (!offset(t, c) || !(bits_[c >> 6] >> (c & 63) & 1u)) {
			if (tuples_elided_) tuples_absent();
			throw std::out_of_range(BLADE_OUT_OF_KEY_SET);
		}
		return before(c);
	}

	// Presence (allocation) query for the <|:> allocated-fallback read: does
	// this compound hold a cell for the full tuple? The mask bit IS the
	// allocation record of the compact buffer (absent cells have no storage).
	bool present(const IDX& t) const {
		if (tuples_elided_) tuples_absent();
		size_t c;
		return offset(t, c) && (bits_[c >> 6] >> (c & 63) & 1u);
	}

	std::pair<size_t, size_t> prefix_range(const IDX& prefix, size_t plen) const {
		if (tuples_elided_) tuples_absent();
		size_t first = 0, block = 1;
		for (size_t d = 0; d < RANK; d++) {
			if (d < plen) {
				if (prefix[d] >= extents[d]) return { 0, 0 };
				first = first * extents[d] + prefix[d];
			} else block *= extents[d];
		}
		return { before(first * block), before((first + 1) * block) };
	}

private:
	std::vector<uint64_t> bits_;  // bit c: dense cell c is kept; one word of slack
	std::vector<size_t> before_;  // kept cells before each word
	const IDX* tuples_ = nullptr; // set at construction only (`walked`)
	mutable std::atomic<const IDX*> late_{ nullptr }; // built on the first use otherwise

	static size_t product(const IDX& e) {
		size_t p = 1;
		for (size_t d = 0; d < RANK; d++) p *= e[d];
		return p;
	}
	static size_t popcount(uint64_t x) {
#if defined(__GNUC__) || defined(__clang__)
		return (size_t)__builtin_popcountll(x);
#else
		x -= (x >> 1) & 0x5555555555555555ull;
		x = (x & 0x3333333333333333ull) + ((x >> 2) & 0x3333333333333333ull);
		return (size_t)((((x + (x >> 4)) & 0x0F0F0F0F0F0F0F0Full) * 0x0101010101010101ull) >> 56);
#endif
	}
	// The dense offset of `t`; false when a coordinate is outside its extent
	// (a negative one arrives as a huge size_t) or there is no mask.
	bool offset(const IDX& t, size_t& c) const {
		size_t off = 0;
		bool in = !tuples_elided_;
		for (size_t d = 0; d < RANK; d++) { in &= t[d] < extents[d]; off = off * extents[d] + t[d]; }
		c = off;
		return in;
	}
	size_t before(size_t c) const {
		return before_[c >> 6] + popcount(bits_[c >> 6] & ((uint64_t(1) << (c & 63)) - 1));
	}
	template<class KEEP>
	void build(KEEP keep, const bool* bytes) {
		const size_t n = this->size;
		bits_.assign(n / 64 + 1, 0);
		before_.resize(n / 64 + 1);
		size_t m = 0;
		for (size_t w = 0; w <= n / 64; w++) {
			const size_t lo = 64 * w, len = n - lo < 64 ? n - lo : 64;
			uint64_t x = 0;
			size_t b = 0;
#if defined(__BYTE_ORDER__) && __BYTE_ORDER__ == __ORDER_LITTLE_ENDIAN__
			// Eight bools (each 0 or 1) to eight bits by one multiplication.
			if (bytes)
				for (; b + 8 <= len; b += 8) {
					uint64_t v;
					std::memcpy(&v, bytes + lo + b, 8);
					x |= ((v * 0x0102040810204080ull) >> 56) << b;
				}
#endif
			for (; b < len; b++) x |= uint64_t(keep(lo + b) ? 1 : 0) << b;
			bits_[w] = x;
			before_[w] = m;
			m += popcount(x);
		}
		this->cardinality = m;
	}
	const IDX* make_tuples() const {
		IDX* tab = new IDX[this->cardinality + 1];
		size_t r = 0;
		const size_t len = extents[RANK - 1];
		IDX t{};
		for (size_t c = 0; c < this->size; c += len) {
			// One run of the last axis; the outer coordinates are fixed in it.
			for (size_t v = 0; v < len;) {
				const size_t at = c + v;
				uint64_t x = bits_[at >> 6] >> (at & 63);
				const size_t take = std::min<size_t>(64 - (at & 63), len - v);
				if (take < 64) x &= (uint64_t(1) << take) - 1;
				for (; x; x &= x - 1) {
					t[RANK - 1] = v + popcount((x & (~x + 1)) - 1);
					tab[r++] = t;
				}
				v += take;
			}
			for (size_t d = RANK - 1; d-- > 0;) { if (++t[d] < extents[d]) break; t[d] = 0; }
		}
		return tab;
	}
	const IDX* late_tuples() const {
		if (tuples_elided_) tuples_absent();
		const IDX* p = late_.load(std::memory_order_acquire);
		if (p) return p;
		// Two threads may both build it: the first to publish wins, and the
		// other drops its copy.
		const IDX* mine = make_tuples();
		if (!late_.compare_exchange_strong(p, mine, std::memory_order_acq_rel, std::memory_order_acquire)) {
			delete[] mine;
			return p;
		}
		return mine;
	}
};

/* RANK-1 COMPOUND INDEX: the compaction representation (bench gap G9).
 *
 * A rank-1 mask selects cells of ONE dense axis [0, n), so the valid set is a
 * SORTED list of positions and nothing more: the rank of a present cell is its
 * position in that list, and the list IS the mask (a cell is present iff its
 * position is in it). The generic template above materializes a tuple->rank
 * unordered_map -- one hash node per present cell, ~40 B and ~78 ns each
 * (bench/notes/gap-register.md G9: 85% of maskagg's time) -- which a rank-1
 * index never needs. This specialization keeps:
 *
 *   - rank_to_tuple : the kept positions, ascending (== lex order), owned raw
 *       buffer behind a vector-shaped view (operator[], size(), data()). It
 *       doubles as the mask: present(t) and linearize(t) are a binary search.
 *   - extents       : the source axis's extent, as the generic type exposes it.
 *
 * Construction is a COUNT pass over the bool array (vectorizes) and ONE
 * branchless fill (`pos[q] = i; q += keep[i]`, one slot of slack): no hash,
 * no std::vector<bool> bit copy. The legacy (name, extents, vector<bool>)
 * constructor is kept for the sites that still hand over a bit vector
 * (cuda range<CompoundIdx>, alloc_layout_tests) and builds the same table.
 * A key outside the kept set is BL8006, exactly as the generic linearize.
 * Under compaction fusion the emitter counts in the mask pass and fills the
 * table in its value-gather pass, and hands it over to the ADOPTING
 * (name, n, m, pos) constructor: the same table, built without a pass here.
 *
 * The data gather is NOT here: codegen reads rank_to_tuple[q][0] and copies
 * cell q from the dense pool (EmitCpp.compactScatter, Rank1 arm), so the
 * compact buffer is written exactly once, in kept order, by position.
 */
template<>
struct compound_index_t<1> : abstract_idx_t<1> {
	// Wrappers that own a share of this index (nested_array_types.hpp, share_compound_index /
	// deallocate_compound): the last one frees it.
	std::atomic<size_t> holders{1};
	using IDX = std::array<size_t, 1>;

	/* A lookup through an ELIDED table (compaction fusion v2, T4b: the
	 * compiler's demand census proved no consumer reads the positions, and
	 * built the index cardinality-only). Unreachable by that certificate; if
	 * it is ever reached it is an internal error, reported as such -- never a
	 * read through a null pointer. */
	[[noreturn]] static void positions_absent() {
		throw std::logic_error("[BL9002] internal codegen invariant violated: a lookup through a compound index whose kept positions were elided (the positions demand census missed a consumer)");
	}

	/* The kept-position table: a vector-shaped view over an owned raw buffer
	 * (new IDX[] leaves the cells indeterminate instead of zero-filling them,
	 * which std::vector::resize would -- one whole write pass of the table).
	 * Every constructor but the positions-elided one leaves `p` non-null (the
	 * counting forms allocate m + 1 cells, the adopting form refuses a null
	 * buffer), so a null `p` means exactly "elided", and every accessor
	 * refuses it. */
	struct positions_t {
		IDX* p = nullptr;
		size_t n = 0;
		positions_t() = default;
		positions_t(const positions_t&) = delete;
		positions_t& operator=(const positions_t&) = delete;
		~positions_t() { delete[] p; }
		void reset(size_t cap) { delete[] p; p = cap ? new IDX[cap] : nullptr; n = 0; }
		// Take ownership of a caller-built `new IDX[]` buffer holding `count`
		// table cells (plus whatever slack the caller allocated).
		void adopt(IDX* buf, size_t count) { delete[] p; p = buf; n = count; }
		IDX& operator[](size_t i) { if (!p) positions_absent(); return p[i]; }
		const IDX& operator[](size_t i) const { if (!p) positions_absent(); return p[i]; }
		size_t size() const { return n; }
		IDX* data() { if (!p) positions_absent(); return p; }
		const IDX* data() const { if (!p) positions_absent(); return p; }
		const IDX* begin() const { if (!p) positions_absent(); return p; }
		const IDX* end() const { if (!p) positions_absent(); return p + n; }
	};

	IDX extents;
	positions_t rank_to_tuple;
	/* True only for the positions-elided form: cardinality and extent are
	 * intact (rank_to_tuple.n == cardinality == m), the table is absent. */
	bool positions_elided_ = false;

	/* The tag selecting the positions-elided constructor. */
	struct positions_elided_t {};
	static constexpr positions_elided_t positions_elided{};

	/* The compaction constructor: `keep` is the flat bool array over [0, n). */
	compound_index_t(std::string name_in, size_t n, const bool* keep)
		: abstract_idx_t<1>(std::move(name_in), n), extents{ n } {
		size_t m = 0;
		for (size_t i = 0; i < n; i++) m += (size_t)(!!keep[i]);
		// The unconditional store below lands one past the last kept slot
		// after the last kept cell, hence the slack cell (never read).
		rank_to_tuple.reset(m + 1);
		size_t q = 0;
		for (size_t i = 0; i < n; i++) { rank_to_tuple.p[q][0] = i; q += (size_t)(!!keep[i]); }
		rank_to_tuple.n = m;
		this->cardinality = m;
	}

	/* The ADOPTING constructor (compaction fusion, Blade.Optimize
	 * planCompactionFusion): the caller already counted m (in its mask pass)
	 * and filled `pos` -- a `new IDX[m + 1]` buffer whose first m cells are
	 * the ascending kept positions, the last one the branchless fill's slack
	 * -- in the same pass that gathered the values. No count, no fill here;
	 * the table is the one the compaction constructor would have built
	 * (dense extent n, cardinality m, rank_to_tuple.n = m), and it is owned
	 * and freed exactly as that one is. */
	compound_index_t(std::string name_in, size_t n, size_t m, IDX* pos)
		: abstract_idx_t<1>(std::move(name_in), n), extents{ n } {
		// A null table is the elided form's, which has its own constructor:
		// refusing it here keeps "p == nullptr" meaning exactly "elided".
		if (!pos) throw std::logic_error("[BL9002] internal codegen invariant violated: the adopting compound-index constructor was handed no position table");
		rank_to_tuple.adopt(pos, m);
		this->cardinality = m;
	}

	/* The POSITIONS-ELIDED constructor (compaction fusion v2, T4b): the
	 * caller counted m and gathered the values; no consumer reads the kept
	 * positions (the compiler's demand census certified it), so no table is
	 * built. Dense extent n and cardinality m are those of every other form
	 * (rank_to_tuple.n == m: the count is kept, never a 0 meaning "absent");
	 * `unhash`, `linearize`, `present`, `prefix_range` and every table
	 * accessor refuse the absent table (positions_absent, BL9002). */
	compound_index_t(std::string name_in, size_t n, size_t m, positions_elided_t)
		: abstract_idx_t<1>(std::move(name_in), n), extents{ n } {
		rank_to_tuple.p = nullptr;
		rank_to_tuple.n = m;
		this->cardinality = m;
		positions_elided_ = true;
	}

	/* The legacy constructor: the same table from a bit vector. */
	compound_index_t(std::string name_in, IDX extents_in, std::vector<bool> mask_in)
		: abstract_idx_t<1>(std::move(name_in), extents_in[0]), extents(extents_in) {
		const size_t n = extents_in[0];
		size_t m = 0;
		for (size_t i = 0; i < n; i++) m += (size_t)(mask_in[i]);
		rank_to_tuple.reset(m + 1);
		size_t q = 0;
		for (size_t i = 0; i < n; i++) { rank_to_tuple.p[q][0] = i; q += (size_t)(mask_in[i]); }
		rank_to_tuple.n = m;
		this->cardinality = m;
	}

	// The table is built at construction; nothing to (re)build.
	void hash() override {}

	IDX unhash(size_t index) override { if (positions_elided_) positions_absent(); return rank_to_tuple[index]; }

	// Binary search for a position: the first slot >= key (== size when none).
	size_t lower_bound(size_t key) const {
		if (positions_elided_) positions_absent();
		size_t a = 0, b = rank_to_tuple.n;
		while (a < b) {
			size_t mid = a + (b - a) / 2;
			if (rank_to_tuple.p[mid][0] < key) a = mid + 1; else b = mid;
		}
		return a;
	}

	// tuple -> rank. A position that was not kept is an out-of-domain read:
	// BL8006, the generic type's (and the interpreter's) contract.
	size_t linearize(const IDX& tuple) const {
		size_t r = lower_bound(tuple[0]);
		if (r >= rank_to_tuple.n || rank_to_tuple.p[r][0] != tuple[0])
			throw std::out_of_range(BLADE_OUT_OF_KEY_SET);
		return r;
	}

	// Does another index keep the same cells, in the same order? (An index without its
	// positions answers by the number of cells alone.)
	bool same_cells(const compound_index_t& o) const {
		if (this == &o) return true;
		if (this->cardinality != o.cardinality || extents != o.extents) return false;
		if (positions_elided_ || o.positions_elided_) return true;
		for (size_t r = 0; r < rank_to_tuple.n; r++)
			if (rank_to_tuple.p[r][0] != o.rank_to_tuple.p[r][0]) return false;
		return true;
	}

	// Presence query for the <|:> allocated-fallback read.
	bool present(const IDX& t) const {
		size_t r = lower_bound(t[0]);
		return r < rank_to_tuple.n && rank_to_tuple.p[r][0] == t[0];
	}

	// The half-open rank range sharing a leading prefix: the whole table for
	// an empty prefix, the single kept slot (or an empty range) for a full one.
	std::pair<size_t, size_t> prefix_range(const IDX& prefix, size_t plen) const {
		if (positions_elided_) positions_absent();
		if (plen == 0) return { 0, rank_to_tuple.n };
		size_t r = lower_bound(prefix[0]);
		if (r < rank_to_tuple.n && rank_to_tuple.p[r][0] == prefix[0]) return { r, r + 1 };
		return { r, r };
	}
};

/* Sparse index type: an explicit valid-tuple enumeration (formalism 3.5).
 *
 * Models the "arbitrary key set" regime -- edge lists, CG triples: a rank-k
 * index whose valid tuples are handed over as an explicit list rather than
 * derived from a mask over a product space. There are no per-axis extents and
 * no grid; the entry list IS the type's whole content.
 *
 * The keys are kept in GIVEN order, never sorted. A CompoundIdx has its lex
 * order for free from its mask, which is what makes contiguous prefix slicing
 * possible; a sparse key set has no such structure to exploit, so it keeps the
 * caller's order (iteration order == key order) and answers every lookup through
 * the first-occurrence index of its keys (blade_first_index.hpp). Consequently
 * there is no prefix_range here -- partial (wildcard) indexing is always a
 * gather over the entry list.
 *
 * Static: the entry set is fixed at construction. Duplicate keys are a
 * construction error -- the rank<->tuple bijection would be ill-defined.
 */
/* A closed-form domain hands over its RUNS: signed lex order, with one contiguous
 * stretch of the last coordinate at each outer prefix, so nothing of the size of
 * the key set is built. When the box of the outer prefixes is larger than the key
 * set, a table over it would cost more than the keys, and the ordinary hash form
 * is built from the runs instead. Accessors never mutate; construction completes
 * before publication. */
template<size_t RANK>
struct sparse_index_t : abstract_idx_t<RANK> {
	using base = abstract_idx_t<RANK>;
	using IDX = typename base::IDX;
	static_assert(RANK > 0, "SparseIdx needs at least one coordinate");
	// The keys (prefix, lo) .. (prefix, hi) of one outer prefix, lo <= hi, signed;
	// `prefix` holds the outer coordinates (its last cell is not read).
	struct key_run { IDX prefix; int64_t lo, hi; };
	// Wrappers that own a share of this table (nested_array_types.hpp,
	// share_sparse_index / deallocate_sparse): the last one frees it. Atomic:
	// a map inside a threaded kernel may share a table other threads read.
	std::atomic<size_t> holders{1};

	sparse_index_t(std::string name_in, std::vector<IDX> keys)
		: base(name_in, keys.size()) {
		build_hash(keys);
	}

	sparse_index_t(std::string name_in, const std::vector<key_run>& runs)
		: base(name_in, 0) {
		size_t n = 0;
		for (const key_run& r : runs) n += static_cast<size_t>(r.hi - r.lo) + 1;
		this->size = this->cardinality = n;
		runs_mode_ = try_build_runs(runs);
		if (runs_mode_) return;
		std::vector<IDX> keys;
		keys.reserve(n);
		for (const key_run& r : runs) {
			IDX key = r.prefix;
			for (int64_t v = r.lo;; ++v) {
				key[RANK - 1] = static_cast<size_t>(v);
				keys.push_back(key);
				if (v == r.hi) break;
			}
		}
		build_hash(keys);
	}

	void hash() override {} // Both representations are complete at construction.

	size_t linearize(const IDX& tuple) const {
		const size_t rank = runs_mode_ ? run_rank(tuple) : keys_.find(tuple);
		if (rank >= this->cardinality) throw std::out_of_range(BLADE_OUT_OF_KEY_SET);
		return rank;
	}

	bool present(const IDX& tuple) const {
		return (runs_mode_ ? run_rank(tuple) : keys_.find(tuple)) < this->cardinality;
	}

	// Does another table hold the same keys, in the same order?
	bool same_cells(sparse_index_t& o) {
		if (this == &o) return true;
		if (this->cardinality != o.cardinality) return false;
		for (size_t r = 0; r < this->cardinality; r++)
			if (unhash(r) != o.unhash(r)) return false;
		return true;
	}

	// What to add to the last coordinate of a key of this row to get its rank.
	// For a loop that walks the domain itself (CodeGenLoopNest.walkedRowSubst),
	// which visits only keys, so nothing is checked per cell; a row without keys
	// answers 0 and is not read. Only the run form has rows.
	template<class... C>
	std::ptrdiff_t row_shift(C... outer) const {
		static_assert(sizeof...(C) + 1 == RANK, "one coordinate per outer axis");
		if (!runs_mode_) throw std::logic_error("[BL9002] internal codegen invariant violated: a row read of a domain array whose keys are hashed");
		if (runs_.empty()) return 0;
		const std::array<size_t, RANK - 1> at{ static_cast<size_t>(outer)... };
		size_t slot = 0;
		for (size_t d = 0; d + 1 < RANK; ++d) {
			const size_t delta = at[d] - outer_lo_[d];
			if (delta >= outer_width_[d]) return 0;
			slot = slot * outer_width_[d] + delta;
		}
		return static_cast<std::ptrdiff_t>(runs_[slot].start - runs_[slot].first);
	}

	IDX unhash(size_t index) final {
		if (!runs_mode_) return keys_.keys[index];
		if (index >= this->cardinality) throw std::out_of_range(BLADE_OUT_OF_KEY_SET);
		// Starts are nondecreasing, including empty prefixes. The LAST
		// start <= index is the nonempty run containing index, even at holes.
		size_t lo = 0, hi = runs_.size();
		while (lo < hi) {
			const size_t mid = lo + (hi - lo) / 2;
			if (runs_[mid].start <= index) lo = mid + 1; else hi = mid;
		}
		size_t slot = lo - 1;
		const auto& run = runs_[slot];
		IDX tuple{};
		tuple[RANK - 1] = run.first + (index - run.start);
		for (size_t d = RANK - 1; d > 0; --d) {
			tuple[d - 1] = outer_lo_[d - 1] + slot % outer_width_[d - 1];
			slot /= outer_width_[d - 1];
		}
		return tuple;
	}

private:
	struct run_t { size_t start = 0, first = 0, length = 0; };
	bool runs_mode_ = false;
	blade_rt::first_index<IDX> keys_; // the hash form: every key, in given order
	std::array<size_t, RANK - 1> outer_lo_{}, outer_width_{};
	std::vector<run_t> runs_; // Freed with the existing virtual index teardown.

	// Signed order for negative domain coordinates encoded in size_t. The
	// subsequent differences are unsigned, avoiding signed-overflow UB.
	size_t run_rank(const IDX& tuple) const {
		if (runs_.empty()) return this->cardinality;
		size_t slot = 0;
		for (size_t d = 0; d + 1 < RANK; ++d) {
			if (static_cast<int64_t>(tuple[d]) < static_cast<int64_t>(outer_lo_[d]))
				return this->cardinality;
			const size_t delta = tuple[d] - outer_lo_[d];
			if (delta >= outer_width_[d]) return this->cardinality;
			slot = slot * outer_width_[d] + delta;
		}
		const auto& run = runs_[slot];
		if (static_cast<int64_t>(tuple[RANK - 1]) < static_cast<int64_t>(run.first))
			return this->cardinality;
		const size_t delta = tuple[RANK - 1] - run.first;
		return delta < run.length ? run.start + delta : this->cardinality;
	}

	bool try_build_runs(const std::vector<key_run>& runs) {
		if (runs.empty()) return true;
		IDX low = runs.front().prefix, high = low;
		for (const key_run& r : runs)
			for (size_t d = 0; d + 1 < RANK; ++d) {
				if (static_cast<int64_t>(r.prefix[d]) < static_cast<int64_t>(low[d])) low[d] = r.prefix[d];
				if (static_cast<int64_t>(r.prefix[d]) > static_cast<int64_t>(high[d])) high[d] = r.prefix[d];
			}
		size_t boxes = 1;
		for (size_t d = 0; d + 1 < RANK; ++d) {
			const size_t span = high[d] - low[d];
			// Test before +1 or multiplication: huge/signed-crossing boxes
			// cannot wrap into an erroneously small allocation.
			if (span >= this->cardinality) return false;
			const size_t width = span + 1;
			if (width > this->cardinality / boxes) return false;
			outer_lo_[d] = low[d]; outer_width_[d] = width;
			boxes *= width;
		}
		if (boxes > runs_.max_size()) return false;
		runs_.resize(boxes);
		for (const key_run& r : runs) {
			size_t slot = 0;
			for (size_t d = 0; d + 1 < RANK; ++d)
				slot = slot * outer_width_[d] + (r.prefix[d] - outer_lo_[d]);
			runs_[slot].first = static_cast<size_t>(r.lo);
			runs_[slot].length = static_cast<size_t>(r.hi - r.lo) + 1;
		}
		size_t start = 0;
		for (auto& run : runs_) { run.start = start; start += run.length; }
		return true;
	}

	void build_hash(const std::vector<IDX>& keys) {
		keys_.keys.reserve(keys.size());
		for (const IDX& key : keys) keys_.insert(key);
		if (keys_.size() != keys.size())
			throw std::runtime_error("SparseIdx '" + this->name + "': duplicate key tuple");
		this->cardinality = keys.size();
	}
};

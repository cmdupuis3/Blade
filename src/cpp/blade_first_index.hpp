// Blade: the distinct keys of a sequence, numbered in first-occurrence order.
//
// `first_index<K>` answers "which distinct key is this one?": insert(k) gives a key
// its number, the next free one when it is new; find(k) looks without adding. The
// relational operations are all this question: unique and union insert every cell,
// intersect inserts the cells found in the other set, group_keys keeps insert's
// answer per row, and a SparseIdx key set maps a tuple to its position.
//
// An open-addressing table of 16-byte slots (a 64-bit code of the key, its number
// + 1), linear probing, never more than half full; the keys themselves stand in
// `keys`, in order, so a result is a copy of that array. One probe touches one
// cache line, where std::unordered_map follows a bucket pointer to a heap node.
//
// KEY EQUALITY is blade_rt::set_eq's (docs/features/sql.md section 3): every NaN is
// one key, -0.0 and +0.0 are one key, the first occurrence is the one kept. For
// numbers equal codes ARE equal keys, so a hit reads nothing but its slot.
#pragma once
#include <array>
#include <cstddef>
#include <cstdint>
#include <cstring>
#include <functional>
#include <initializer_list>
#include <tuple>
#include <type_traits>
#include <utility>
#include <vector>

namespace blade_rt {
  template <class K> struct set_eq {
    bool operator()(const K& a, const K& b) const {
      if constexpr (std::is_floating_point<K>::value) return a == b || (a != a && b != b);
      else return a == b;
    }
  };

  inline uint64_t key_mix(uint64_t x) { x *= 0x9E3779B97F4A7C15ull; return x ^ (x >> 32); }

  // A key's 64-bit code: equal keys have equal codes; `exact` says the converse holds.
  template <class K> struct key_code {
    static constexpr bool exact = std::is_arithmetic<K>::value;
    static uint64_t of(const K& k) {
      if constexpr (std::is_floating_point<K>::value) {
        const double d = static_cast<double>(k);
        if (d != d) return 0x7FF8000000000000ull;
        if (d == 0.0) return 0;
        uint64_t bits;
        std::memcpy(&bits, &d, sizeof bits);
        return bits;
      }
      else if constexpr (std::is_integral<K>::value) return static_cast<uint64_t>(k);
      else return static_cast<uint64_t>(std::hash<K>{}(k));
    }
    static bool eq(const K& a, const K& b) { return set_eq<K>{}(a, b); }
  };
  template <class... Ts> struct key_code<std::tuple<Ts...>> {
    using K = std::tuple<Ts...>;
    static constexpr bool exact = false;
    static uint64_t of(const K& k) {
      uint64_t h = 0;
      std::apply([&h](const Ts&... x) { ((h = key_mix(h + key_code<Ts>::of(x))), ...); }, k);
      return h;
    }
    static bool eq(const K& a, const K& b) { return eq_all(a, b, std::index_sequence_for<Ts...>{}); }
  private:
    template <std::size_t... I> static bool eq_all(const K& a, const K& b, std::index_sequence<I...>) {
      return (key_code<Ts>::eq(std::get<I>(a), std::get<I>(b)) && ...);
    }
  };
  template <std::size_t R> struct key_code<std::array<std::size_t, R>> {
    using K = std::array<std::size_t, R>;
    static constexpr bool exact = false;
    static uint64_t of(const K& k) {
      uint64_t h = 0;
      for (std::size_t x : k) h = key_mix(h + x);
      return h;
    }
    static bool eq(const K& a, const K& b) { return a == b; }
  };

  template <class K> struct first_index {
    static constexpr std::size_t npos = static_cast<std::size_t>(-1);
    std::vector<K> keys; // the distinct keys, in first-occurrence order

    first_index() : table_(16, slot{ 0, 0 }) {}
    first_index(std::initializer_list<K> ks) : first_index() { for (const K& k : ks) insert(k); }

    std::size_t size() const { return keys.size(); }

    std::size_t insert(const K& k) {
      const uint64_t code = key_code<K>::of(k);
      std::size_t p = place(code, k);
      if (table_[p].number1) return table_[p].number1 - 1;
      // keep an empty slot for every full one, so a probe ends
      if (2 * (keys.size() + 1) > table_.size()) { grow(); p = place(code, k); }
      keys.push_back(k);
      table_[p] = slot{ code, keys.size() };
      return keys.size() - 1;
    }
    // npos when `k` is not there.
    std::size_t find(const K& k) const { return table_[place(key_code<K>::of(k), k)].number1 - 1; }

  private:
    struct slot { uint64_t code; std::size_t number1; }; // number1 = 0: empty
    std::vector<slot> table_;                            // a power of two of them
    int shift_ = 60;                                     // 64 - log2 of that

    std::size_t start(uint64_t code) const { return static_cast<std::size_t>((code * 0x9E3779B97F4A7C15ull) >> shift_); }
    // The slot holding `k`, or the empty one where it belongs.
    std::size_t place(uint64_t code, const K& k) const {
      const std::size_t mask = table_.size() - 1;
      std::size_t p = start(code);
      for (; table_[p].number1; p = (p + 1) & mask)
        if (table_[p].code == code && (key_code<K>::exact || key_code<K>::eq(keys[table_[p].number1 - 1], k))) break;
      return p;
    }
    void grow() {
      std::vector<slot> old(2 * table_.size(), slot{ 0, 0 });
      old.swap(table_);
      --shift_;
      const std::size_t mask = table_.size() - 1;
      for (const slot& s : old) {
        if (!s.number1) continue;
        std::size_t p = start(s.code);
        while (table_[p].number1) p = (p + 1) & mask;
        table_[p] = s;
      }
    }
  };

  // The CSR tables of a grouping from its rows' group numbers: offsets (one cell a
  // group and one more) and perm (the rows, group after group, each group in row
  // order). A row of no group carries the largest value of G and is left out.
  template <class G>
  inline void group_rows(const G* group, std::size_t n, std::size_t ngroups, std::size_t* offsets, std::size_t* perm) {
    constexpr G none = static_cast<G>(-1);
    for (std::size_t g = 0; g <= ngroups; ++g) offsets[g] = 0;
    // offsets[g + 1] is group g's cursor while the rows are placed, and its end after
    std::size_t* const cursor = offsets + 1;
    for (std::size_t i = 0; i < n; ++i)
      if (group[i] != none) ++cursor[group[i]];
    std::size_t at = 0;
    for (std::size_t g = 0; g < ngroups; ++g) { const std::size_t c = cursor[g]; cursor[g] = at; at += c; }
    for (std::size_t i = 0; i < n; ++i)
      if (group[i] != none) perm[cursor[group[i]]++] = i;
  }
}

/* The runtime calls the LLVM lane makes once per CELL, as bodies clang can
 * inline into the program.
 *
 * blade_llvm_shim.c is an object of its own, so every call into it is opaque:
 * a grouped sum paid a call per row for a hash probe of a few instructions
 * (bench groupagg_dyn: 1.2 times the C++ lane's time, whose probe is an inline
 * function of the same header). This file is compiled to LLVM bitcode and
 * linked into the program's module before it is optimized
 * (Build.buildLlvmInlineBitcode, `-mlink-builtin-bitcode`), and only into a
 * program that calls one of EmitLlvm.inlineSymbols. Each function is the
 * shim's of the same name, whose text states what it does; the shim still
 * exports it, for a build without this file.
 *
 * Nothing here allocates, frees or prints: a probe that has to do so calls the
 * shim. */
#include <stdint.h>
#include <stddef.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include "blade_member.h"

#define BLADE_HOT __attribute__((always_inline))

/* The shim's: the insertion of a key the probe did not find. */
extern long long blade_gkmap_insert_llvm(void *t, long long key) __attribute__((cold));

/* The probe of blade_gkmap_group_i64 (blade_member.h). */
BLADE_HOT long long blade_gkmap_group_llvm(void *map, long long key) {
    const blade_gkmap_i64 *t = (const blade_gkmap_i64 *)map;
    uint64_t h = ((uint64_t)key * BLADE_MEMBER_GOLDEN) >> t->shift;
    while (t->used[h]) {
        if (t->keys[h] == (int64_t)key) return (long long)t->group[h];
        h = (h + 1) & t->cap_mask;
    }
    return blade_gkmap_insert_llvm(map, key);
}

BLADE_HOT void *blade_gkmap_record_llvm(const void *t, long long g) {
    return (void *)blade_gkmap_record_i64((const blade_gkmap_i64 *)t, (int64_t)g);
}

BLADE_HOT int blade_member_has_i64(const void *t, long long x) {
    return blade_member_test_i64((const blade_member_i64 *)t, (int64_t)x);
}

BLADE_HOT long long blade_compact1_rank(const long long *pos, long long m, long long key) {
    long long a = 0, b = m;
    while (a < b) {
        long long mid = a + (b - a) / 2;
        if (pos[mid] < key) a = mid + 1; else b = mid;
    }
    return (a < m && pos[a] == key) ? a : -1;
}

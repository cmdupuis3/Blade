#!/usr/bin/env python3
"""store_audit.py <workdir> [size]: does every arm of the census store its output array?
The machine code is read: an arm passes when the function that holds the kernel (its symbol, or main where it was
inlined) has a loop (a backward jump) with a store through a register other than the stack's; the store is printed.
For the Blade arms the loop found in main may be the one that makes the inputs, so the evidence there is the timing:
no Blade row is faster than the arms whose kernel loop is seen to store."""
import subprocess, sys, re, os, glob, collections
D = sys.argv[1]; S = sys.argv[2] if len(sys.argv) > 2 else "s"
ARMS = "cpp llvm gcc16 clang mvec gfort ifxp ifx".split()
ST = re.compile(r"^(v?mov[a-z0-9]*|v?movnt\w+|vscatter\w+|vextract\w+|vpmov\w+|vcvtps2ph|set\w+|vpcompress\w+|vmovdq\w+)\s+(.*),(-?0x[0-9a-f]+|)?\(([^)]*)\)(\{%k\d\})?$")
bad = 0
for src in sorted(glob.glob(f"{D}/*_{S}.blade")):
    n = os.path.basename(src)[:-6]; row = []
    for a in ARMS:
        e = f"{D}/{n}.{a}"
        if not os.path.isfile(e): row.append(f"{a} -"); continue
        fn = None; F = collections.OrderedDict()
        for l in subprocess.run(["objdump", "-d", "--no-show-raw-insn", e], capture_output=True, text=True).stdout.splitlines():
            m = re.match(r"^([0-9a-f]+) <(.*)>:", l)
            if m: fn = m.group(2); F[fn] = []; continue
            m = re.match(r"^ *([0-9a-f]+):\s+(.*?)\s*(#.*)?$", l)
            if m and fn: F[fn].append((int(m.group(1), 16), m.group(2).replace("  ", " ")))
        cand = [f for f in F if re.search(r"kernel", f)] or [f for f in F if f in ("main", "MAIN__", "blade_main")]
        if a in ("cpp", "llvm"): cand += [f for f in F if f in ("main", "blade_main") and f not in cand]
        hit = None
        for f in cand:
            ins = F[f]
            for i, (ad, t) in enumerate(ins):
                m = re.match(r"j\w+ +([0-9a-f]+)", t)
                if not m or int(m.group(1), 16) > ad: continue
                for (b, u) in ins:
                    if int(m.group(1), 16) <= b <= ad:
                        k = ST.match(re.sub(r"\s+", " ", u).strip())
                        if k and not re.match(r"%rsp\b|%rbp$", k.group(4)) and "%rip" not in k.group(4): hit = u.split()[0]; break
                if hit: break
            if hit: break
        row.append(f"{a} {hit or 'NO STORE'}"); bad += hit is None
    print(f"{n:14s} " + "  ".join(row))
print("arms without a store loop:", bad)

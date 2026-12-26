#!/usr/bin/env python3
"""List every counted Rocq result (the convention of proofs/count-theorems.ps1) and
merge the list into ledger/<file>.tsv, one ledger per Rocq file, keeping the rows
that already carry a status.

    python3 scripts/inventory.py            # rewrite the ledgers in place
    python3 scripts/inventory.py --check    # fail if a ledger is not in step with its .v file
    python3 scripts/inventory.py --summary  # status counts per file
"""
import re, sys, pathlib

here = pathlib.Path(__file__).resolve().parent.parent      # proofs/lean
proofs = here.parent
ledger = here / "ledger"
HEAD = ["rocq_name", "status", "lean_ref", "note"]

def strip_comments(s):
    out, depth, i = [], 0, 0
    while i < len(s):
        if s.startswith("(*", i):
            depth += 1; i += 2
        elif depth > 0 and s.startswith("*)", i):
            depth -= 1; i += 2
        else:
            if depth == 0: out.append(s[i])
            elif s[i] == "\n": out.append("\n")
            i += 1
    return "".join(out)

def manifest(d):
    return [l.strip() for l in (d / "_CoqProject").read_text().splitlines() if l.strip().endswith(".v")]

def results():
    rows = []
    for sub in ["", "reals", "floats"]:
        d = proofs / sub if sub else proofs
        for f in manifest(d):
            text = strip_comments((d / f).read_text(encoding="utf-8", errors="replace"))
            for m in re.finditer(r"^\s*(?:Local\s+|Global\s+|#\[[^\]]*\]\s*)*(?:Lemma|Theorem|Corollary|Example)\s+([A-Za-z_][A-Za-z0-9_']*)", text, re.M):
                rows.append(((sub + "/" if sub else "") + f, m.group(1)))
    return rows

def path_of(f):
    return ledger / (f.replace("/", "__")[:-2] + ".tsv")

def load(f):
    p = path_of(f)
    if not p.exists(): return {}
    rows = {}
    for line in p.read_text().splitlines()[1:]:
        c = line.split("\t")
        c += [""] * (4 - len(c))
        rows[c[0]] = c[1:4]
    return rows

def main():
    want = {}
    for f, name in results():
        want.setdefault(f, []).append(name)
    bad, total, counts = 0, 0, {}
    ledger.mkdir(exist_ok=True)
    for f, names in want.items():
        old = load(f)
        total += len(names)
        if "--check" in sys.argv:
            stale = [k for k in old if k not in set(names)]
            missing = [k for k in names if k not in old]
            if stale or missing:
                bad += 1; print(f"{f}: {len(missing)} missing, {len(stale)} stale")
            continue
        per = {}
        for n in names:
            st = old.get(n, ["todo", "", ""])[0]
            per[st] = per.get(st, 0) + 1; counts[st] = counts.get(st, 0) + 1
        if "--summary" in sys.argv:
            print(f"{f:36s} " + "  ".join(f"{k}={v}" for k, v in sorted(per.items())))
            continue
        lines = ["\t".join(HEAD)] + ["\t".join([n, *old.get(n, ["todo", "", ""])]) for n in names]
        path_of(f).write_text("\n".join(lines) + "\n")
    if "--check" in sys.argv:
        if bad: sys.exit(1)
        print(f"ledgers in step: {total} results in {len(want)} files")
    else:
        print(f"{total} results in {len(want)} files: " + "  ".join(f"{k}={v}" for k, v in sorted(counts.items())))

main()

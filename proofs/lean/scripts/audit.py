#!/usr/bin/env python3
"""Check the ledgers against the built Lean library.

For every row with status ported / subsumed / mathlib: the name in `lean_ref` exists.
For every ported / subsumed row: the theorem's axioms are among propext, Classical.choice
and Quot.sound, plus the axioms `native_decide` adds when the note starts with `native:`. Also refuses `sorry`, `admit` and `axiom` in the sources, and a ledger that is
out of step with its .v file.

    lake build && python3 scripts/audit.py        # exit 1 on any finding
"""
import pathlib, re, subprocess, sys, tempfile

here = pathlib.Path(__file__).resolve().parent.parent
STD = {"propext", "Classical.choice", "Quot.sound"}
NATIVE = {"Lean.ofReduceBool", "Lean.trustCompiler"}
findings = []

def rows():
    for p in sorted((here / "ledger").glob("*.tsv")):
        for line in p.read_text().splitlines()[1:]:
            c = line.split("\t"); c += [""] * (4 - len(c))
            yield p.stem, c[0], c[1], c[2].strip(), c[3].strip()

mods = sorted(".".join(p.relative_to(here).with_suffix("").parts)
              for p in (here / "BladeProofs").rglob("*.lean"))
for p in (here / "BladeProofs").rglob("*.lean"):
    text = re.sub(r"/-.*?-/", "", p.read_text(), flags=re.S)
    text = re.sub(r"--.*", "", text)
    for word in ("sorry", "admit"):
        if re.search(rf"\b{word}\b", text): findings.append(f"{p.name}: uses `{word}`")
    if re.search(r"^\s*(?:private\s+|protected\s+)?axiom\b", text, re.M): findings.append(f"{p.name}: declares an axiom")

want, counts = {}, {}
for f, name, st, ref, note in rows():
    counts[st] = counts.get(st, 0) + 1
    if st not in ("ported", "subsumed", "mathlib", "dropped", "todo"):
        findings.append(f"{f}/{name}: unknown status `{st}`"); continue
    if st in ("ported", "subsumed", "mathlib"):
        if not ref: findings.append(f"{f}/{name}: {st} without lean_ref"); continue
        want.setdefault(ref, []).append((f, name, st, note))
    if st == "dropped" and not note: findings.append(f"{f}/{name}: dropped without a reason")
    if st == "subsumed" and not note: findings.append(f"{f}/{name}: subsumed without a note")

probe = ["import Mathlib"] + [f"import {m}" for m in mods] + ["""
open Lean Elab Command in
elab "#audit " n:ident : command => do
  let name := n.getId
  if (← getEnv).contains name then
    let ax ← Lean.collectAxioms name
    logInfo m!"AUDIT|{name}|{", ".intercalate (ax.toList.map toString)}"
  else
    logInfo m!"AUDIT|{name}|MISSING"
"""] + [f"#audit {ref}" for ref in want]
with tempfile.NamedTemporaryFile("w", suffix=".lean", delete=False) as t:
    t.write("\n".join(probe) + "\n")
out = subprocess.run(["lake", "env", "lean", t.name], cwd=here, capture_output=True, text=True)
seen, tiers = set(), {"kernel": 0, "native": 0}
for m in re.finditer(r"AUDIT\|([^|\n]+)\|([^\n]*)", out.stdout):
    ref, ax = m.group(1), m.group(2).strip()
    seen.add(ref)
    for f, name, st, note in want.get(ref, []):
        if ax == "MISSING": findings.append(f"{f}/{name}: `{ref}` does not exist"); continue
        if st == "mathlib": continue
        axs = {a.strip() for a in ax.split(",") if a.strip()}
        native = note.startswith("native:")
        compiled = {a for a in axs if a in NATIVE or "._native.native_decide." in a}
        extra = axs - STD - compiled
        if extra: findings.append(f"{f}/{name}: `{ref}` depends on {sorted(extra)}")
        if compiled and not native: findings.append(f"{f}/{name}: `{ref}` uses native_decide; the note must start with `native:`")
        if native and not compiled: findings.append(f"{f}/{name}: note says native, the proof is not")
        tiers["native" if compiled else "kernel"] += 1
for ref in want:
    if ref not in seen: findings.append(f"`{ref}`: no answer from Lean (probe failed?)")
if out.returncode != 0 and not seen:
    findings.append("probe did not run: " + (out.stdout + out.stderr)[-600:])
chk = subprocess.run([sys.executable, str(here / "scripts" / "inventory.py"), "--check"], capture_output=True, text=True)
if chk.returncode != 0: findings.append(chk.stdout.strip())

print("ledger: " + "  ".join(f"{k}={v}" for k, v in sorted(counts.items())))
print(f"proved in Lean: {tiers['kernel']} on the standard axioms, {tiers['native']} by native_decide")
for x in findings: print("FINDING: " + x)
print(f"{len(findings)} finding(s)")
sys.exit(1 if findings else 0)

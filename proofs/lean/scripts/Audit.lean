/-
The audit of the Lean proof layer. One home for every check; CI and `blade test proof-bridge`
both run it.

    lake build && lake env lean --run scripts/Audit.lean     -- every check; exit 1 on a finding
    lake env lean --run scripts/Audit.lean --ledgers         -- only: ledgers in step with the .v files
    lake env lean --run scripts/Audit.lean --summary         -- status counts per Rocq file
    lake env lean --run scripts/Audit.lean --rebuild         -- rewrite the ledgers, keeping statuses

Run it from `proofs/lean`. The checks:

 1. every ledger is in step with its `.v` file (the convention of `../count-theorems.ps1`);
 2. every row has a known status; `ported`, `subsumed`, `mathlib` name a `lean_ref`; `dropped` and
    `subsumed` give a note;
 3. every `lean_ref` exists in the built library;
 4. a `ported` or `subsumed` theorem depends on `propext`, `Classical.choice`, `Quot.sound` and
    nothing else, except the axioms of `native_decide` when the note starts with `native:`;
 5. no source file says `sorry`, `admit` or `axiom`, and no declaration of the library depends on
    `sorryAx`;
 6. every row of `compiler-links.tsv` (written by the compiler from `src/ProofLinks.fs`) names a
    ledger row; a link that names a Lean theorem names a `ported`, `subsumed` or `mathlib` row with
    that `lean_ref`; a link without one names a row that Lean has not checked.
-/
import Lean.Util.CollectAxioms
import Lean.CoreM
import Lean.Util.Path
open Lean System

namespace Audit

structure Row where
  file : String
  name : String
  status : String
  ref : String
  note : String

def cell (cs : List String) (i : Nat) : String := (cs.getD i "").trimAscii.toString

def readRows (path : FilePath) : IO (Array Row) := do
  let text ← IO.FS.readFile path
  let stem := path.fileStem.getD ""
  let lines := ((text.splitOn "\n").drop 1).filter (fun l => l.trimAscii.toString ≠ "")
  return lines.toArray.map fun l =>
    let c := l.splitOn "\t"
    { file := stem, name := cell c 0, status := cell c 1, ref := cell c 2, note := cell c 3 }

/-- Remove nested `(* ... *)` comments, keeping the newlines inside them. -/
def stripRocqComments (s : String) : Array Char := Id.run do
  let cs := s.toList.toArray
  let mut out : Array Char := #[]
  let mut depth := 0
  let mut i := 0
  while i < cs.size do
    if i + 1 < cs.size && cs[i]! == '(' && cs[i+1]! == '*' then
      depth := depth + 1
      i := i + 2
    else if depth > 0 && i + 1 < cs.size && cs[i]! == '*' && cs[i+1]! == ')' then
      depth := depth - 1
      i := i + 2
    else
      if depth == 0 then out := out.push cs[i]!
      else if cs[i]! == '\n' then out := out.push '\n'
      i := i + 1
  return out

def isWs (c : Char) : Bool := c == ' ' || c == '\t' || c == '\n' || c == '\r' || c == '\x0b' || c == '\x0c'
def isIdStart (c : Char) : Bool := c.isAlpha || c == '_'
def isIdChar (c : Char) : Bool := c.isAlphanum || c == '_' || c == '\''

def skipWs (cs : Array Char) (i : Nat) : Nat := Id.run do
  let mut j := i
  while j < cs.size && isWs cs[j]! do j := j + 1
  return j

def startsAt (cs : Array Char) (i : Nat) (word : String) : Bool := Id.run do
  let w := word.toList.toArray
  if i + w.size > cs.size then return false
  for k in [0:w.size] do
    if cs[i + k]! != w[k]! then return false
  return true

/-- A counted result that starts at `i` (a line start): its name and the position after it.
`^\s*(?:Local\s+|Global\s+|#\[[^\]]*\]\s*)*(?:Lemma|Theorem|Corollary|Example)\s+(name)`. -/
def resultAt (cs : Array Char) (i : Nat) : Option (String × Nat) := Id.run do
  let mut j := skipWs cs i
  let mut more := true
  while more do
    more := false
    for w in ["Local", "Global"] do
      if startsAt cs j w && j + w.length < cs.size && isWs cs[j + w.length]! then
        j := skipWs cs (j + w.length)
        more := true
    if startsAt cs j "#[" then
      let mut k := j + 2
      while k < cs.size && cs[k]! != ']' do k := k + 1
      if k < cs.size then
        j := skipWs cs (k + 1)
        more := true
  for w in ["Lemma", "Theorem", "Corollary", "Example"] do
    if startsAt cs j w && j + w.length < cs.size && isWs cs[j + w.length]! then
      let k := skipWs cs (j + w.length)
      if k < cs.size && isIdStart cs[k]! then
        let mut e := k
        while e < cs.size && isIdChar cs[e]! do e := e + 1
        return some (String.ofList (cs.extract k e).toList, e)
  return none

/-- The counted results of one Rocq file, in order. -/
def resultsOf (text : String) : Array String := Id.run do
  let cs := stripRocqComments text
  let mut names : Array String := #[]
  let mut floor := 0
  let mut i := 0
  while i < cs.size do
    if i ≥ floor && (i == 0 || cs[i - 1]! == '\n') then
      match resultAt cs i with
      | some (name, e) =>
        names := names.push name
        floor := e
      | none => pure ()
    i := i + 1
  return names

/-- `(Rocq file as the manifest names it, with its folder; its counted results)`. -/
def inventory (proofs : FilePath) : IO (Array (String × Array String)) := do
  let mut out := #[]
  for sub in ["", "reals", "floats"] do
    let dir := if sub == "" then proofs else proofs / sub
    let manifest ← IO.FS.readFile (dir / "_CoqProject")
    for line in manifest.splitOn "\n" do
      let f := line.trimAscii.toString
      if f.endsWith ".v" then
        let text ← IO.FS.readFile (dir / f)
        out := out.push ((if sub == "" then f else sub ++ "/" ++ f), resultsOf text)
  return out

def ledgerStem (rocqFile : String) : String :=
  ((rocqFile.replace "/" "__").dropEnd 2).toString

/-- The statuses of a row whose statement Lean has checked. -/
def checkedInLean : List String := ["ported", "subsumed", "mathlib"]

def header : String := "rocq_name\tstatus\tlean_ref\tnote"

def stdAxioms : List Name := [`propext, `Classical.choice, `Quot.sound]

def isNativeAxiom (n : Name) : Bool :=
  n == `Lean.ofReduceBool || n == `Lean.trustCompiler ||
    (n.toString.splitOn "._native.native_decide.").length > 1

def axiomsOf (env : Environment) (n : Name) : IO (Array Name) := do
  let ctx : Core.Context := { fileName := "<audit>", fileMap := default }
  let st : Core.State := { env }
  let (axs, _) ← (Lean.collectAxioms n : CoreM _).toIO ctx st
  return axs

/-- Lean source with comments removed: `/- -/` (nested) and `--` to the end of the line. -/
def stripLeanComments (s : String) : String := Id.run do
  let cs := s.toList.toArray
  let mut out : Array Char := #[]
  let mut depth := 0
  let mut i := 0
  while i < cs.size do
    if i + 1 < cs.size && cs[i]! == '/' && cs[i+1]! == '-' then
      depth := depth + 1
      i := i + 2
    else if depth > 0 && i + 1 < cs.size && cs[i]! == '-' && cs[i+1]! == '/' then
      depth := depth - 1
      i := i + 2
    else if depth == 0 && i + 1 < cs.size && cs[i]! == '-' && cs[i+1]! == '-' then
      while i < cs.size && cs[i]! != '\n' do i := i + 1
    else
      if depth == 0 || cs[i]! == '\n' then out := out.push cs[i]!
      i := i + 1
  return String.ofList out.toList

/-- Does `word` occur in `text` as a whole word? -/
def hasWord (text word : String) : Bool := Id.run do
  let cs := text.toList.toArray
  let n := word.length
  let mut i := 0
  while i + n ≤ cs.size do
    if startsAt cs i word then
      let before := i == 0 || !(isIdChar cs[i - 1]! || cs[i - 1]! == '.')
      let after := i + n == cs.size || !isIdChar cs[i + n]!
      if before && after then return true
    i := i + 1
  return false

/-- Does a line of `text` declare an axiom? -/
def declaresAxiom (text : String) : Bool :=
  (text.splitOn "\n").any fun l =>
    let t := l.trimAscii.toString
    let t := if t.startsWith "private " then (t.drop 8).toString.trimAscii.toString else t
    let t := if t.startsWith "protected " then (t.drop 10).toString.trimAscii.toString else t
    t.startsWith "axiom " || t == "axiom"

partial def leanFiles (dir : FilePath) : IO (Array FilePath) := do
  let mut out := #[]
  for e in (← dir.readDir) do
    if (← e.path.isDir) then out := out ++ (← leanFiles e.path)
    else if e.path.extension == some "lean" then out := out.push e.path
  return out

def moduleOf (root file : FilePath) : Name := Id.run do
  let rel := (file.toString.drop (root.toString.length + 1)).toString
  let rel := (rel.dropEnd 5).toString
  let mut n := Name.anonymous
  for part in (rel.replace "\\" "/").splitOn "/" do
    n := Name.str n part
  return n

def countBy (rows : Array Row) : List (String × Nat) :=
  let statuses := rows.foldl (fun acc r => if acc.contains r.status then acc else r.status :: acc) []
  (statuses.mergeSort (· ≤ ·)).map fun s => (s, (rows.filter (·.status == s)).size)

def countsText (rows : Array Row) : String :=
  "  ".intercalate ((countBy rows).map fun (s, n) => s!"{s}={n}")

end Audit

open Audit in
unsafe def main (args : List String) : IO UInt32 := do
  let here ← IO.currentDir
  let ledgerDir := here / "ledger"
  let proofs := (here / "..").normalize
  unless (← (here / "lakefile.toml").pathExists) do
    IO.eprintln "run this from proofs/lean"
    return 2
  let inv ← inventory proofs
  let mut findings : Array String := #[]
  -- the ledgers on disk, by stem
  let mut ledgers : Std.HashMap String (Array Row) := {}
  for (f, _) in inv do
    let p := ledgerDir / (ledgerStem f ++ ".tsv")
    if (← p.pathExists) then ledgers := ledgers.insert (ledgerStem f) (← readRows p)

  if args.contains "--rebuild" then
    IO.FS.createDirAll ledgerDir
    let mut total := 0
    for (f, names) in inv do
      let old := ledgers.getD (ledgerStem f) #[]
      let lines := names.map fun n =>
        match old.find? (·.name == n) with
        | some r => "\t".intercalate [n, r.status, r.ref, r.note]
        | none => "\t".intercalate [n, "todo", "", ""]
      IO.FS.writeFile (ledgerDir / (ledgerStem f ++ ".tsv"))
        ("\n".intercalate (header :: lines.toList) ++ "\n")
      total := total + names.size
    IO.println s!"{total} results in {inv.size} files"
    return 0

  if args.contains "--summary" then
    let mut all : Array Row := #[]
    for (f, _) in inv do
      let rows := ledgers.getD (ledgerStem f) #[]
      all := all ++ rows
      IO.println s!"{f.pushn ' ' (36 - f.length)} {countsText rows}"
    IO.println s!"{all.size} results in {inv.size} files: {countsText all}"
    return 0

  -- 1. ledgers in step with the .v files
  for e in (← ledgerDir.readDir) do
    if e.path.extension == some "tsv" && !inv.any (ledgerStem ·.1 == e.path.fileStem.getD "") then
      findings := findings.push s!"ledger/{e.fileName}: no Rocq file of that name in a _CoqProject"
  for (f, names) in inv do
    match ledgers.get? (ledgerStem f) with
    | none => findings := findings.push s!"{f}: no ledger"
    | some rows =>
      let missing := (names.filter fun n => !rows.any (·.name == n)).size
      let stale := (rows.filter fun r => !names.contains r.name).size
      if missing > 0 || stale > 0 then
        findings := findings.push s!"{f}: {missing} missing, {stale} stale"

  let allRows : Array Row := inv.foldl (fun acc (f, _) => acc ++ ledgers.getD (ledgerStem f) #[]) #[]
  if args.contains "--ledgers" then
    IO.println s!"ledger: {countsText allRows}"
    for x in findings do IO.println s!"FINDING: {x}"
    IO.println s!"{findings.size} finding(s)"
    return (if findings.isEmpty then 0 else 1)

  -- 2. statuses and the fields each needs
  for r in allRows do
    let loc := s!"{r.file}/{r.name}"
    if !["ported", "subsumed", "mathlib", "dropped", "todo"].contains r.status then
      findings := findings.push s!"{loc}: unknown status `{r.status}`"
    if checkedInLean.contains r.status && r.ref == "" then
      findings := findings.push s!"{loc}: {r.status} without lean_ref"
    if r.status == "dropped" && r.note == "" then
      findings := findings.push s!"{loc}: dropped without a reason"
    if r.status == "subsumed" && r.note == "" then
      findings := findings.push s!"{loc}: subsumed without a note"

  -- 5a. the sources
  let srcRoot := here / "BladeProofs"
  let files ← leanFiles srcRoot
  for p in files do
    let text := stripLeanComments (← IO.FS.readFile p)
    for word in ["sorry", "admit"] do
      if hasWord text word then findings := findings.push s!"{p.fileName.getD ""}: uses `{word}`"
    if declaresAxiom text then findings := findings.push s!"{p.fileName.getD ""}: declares an axiom"

  -- the built library
  initSearchPath (← getBuildDir)
  enableInitializersExecution
  let mods := files.map fun p => Name.str .anonymous "BladeProofs" ++ moduleOf srcRoot p
  -- Load private declarations for every Blade module. Mathlib contributes
  -- its public interface and exported axiom dependencies, as in a normal
  -- module import. Loading its private implementation as well is expensive.
  let imports : Array Import := mods.map fun m => { module := m, importAll := true }
  let env? ← try
      let env ← importModules (loadExts := true) (level := .exported) imports {} 0
      pure (some (env.setExporting false))
    catch e =>
      IO.eprintln s!"{e}"
      pure none
  let some env := env? | do
    IO.println "FINDING: the library is not built (run `lake build` first)"
    IO.println s!"{findings.size + 1} finding(s)"
    return 1

  -- 3, 4. every lean_ref, and the axioms of what is proved here
  let mut kernel := 0
  let mut native := 0
  for r in allRows do
    if checkedInLean.contains r.status && r.ref != "" then
      let loc := s!"{r.file}/{r.name}"
      let n := r.ref.toName
      if !env.contains n then
        findings := findings.push s!"{loc}: `{r.ref}` does not exist"
      else if r.status != "mathlib" then
        let axs ← axiomsOf env n
        let compiled := axs.filter isNativeAxiom
        let extra := axs.filter fun a => !stdAxioms.contains a && !isNativeAxiom a
        let saysNative := r.note.startsWith "native:"
        if !extra.isEmpty then
          findings := findings.push s!"{loc}: `{r.ref}` depends on {extra}"
        if !compiled.isEmpty && !saysNative then
          findings := findings.push
            s!"{loc}: `{r.ref}` uses native_decide; the note must start with `native:`"
        if compiled.isEmpty && saysNative then
          findings := findings.push s!"{loc}: note says native, the proof is not"
        if compiled.isEmpty then kernel := kernel + 1 else native := native + 1

  -- The compiler's replay theorem originates in Lean. It has no Rocq
  -- migration row and must not rely on native evaluation or extra axioms.
  for replay in [`Blade.TransposeReplay.accepted_normalization,
                 `Blade.TransposeReplay.accepted_copy,
                 `Blade.StorageReplay.accepted_stability,
                 `Blade.StorageReplay.accepted_alias,
                 `Blade.TransposeReplay.alias_after_copy,
                 `Blade.TransposeReplay.accepted_splice,
                 `Blade.PayloadReplay.accepted_payload,
                 `Blade.PayloadReplay.accepted_payload_splice,
                 `Blade.PayloadReplay.alias_after_payload,
                 `Blade.IndexDomain.accepted_walk,
                 `Blade.ComputationReplay.strict_fold,
                 `Blade.ComputationReplay.wrap_add,
                 `Blade.ComputationReplay.licensed_fold,
                 `Blade.ComputationReplay.accepted_point,
                 `Blade.IdentityReplay.accepted_key,
                 `Blade.IdentityReplay.accepted_identity,
                 `Blade.IdentityReplay.accepted_read,
                 `Blade.IdentityReplay.accepted_materialization,
                 `Blade.IdentityReplay.alias_after_materialization,
                 `Blade.BackendReplay.simulation,
                 `Blade.BackendReplay.checked_body,
                 `Blade.KernelReplay.sweep_spec,
                 `Blade.KernelReplay.nest_spec,
                 `Blade.KernelReplay.transpose_write,
                 `Blade.KernelReplay.frame,
                 `Blade.KernelReplay.expression,
                 `Blade.KernelReplay.simulation,
                 `Blade.KernelReplay.checked_body] do
    if !env.contains replay then
      findings := findings.push s!"missing compiler theorem {replay}"
    else
      let extra := (← axiomsOf env replay).filter fun a => !stdAxioms.contains a
      if !extra.isEmpty then
        findings := findings.push s!"{replay} depends on {extra}"

  -- 5b. no declaration of the library rests on `sorryAx`
  for n in env.constants.fold (fun (acc : Array Name) n _ => acc.push n) #[] do
    match env.getModuleIdxFor? n with
    | some idx =>
      let m := env.header.moduleNames[idx.toNat]!
      if m.getRoot == `BladeProofs && !n.isInternal then
        let axs ← axiomsOf env n
        if axs.contains ``sorryAx then findings := findings.push s!"`{n}` depends on sorryAx"
    | none => pure ()

  -- 6. the compiler's links
  let linksPath := here / "compiler-links.tsv"
  let mut links := 0
  let mut leanLinks := 0
  if (← linksPath.pathExists) then
    let text ← IO.FS.readFile linksPath
    for l in ((text.splitOn "\n").drop 1).filter (fun l => l.trimAscii.toString ≠ "") do
      let c := l.splitOn "\t"
      let id := cell c 0
      let rocqFile := cell c 3
      let rocqName := cell c 4
      let leanName := cell c 5
      links := links + 1
      match ledgers.get? (ledgerStem rocqFile) with
      | none => findings := findings.push s!"link {id}: no ledger for `{rocqFile}`"
      | some rows =>
        match rows.find? (·.name == rocqName) with
        | none => findings := findings.push s!"link {id}: `{rocqFile}` has no result `{rocqName}`"
        | some r =>
          let inLean := checkedInLean.contains r.status
          if leanName == "" then
            if inLean then
              findings := findings.push
                s!"link {id}: `{rocqName}` is {r.status} in the ledger; name `{r.ref}` in src/ProofLinks.fs"
          else
            leanLinks := leanLinks + 1
            if !inLean then
              findings := findings.push
                s!"link {id}: names `{leanName}`, but `{rocqName}` is {r.status} in the ledger"
            else if r.ref != leanName then
              findings := findings.push s!"link {id}: names `{leanName}`, the ledger says `{r.ref}`"
            if !env.contains leanName.toName then
              findings := findings.push s!"link {id}: `{leanName}` does not exist"
  else
    findings := findings.push "compiler-links.tsv is missing (write it with `blade test proof-links --write`)"

  IO.println s!"ledger: {countsText allRows}"
  IO.println s!"proved in Lean: {kernel} on the standard axioms, {native} by native_decide"
  IO.println s!"compiler links: {links}, of which {leanLinks} name a Lean theorem"
  for x in findings do IO.println s!"FINDING: {x}"
  IO.println s!"{findings.size} finding(s)"
  return (if findings.isEmpty then 0 else 1)

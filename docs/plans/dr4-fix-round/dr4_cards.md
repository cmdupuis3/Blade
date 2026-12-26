# Blade Deep Review 4: extracted cards

Artifact slug `d27839d2-f6ab-406d-b656-544035db258e`, version `1798227001-220e`, 703 lines as counted by `read_artifact`. All lines read. Read-only; nothing changed.

## 1. The eleven cards, as shown after all layers

### G1080
- id: G1080
- kind: C (Valid programs that do not compile)
- status: open (tag "open")
- evidence: run
- title: A ragged array passed to a `T^2` parameter does not compile
- description: `let rg = [[1, 2], [3]]`, `function f(r: T^2) = r + 1`, `f(rg)`: BL9002 in C++, and an index error in the interpreter.
- where it stands: Open, on master too. Either the instance is typed over the ragged axis, or the call is refused.

### G1100
- id: G1100
- kind: C
- status: open
- evidence: run
- title: `join` or `stack` of a range is refused by the C++ lane
- description: `join(0..3, 0..2, 0)`: BL7001.
- where it stands: Open, older than the round. Refuse a virtual operand with subset's message, or force the range as a map is forced.

### G1115
- id: G1115
- kind: C
- status: open
- evidence: run
- title: A fold of the real part of untyped complex rows is refused
- description: `reduce(real(r), (+))`: BL3025, with and without units. `real(reduce(r, (+)))` works.
- where it stands: Open, on master too.

### G1119
- id: G1119
- kind: C
- status: open
- evidence: run
- title: A map's kernel that multiplies by a captured generic array ends in a compiler-bug message
- description: BL9002.
- where it stands: Open, on master too. Found reworking G1092.

### G1121
- id: G1121
- kind: C
- status: open
- evidence: run
- title: An unannotated kernel that hands its row to a function of two `T^1` parameters is refused when the rows differ in length
- description: `lambda(b) -> pick(x, b)` with `pick(a: T^1, b: T^1) -> T^1 = b`: BL3016. With `b: T^1` written it runs.
- where it stands: Open, on master too. Lifting the refusal cut the result to the first row's length, so it stays refused.

### G1107
- id: G1107
- kind: M (Leaks)
- status: open
- evidence: run
- title: A choice between a call's array and a named one leaks
- description: One or two blocks at each evaluation, in `w = if ..` and in a `match`.
- where it stands: Open, on master too. The arms the compiler turns into calls are freed in an `if` bound to a name or folded in place.

### G829
- id: G829
- kind: W (Wrong values)
- status: part (tag "part solved")
- evidence: run
- title: A `mut` parameter handed back in one arm beside an array literal is a copy when the select is a tuple member
- description: `function f(k: Int64, x: mut A) -> (A, Int64) = ((if k == 0 then x else [7, 8]), k)`, then `let t = f(0, a)` and `a(0) = 50`: `t[0](0)` is 1 where 50 is right. The same select returned without the tuple shares since G871.
- where it stands: On master since 25 Dec (`2cc77d2`). Members of a returned tuple or struct share with the caller's array, and so does the tuple or struct that one arm of a returned `if` or `match` makes. Left: a member select followed by a member that itself writes the parameter is still a copy (decision G829). The array a literal or copying arm makes in these forms is not freed, one a call. The rule is settled (your ruling of 16 Dec, formalism 2.7; decision G829 is marked decided), so the copy that is left is a defect to fix and waits for no decision.

#### Decision G829
- status: dec (tag "decided")
- question: Should a returned `mut` parameter chosen by an `if` still share when a later member of the same tuple writes it?
- state text: Today it is a copy, while the plain `(x, { x(1) = 5; .. })` shares. Options: share in both, which is the rule of formalism 2.7 and is recommended; or keep the copy and say so in 2.7. Already answered, found by the survey of 25 Dec: your ruling of 16 Dec says a `mut` parameter handed back shares, and formalism 2.7 states it. So the copy is a defect to fix, on card G829, and not a choice.

### G964
- id: G964
- kind: M
- status: part
- evidence: run
- title: A function that may hand back its `mut` parameter or an array of its own leaks its own
- description: `if k > 199 then x else [7.0, 8.0, 9.0]` called 400 times loses 400 arrays.
- where it stands: On master since 25 Dec (`2cc77d2`). In C++ an array that another name may still hold is kept and freed when the body ends; the LLVM lane compares pointers. Left: the other name returned as a tuple member, two members that may be one array, an assignment through a third name. The team's suite found a use after free in this change (`memfree/295`, 4.5 for 9.0), and it is fixed.

### G981
- id: G981
- kind: M
- status: part
- evidence: run
- title: An array rebound to a fresh one still leaks when only the run knows its length
- description: `function f(..) -> A = { let mut w = [..]; w = fresh(w); w }` leaked one array a call. With literal lengths it is solved, for packed arrays too. With run-time lengths it still leaks, and in the LLVM lane so does a name rebound to a copy of the caller's array.
- where it stands: On master since 25 Dec (`2cc77d2`). Run-time lengths and the LLVM copy of the caller's array are done. Still lost at each call: one block for a returned struct whose field was assigned (C++), one for one array of a returned tuple from a call or `eigh` (LLVM), two for a returned row of an array rebound after the row was taken (LLVM).

Note: the title and description predate the last round; "where it stands" is the current state.

### G1050
- id: G1050
- kind: M
- status: part
- evidence: run
- title: The length table of an array of run-time length still leaks in some places
- description: The table of `{ let a = d; a }` over a run-time length was lost at each call, and is freed now. Moves between arrays of run-time length, arrays assigned in a branch, a member of a returned tuple and row views of a returned array still lose one or two blocks a call.
- where it stands: On master since 25 Dec (`2cc77d2`). Length tables are freed for moves, branches, steps, returned members and row views. Left: a target that is itself a local of an expression block keeps its table.

Note: as with G981, the description predates the last round.

### G949
- id: G949
- kind: W
- status: part
- evidence: run
- title: Units of two unannotated parameters that share one type go wrong
- description: `function add(x, y) = x + y` called as `add(2.0, q)` with `q` in metres gives a bare 5.0, which takes any unit. `add(q, 2.0)` gives metres. In the other direction, a map of `lambda(x, y) -> td(x, y)` with `td(x, y) = x * y` over metres and seconds is refused (BL3006), where the direct call runs.
- where it stands: On master since 25 Dec (`2cc77d2`). Both programs of the card are fixed. Left: inside a function, `method_for(zip(a, b)) <@> lambda(x, y) -> td(x, y)` with a captured `a` and an open `b` ties `b` to `a`'s unit, so a call with another unit is refused where `x * y` runs. It needs a type variable that can hold a number whose unit is still open.

## 2. How the page is layered

Base data (declared first in the single `<script>`):
- `ST` (status spellings), `EV` (evidence: run, read), `D` (decisions), `AREAS`, `WHY`, `W` (cards).

Layers, in the order applied:
1. `R` (object, id -> `[status, where]`), applied by `W.forEach`; then `W.push(...)` of that round's new cards.
2. `B2` + `R2` (object, id -> where text; status becomes `prog`); then `W.push(...)` (G1040, G1021); then another `W.push(...)` (four "no row" cards).
3. `R3` (object, id -> `[status, where or null]`), `N3` (array of new cards); helpers `rep3`, `FE3`, `landed3`; then `W.forEach` (prog -> ok unless in R3), `D.forEach` (landed3 on text), `D.push` (G1053), and push of `N3` entries whose id is not yet in W.
4. `AREAS.L`, `AREAS.K`; `N4` (cards from deep review 2), pushed if new; then an inline decision array `.forEach` pushed if new (D2.3 ...).
5. `B5` + `R5` (object, id -> `[status, where]`), applied by `W.forEach` (also renumbers three "no row" cards to G1068, G1069, G1118); `N5` (new cards), pushed if new; an inline decision array `.forEach(d=>D.push(d))`.
6. `R5ids`, `D5ids`, `land5`; `W.forEach` turns every `prog` into `ok` and rewrites branch wording; `D.forEach` likewise.
7. `dS` (decisions, id -> `[new status or null, text to APPEND, new question or null]`), applied by `D.forEach`.
8. `M6` + `cS` (cards, id -> `[new status or null, where (replaces), new title or null, new description or null]`), applied by `W.forEach`, which also appends a sentence to G829's `w[6]`.

Then come `order`, `count`, the tally, the decisions render and `render()`.

Card row shape: `[id, kind, status, evidence, title, description, where, optional code sample]`.
Decision row shape: `[id, status, question, state text]`.

A real override entry, verbatim (from `R5`):

```
G1050:["part",B5+"Length tables are freed for moves, branches, steps, returned members and row views. Left: a target that is itself a local of an expression block keeps its table."],
```

A `cS` entry (the newest card map's shape), verbatim:

```
"L4":[null,"Open. "+M6+"both are BL6002 in a function body. It waits for decision D2.5.",null,null],
```

Status codes (`const ST={open:["open","open"],part:["part solved","part"],prog:["built, not landed","prog"],ok:["solved","ok"],dec:["decided","dec"]};`):
- cards: `open`, `part`, `prog`, `ok`. There is no `mv`.
- decisions: `open`, `dec`, or `prog` (rendered "decided · built, not landed"). A decision is marked decided by setting its status `d[1]` to `"dec"`, for example through a `dS`-shaped entry: `"G829":["dec","<text to append>",null],`. The "decisions open" tally counts `d[1]==="open"`.
- Kinds: `W`, `U`, `C`, `M`, `S`, `T`, `L`, `K`.

A new layer placed after step 8 is not passed through `landed3` or `land5`, so write its text exactly as it should show. A `prog` status set there stays `prog`.

Header line (hard-coded text, `<div class="eyebrow">`):

```
<div class="eyebrow">Opened 24 Dec 2026 · refreshed 25 Dec · master @ 2cc77d2 · the four-team round of 25 Dec is on master · holds deep review 2's open items</div>
```

The long `<p>` under the `<h1>` is also hard-coded prose. The tallies (`<div class="tally" id="tally">`) are computed by the script; do not edit them by hand.

Line ending: NOT DETERMINED. `read_artifact` output does not show whether lines end in CRLF or LF. Use single-line anchors for `edit_version` so that it does not matter.

Version id: `1798227001-220e`. The read results report it as `1798227001-220e#part`; the tool's note says to use it "#part included" as `base_version` for `edit_version`. Other sessions edit this page, so re-read the version before editing.

Anchor for a new layer: insert it immediately BEFORE this line, which occurs once and directly follows the last layer:

```
const order={open:0,prog:1,part:2,ok:3,dec:4};
```

That is, `old_text` = that line, `new_text` = new layer + newline + that line. The end of the last layer itself is the unique string `so the copy that is left is a defect to fix and waits for no decision.";` followed by a line `});`.

## 3. All open decisions (39)

- G641: How should an array captured by a returned closure be freed?
- G848: What may a program do with a NaN: compute it, store it, or neither?
- G825: Should `Nat^1` be accepted as an array type?
- G824: Should unsigned NetCDF and Zarr columns be read as `Nat`?
- G1003: Should a key of untagged integers into a compound or sparse array draw the warning that a struct-domain key draws?
- G769: Should a block lambda with a `where` clause called at two magnitudes of one unit convert, or be refused?
- G780: Should the g++ 15 and 16 forward-propagation bug be reported upstream?
- G1008: Should a compound array over an `EnumIdx` axis be an array over a new enum, the subset of values its mask keeps?
- G1053: May a parameter of open length take a filtered array?
- D2.3: Do the day-one numeric names (`min`, `max`, `sum`, ...) and the two reverse-mode AD forms come back?
- D2.5: A function cannot return a filtered array: build it, or record the gap?
- D2.7: Is the ruling on float literals out of range right?
- G570: In what order should `m.eig` return two different eigenvalues of the same modulus?
- G635: May a written tuple parameter of a kernel fix the cell type of a generic operand?
- RV8: Should the small-block cache be on by default?
- DF4: Should a constraint that only narrows a field's declared bounds be refused as well?
- T10: The five oracle projects that no CI job builds, and the pinned diff-oracle: build them weekly, or retire the verb?
- G336: What does `c @>> L` mean when `c` is a guard or a choice and not an application of `L`'s loop?
- G601: In what order does a `<&!>` join over run-time ranges evaluate its seeds and read its bounds?
- G619: Must an extent written over `let static` names fit the width its expression has?
- L11: Should a partial fold over compact storage run over the canonical cells or the logical ones?
- D14: First review: halo neighbours on irregular domains.
- D15: First review: an explicit cast of a constant that cannot fit.
- D16: First review: subnormal float literals.
- G685 design: Should stack storage be decided in the IR, and not from the generated text?
- G1066: Does the guard for g++ 15.0 to 15.2 stay?
- G1021: Does the orbit-class fold over a waiting packed map stay?
- G849: Should a generic function or lambda convert when it is called or passed by name at another scale?
- G827: How should the `where` clause of a `static struct` read unsigned fields when a value is built at run time?
- G864: Should a static call inside `Idx<..>` parse, as in `Idx<rank(xs)>`?
- G865: Should static tuples and arrays print like static scalars?
- G1079: Should `let rec` accept a length known only at run time?
- L2: Slicing: what should `v(1..3)` mean, may bounds be run-time values, and do the words stay unreserved?
- L6: Should a function be able to take index types?
- G1087: Should `T(0)` work at integer instances?
- G1091: Beside which named axes may an unnamed index go?
- G1084: A `zip` used as a value: storage in the C++ lane, or a refusal by the checker?
- G1095: Should a compound or sparse array over a packed symmetric trailing axis be built?
- G923: Should a provider's dimension names be usable as types without a declaration?

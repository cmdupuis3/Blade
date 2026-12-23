# 2. A second name of a ragged array shares its cells, and the lanes disagree

**Status:** BUILT 2026-12-19 ("A second name of a ragged or dependent-index array is a copy in
every lane"). The interpreter and the C++ lane now copy a ragged, dependent-index or ragged-row
second name as the LLVM lane did (rows into a fresh pool, length tables shared); the write and
storage analyses (`swIsProvedCopy`, `programWriteContext`, `isCopiedArrayLet`, the scheduling write
facts) read such a name as its own storage through one predicate, `IR.isPlainOrRaggedCopyIndexList`;
the read-only alias plan still removes a copy neither name writes (it declines ragged shapes, so they
always copy). Both print lanes now print the second name. Witness `mutability/070`. Grouped cell
writes stay BL7004 in C++.

**Ruling (owner, 2026-12-19):** "copy is the right judgement". Option 1 below is the plan.

## The finding

Since the ruling of 2026-12-16 a second name of an array is a copy: `let w = a`, `w = a`,
`a |> compute`, and what a function returns. Dense and compound arrays follow it. Ragged arrays do
not, and not in the same way in every lane:

```blade sketch
let mut r = [[1.0, 2.0, 3.0], [4.0]]
let mut s = r
s(0, 1) = 77.0
let r01 = r(0, 1)
```

| Lane | `r01` | Prints `s`? |
|---|---|---|
| Interpreter | 77.0 (shared) | |
| C++ (`blade run`) | 77.0 (shared) | no |
| LLVM (`BLADE_LLVM=1`) | 2.0 (copied) | yes |

Run on the build of 2026-12-19. The same program gives two answers, which is a defect under the
"lanes are differential twins" rule whatever the intended meaning is.

Formalism 2.7 still says "Compound, sparse, ragged and dependent-index stores keep the alias". For
compound arrays that sentence is stale: a second name of a filtered array has been a copy since G505
and G507 (master e9442688), and the probe confirms it (`d(1) = 99.0` leaves `c(1)` at 2.0).

## What the research found

Read from the source by Codex, not run, except where a probe is named.

| Storage | C++ | Interpreter | LLVM |
|---|---|---|---|
| Dense | copy | copy | copy |
| Compound | copy | copy | copy; cell writes decline |
| Sparse | copy | copy | declines the initializer |
| Ragged, dependent-index | shared (probe) | shared (probe) | copy (probe) |
| Grouped | copies the pool, rebuilds rows | shared through the ragged store | copies the pool |

- **Sites.** C++: `CodeGenBinding.genVarAliasBindingCore`, `CodeGenExpr.materializeArrayCopyForm`.
  Interpreter: `Core.evalBinding`, `isDenseCopyableArray`, `Value.copyStore`. LLVM: `EmitLlvm.bindNamed`,
  `copyArr`.
- **Analyses that assume today's answer.** `Lowering.swIsProvedCopy` and `programWriteContext`,
  `CodeGenExprSupport.isCopiedArrayLet`, `OptimizeAnalysis.scheduleFactsWith`. They must change with the
  emitters.
- **Tests.** `sql-masks/903`, `904`, `906`, `907` pin compound copies. No corpus test pins whether a
  whole second name of a ragged, dependent-index, grouped or sparse array shares.
- A cell write into a grouped array is refused by the C++ lane (BL7004, probe), so the grouped row of
  the table cannot be observed that way today.

## Options

1. **Every second name owns its cells.** Ragged and dependent-index bindings copy in C++ and the
   interpreter, as LLVM already does. Immutable tables (row lengths, key tables) may still be shared,
   and the read-only alias plan may still share storage nothing writes.
2. **Keep the exception and state it.** LLVM changes to share; the formalism lists which storage
   classes alias. Less allocation, and a rule users must memorise.
3. **Refuse the write.** A cell write through a second name of a ragged array is a coded refusal until
   the meaning is settled.

## Recommendation

Option 1. Codex and I agree. It is the ruling of 2026-12-16 read uniformly, and it removes the
lane disagreement in the direction one lane already takes. The view cases the ruling kept by design
(a directly bound `G(0)`, a returned `mut` parameter) are not touched.

**Question for the owner:** does `let b = a` copy the cells of every stored array, ragged and
dependent-index ones included, with only the two documented views left sharing?

## Phases

1. **Witnesses.** For each of the six storage classes: a second name, a write through each name, both
   values pinned, at module level, in a block, in a function body and in a kernel body. Keep a control
   for each view case.
2. **Emitters and analyses together.** The copy paths gain ragged and dependent-index stores (row
   pointers rebuilt, lengths and offsets kept); the three analyses above learn the same answer. A copy
   whose rows still point into the source is a dangling pointer or a double free, so the memcheck build
   runs on the witnesses.
3. **Text.** Formalism 2.7's last paragraph becomes one sentence with no storage-class list.
4. **Validate.** Zero-warning build; the affected corpus blocks; `test interp`, `test llvm`,
   `test opt-diff`; `blade test alloc` and the memcheck witnesses.

## Risks

- A program that relied on the sharing changes value. None is pinned in the corpus; outside it, unknown.
- Copies cost memory. The read-only alias plan already removes a copy nothing can observe, and its
  proof needs to cover ragged stores before the cost is known.
- Not verified: the sparse, dependent-index and grouped rows of the table (source reading only), and
  the cost of the copies.

# Blade Documentation Set

Hub for most documentation, including guides, formalisms, and proof explanations.

## The documents

| Document | Description | Canonical For |
|----------|-----|---------------|
| [formalism.md](formalism.md) | The language semantics: types, index types, loop objects, combinators, symmetry system, operational semantics, concrete syntax | What Blade programs *mean* |
| [proofs.md](proofs.md) | Theorem-by-theorem correspondence to the Coq proof stack (the theorem count, and the script that checks it, are stated at the top of proofs.md) | What is *proved*, and exactly how much |
| [features.md](features.md) | Catalog of every language feature with one-paragraph semantics and pointers | What Blade *has* |
| [quickstart-1.md](quickstart-1.md) | Quickstart part 1: basics through arity polymorphism and units | Tutorial |
| [quickstart-2.md](quickstart-2.md) | Quickstart part 2: advanced features | Tutorial |
| [examples.md](examples.md) | Worked end-to-end examples (each block compiled and run by `blade test docs`) | Cookbook |
| [features/sql.md](features/sql.md) | SQL-like / relational operations | Relational feature module |
| [features/equivariant-nn.md](features/equivariant-nn.md) | Equivariant ML: irreps, CG tensor products, spherical harmonics, message passing | ML feature module |
| [features/trees.md](features/trees.md), [features/graphs-trees.md](features/graphs-trees.md) | Trees as an index type: what is built, and the design for graphs | Tree feature module |
| [features/ppl.md](features/ppl.md) | Probabilistic programming: moment formers, Dist algebra, mstate streaming, inference | PPL feature module |
| [Pattern matching](features/match.md), [What a call checks](features/call-checking.md), [Recursive arrays: stopping early, storing less](features/recursive-array-storage.md), [Derivatives](features/automatic-differentiation.md), [Constrained domains](features/domains.md), [Fewer intermediate arrays](features/intermediate-arrays.md), [Folds without storage](features/streaming-reductions.md), [Symmetric arrays](features/symmetric-arrays.md), [Linear algebra](features/linear-algebra.md), [Taking arrays apart: `subset` and `split`](features/subset-split.md), [Random numbers](features/random-numbers.md), [Math functions](features/math-functions.md), [Inputs and run records](features/input-records.md), [Fast folds and reproducible results](features/fast-folds.md), [Chunked data](features/chunked-data.md), [Icechunk stores](features/icechunk.md), [Long computations in notebooks](features/notebooks.md), [Toolchain setup](features/toolchain.md), [The LLVM back end](features/llvm-backend.md) | One short page per finished feature: how to use it, what it refuses, what is not built | Those features |
| [blade_literature_survey.md](blade_literature_survey.md) | Broad list of related literature and packages | Related work |
| [testing.md](testing.md) | Which test to run, what each can see, how to write one | Testing |
| [reference/compiler-guide.md](reference/compiler-guide.md), [reference/knobs.md](reference/knobs.md) | Rules for changing the compiler; every environment setting | Working on the compiler |
| [plans/README.md](plans/README.md) | Living design docs with per-doc status (active specs, executed plans, investigation verdicts) | Design history and intent |
# Recurrences in the written order and on fronts

The measurement P0 of `docs/plans/plan-scheduled-recurrences.md`: does the order of a
recurrence's cells matter enough to be worth deriving? Results and their reading are in
section 8.1 of that plan.

Three recurrences, each written four ways:

| | C, written order | Blade, written order | Blade, fronts by hand | C, fronts with exact bounds |
|---|---|---|---|---|
| Edit distance: reads `(i, j-1)`, `(i-1, j)`, `(i-1, j-1)`; fronts `i + j` | `edit.c` | `edit_cells.blade` | `edit_fronts.blade` | `edit_fronts.c` |
| Gauss-Seidel sweeps: fronts `2 s + i + j` | `gs.c` | `gs_cells.blade` | `gs_fronts.blade` | `gs_fronts.c` |
| Binomial tree: rows are already fronts; the domain is a triangle | `tree.c` | `tree_cells.blade` (cell by cell) | `tree_rows.blade` (rows over the rectangle) | `tree.c -DTRI` (rows over the triangle) |

The last column is a hand-written stand-in for the loop nest a derived order would emit: only
the cells of the domain, a ring of fronts, the edge cells peeled. It is not compiler output.

```
python bench.py                  # builds every size, checks the results agree, times them
python bench.py --only gs -r 9
```

Every program is first run once under a hard memory limit (`--cap-mb`, default 3000). Times are
the wall time of the whole process on one thread, rounds interleaved, median of `-r` runs.
The `.blade` files hold small default sizes; `bench.py` substitutes the measured ones.

`edit_product.blade`, `tree_product.blade` and `gs_product.blade` are the same recurrences over one
product or triangular key, where the compiler derives the fronts (`blade plan`, rules `rec-front` and
`rec-front-interior`); section 8.3 of the plan has their times. `gs_product` reads one cell of the last
sweep, so it is timed by itself. `check_front_interior.py` checks the interval rule against a
brute-force walk, without the compiler.

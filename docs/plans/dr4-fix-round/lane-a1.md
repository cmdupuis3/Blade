# Lane a1 (team A, types): G1121

Read `/home/user/dr4/briefs/COMMON.md` first, then the ledger row G1121 and the card in `/home/user/dr4/briefs/dr4_cards.md`.

## G1121 (the hardest of the six type items; it is your only one)
An unannotated kernel parameter handed to a generic function of two `T^1` parameters, beside a stored
array of another length, is refused (BL3016), where the annotated twin `lambda(b: T^1)` runs:

    function both(a: T^1, b: T^1) = reduce(a, (+)) + reduce(b, (+))
    // x of 2 cells, m with rows of 3
    method_for(m) <@> lambda(b) -> both(x, b)

Known from the row: `instantiatedReturn` (`linkOpen`, TypeCheckSupport.fs) binds the open parameter to the
type the other argument gave the letter, its length included. The last attempt dropped the length there
and that was NOT enough: a result that hands the row back, `pick(a: T^1, b: T^1) -> T^1 = b` called as
`pick(x, b)`, was then typed at x's length and CUT SHORT (a silent wrong value). So the result's type must
follow which parameter the body returns, per instance, as the annotated twin's does.

Wanted: the unannotated kernel behaves exactly as `lambda(b: T^1)` in every form: values, lengths of the
results, all three lanes. Judge the fix on a matrix against the annotated twin: `both` (scalars out),
`pick(x, b)` and `pick(b, x)` (a row handed back: check the LENGTH of each result row), a body that
returns `a + 1`, a map of the row, the kernel in `method_for(m)`, in `method_for(zip(..))`, at top level
and inside a function, rows longer and shorter than x, run-time lengths, units on one side. If one form
cannot be made right, it stays REFUSED with its code, and the row says which; a cut result is never
acceptable.

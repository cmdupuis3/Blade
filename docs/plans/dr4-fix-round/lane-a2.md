# Lane a2 (team A, types): G1119, G1080

Read `/home/user/dr4/briefs/COMMON.md` first, then the ledger rows and the cards in `/home/user/dr4/briefs/dr4_cards.md`.

## G1119
A map's kernel that multiplies by a captured generic value, at a call where that value is an array, ends
in BL9002 (g++: cannot convert `Array<double, 1>` to `double` in return):

    function k(x: T^1, y: U) = method_for(x) <@> lambda(a) -> a * y |> compute
    k(xs, xs)          // the same with `y: T`; a scalar y runs

From the row: the map's cells are typed as `a`'s element, one cell, and nothing judges `y`'s rank per
instance. Wanted: the right value (a matrix: each cell of x times the array y, as the same kernel written
at top level over a stored array gives; check what the non-generic spelling does and match it), or, where
the rule is not settled, a coded refusal at the argument. Never BL9002. Cover `+ - * /`, `y` on either
side, `y: U` and `y: T`, y of rank 1 and 2, the map bound, returned and folded, all three lanes.

## G1080
A ragged array passed to a generic `T^2` parameter:

    let rg = [[1, 2], [3]]
    function f(r: T^2) = r + 1
    f(rg)

BL9002 in C++ (`Ragged<int>` for `Array<int, 2>`), "Index was outside the bounds of the array" in the
interpreter. The instance's parameter keeps no ragged axis. Either type the instance over the ragged
axis (then `r + 1`, row maps, folds per row and `extents` must be right in all three lanes), or refuse
the call in the checker with a code and a message that names the fix. Look first at how a ragged array
passed to a `T^1` parameter of rows, and to an annotated `Array<.. like RaggedIdx ..>` parameter, is
typed today, and pick the reading the existing ragged tests support. If typing it is more than this
round holds, the refusal is the floor and the row says so.

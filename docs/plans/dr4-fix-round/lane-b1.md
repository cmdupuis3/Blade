# Lane b1 (team B, storage): G1107

Read `/home/user/dr4/briefs/COMMON.md` first, then the ledger rows G1107, G1058, G715 and the card in `/home/user/dr4/briefs/dr4_cards.md`.

## G1107
A choice between a CALL's array and a named one, bound to a name or folded in place in a body, leaks one
or two blocks at each evaluation: a value that owns its storage on one arm only is never freed.

    let w = if k > 2 then sc(a, 2.0) else a                    // in a body called 1,000 times
    reduce(if i % 2 == 0 then sc(x, 2.0) else x, (+))
    a `match` with calls in its cases

From the row: `CodeGenExprSupport.freshCallChoice`, `choiceWith` (a returned `if` only; no `match`, gap
G715). An `if` with an arm the compiler made a call copies its named arms (G1058, `ownArms` in
Lowering.fs), so both arms own; the same could serve a written call. Mind the cost: copying a named arm
is a copy the program did not ask for; where a cheaper correct form exists (a flag or a pointer compare
that says whether the value owns its storage, as `LentOrNew` / `stands_in` do for G964), prefer it, and
say in the row which you chose and why.

Class to close: `if`, `match`, a block value; bound by `let`, assigned, returned, folded in place, passed
as an argument, a tuple member; arms that are calls, literals, maps computed in place, named arrays,
parameters (plain and `mut`); static and run-time lengths; C++ and LLVM lanes. Values must not change:
sharing rules of formalism 2.7 stay exactly as they are (a `mut` parameter handed back shares). Measure
with `--memcheck` by scaling the call count, in both compiled lanes.

You own the choice forms. Lane b2 owns members of returned tuples and structs (G829, G964) and lane b3
owns rebound and returned names, struct fields and length tables (G981, G1050): where your fix needs a
change in their mechanism, keep it minimal and tell them through a FINDINGS entry.

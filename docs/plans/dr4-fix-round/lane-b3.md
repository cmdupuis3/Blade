# Lane b3 (team B, storage): G981 (what is left), G1050 (what is left)

Read `/home/user/dr4/briefs/COMMON.md` first, then the ledger rows G981, G1050, G1067 and the cards in `/home/user/dr4/briefs/dr4_cards.md`.

## G981, what is left (each loses blocks at every call)
- C++: a returned struct whose field was assigned, `h.a = w; h`: one block a call.
- LLVM: one array of a tuple that a call or an `eigh` made, returned (`p[1]`): one block.
- LLVM: a row of an array that was rebound after the row was taken, returned under its name: two.
Mechanisms on master: `madeByCall`, `installReboundReturns`, `noteReturnedPacked`, `computeFreshReturnFacts`,
and in the LLVM lane `movedPool`, `FreshReturns`.

## G1050, what is left
A target that is itself a `let` of an expression block keeps its length table (run-time lengths):
the table of a local bound inside `{ ... }` used as a value is not freed with the pool. Mechanisms:
`noteReturnedTable`, `Tables.ReturnedTables`, `joinTableProof`, `GivenUp.take`, `Scope.InlineTables`.
Cover: the block as a `let` value, as an arm, as an argument, as a fold operand, inside a kernel and a
function body, a move into that local, both compiled lanes.

For both: measure with `--memcheck` by scaling the call count, C++ and LLVM. Every free you add needs a
control test in which the array (or table) must survive: the last round's storage changes had one use
after free that only the suite caught.

Lane b1 owns choices between a call's array and a named one (G1107); lane b2 owns members of returned
tuples and structs where a `mut` parameter may be handed back (G829, G964).

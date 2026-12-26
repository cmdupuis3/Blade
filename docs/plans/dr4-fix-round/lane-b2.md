# Lane b2 (team B, storage): G829 (what is left), G964 (what is left)

Read `/home/user/dr4/briefs/COMMON.md` first, then the ledger rows G829, G871, G964 and the cards in `/home/user/dr4/briefs/dr4_cards.md`.

## G829, what is left (the rule is DECIDED: share; formalism 2.7, the owner's ruling of 16 Dec)
1. A member select followed by a LATER member that itself writes the parameter is still a copy:
       ((if k == 0 then x else snap(x)), { x(1) = 5; .. })
   where the plain `(x, { x(1) = 5; .. })` shares. The operand rule makes the copy (`detachOperands`).
   Wanted: it shares, as formalism 2.7 says a `mut` parameter handed back does, in all three lanes, for
   tuples and struct literals, `if` and `match`, nested members. Keep written order of the members'
   effects. This is a value change in the direction of the rule: pin it, and check that no existing test
   pinned the copy.
2. The array a literal or copying arm makes in these member forms is not freed by the caller, one a call
   (`function f(k, x: mut A) -> (A, Int64) = ((if k == 0 then x else [7, 8]), k)`). Free it.

## G964, what is left (leaks)
- the OTHER name returned as a member of a tuple beside x or a number
  (`let r = pick(k, x); x = halved(x); (r, x)` and `(r, 1)`),
- two members that may be one array, `(pick(k, x), pick(k + 1, x))`, which no caller could tell apart
  today: the caller must free each distinct array once (compare the pointers; a double free is worse
  than the leak, so prove the no-alias and the alias case both under `--memcheck`),
- an assignment whose value may be the array under a third name
  (`let y = pick(k, x); x = pick_same(k, y)`),
- in the LLVM lane a program with an assigned array still goes to C++ or leaks as before: see how far
  the LLVM lane can follow, and say in the row what it still does.

Mechanisms on master to build on, not beside: `LentOrNew`, `mayBeNewCall`, `stands_in`, `lentMembers`,
`returnedOtherName`, `GivenUp` / `keepGivenUpHere`, `renderOwnedMove`, and in the LLVM lane `LentReturns`,
`ComparedReturns`. The last round's change here had a use after free that its suite caught
(memfree/295: 4.5 for 9.0): every free you add needs a control test in which the array must survive.

Lane b1 owns choices between a call's array and a named one outside returned members (G1107); lane b3
owns rebound and returned names, struct fields that were assigned and length tables (G981, G1050).

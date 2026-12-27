# Lane a3 (team A, types and units): G1115, G949 (what is left), G1100

Read `/home/user/dr4/briefs/COMMON.md` first, then the ledger rows and the cards in `/home/user/dr4/briefs/dr4_cards.md`.
G1115 and G949 want the same kind of thing: a type variable that keeps a demand open and hands it back.

## G1115
    method_for(z) <@> lambda(r) -> reduce(real(r), (+)) |> compute     // z a Complex128 matrix
BL3025 "reduce() requires an array as first argument"; `imag` and `arg` the same; with and without units.
`real(reduce(r, (+)))` and `lambda(r: Array<Complex128 like I>)` work. From the row: the three accessors
of an open parameter answer a bare Float64 scalar, so the row is lost (`abs`, `sqrt`, `floor` keep the
parameter's shape); they need the parameter's real counterpart WITH the demand handed back to the
parameter (`Subst.RealPartVar` hands nothing back). Cover `real`, `imag`, `arg` (and `conj`, `abs` as
controls), a row and a cell, Complex64 and Complex128, units, folds and maps of the result, three lanes.

## G949, what is left
Inside a FUNCTION whose array parameter is open,
    method_for(zip(a, b)) <@> lambda(x, y) -> td(x, y)      // td(x, y) = x * y; a captured, in meters
ties `b`'s element type to meters, so a call with seconds is refused (BL3006), where `x * y` in place of
`td(x, y)` runs. From the row: a type variable cannot be bound to a number whose unit stays open (`Unify`
drops an open unit where it binds). Wanted: the call runs with the product unit, and what must agree is
still refused (`add(x, y)`, `[x, y]`, `c = y`: tests units/432, unit-errors/303, 304 must keep passing).
Units are a refusal discipline: a wrong unit accepted is a silent wrong value, so compare accept / refuse
against the base on a matrix (same unit, another unit, bare beside a quantity, scaled units km / m).

## G1100
`join(0..3, 0..2, 0)` / `stack` of a RANGE: the checker accepts, the C++ lane refuses BL7001 "no rule for
IRRange in expression position". `subset` of a range is refused by the checker with the fix named (BL4004,
stack-join/038). Preferred: force the range as `forceDeferredArrayInput` forces a map, so the program
runs with the right values in all three lanes (ranges are first-class rank-1 arrays). If forcing cannot
be made right in every lane this round, refuse a virtual operand in `stackJoinOperandTypes` with
subset's message. Check what the interpreter does today (the row says it was not asked).

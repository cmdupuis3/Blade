# Units as variables in the type

Status: DESIGN 2026-12-29, nothing built. The owner chose the direction on 2026-12-28 ("we can do B, with the
experiment first") and ruled four points on 2026-12-29 (section 1). Section 10 lists what he still has to rule.

**Read** means read in the source at `700544ad`; line numbers are of that commit. **Run** means run on a build of it, or
in the experiment of 2026-12-29 on `1fc540cc` (its numbers cover 418 programs with units, 206 of them accepted).
A **quantity** is any value with a unit. The **judgment** is today's separate walk over the typed program.

## 1. The rule

Every number type has a unit, and inference carries it: known, or a variable. `Float64` alone means the unit 1.
There is no second pass that works units out again.

| Ruling, in the owner's words | What it means here |
|---|---|
| "we can do B, with the experiment first" | Units become variables in the type; the judgment goes |
| To "refuse, with an explicit way to take a unit off": "I agree, let's do it your way." | A place that writes `Float64` refuses a quantity (6.1). The way to take the unit off is in 6.3 |
| On who may adopt a unit: "Literals only" | Section 6.2 |
| On one letter for two parameters: "It's ambiguous in this case, so we can't assume. If we wanted explicit types, it would have to be written like (a: T<u1>^1, b: T<u2>^1)" | A type letter says nothing about the unit. A signature may write unit letters (2.4). The coordinator's reading, put to the owner: each parameter's unit is deduced on its own, so `covariance(a: T^1, b: T^1)` over meters and seconds stays accepted |
| On a literal beside an open scale: "leave it refused for now" | `(x + h) > 3.0` is BL3041; zero is allowed. "For now": a later rule that lets the literal bind must name the scale it picks |
| 27 Dec, G769 and G849: units are deduced like any other part of a type; an open scale converts where the result's unit is written or deducible further up, else it is refused; one rule for a function, a named lambda and a lambda in place | Sections 3 to 5 |

## 2. Representation

### 2.1 A unit

A unit has three parts. `UnitSig` (Types.fs:1199) keeps them and loses `Open`:

| Part | Today | New |
|---|---|---|
| Dimensions | exponents of base units | the same, plus exponents of **dimension variables** |
| Scale | a rational times powers of named constants (Types.fs:1030) | the same, plus exponents of **scale variables** |
| Quantity name | a name or none | a name or none; filled in once, two different names clash |

A **unit variable** is a pair: one dimension variable and one scale variable. One variable for the whole unit is not
enough, because `+` asks for equal dimensions and lets the scales differ. A scale variable alone is not enough either:
at 138 of the 349 places where an open unit is born today, at least one birth has unknown dimensions (run).

### 2.2 Where it stands

In the type, where units stand today: `IRTUnitAnnotated (number type, unit)`. A bare number type is the unit 1, and an
annotation with the unit 1 is written bare, so programs without units keep their types.

- An unannotated parameter has a type variable of its own, which stands for a whole type, units included.
- A letter `T` stands for a type **without** its units. Each place that writes `T` has a variable of its own, tied to
  the letter by the relation "the same but for the units". `Subst` already keeps relations between variables and copies
  them at a call (`GetDerived`, `CopyDerived`). So the units of `pair(a: T, b: T)` may differ at every depth, also
  inside a tuple: over `(2 km, 1)` and `(500 m, 1)` it is accepted today (run), and stays so.
- An operator on a value of unknown type splits it into number and unit. `*` then ties the two **numbers** and
  multiplies the units. Today it makes the operands one type variable (TypeCheckInferUnits.fs:397), which is why today's
  variable cannot carry a unit: that reading refused three right programs (run).

### 2.3 Unification

Units form a free abelian group. Two units are equal if their quotient is 1, and that equation is solved over the
integers by the usual elimination. It has a most general solution or none. Scales solve the same way, but a constant
must be an exact power: a scale of 1000 has no square root (`scaleSqrt`, Types.fs:1125, becomes an exact n-th root).
`sqrt(u)` makes a new variable `r` with `r^2 = u`; if `u` has an odd exponent that no variable can repair, the program
is refused, as today.

`unify` only relates. It never drops a unit and never converts. The arms that drop go (Unify.fs:1968, 1969, 1971, 2269).

### 2.4 Unit letters in a signature

`function f(a: T<u1>^1, b: T<u2>^1)` names the variables that `T^1` leaves unnamed. Nothing else changes.

- **Names:** `u`, or `u` and digits. A declared `Unit` of that name wins; nine tests declare a `Unit u` (read) and keep
  their meaning. Every other undeclared name stays an error, so a misspelt unit is still caught: `Float64<metre>`,
  `T<u1>` and `T<U>` are all BL3015 today (run). A wider rule, such as any single letter, would turn `T<s>`, meant for
  seconds, into a function of every unit.
- **Scope and places:** the signature and the body under it, wherever a unit may stand: `T<u>`, `T<u>^1`, `Float64<u>`,
  an arrow's slots, the return type, annotations in the body. Outside, BL3015. A letter that stands only in the return
  type is refused: no argument decides it.
- **Products and powers:** allowed, `T<u1 * u2>` and `T<u^2>`. The unit grammar parses them already (run: BL3015 names
  `u1`, not a syntax error), and without them no signature could write what `covariance` returns.
- **Meaning:** the body may still fix a named variable or tie two of them, as it may for type letters (formalism 5.1).
  With `a + b`, `u1` and `u2` have one dimension, and a call with two is refused at the call. A unit letter in a return
  type **writes** the scale: `function f(x: T<u>) -> T<u> = x + h` gives kilometers for kilometers. `-> T` writes none.
- **Change:** lowering a signature adds its letters to the unit names in scope. `unitOfTypeVarArgs` (TypeLower.fs:470)
  and `resolveUnitExpr` then answer with variables, and `unitAnnoError` (TypeCheckSupport.fs:16214) learns the rule for
  names.

## 3. Schemes and calls

### 3.1 What a scheme holds

A declaration's scheme holds its type with unit variables and a list of **constraints**, a closed union with three
cases:

| Constraint | Made by | What it asks |
|---|---|---|
| `Meet(result, left, right)` | `+ - %`, `min`, `max`, `hypot`, arms of `if` and `match` | equal dimensions; a scale for the result (section 4) |
| `Into(place, value)` | an annotated `let`; a function of a pure number, whose place is the unit 1 (`sin` of 90 degrees is 1.0 today, run) | equal dimensions; the value converts into the place, or takes its scale if its own is still open |
| `Order(left, right)` | comparisons, `sign`, a sort key | equal dimensions; the right side converts; no scale comes out |

Everything else is an equation, solved at once: products, roots, arguments, array operators, `join`, stores, cells, and
folds. Literals have a rule of their own (6.2). A default fixes the unit of its parameter, as today (run), unless it is
a literal.

### 3.2 What changes in the code

| Function | Change |
|---|---|
| `freeInferVars` (Unify.fs:2283) | also answers the unit variables; its arm at 2294 skips them today |
| `substInferVars` (TypeCheckSupport.fs:3267) | also renames them; line 3284 passes the unit through today |
| `instantiateOpenVarsWithMap` (TypeCheckSupport.fs:3298) | also copies the declaration's constraints, renamed |
| `TypeScheme` (Unify.fs:2276), `generalize` (TypeEnv.fs:2870), `instantiate` (TypeEnv.fs:19) | the same for let-schemes |
| `argPairClash` (TypeCheckSupport.fs:6119) | unifies the types with their units; its strips go |
| `Subst.Snapshot` and `Restore` (Unify.fs) | carry the unit table and the constraints |

Without the copy, all calls of a function would share one unit: that reading refused eight right programs, with the copy
four (run). A nested function generalizes only the variables it made itself; those of the function around it stay
shared. **The unit of a `let mut`, of a mutable array's cells and of a captured mutable is never generalized**, or each
store would have a unit of its own.

### 3.3 One rule for every callable

A lambda written in place is treated as a declaration that is used once: its body is solved first, its parameters are
generalized, and the scheme is then applied to the cells. The rule of section 4 asks whether a scale was open **in the
body**, and the answer must not depend on what was checked first. So the units of its parameters may not be known while
its body is read: `inferLambdaSeeded` (TypeCheckInfer.fs:5774) goes on passing shapes and number types in, but not
units.

`UnitScheme` (TypeEnv.fs:434) already is such a scheme, kept beside the type: a base per argument, equations, roots, and
an instantiation per call (TypeCheckSupport.fs:3063). This design moves it into the type. `Lost`, its mark for a body it
could not follow, has no counterpart.

## 4. Open scales and BL3041

### 4.1 The scale of a `Meet`

When a body is solved, each `Meet` is looked at once:

1. The two scales are equal: the result has that scale. Nothing converts.
2. Both are known, and no parameter's variable stands in them: a sum takes the left scale, as `d + h` does today.
   Arms of an `if` or `match` must be equal, as today.
3. A parameter's variable stands in one of them: it cannot be decided here, and the `Meet` goes into the scheme. A call
   looks at it again. Equal scales are rule 1. Two known, different scales give the result an **open** scale, a variable
   that only an equation can fix; both operands convert into it once it is known. If the call stands in a generic body
   and a variable is still there, the `Meet` travels on undecided into that body's scheme.

### 4.2 Where it is refused

If an open scale is still a variable when the statement around the call is solved, it is either part of the enclosing
declaration's result, and goes into that scheme for its callers to decide, or it is BL3041, at the operator, with the
call in the message. So there is no list of accepted places. Every equation with a known scale fixes one: a return type,
an annotation, a parameter, a field, an ascription, a unit letter that has the argument's unit.

A `Meet` is settled when the scale of its result is known. That is kept on the constraint and not read off the type of
the result: in `{ let y = x + h; y / y }` the open scale stands in no type afterwards. This stays BL3041, as today
(run).

### 4.3 The additions of decision G769

Formalism 2.4 marks some rules as additions that wait for the owner's word. Under variables:

| Addition | Now |
|---|---|
| `let r: Float64 = f(d) / d` | falls out: the place is the unit 1, so the open scale is kilometers |
| `let r: Float64 = f(d) / h`, refused today (run) | becomes 5.0 by the same equation. **Changes an answer** |
| compared with another quantity | rule of `Order`: an open side takes the other's scale; two open sides are BL3041 |
| for its sign; as a sort key; beside zero | rule of `Order`: the first operand's scale is taken |
| in a function of a pure number, `exp(q / w)` | falls out: `Into` the unit 1 fixes the scale |
| given back by the kernel of a fold over written cells | falls out: a fold's kernel gives back the type of the cells |

The scale that `Order` takes is a choice, and at ties and cancellations it shows. For 0.1 km, 200 m and 0.3 km,
`sign(xk + hm - tk)` is 1.0 and `sign(hm + xk - tk)` is 0.0 (run, all units written). The formalism has to state the
rule for all of these forms, as it does for comparisons.

### 4.4 A difference that falls out, for the owner

A store and a fold are equations: what is stored has the type of the variable. So with `x` of 2 km,
`{ let mut q = x; q = q + h; q }` is 2.5 km, and `reduce(row, lambda(p, q) -> p + q + h)` in a function is in the unit
of the row. Both are BL3041 today (run), because nothing **spells** the unit. The type system cannot tell a spelled unit
from a deduced one, and rule (1) of G769 says units are deduced like the rest of a type. To keep the refusal, every
known scale would have to carry where it came from, which is the judgment's `scaleIsWritten` again.

## 5. Conversions and instances

**Who inserts the factor.** The checker, after a body is solved, at `Meet`, `Into` and `Order` only. The node keeps the
constraint; the factor is the quotient of two scales. Where both are known it becomes the multiplication that
`convertScaleTo` writes today (TypeCheckInferUnits.fs:1261). Arrays do not convert, as today: a factor other than 1 at
rank 1 or more is BL3006 at the call. An integer converts by a whole number only. Both are judged in the checker, where
the call's types are known. Later phases never refuse for a unit.

**Instances.** In a generic body a factor depends on the call. Each such factor becomes a hidden constant parameter of
the function. A call passes constants, or its own hidden parameters where it stands in a generic body itself.
Monomorphization adds **the values of these factors** to the key of an instance, not the units: `canonTypeKey` goes on
ignoring units (IRMono.fs:483). The key holds the exact factor, not a rounded double. A function without a conversion
that depends on its caller keeps the key and the emitted name it has now, and two units with the same factor share an
instance. Only functions with type variables in their parameters are cloned today (IRMono.fs:1464); for
`f(a: Float64<u1>)` that test has to widen. This replaces the second check of a declaration per unit (`unitInstanceOf`,
TypeCheckSupport.fs:10988). The instances per array shape and per arrow (`checkArrowVariant`) stay. A `comm` claim is
not touched: packing needs one array twice, and that has one unit. A bound on a unit letter, `T<u, min=0.0>`, is
refused.

**Handed functions.** The arrow of `g` in `function plus(g, x) = g(x) + h` gets a unit variable per slot. The call
`plus(same, d)` ties them to `same`'s types, the sum is a `Meet` as in any body, and the factor is a hidden parameter of
`plus`. So a call that hands over a function converts under a written result, which is rule (4) of G769; today it is
BL3006 (run). Inside one call `g` has one type. A body that applies `g` at two scales is refused, as is a lambda that is
one value (`let mut k`). Compositions, tuple members and partial applications need no rule: they have types.
`(f >> f)(d)`, `p[0](d)` and `add(d)(h)`, all BL3006 today (run), convert.

**Lanes.** All three run the tree that comes out of `lowerTypedProgram`, where monomorphization happens
(Lowering.fs:12481; the interpreter through Interp/Repl.fs:103; read). A factor is an ordinary constant there, so no
lane needs work of its own. **Derivatives** are written before types are checked (TypeCheck.fs:4283). In a derived body
every `Meet` is an equation, so two scales are refused there, as today (`Constraints.inAdBody`).

## 6. The plain type, literals, and the way out

### 6.1 A plain type refuses

`Float64` in a `let`, a parameter, a return type, a field or a cell is the unit 1 without a quantity name. A value with
another unit there is BL3006, and so is one with only a name (`Unit gain: 1`). A quantity in any of the five is accepted
today and prints as the raw number (run). A ratio with a scale is refused too: `let r: Float64 = d / h` is 0.004
today for 2 km over 500 m (run) and has to be written `Float64<one>`, which converts.

### 6.2 Literals only

Reading taken: a literal is a number as written, what is made of literals alone (`isLiteralOnly`,
TypeCheckSupport.fs:850, the notion that widths use), **or a cast of one**. The cast is new there. It is needed because
`Float64(8.0)` is how a program writes a literal whose width nothing else fixes. `let n = 3.0` makes `n` a name of the
unit 1, and `d + n` is refused. It is 5.0 today (run).

A literal's unit is not an ordinary variable, because an equation must not compute it:

- **It takes the whole unit of a neighbour, or 1.** It has one where the literal itself is an operand of a `Meet` or
  `Order`, an argument, a stored value, a cell, or the value for a place. As a factor, a divisor or an exponent it is 1.
  Solved like a variable, `tom(d * 2.0)` for a `tom` that takes meters would make 2.0 a number per 1000 and pass 4.0 for
  4000 m; it is BL3006 today (run) and stays so.
- **As an argument** it takes what its parameter meets in the body, and 1 if it meets nothing. An equation where it
  stands in a product waits until that is decided, and then only checks.
- **It never takes an open scale, however it gets there.** Scales that equations tie form a class. A class with the
  result of an open `Meet` is marked, and stays marked when a known scale is attached. A literal that joins a marked
  class is BL3041. Schemes and calls carry both facts: `add2x(x + h, 3.0)` with `add2x(a, c) = a + c` is
  `(x + h) + 3.0`, and today it slips through and gives 5500.0 (run). A written type is in no class: with
  `let y: Float64<meter> = x + h`, `y + 1.0` is right.

Zero has every unit. `let mut total = T(0)` leaves the unit open, and the first store decides it, once. The library's
`cumsum` needs this (stdlib/arrays.blade:51).

### 6.3 Taking a unit off, putting one on

**Divide by one of the unit you want the number in:** `d / (1.0 : km)`. It needs no new syntax, works on numbers,
integers, complex numbers and arrays today (run), and names the scale. So the number cannot change its meaning when
somebody declares `d` in meters. Because a plain place takes only magnitude 1, the wrong scale is caught:
`let b: Float64 = d / (1.0 : meter)` is 2.0 today, where 2 km over 1 m is 2000 (run), and becomes BL3006. A compound
unit is written `(1.0 : Float64<meter / second>)`; `(1.0 : meter / second)` does not parse (run).

**A trap that stays:** `d / (1.0 : meter) > 1500.0` is false (run). The ratio has the magnitude 1000, and formalism 2.4
lets a literal adopt that, for percentages. Refusing a literal beside an unnamed magnitude would close it. That is a
change to a written rule, so it is a question for the owner.

**Cost:** a division by 1.0 stays in the emitted C++ (run; whether g++ removes it was not checked), so lowering should
drop it. `n * (1.0 : km)` puts a unit on. A cast keeps the unit, as today, so `Float64(d)` is no way out.

**Labels on strings.** `String<title>` has no division, and no number that could be wrong. Proposal: a unit on a String
or a Bool is a label. Two different labels clash, and a plain `String` accepts any. This needs the owner's word.

### 6.4 Migration

The experiment's switches refused 14 programs for a quantity in a plain place or parameter, and 16 for a bare value,
both without the plot library. Read one by one, 15 of these 30 entries need no change: the switch stopped at a slot of
the checker, at a parameter that writes no type, or at a cast literal. The other 15 are **twelve programs:**

| Program | Becomes |
|---|---|
| `examples/03_signal_conditioning` | `(0.25 : seconds) * Float64(0..8)` |
| `examples/04_trajectory_sensitivity` | `landing(0) * (1.0 : meters)`, and the same for the clock |
| `basic/052` | `Float64(i) * (2.0 : meters)`; `Float64(i) * (0.5 : Float64<meters / seconds>)` |
| `functions/549` | `(x(i) + 1.0) * (1.0 : meters)`; `Float64(kunit(x)) / (1.0 : meters)` |
| `intrinsics/2181` | `z * (1.0 : volts)` |
| `numeric-defaults/066`, `units/040` | default `x * (2.0 : gain)`; body `x + g / (1.0 : gain)` |
| `struct-aborts/020` | `(z * (1.0 : psu)) : Salinity`; it still aborts on the bound |
| `units/064` | `total(bare * (1.0 : second))` |
| `units/273` | the line `dropped` moves to `unit-errors/` |
| `units/343` | `ns` is declared in meters |
| `units/368` | `d1` divides by one meter and multiplies by one second |

No change to the source: `ad/025`, `ad/9912`, `units/233`, `234`, `275`, `369`, `370`, `383`, `434`, `9190`,
`functions/065`, `functions/1900`. The first two need derived code to carry units through its own temporaries. Every
new spelling in the table but that of `units/273` was run on today's compiler and gives the pinned values.

**Operators.** The switches did not cover a named bare number beside a quantity. `units/432` has one, `add(bare, x)`,
and becomes `add(bare * (1.0 : km), x)`. Others may exist; stage 4 finds them.

**The plot library** is one file, `stdlib/plot.blade`. `Int64<maxdim>` meets plain integers in three factories (lines
386, 407, 427): one `let cap = m / (1 : maxdim)` in each. Its other labels are on strings and need nothing under the
proposal of 6.3; without it, `pid` needs a way out at lines 366 and 368. Calls such as `"x": title` and
`Int64(4): maxdim` put labels on literals and stay.

## 7. What goes and what stays

- **Goes:** the walk from `kernelBodyUnits` to the end of `nestedStageElemUnits` (TypeCheckInferUnits.fs:1575 to 3991,
  about 2400 lines), with `claimedUnits`, `followedUnits`, `takesUnit`, `scaleChoice`, `scaleIsWritten` and
  `recordUnitScheme`; `TypeCheckUnitSettle.fs` (436 lines); `UnitScheme`, `UnitTree` and the walk's tables in
  `SharedTables`; `ConvertsNothing`; `unitsStillOpen`, `unitStampedReturnOnto` and `unitInstanceOf` in
  TypeCheckSupport.fs; `plainParamsMeet` if A1's branch brings it. Some helpers in that range serve other questions and
  move out first; stage 6 finds them.
- **Stays:** `unitRulesForOp` (line 1067) and its relatives, as the typing rules of the operators; `convertScaleTo`; the
  wording of BL3006, BL3010, BL3011, BL3015 and BL3041.

**`stripUnits`.** Of its 1427 uses, 600 run after the judgment and stay. Of the 827 before it, 765 stand in a match or a
test, where they only look at a type (run, by pattern). They stay, but as `shapeOf`, which answers a **different F#
type** that no typed node accepts. One is a comment. The other 61 are gone through one by one: they build a type or feed
`unify`.

## 8. Stages

The switch is `BLADE_UNIT_VARS`: `off` (the judgment), `on` (this design). One build has both, and a program is checked
by one of them. A new key, `blade test unit-vars`, checks every program both ways and compares the verdict, the code,
the printed types and, where both accept, the values. The differences it allows stand in one file, each with the ruling
or the section here that changes the answer. The key fails on a difference that is not in the file, **and on an entry
that no longer differs**.

| Stage | Built | Exit test |
|---|---|---|
| 0 | `shapeOf` as its own type; one constructor for typed nodes that asks for the unit | the emitted C++ of the whole corpus is byte for byte the same |
| 1 | the unit algebra with variables, alone | a self-test: random equations against brute force over small exponents; roots; two orders give one answer |
| 2 | variables in types, signatures and schemes; unit letters; the table of operands of section 9. Equations only: every `Meet` asks for one scale | `unit-vars` over `units` and `unit-errors`: a program may be refused by `on` alone only where two scales meet. **None may be accepted by `on` alone** outside the file. `let mut q = Float64(0.0); q = q + d; q = q + s` over km and seconds, 7.0 today (run), is refused |
| 3 | `Meet`, `Into`, `Order`; marked scales; hidden factors; instances | `unit-vars` on the sets below; values agree in the interpreter, C++ and LLVM; a program without units emits the same C++ as before |
| 4 | the plain type, literals only, the migration of 6.4 | `units`, `unit-errors`, `ad`, `display`, `examples`, with changed pins named one by one |
| 5 | `on` becomes the default | full suite, `test interp`, `test llvm all`, `test opt-diff`, `test docs`, and the keys `csv`, `netcdf`, `zarr`, `icechunk` |
| 6 | the judgment, the switch and the key are removed | full suite; a search for the names of section 7 finds none |

- **The sets for stage 3:** the corpus tests `units/9190`, `9192` to `9194`, `9196`, `9197`, `9199` and
  `unit-errors/9189` to `9199` (some are not on `700544ad` yet); the experiment's 48 leak programs, each with its right
  answer or a refusal; `add2x`, `tom` and `rc` of this page and its review (a function that calls itself, `units/9194`);
  the reviewer's folders `a112` to `a112i`, `a113`, `a19`, `a1let` and `a1med`; and A1's tables. The probe sets live in
  a scratch folder that may not outlive the session, so stage 2 starts by copying them into the tests.
- **Known entries for the file of differences:** section 4.4 (parts of `unit-errors/9179`, `9181`, `9183`); handed
  functions, compositions and partial applications, which convert (`9189`); `f(d) / h` into a plain place (4.3); and
  `add(x: T, y: T)` over two scales with a written result, BL3006 today (run), 2500 m by the fourth ruling.

## 9. What is not known

**A form nobody looked at.** That was the judgment's weakness: a walk beside inference can miss a form. Inference types
every node, so nothing is unvisited, but a typing rule can still be wrong in five ways:

| Mistake in a typing rule | What happens | Guard |
|---|---|---|
| it builds its result from a stripped type | the result has the unit 1. It is refused where it meets a quantity, but printed or multiplied it is **silently wrong** | `shapeOf` does not compile there (stage 0) |
| it answers a fresh variable tied to nothing | the variable takes whatever unit the place writes: **silent** | unit variables are made in five places only: parameters and letters, literals, results of `Meet`, roots, copies at a call. The 55 lines with `Fresh ()` in the type checker (read) are gone through in stage 2 |
| it says nothing of an operand: `atan2`, a sort key against its cells, a fold's seed | the operand is taken in any unit: **silent**. This is the judgment's weakness in a new coat | a table with one of four words for **each operand** of each builtin: enters the result, tied to operand k, must be 1, reads no number. No default. A generated test gives every pair of operands two scales and two dimensions |
| it generalizes a variable that a store shares | each store has its own unit: **silent** | the restriction in 3.2, and its test in stage 2 |
| it ties too much | a right program is refused | loud |

No guard finds a rule that ties the wrong things. Stage 3's sets are for that.

**The nine leaks where the unit was never in the type.** None of this was run. Stage 2 answers it for the seconds, stage
3 for the scales.

| Leak | Do variables catch it? |
|---|---|
| `x + y` in a map over `range<I, J>` | yes: the lambda's body is typed like any other |
| three joins of maps `<&!>` | yes, **if** the fold's result is built from the types of the legs. This rule is the one to test first |
| `same((d, 1))[0] + h` | yes: `T` stands for the tuple with its units |
| `let y: Float64<meter> = g(x)` | yes: `g`'s result has a variable, `Into` converts, the factor is a hidden parameter |
| two through a tuple that a function gives | yes, if a letter keeps the units inside a tuple (2.2) |
| `join` of two scales | refused, not converted: arrays do not convert |

**Also open:**
- **Long constraint lists.** A `Meet` that no call settles travels up the call chain. Stage 3 reports the longest list.
- **Units across modules.** The experiment left out about 165 module files. By reading, schemes stand in one table for
  the whole program and monomorphization runs over all modules. The corpus folder `modules` joins the key in stage 2.
- **Compile time.** 395 of 8162 programs declare a unit. For the others the checks `Map.isEmpty env.Units` stay, and no
  unit variable is made. Not measured.
- **Not designed:** converting whole arrays, or a tuple member by member (both refused as today); fractional exponents;
  what an editor shows for an unnamed unit variable.

## 10. For the owner to rule

1. **Section 4.4:** does a store or a fold fix an open scale? Designed: yes, because it is deduced. Today it is refused.
2. **Section 4.3:** the additions of G769 that wait for his word. `Order` keeps three of them, the others fall out, and
   `f(d) / h` into a plain number is accepted. The scale that `Order` takes is a rule the user can see.
3. **Section 6.3:** may a plain `String` take a labelled one? Designed: yes.
4. **Section 2.4:** unit letters are `u`, `u1`, `u2` and so on, and nothing else. In a return type one writes the scale;
   a type letter does not.
5. **Section 6.2:** what is made of literals alone, and a cast of it, counts as a literal.
6. **Section 6.3:** may a literal go on adopting a ratio's magnitude, as in `d / (1.0 : meter) > 1500.0`? Designed: as
   today.

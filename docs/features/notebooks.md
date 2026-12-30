# Long computations in notebooks

Status: built. How to lay out a notebook that trains or simulates for minutes, with a chart that moves
while it runs. The four networks built this way are listed in
[examples/README.md](../../examples/README.md); the operations they use are in
[equivariant-nn.md](equivariant-nn.md).

## What a cell leaves behind

A session is one program: the cells you ran, in order. What each kind of cell adds to it:

| A cell that | What later cells see |
|---|---|
| binds or defines (`let a = ...`, `function f ...`) | the binding; running it again replaces it where it stood |
| assigns (`a = b`, `a(0) = 7`) | the new value |
| is an expression that writes to a variable (`poke()`, `bump(a)` with a `mut` parameter, a block that assigns) | what it wrote, like an assignment |
| is an expression that only computes (`a`, `reduce(a, (+))`) | nothing: it is shown and forgotten |

```blade check
let mut a: Array<Int64 like Idx<3>> = [1, 2, 3]
function poke() -> Int64 = { a(0) = a(0) + 10; a(0) }
poke()                       // in a cell of its own: shows 11, and `a` is [11, 2, 3] afterwards
```

Run the last cell twice and `a(0)` is 21, as it would be after two assignments. A write stays when an
earlier cell is given a new definition: after `let mut a = ...` is run again with other numbers, the
writes that followed it are made to the new array. Only binding the name again, below the write or by
running the write's own `let r = poke()` cell with something else in it, takes a write away.

## A chart that updates while a cell runs

```blade check
import plot
let x: Array<Float64 like Idx<3>> = [0.0, 1.0, 2.0]
let ok = plot.stream("loss", x, x * x, (0 : epoch), ("Training loss" : title))
```

`plot.stream(name, x, y)` adds points to the chart called `name`; every call with that name extends the
same chart. Call it from the step of a recursive array and the chart grows as the array is computed.
`epoch`, `title`, `xlabel` and `ylabel` are optional, in any order. The points are sent as they are, not
thinned. In a notebook each call appears at once; under `blade run` it is an ordinary output line.

`display.json_array(a)` writes an array as JSON text for a figure of your own. `display.json_array(a, m)` writes `null`
where the Bool array `m`, of the same shape, is false: that is how a line gets a gap. In `plot.groups`, a point of a
group without a name (say `-1`) is a gap too. The mask's axes must be the array's: another named axis of the same length
is refused (BL3027), and so is an array literal written inside the call when the program is compiled (BL7001: give it a
name).

`display.emit_id(mime, id, data)` is the general form: any output, with a name that a later call replaces.

## Laying out the cells

A notebook evaluates the whole session at each cell, and reuses what has not changed.

- **Train in one binding and plot in another.** A binding that draws is not reused, so it runs again at
  every later cell.
- **Keep cells within the interpreter.** A cell it cannot run falls back to compiling the session, and
  what was kept is lost. It also has a budget of a billion steps. A cell that uses the budget up is
  compiled instead, and while that cell stays in the session so is every cell after it: redefine it
  with less work and the session returns to the interpreter. `BLADE_SESSION_INTERP_STEPS` sets a
  smaller budget ([knobs](../reference/knobs.md)); without g++ the cell stops with BL8005, as before.
- **Pack the weights into one array.** A recursive array holds numbers, not tuples, so the state of a
  training loop is one row: the weights, plus a cell for the loss.

## What the moment-descriptor experiment found

A fifth notebook described molecules by the moments of their atom pairs, instead of by histograms of
pair distances, and predicted aspirin's energy. It lost, and was removed on 2026-08-28. So that nobody
repeats it:

- Test error (mean squared, constant prediction = 1.09): histogram 0.89, moments 1.03 to 1.05, moments
  within distance windows 1.06.
- 8 to 64 times more training, weight decay, learned windows and atom-centred moments did not change the
  order. The moments fitted the training part of the trajectory and did not carry over to the rest.
- Validating on frames taken evenly from the training trajectory reversed the ranking of the models. Use
  a separate stretch of the trajectory.
- The histogram is itself the zeroth moment within windows. The higher moments added 0.015 ± 0.029.

`examples/matched_moments.bladenb` is the case where moments are the only signal, by construction.

## Not built

- An operation that rotates irreps by a given matrix, and one that rescales them by an invariant
  ([equivariant-nn.md](equivariant-nn.md)).
- `max` as a fold operator: write `lambda(a, b) -> if a > b then a else b`.
- Chart output that is still there after the notebook is closed and reopened.
- A clear error when a sizing function such as `ml.total_dim` is used outside `let static`; it reports an
  internal name (BL2001).

# blade for Python

Call functions written in [Blade](../docs/quickstart-1.md) on NumPy arrays. Python owns the data and the program;
Blade compiles the kernels.

```python
import blade
from blade import Array, f64

stats = blade.load("mystats.blade")

@stats.function
def cross(x: Array[f64, "station", "time"], y: Array[f64, "station", "time"]): ...

c = cross(a, b)          # a numpy.ndarray
s = cross(a, a)          # a blade.SymmetricArray: the triangle, n(n+1)/2 cells
```

`mystats.blade` holds the function. It may be generic (`T^2`): the annotations say which concrete one to build.

Needed: Python 3.10 or later, NumPy, the Blade compiler and g++ on `PATH`. The compiler is looked for in `BLADE_EXE`,
then in the checkout this directory sits in, then as `blade` on `PATH`. Until there is a wheel, put this directory on
`PYTHONPATH` or run `pip install -e python`.

## Calling a function

| You write | What is built |
|---|---|
| `stats.name(...)` and the file gives `name` concrete types | the file's own functions, once, in one library |
| `stats.name(...)` and `name` is generic | one version for each combination of element types and ranks you pass |
| `@stats.function` | the version the annotations describe; a parameter without one is read off the argument |

- **Annotations** are `f64`, `f32`, `i64`, `i32`, `c128`, `c64`, `bool_`; `Array[f64, "station", "time"]`;
  `Symmetric[f64, "station"]`, `Antisymmetric[...]` and `Hermitian[c128, "station"]` for a packed array (a third item
  gives a rank other than 2); `Mut[...]` around an array the function writes; and `Type("Float64<meters>")` for any
  other Blade type.
- **An axis name** used twice means one length, checked at every call. Two names do not mix, even at equal length:
  Blade refuses to add a `station` array to a `time` array. (It does not see it yet inside `gram` and `prodsum`, nor in a
  generic function that gives its parameters different types, `x: T^1, y: X^1`.)
- **The body** of a decorated function is `...`; anything else is refused, because it would not run.
- **The first call compiles**, which takes some seconds. Later calls and later runs use the cache. `cross.compile()`
  builds ahead of time, and `stats.exports` / `stats.skipped` list what the file offers and why the rest cannot be
  called.

## What crosses

| Python | Blade |
|---|---|
| `numpy.ndarray`, exact element type | `Array<T like ...>`, no copy when it is C-ordered; other layouts are copied |
| `blade.SymmetricArray` and its siblings | `Array<T like SymIdx<r, I>>` and so on, its pool, no copy |
| `float`, `int`, `bool`, `complex`, NumPy scalars | the scalar of that kind; an `int` is never taken for a float: write `2.0` |
| an integer for a `Nat<I>` parameter | checked against the axis it points into |

Results are NumPy arrays, packed arrays (below) and NumPy scalars, or tuples of them. An argument declared `mut` changes
in place, and the function returns that same array.

Nothing is converted silently. A wrong element type, rank or container is a `TypeError` before the call.

## Packed arrays

Blade stores half of a symmetric matrix. A result that Blade keeps that way comes back as a class over the stored cells:

| Class | Blade | Stored |
|---|---|---|
| `SymmetricArray` | `SymIdx<r, I>` | the cells with indices in order |
| `AntisymmetricArray` | `AntisymIdx<r, I>` | the same without the diagonal, which is zero |
| `HermitianArray` | `HermitianIdx<I>` | the upper triangle; the lower one is its conjugate |
| `MixedArray` | several groups, `SymIdx<2, I>, J` | the product of the groups |

```python
c = cross(a, a)
c.pool                                      # the stored cells, a 1-D ndarray, no copy
c.to_dense()                                # the whole array
c[3, 1], c * 2.0, c + c, -c                 # one cell; these stay packed
np.linalg.eigvalsh(c)                       # anything else works on a dense copy
SymmetricArray.from_dense(m)                # checked: every mirrored cell must be equal, exactly
SymmetricArray.from_dense(m, check=False)   # trusted
SymmetricArray.from_pool(cells, n)          # no copy; the order is in src/cpp/blade_library.hpp
```

- **`cross(a, a)` and `cross(a, b)` differ.** Blade keeps the triangle when one array fills both places, so the package
  builds a version for each pattern of repeated arguments. The same object counts, and so do two views of the same
  memory with one shape and element type. Two parameters with different axis names are never one array.
- **A return annotation fixes the form.** `-> Array[f64, "station", "station"]` always gives the dense array.
  `-> SymmetricArray` gives the class, and is a `TypeError` when the result is not of that class.
- **Subclass them.** `class Covariance(blade.SymmetricArray)` with its own methods can be a return annotation. The
  result is made without calling `__init__`. Arithmetic on it gives a plain `SymmetricArray`: the negative of a
  covariance is not one.
- **A packed argument needs a function that takes one**: a parameter declared `SymIdx<2, I>`, or one with no declared
  type. `T^2` means a dense array in Blade. Nothing is packed or expanded for you on the way in. Blade refuses an
  operation whose result would not be of the array's class, such as `x + 1.0` on an antisymmetric array (BL4015).
- A dense copy above 64 MiB that you did not ask for by name gives a `RuntimeWarning`.

## Values the file computes

A function may read what its file computes at top level, and what the modules it imports compute:

```blade
let g: Float64 = 9.81
let table = method_for(0..100) <@> lambda(k) -> Float64(k) * g |> compute
function fall(t: Float64) -> Float64 = 0.5 * g * t * t
function lookup(k: Int64) -> Float64 = table(k)
```

- **They are computed once**, before the first call, by running all the file's top-level statements in order. Nothing is
  printed. Every call reads the same values, and they stay in memory as long as the process does.
- **If one of those statements fails**, that call raises its `BladeError`, and so does every later call into the library.
  Nothing is tried again.
- **A function may only read them.** One that assigns a module value, or writes into a module array itself or through what
  it calls, is refused (BL7001), and `stats.skipped` names the value.
- **A map without `|> compute`** is evaluated by the calls that read it. Write `|> compute` to compute it once.
- **A data store** (CSV, NetCDF, Zarr) that top-level code reads or writes is not touched: functions that read a module
  value of such a file are refused. Read the store in Python and pass the array.
- A file none of whose functions reads a module value runs no top-level code. Each version of a generic function is a
  library of its own and computes the values for itself.

`stats.exports[name]["module_values"]` lists what a function reads.

## xarray

A function takes `xarray.DataArray` arguments as they are, and gives labelled results back.

```python
@stats.function
def cross(x: Array[f64, "station", "time"], y: Array[f64, "station", "time"]) -> Array[f64, "station", "station"]: ...

c = cross(da, db)        # a DataArray over (station, station_2), with the station coordinates on both
c = cross(ds)            # a Dataset: its variables `x` and `y`
```

**Dimensions are names.** An annotated argument must have exactly the dimensions the annotation names, in any order.
Without an annotation the array's own dimensions become its named axes. NumPy arrays and numbers may stand beside
labelled ones; they are positional, as always.

**Coordinates are compared, never aligned.** Two arguments that share a dimension need equal coordinates on it, or none.
Values and order count, as in xarray's `join="exact"`.

**What a result carries:**

- Its dimensions are the ones the return annotation names, else the ones Blade deduced. Blade does not always know:
  a call through a generic function (`T^2`) can lose them. Then the call asks for a return annotation. A tuple's is
  written as a tuple: `-> (Array[f64, "station"], f64)`.
- A return annotation is believed where Blade does not know better. Only the length is checked, so a wrong name of the
  same length gives wrong labels.
- A repeated dimension is numbered: `station`, `station_2`.
- A dimension that came from an argument has that argument's coordinates. Other coordinates along it (a `height` for
  each `station`) come back too, unless two arguments disagree about them. Coordinates without a dimension do not.
- It has no `name`, and no `attrs` except a unit. Scalars are NumPy scalars. An argument declared `mut` is written in
  place and comes back as the same object; its dimensions have to be in the declared order.

**Units** are checked with `blade.load(path, units=True)` or `@stats.function(units=True)`. The Blade file declares them
(`Unit meters`).

- Every labelled argument needs `attrs["units"]`: a unit the file declares, or an expression of such units,
  `meters / seconds^2`. A plain number is `"1"`. There is no table of other spellings: `"m s-1"` is an error unless the
  file declares its parts and it is written as Blade writes it. Flags (`bool`) and index arguments need none.
- Blade checks the call. Adding meters to seconds is a `BladeCompileError`, and so is adding meters to kilometers.
- NumPy arguments and numbers have no unit, and Blade lets them meet any.
- The result's unit is in its `attrs["units"]`, as Blade spells it: a unit declared as `Unit km = 1000 * meters` comes
  back as `1000 * meters`. A scalar with a unit comes back as a DataArray without dimensions, so that it can carry it.
- Blade can lose a unit on the way through a generic function. The result then has none, and the call warns.

Refused, each with a sentence that names the argument: chunked (dask) arrays (pass `.compute()`), a MultiIndex, and
element types Blade does not have, such as `datetime64`.

## When something fails

`blade.BladeError` has `.code` (such as `BL8011`), `.message`, `.where` (`file.blade:line`) and `.trace`. The process
goes on, also when the failure happened in a parallel loop, and the call's memory is freed. `BladeCompileError` carries
the compiler's report.

- NaN and infinity in an argument are refused (BL8015). `blade.load(path, check_missing=False)` skips the scan.
- A call that fails half way may have changed a `mut` argument.
- Runaway recursion in Blade code still ends the process.

## Limits today

- No ragged, masked, sparse or orbit (`OrbIdx`) arrays, and no uxarray grids. A labelled (xarray) result is always
  written out in full, also where the plain call would return a packed class.
- Calls into one library run one at a time. Loops inside a call use all threads.
- Tested on Windows only.

## Settings and tests

`BLADE_PYTHON_CACHE` moves the cache of built libraries (default: `Blade\python-cache` in the local application data
directory, `~/.cache/blade/python` elsewhere). It is always safe to delete.

`blade test python` runs `python/tests` with pytest; `BLADE_PYTHON` names the interpreter.

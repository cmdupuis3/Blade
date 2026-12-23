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
- **An axis name** used twice means one length, checked at every call. Two names never mix, even at equal length.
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

## When something fails

`blade.BladeError` has `.code` (such as `BL8011`), `.message`, `.where` (`file.blade:line`) and `.trace`. The process
goes on, also when the failure happened in a parallel loop, and the call's memory is freed. `BladeCompileError` carries
the compiler's report.

- NaN and infinity in an argument are refused (BL8015). `blade.load(path, check_missing=False)` skips the scan.
- A call that fails half way may have changed a `mut` argument.
- Runaway recursion in Blade code still ends the process.

## Limits today

- No xarray objects, and no ragged, masked, sparse or orbit (`OrbIdx`) arrays.
- A function that reads a module value (`let g = 9.81`) cannot be called; declare it `let static`, or pass it in.
- Calls into one library run one at a time. Loops inside a call use all threads.
- Tested on Windows only.

## Settings and tests

`BLADE_PYTHON_CACHE` moves the cache of built libraries (default: `Blade\python-cache` in the local application data
directory, `~/.cache/blade/python` elsewhere). It is always safe to delete.

`blade test python` runs `python/tests` with pytest; `BLADE_PYTHON` names the interpreter.

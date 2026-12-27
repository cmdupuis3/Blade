# Python interop: Python wraps Blade

Status: PHASES 1 TO 3 BUILT 2026-12-23 (dense NumPy, packed classes, xarray with units, module values; section 11
says what differs from this design); C6 is open; phases 4 to 6 are design. D1 is decided; the build follows the
recommendations for D2 to D5. Section 2 was probed by hand on master `b6c8aec1`
(Windows, CPython 3.14.7, NumPy 2.4.6, xarray 2026.7.0). uxarray is not installed here, so its
rows come from its documentation. Section 9 lists the decisions.

Python owns the data and the program. Blade compiles the kernels. A Python function calls a
compiled Blade function on NumPy memory, and gets back either a NumPy array or a class that
holds one of Blade's packed layouts.

## 1. Summary

The starting idea holds: dense arrays from Python, decorators for functions, and Blade-backed
classes for the index types Python has no word for. Four points refine it.

1. **The decorator is where a generic function becomes concrete.** `T^2` has no compiled form.
   The decorator's annotations give the element types and axes, and the package writes one
   concrete Blade function from them. Blade's checker still deduces the result type.
2. **Named dimensions are the best part of the mapping.** An xarray dimension becomes a nominal
   index type, so mixing `station` with `time` is a compile error even at equal length.
3. **A Blade array class must not subclass `numpy.ndarray`.** An `ndarray` promises strided
   memory, and a packed triangle has no strides. The class is an ordinary abstract base class
   that implements NumPy's array protocols.
4. **The largest compiler item is failure.** A Blade failure ends the process, which would take
   the Python session with it.

## 2. What was probed

A hand-written C boundary was added to emitted C++, built as a DLL and called through `ctypes`.

| Question | Result |
|---|---|
| Are uncalled functions with concrete types emitted? | Yes. `Idx<n>` extents are read at run time, so one binary serves every shape |
| Can NumPy memory be used without a copy? | Yes. `Array<T, N>` is a table of row pointers over one contiguous pool; the boundary builds the table over NumPy's buffer |
| Is a packed result usable? | Yes. A 301 x 1003 covariance came back as a packed triangle, within 6e-16 of `numpy.cov` |
| What does a call cost? | About 1 us raw; 7 to 8 us with naive marshalling in Python |
| What does a build cost? | 2 to 4 s for the compiler and about 5 s for g++, on a busy machine and without the precompiled prelude |
| Are run-time extents allowed in a named index type? | Yes. `type Station = Idx<n>` checks, and mixing two of them is BL3027 |
| Does symmetry survive a wrapper? | Yes. `cross(x, x)` is `SymIdx<2, ...>`; `cross(x, y)` is dense |
| Does xarray accept a packed class? | Yes. `d * 2.0` and `d + d` stay packed; `sum` and `sel` fall back to a dense copy |
| What does a failure do today? | It ends the Python process |
| Does throwing instead work? | In serial code, yes: the next call succeeds. Thrown inside an OpenMP loop it still kills the process |
| Is there a fix for the OpenMP case? | Yes. Catching in the worker and rethrowing after the loop worked in 3 runs of 3 |

The probe also found these gaps:

- **A returned parameter is not copied.** `function f(x) = x` compiles to `return x`. Blade makes
  the copy at the Blade call site, and a Python call has none.
- **An index parameter is not checked.** `function at(x, k: Nat<I>) = x(k)` compiles to a bare
  `x[k]`, because formalism 3.10 trusts the caller to have checked `k`.
- **A generic callee drops axis names.** `cross(x, x)` through a `T^2` parameter returns
  `SymIdx<2, _>`. A return annotation restores the name, but a wrong name is accepted too.
- **A function that reads a module value is a closure inside `main`**, so it cannot be exported.
- **The stdlib wins a name clash.** A user file named `stats.blade` was shadowed by `stats`.
- **Some axis names are reserved words.** `type NodeIdx = ...` is BL1999.
- **Some constructs need a static extent**: `let rec` (BL3030), and the full fold of a compact
  array (BL3025).
- **`compound(...)` inside a function is BL6002**, so an exported function cannot filter yet.

## 3. What it looks like

```blade check
// mystats.blade
module mystats
function mean(row: T^1) -> T^0 = reduce(row, (+)) / Float64(extents(row))
function covariance(a: T^1, b: T^1) where comm(a, b) =
    mean((a - mean(a)) * (b - mean(b)))
function cross(x: T^2, y: T^2) = (object_for(covariance) <@> (x, y)) |> compute
```

```python
import blade
from blade import Array, Axis, Sym, f64

Station, Time = Axis("station"), Axis("time")
mystats = blade.load("mystats.blade")

@mystats.function
def cross(x: Array[f64, Station, Time],
          y: Array[f64, Station, Time]): ...

c = cross(a, a)     # blade.SymmetricArray, n(n+1)/2 cells
d = cross(a, b)     # numpy.ndarray, dense
```

For the first call the package generates this module, compiles it once and caches it:

```blade sketch
from mystats import cross
type d_station = Idx<n_station>
type d_time = Idx<n_time>
function px_cross_xx(x: Array<Float64 like d_station, d_time>) = cross(x, x)
```

`cross(a, a)` and `cross(a, b)` are different specializations. Blade gives the triangle only when
the same array fills both places, and it decides that from names at compile time. The package
compares the arguments at the call (same pointer, shape and strides) and picks the version.
This needs no new language rule.

A specialization is keyed on element types, ranks, index types and which arguments are the same
array. Extents are not in the key: one build serves every length.

## 4. Types across the boundary

### 4.1 Arrays

| Python | Blade | Notes |
|---|---|---|
| `ndarray` | `Array<T like Idx<n0>, Idx<n1>>` | One fresh axis per dimension |
| `float32/64`, `int32/64`, `complex64/128`, `bool` | the same width | No conversion: `int64` for a `Float64` parameter is a `TypeError`, as BL3020 is in Blade |
| `xarray.DataArray` dimension | nominal index type | Names are mangled away from reserved words |
| `xarray` coordinates | not passed | Compared on the way in, reattached to the result |
| `attrs["units"]` | `Float64<unit>` | Opt-in; an unknown unit string is an error |
| `xarray.Dataset` | several parameters | Matched by name |
| uxarray `n_node`, `n_edge`, `n_face` | three nominal index types | `UxDataArray` is a `DataArray`, so this follows from the xarray rows |
| uxarray connectivity | `Array<Nat<Node> like Face, RaggedIdx<...>>` | Padded rows; the fill value is dropped using `n_nodes_per_face` |

Two rules for xarray:

- **Shared dimensions must agree exactly.** Two inputs over `time` need equal coordinates. This is
  xarray's `join="exact"`. Silent alignment would change the extents behind the caller's back.
- **A symmetric result needs two dimension names.** xarray warns that it does not support a
  repeated name, so `SymIdx<2, Station>` comes back as `station`, `station_2`.

### 4.2 Classes for the other index types

```python
class BladeArray(abc.ABC):      # shape, dtype, ndim, index_types
    pool                        # the stored cells, a 1-D ndarray, no copy
    def to_dense(self): ...     # always explicit in our own API
    # __array__, __array_ufunc__, __array_function__, __getitem__
```

| Class | Index type | Built from |
|---|---|---|
| `SymmetricArray` | `SymIdx<r, I>` | a dense array (checked), or a pool |
| `AntisymmetricArray` | `AntisymIdx<r, I>` | same; no stored diagonal |
| `HermitianArray` | `HermitianIdx<I>` | same |
| `RaggedArray` | `RaggedIdx` | values and row lengths |
| `CompoundArray` | `CompoundIdx<mask>` | a dense array and a mask |
| `SparseArray` | `SparseIdx<keys>` | values and keys |

- `from_dense(a)` verifies the claim. `from_dense(a, check=False)` trusts it.
- Users subclass these: `class Covariance(blade.SymmetricArray)` with its own methods, and a
  decorated function may name it as its return type.
- An operation keeps the packed form only where the class can show it is right: a scalar times a
  symmetric array, or a sum of two over one axis. Anything else goes through `__array__`, with a
  warning above a size limit. A silent dense copy is how a memory saving disappears.

### 4.3 Functions

An array type in Blade is a function from indices to cells, so functions get the same split.

- **`@module.function`** binds a stub to a Blade function. The body is `...`.
- **`blade.source("""...""")`** does the same for Blade text inside a Python file.
- **`blade.IndexedFunction`** is the abstract class for a function over a non-simple index type: it
  has an index type and a body, `f(i, j)` evaluates one cell, and `f.compute()` returns the
  matching `BladeArray`. It is the Python face of a deferred map.
- **`@blade.kernel`** (phase 5) compiles a kernel whose body is Python. The function runs once on
  placeholder values that record Blade source. `@blade.comm("a", "b")` and `@blade.omp(a=1)` become
  its `where` clause, and Blade's claim verdict applies: a false `comm` is BL4013. A Python `if` on
  a placeholder is an error naming the Blade form.

Blade never calls back into Python. One callback per cell would cost more than the kernel.

## 5. The boundary's duties

A Blade call site normally does these checks. Python has no such site, so generated code must do
them. Each needs a test that fails without it.

| # | Duty |
|---|---|
| B1 | Dtype, rank and byte order match exactly |
| B2 | Every axis with one name has one extent across all arguments; a static axis has its compiled extent |
| B3 | Every index argument is in range, scalars and arrays alike |
| B4 | An input that is not C-contiguous and aligned is copied. For a `mut` parameter it is refused |
| B5 | A `mut` argument is writable and overlaps no other argument (`numpy.shares_memory`) |
| B6 | A result that points into an argument's memory is copied, or is the caller's own array for a returned `mut` parameter. It is never freed as Blade memory |
| B7 | Missing values are refused, as every provider read does (BL8015); see D3 |
| B8 | A result's extents agree with the axes it claims |

A result's memory belongs to Blade. The NumPy array holds a handle that calls the library's own
release function, and a library is never unloaded.

## 6. Compiler work

**C1. A library build.** A new verb, `blade build-lib gen.blade --manifest out.json`, produces a
shared library with `extern "C"` entries and a manifest of each export: parameter types, deduced
result type, layout and effects. The deduction already exists in `blade ide check --json`. The
build has no `main`, prints nothing, writes no run record and installs no stack-overflow handler,
since those belong to a program and not to a guest. It is one more setting in `EmitModes`.

```c
typedef struct {
    void*          data;      /* the pool */
    const int64_t* extents;
    int32_t        rank, dtype, layout, flags;
} blade_array;

int32_t px_cross_xx(const blade_array* in, blade_array* out);  /* 0 = ok */
```

**C2. Failure as an error return.** In a library build `blade_rt::panic` throws, and the entry
turns it into a status and a message. Python raises `blade.BladeError` with the code, the source
line and the Blade call trace. The runtime has one process exit (`blade_runtime.hpp:460`), so the
change of `panic` itself is small. The work is in the parallel loops: one whose body may fail
catches in the worker and rethrows after the loop. `IRTotality` says which bodies may fail, and a
body that allocates counts as one, since `bad_alloc` in a worker is fatal too. All other loops are
emitted as today. Five emitter files write parallel loops (`CodeGenBinding`, `CodeGenCuda`,
`CodeGenFusion`, `CodeGenLoopNest`, `CodeGenState`), and three runtime headers open their own teams
(`blade_band_pipeline`, `blade_linalg`, `blade_packed_gemm`). Each site needs the catch or a reason
it cannot fail.

**C3. Memory after a failure.** Blade frees temporaries at scope exit in plain code, so a throw
skips those frees. A library build records each call's allocations and releases them on failure.

**C4. Module values.** BUILT (section 11). An export may read a module value. The library computes
its module values once, before the first call.

**C5. Threads.** `ctypes` releases the GIL, so two Python threads can enter one library. Some
emitted state is one per program (the private memo's slots, for one), so calls into a library take
a lock until that state has been audited.

**C6. Axis names through generic callees.** The dropped name in section 2 should be kept, and the
wrong annotation refused. This is a checker gap in its own right, useful outside Python.

The Python side is pure Python over `ctypes`: one wheel for every Python version and no Python
headers in the build. If 7 us per call proves too much, a compiled binding can replace it behind
the same C interface.

## 7. Phases

Each phase is useful alone.

| Phase | Contents | Gate |
|---|---|---|
| 1. Dense NumPy | C1, C2, C3, C5; `load`, `source`, `@module.function`; B1 to B7; the cache | Results equal NumPy and `blade run`; every failure test runs in a child process that survives; memory stays flat over 10,000 failing calls |
| 2. Packed classes | `BladeArray`, symmetric, antisymmetric, Hermitian; versions by argument identity; B8 | Round trips are exact; no dense copy on the packed paths |
| 3. xarray | Named axes, coordinates, units; C4, C6 | A labelled round trip keeps names and coordinates; mixing two axes is an error |
| 4. uxarray and masks | Ragged, compound and sparse classes; connectivity | A node-to-face average equals uxarray's own on a mixed mesh |
| 5. Python kernels | `@blade.kernel` with `comm` and `omp`; `IndexedFunction` | A traced kernel emits the same C++ as its hand-written twin |
| 6. Shipping | `python -m blade build` for wheels that need no compiler; Linux and macOS | A wheel installs and runs on a clean machine |

Tests are a standalone lane, `blade test python`, which skips when Python is missing. `opt-diff`
over the corpus confirms that ordinary builds emit the same C++ as before.

## 8. Not planned

- Python callbacks from Blade code, and embedding Python in a Blade program.
- Compiling arbitrary Python. Phase 5 traces array expressions only.
- Automatic conversion, broadcasting or alignment. Blade refuses these, and so does the boundary.
- Dask inputs in early phases. They are an error that suggests `.compute()`; chunked data already
  has a route through the Zarr and Icechunk providers.
- GPU arrays. DLPack would be the way in, later.

## 9. Decisions for the owner

| # | Question | Recommendation |
|---|---|---|
| D1 | Do decorators bind Blade source first, or trace Python bodies first? | **DECIDED 2026-12-22: bind Blade first.** It tests the whole boundary without a second front end, and tracing (phase 5) then only generates source |
| D2 | May `cross(a, a)` return a different class than `cross(a, b)`? | Yes; that is Blade's own typing. A return annotation fixes one form for callers who want it |
| D3 | Are NaN inputs refused by default? | Yes, matching the providers, with `check_missing=False` to skip the scan |
| D4 | Is a Python `2` accepted for a `Float64` parameter? | No; `2.0`, by the literal rule |
| D5 | Where does the package live? | `python/` in this repository, so the C interface and its caller change together |

## 10. Risks

- **Every new specialization costs seconds.** The cache removes it on later runs, and
  `cross.compile(...)` lets a program pay at import time. An unexpected dtype is still slow once.
- **Several OpenMP runtimes in one process.** Linking the runtime into each library works, at 3 MB
  each, but gives each its own threads. Shipping one shared copy is better.
- **Runaway recursion still ends the process.** A stack overflow cannot be turned into an error.
- **`-march=native` is wrong for a wheel.** Phase 6 must build for a named CPU level.

## 11. Phase 1 as built

`python/README.md` describes the package. The compiler half is `blade build-lib`
(`src/CodeGenLibrary.fs`, `src/cpp/blade_library.hpp`, `src/cpp/blade_library_entry.hpp`).
Tests: `blade test python`.

What differs from the sections above:

- **Failures in parallel loops are caught by one pass over the finished C++ text**, not at each place that
  writes a loop, so a new loop form is covered without knowing about libraries. A loop whose body cannot
  fail keeps its text. One that may fail loses its `simd` half, and one with a barrier runs on one thread.
- **A static axis was dropped.** `Axis("step", static=True)` was meant for constructs that need a compiled
  length. Those are refused at the generic function's own definition (BL3030, BL3025), so a length known
  to the wrapper never helps. Such a function has to declare its length in the Blade file.
- **A function with concrete types is called as it stands**, and the annotations are checked against it.
  A generated wrapper would only add a second axis name for Blade to refuse.
- **An exported function keeps its declared signature.** The row-destination plan adds a parameter to a
  recursion's step function when every call in the file can pass it; a library drops that plan for exports.
- **Memory from a failed call** is found on a ledger behind the library's own array `new`, so scratch blocks
  are covered as well as arrays.

**Packed classes (phase 2).** Symmetric, antisymmetric and Hermitian groups cross as their pools, in both
directions, alone or beside other groups (`python/blade/_arrays.py`; the layout is in `blade_library.hpp`). A
caller asks per result for the pool or the full array. What differs from the design:

- An array with several groups, such as `SymIdx<2, I>, J`, has a class of its own, `MixedArray`.
- Arithmetic on a subclass gives the library's class, since a subclass may promise more than arithmetic keeps.
- `-> SymmetricArray` is checked per version, so such a function refuses `cross(a, b)` when it is called.
- When the version for a repeated argument does not compile, the one for different arrays is used.
- Packed arguments reach generic functions, which few Blade programs did, and that showed wrong code in the
  compiler itself: elementwise operations in a generic body ran past the rows of an antisymmetric or Hermitian
  array and were never asked whether they keep its class (now BL4015 there too), a generic `gram(x, x)` over
  complex elements was typed symmetric (now BL7001: name the element type), and the axis after a packed group read
  the wrong run-time length. Corpus: `symmetry/373` to `377`.
- B8 compares the axes of a result that carry an index type's name, or a number. An anonymous `Idx<n>` is not
  compared: a callee's own `n` can stand there.

**Module values (C4).** When an export reads a module value, the module's statements run once, under the call
lock, before the first call's body. They are the text a program's `main` would hold, as one function whose locals are
`static`; the functions that read a module value are closures among them, and the entry points call copies of those.
Giving every value namespace scope, the first design, covers only values with a one-line definition.

- All top-level statements run, not only the ones an export needs. If no export reads a module value, none runs.
- A failing statement is the failure of that call and of every later one.
- An export that may write a module value is refused. The judgment is the optimizer's write analysis, which counts an
  array made by another function as possibly the module's.
- An export that reads an uncomputed map is refused when a statement writes the map's inputs after its binding. The
  borrow judgment (formalism 10.2) reports which maps those are.
- What the module's values hold is counted apart from what a call leaves (`blade_module_blocks`). A map's memo slot
  that a later call fills belongs to the module.
- Module code that uses a data store is not run: the providers report a failed read by ending the process.

**xarray (phase 3).** `python/blade/_xarray.py` turns a call on labelled arrays into one on plain arrays; the README
describes the rules. The manifest now gives each parameter's and result's `unit`, spelled as Blade prints it, and `1`
for a unit that cancelled. A result axis that only carries an extent's name (`gram(x, x)` over
`type S = Idx<n>`) is given the index type's name when that is certain. What differs from the design:

- **A function with concrete types is still called as it stands.** Its units are checked by a wrapper call that is
  type-checked and never built, so units cost one compiler run and no second library.
- **A scalar with a unit comes back as a DataArray without dimensions.** A NumPy scalar would drop the unit.
- **C6 is open, and it shows.** `cross(x, x)` through a `T^2` parameter has no axis names, so an unannotated call
  cannot be labelled, and a wrong name in a return annotation is found only by its length. (Units no longer go the
  same way: since master of 2026-12-27 they come through `prodsum`, `gram`, a `-> T^0` annotation and a
  kernel applied inside a generic function.)
- **Mixing two axes is not refused everywhere.** `gram` and `prodsum` accept two different names. (A generic function
  that co-iterates two parameters of different names is refused now, BL3027.)

Known limits: a stack overflow, or running out of memory inside a packed matrix product's worker, still
ends the process; calls into one library take turns; only Windows was tested.

Sources: [xarray duck arrays](https://docs.xarray.dev/en/latest/internals/duck-arrays-integration.html),
[UxDataArray](https://uxarray.readthedocs.io/en/stable/user_api/generated/uxarray.UxDataArray.html),
[uxarray connectivity](https://uxarray.readthedocs.io/en/latest/generated/uxarray.Grid.face_node_connectivity.html),
[uxarray grid topology](https://uxarray.readthedocs.io/en/latest/examples/002-grid-topology.html).

"""Labelled arrays: dimensions are names, coordinates are compared and given back, units are Blade's."""

import subprocess
import sys
from pathlib import Path

import numpy as np
import pytest

xr = pytest.importorskip("xarray")

import blade  # noqa: E402
from blade import Array, Mut, Type, bool_, f64, i64  # noqa: E402

HERE = Path(__file__).parent
rng = np.random.default_rng(3)
STATIONS = ["oslo", "bergen", "hamar", "voss"]
DAYS = np.arange("2026-01-01", "2026-01-08", dtype="M8[D]").astype("M8[ns]")


def table(units=None):
    return xr.DataArray(rng.normal(size=(4, 7)), dims=("station", "time"), name="t", attrs={"units": units} if units else {},
                        coords={"station": ("station", STATIONS, {"long_name": "place"}), "time": DAYS,
                                "height": ("station", [5.0, 12.0, 120.0, 90.0]), "run": 7})


x, y = table(), table()


@pytest.fixture(scope="module")
def lib():
    return blade.load(HERE / "labelled.blade")


@pytest.fixture(scope="module")
def ulib():
    return blade.load(HERE / "labelled.blade", units=True)


@pytest.fixture(scope="module")
def cross(lib):
    @lib.function
    def cross(x: Array[f64, "station", "time"], y: Array[f64, "station", "time"]) -> Array[f64, "station", "station"]: ...
    return cross


def same_coordinate(got, name, want):
    np.testing.assert_array_equal(got[name].values, want.values)
    assert got[name].attrs == want.attrs


# ---- the gate: a round trip keeps names and coordinates, and two axes do not mix

@pytest.mark.parametrize("rank", [1, 2, 3])
def test_round_trip(lib, rank):
    a = x.expand_dims(level=[10, 20, 30], axis=1).copy()
    a = a[:, 0, 0] if rank == 1 else a[:, :, 0] if rank == 2 else a
    got = lib.twice(a)
    assert isinstance(got, xr.DataArray) and got.dims == a.dims and got.name is None and got.attrs == {}
    np.testing.assert_array_equal(got.values, 2 * a.values)
    for d in a.dims:
        same_coordinate(got, d, a[d])
    same_coordinate(got, "height", a.height)
    assert "run" not in got.coords
    np.testing.assert_array_equal(got.sel(station="hamar"), (2 * a).sel(station="hamar"))


def test_a_repeated_dimension_is_numbered(cross):
    got = cross(x, y)
    np.testing.assert_array_equal(got.values, cross(x.values, y.values))
    assert isinstance(cross(x.values, y.values), np.ndarray)
    assert got.dims == ("station", "station_2")
    same_coordinate(got, "station", x.station)
    same_coordinate(got, "station_2", x.station)
    same_coordinate(got, "height", x.height)
    assert got.height_2.dims == ("station_2",)
    np.testing.assert_array_equal(got.sel(station="voss", station_2="oslo"), got.values[3, 0])


def test_dimension_order_does_not_matter(cross):
    want = cross(x, y)
    for a, b in ((x.T, y), (x, y.T), (x.T, y.T)):
        xr.testing.assert_identical(cross(a, b), want)
    xr.testing.assert_identical(cross(y=y.T, x=x), want)


def test_a_numpy_array_beside_a_labelled_one(cross):
    xr.testing.assert_identical(cross(x, y.values), cross(x, y))
    with pytest.raises(blade.BladeError, match=r"(?s)BL8011.*`time`.*7.*`x`.*6.*`y`"):
        cross(x, y.values[:, :6])


def test_two_axes_do_not_mix(lib, cross):
    square = xr.DataArray(rng.normal(size=(4, 4)), dims=("station", "time"))
    np.testing.assert_array_equal(cross(square.T, square).values, cross(square.values, square.values))
    with pytest.raises(blade.BladeCompileError, match="py_ax_|station|time") as e:
        lib.add(square[0], square[:, 0])            # equal lengths, different names
    assert "py_" not in str(e.value) and "station" in str(e.value) and "time" in str(e.value)
    with pytest.raises(TypeError, match=r"axis `time` does not match one axis"):
        lib.axpy(1.0, square[:, 0], square[0])      # a function with types of its own


def test_wrong_dimensions(cross):
    with pytest.raises(TypeError, match=r"argument `y` has no dimension `time`.*\(station, day\).*\(station, time\)"):
        cross(x, y.rename(time="day"))
    with pytest.raises(TypeError, match=r"argument `x` has no dimension `station`"):
        cross(x[0], y)
    with pytest.raises(TypeError, match=r"argument `x` has the dimension `level` too"):
        cross(x.expand_dims("level"), y)


# ---- coordinates

def test_coordinates_are_compared_and_never_aligned(cross):
    moved = y.assign_coords(time=DAYS + np.timedelta64(1, "D"))
    with pytest.raises(ValueError, match=r"dimension `time`.*`x` and `y` differ first at position 0: 2026-01-01.*2026-01-02"):
        cross(x, moved)
    with pytest.raises(ValueError, match=r"dimension `station`.*position 2: hamar and hafslo"):
        cross(x, y.assign_coords(station=["oslo", "bergen", "hafslo", "voss"]))
    with pytest.raises(ValueError, match=r"dimension `time`.*`x` has 7 coordinate values and `y` has 6"):
        cross(x, y[:, :6])
    with pytest.raises(ValueError, match=r"dimension `station`: `y` has coordinates and `x` has none"):
        cross(x.drop_vars("station"), y)
    bare = cross(x.drop_vars(["station", "time", "height"]), y.drop_vars(["station", "time", "height"]))
    assert bare.dims == ("station", "station_2") and not bare.coords


def test_other_coordinates(cross):
    """One along a result's dimension comes back, unless the arguments disagree about it."""
    got = cross(x, y.assign_coords(height=y.height + 1.0, zone=("station", [1, 1, 2, 2]), when=("time", np.arange(7))))
    assert set(got.coords) == {"station", "station_2", "zone", "zone_2"}


def test_a_coordinate_over_two_dimensions(lib):
    grid = xr.DataArray(np.ones((2, 3)), dims=("i", "j"), coords={"lat": (("i", "j"), np.arange(6.0).reshape(2, 3))})
    same_coordinate(lib.twice(grid), "lat", grid.lat)


# ---- the names of a result

def test_result_names(lib):
    a = x[:, 0]
    got = lib.steps(a)                              # `Step` is an index type of the file's own
    assert got.dims == ("Step", "station") and got.shape == (3, 4)
    assert lib.rows(x).dims == ("station", "station_2")
    with pytest.raises(TypeError, match=r"does not say which dimension axis 0.*return annotation"):
        lib.outer(a, x[0])

    @lib.function(name="outer")
    def outer(x: Array[f64, "station"], y: Array[f64, "time"]) -> Array[f64, "station", "time"]: ...
    got = outer(a, x[0])
    assert got.dims == ("station", "time")
    same_coordinate(got, "time", x.time)

    @lib.function(name="outer")
    def wrong(x: Array[f64, "station"], y: Array[f64, "time"]) -> Array[f64, "time", "time"]: ...
    with pytest.raises(blade.BladeError, match=r"axis 0 of the result has length 4, and dimension `time` has 7"):
        wrong(a, x[0])

    @lib.function(name="rows")
    def rows(x: Array[f64, "station", "time"]) -> Array[f64, "time", "time"]: ...
    with pytest.raises(TypeError, match=r"axis 0 of the result is `station`, and the return annotation says `time`"):
        rows(x)


def test_tuples_and_scalars(lib):
    a = x[:, 0]

    @lib.function
    def both(x: Array[f64, "station"]) -> (Array[f64, "station"], (f64, Array[f64, "station"])): ...
    doubled, (total, copy) = both(a)
    assert isinstance(total, np.float64) and np.isclose(total, a.values.sum())
    xr.testing.assert_identical(doubled, lib.twice(a))
    np.testing.assert_array_equal(copy.values, a.values)
    same_coordinate(copy, "station", a.station)

    @lib.function(name="both")
    def three(x: Array[f64, "station"]) -> (f64, f64, f64): ...
    with pytest.raises(TypeError, match="does not return 3 values"):
        three(a)


def test_names_that_are_no_identifiers(lib):
    a = xr.DataArray(rng.normal(size=(3, 3)), dims=("grid cell", "class"), coords={"grid cell": [1, 2, 3]})
    xr.testing.assert_identical(lib.twice(a), 2 * a)
    clash = xr.DataArray(np.ones((2, 2)), dims=("a-b", "a_2d_b"))
    assert lib.twice(clash).dims == clash.dims
    with pytest.raises(blade.BladeCompileError, match="grid cell") as e:
        lib.add(a[:, 0], a[0])
    assert "20_cell" not in str(e.value)


def test_written_argument(lib):
    a = x[:, 0].copy()
    assert lib.bump(a, 1.0) is a and a[0] == x[0, 0] + 1.0

    @lib.function(name="add")
    def add(x: Mut[Array[f64, "station", "time"]], y: Array[f64, "station", "time"]): ...
    with pytest.raises(ValueError, match="cannot be transposed"):
        add(x.T, y)
    heights = xr.DataArray(np.arange(4.0), dims="station", coords={"station": np.arange(4.0)}).station
    with pytest.raises(ValueError, match="index coordinate"):
        lib.bump(heights, 1.0)


# ---- units

def with_unit(a, unit):
    return a.assign_attrs(units=unit)


def test_units_come_back(ulib):
    a, b = with_unit(x[:, 0], "meters"), with_unit(y[:, 0], "seconds")
    got = ulib.ratio(a, b)
    assert got.attrs == {"units": "meters / seconds"} and got.dims == ("station",)
    np.testing.assert_array_equal(got.values, a.values / b.values)
    assert ulib.ratio(a, a).attrs == {"units": "1"}
    assert ulib.ratio(got, with_unit(b, "meters/seconds")).attrs == {"units": "1"}      # what comes out goes in again
    total = ulib.total(a)
    assert total.ndim == 0 and total.attrs == {"units": "meters"} and total == a.values.sum()
    big = ulib.ratio(with_unit(x[:, 0], "km"), a)
    assert big.attrs == {"units": "1000"} and ulib.ratio(big, big).attrs == {"units": "1"}
    assert "units" not in blade.load(HERE / "labelled.blade").twice(a).attrs


def test_units_on_one_function(lib):
    @lib.function(units=True)
    def ratio(x: Array[f64, "station"], y: Array[f64, "station"]) -> Array[f64, "station"]: ...
    assert ratio(with_unit(x[:, 0], "km"), with_unit(y[:, 0], "seconds")).attrs == {"units": "1000 * meters / seconds"}
    with pytest.raises(TypeError, match=r"argument `y` has no attrs\['units'\]"):
        ratio(with_unit(x[:, 0], "km"), y[:, 0])


@pytest.mark.parametrize("text", ["furlongs", "m s-1", "Step", "meters>) = 1 //", 3])
def test_a_unit_the_module_does_not_declare(ulib, text):
    with pytest.raises(TypeError, match=r"argument `arg1` has attrs\['units'\] = .*no unit the Blade module declares"):
        ulib.add(with_unit(x[0], "meters"), with_unit(x[0], text))


def test_a_unit_clash_is_blade_s_error(ulib):
    @ulib.function
    def add(x: Array[f64, "time"], y: Array[f64, "time"]): ...
    with pytest.raises(blade.BladeCompileError, match="(?s)BL3006.*meters.*seconds") as e:
        add(with_unit(x[0], "meters"), with_unit(x[0], "seconds"))
    assert "py_" not in str(e.value) and "add(x, y)" in str(e.value)
    with pytest.raises(blade.BladeCompileError, match="(?s)BL3006.*1000"):
        add(with_unit(x[0], "meters"), with_unit(x[0], "km"))


def test_units_of_a_function_with_types_of_its_own(ulib):
    a = with_unit(x[:, 0], "meters")
    assert ulib.at(a, 2) == a.values[2] and ulib.at(a, 2).attrs == {"units": "meters"}
    with pytest.raises(blade.BladeCompileError, match="(?s)BL3006.*meters.*seconds"):
        ulib.at(with_unit(a, "seconds"), 2)
    with pytest.raises(blade.BladeCompileError, match="(?s)BL3010.*depth"):
        ulib.deep(a)                                # meters are not a depth until somebody says so
    assert ulib.deep(with_unit(a, "depth")).attrs == {"units": "depth"}
    t = xr.DataArray(2.0, attrs={"units": "seconds"})
    assert ulib.lag(a, t).attrs == {"units": "meters / seconds"}


def test_a_unit_through_a_generic_function(ulib):
    a = with_unit(x[0], "meters")
    got = ulib.dot(a, a)
    assert got.attrs == {"units": "meters^2"} and got.dims == ()
    np.testing.assert_allclose(got.values, a.values @ a.values, rtol=1e-13)


def test_a_result_blade_gives_no_unit(ulib):
    a = with_unit(x[0], "meters")
    with pytest.warns(UserWarning, match="cells: Blade does not say what unit") as seen:
        got = ulib.cells(a)
    assert isinstance(got, np.float64) and got == a.size and seen[0].filename == __file__


# ---- datasets

def test_dataset(lib, cross):
    ds = xr.Dataset({"x": x, "y": y.T, "extra": ("other", [1, 2])})
    xr.testing.assert_identical(cross(ds), cross(x, y))
    xr.testing.assert_identical(cross(ds, y=x), cross(x, x))
    with pytest.raises(TypeError, match=r"the Dataset has no variable `y`; it has x, extra"):
        cross(ds.drop_vars("y"))
    with pytest.raises(TypeError, match="only positional argument"):
        cross(ds, y)
    with pytest.raises(TypeError, match="@module.function"):
        lib.twice(ds)

    @lib.function
    def scale(x: Array[f64, "station", "time"], by: f64 = 3.0): ...
    np.testing.assert_array_equal(scale(ds).values, 3.0 * x.values)


# ---- refusals

def test_refused_arrays(lib, cross):
    stacked = x.stack(both=("station", "time"))
    with pytest.raises(TypeError, match="argument `arg0`: dimension `both` has a MultiIndex"):
        lib.twice(stacked)
    with pytest.raises(TypeError, match=r"argument `arg0` has element type datetime64\[ns\]"):
        lib.twice(x.time)
    with pytest.raises(TypeError, match="argument `y` has element type object"):
        cross(x, y.astype(object))
    with pytest.raises(TypeError, match=r"argument `x` is a float64 array, not float32: convert it with .astype"):
        cross(x.astype("float32"), y)
    with pytest.raises(TypeError, match="argument `x` is a DataArray, and Type"):
        lib.function(name="twice")(_typed)(x[0])
    gap = y.copy()
    gap[1, 2] = np.nan
    with pytest.raises(blade.BladeError, match=r"BL8015.*`y`"):
        cross(x, gap)


def _typed(x: Type("Array<Float64 like Idx<n_x>>")): ...


def test_flags_and_counts_need_no_unit(ulib):
    @ulib.function(name="twice")
    def flags(x: Array[bool_, "station"]): ...
    with pytest.raises(blade.BladeCompileError):        # Blade does not add flags; the unit is not what is wrong
        flags(x[:, 0] > 0)

    @ulib.function(name="twice")
    def counts(x: Array[i64, "station"]) -> Array[i64, "station"]: ...
    with pytest.raises(TypeError, match="has no attrs"):
        counts(x[:, 0].astype(int))
    assert counts(with_unit(x[:, 0].astype(int), "1")).attrs == {"units": "1"}


def test_a_chunked_array_asks_for_compute(cross, monkeypatch):
    asks = pytest.raises(TypeError, match=r"argument `x` is a chunked.*\.compute\(\)")
    try:
        import dask  # noqa: F401
    except ImportError:         # what xarray says of a chunked array, without one
        monkeypatch.setattr(xr.DataArray, "chunks", property(lambda _: ((2, 2), (7,))))
        with asks:
            cross(x, y)
    else:
        with asks:
            cross(x.chunk(time=2), y)


def test_xarray_is_imported_only_for_its_own_objects():
    code = ("import sys, numpy as np, blade\n"
            f"m = blade.load({str(HERE / 'labelled.blade')!r})\n"
            "assert m.axpy(2.0, np.ones(3), np.ones(3))[0] == 3.0\n"
            "assert 'xarray' not in sys.modules\n")
    done = subprocess.run([sys.executable, "-c", code], cwd=HERE.parent, stdin=subprocess.DEVNULL, capture_output=True, text=True)
    assert done.returncode == 0, done.stderr

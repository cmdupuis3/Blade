# Setting up the native tools

Status: built. How Blade finds the C++ compiler and the optional libraries, and how to configure them.
Tests: `blade test linalg` (the BLAS choice), `tests/SetupTests.fs`.

On Debian or Ubuntu (24.04 or later) everything but CUDA is

```bash
sudo apt install g++ libopenblas-dev liblapacke-dev libnetcdf-dev netcdf-bin libopenmpi-dev openmpi-bin clang
```

Building Blade needs only the .NET SDK. Running a Blade program also needs g++ with OpenMP. BLAS,
LAPACK, NetCDF, MPI, CUDA and clang are optional.

```bash
blade doctor           # what works, what is missing, and where each setting came from (--json)
blade setup            # save the settings now in the environment
```

`blade doctor` compiles, links and runs a small program for each tool. Finding a program on the path is
not enough: on Windows a second MinGW earlier on the path lets `g++` start and then fail without a
message.

Some versions of g++ compile right programs wrongly, and Blade passes them a flag against it: g++ 15 and later
(`-fno-tree-forwprop`), and 15.0 to 15.2, the default of Ubuntu 26.04 (`-ffp-contract=on`). `blade doctor` names
the flags in its g++ row, and `BLADE_GCC_PERM_GUARD=off` drops them.

## Settings

The [knob registry](../reference/knobs.md) lists which settings support
`blade.toolchain.json` beside the compiler. `BLADE_TOOLCHAIN_FILE` selects another path.
Environment variables take precedence. An environment-only setting such as
`BLADE_FP_REPRO` has no effect in the file. Blade warns when it reads such a key.
Use a JSON object with unique keys and string values. Setup refuses malformed files
and replaces a valid file only after checking the requested configuration.

## BLAS and LAPACK

Without a configured library Blade writes its own loops. The first of these that applies is used:

| Set | Meaning |
|---|---|
| `BLADE_BLAS=0` | no library |
| `BLADE_BLAS_LINK`, with `BLADE_BLAS_INCLUDE`, `BLADE_LAPACK_LINK`, `BLADE_LAPACK_INCLUDE` as needed | exactly these link inputs and include folders; for MKL or BLIS |
| `OPENBLAS_DIR` | an OpenBLAS installation folder |
| `BLADE_BLAS=1` | `-lopenblas` from the system's own folders, and on Linux `-llapacke` where the distribution ships it apart |

With the explicit form LAPACK is used only if `BLADE_LAPACK_LINK` is also set, since some BLAS libraries
come without it. For MKL set `BLADE_BLAS_FLAVOR=mkl`, because its headers have other names.

`BLADE_BLAS_PREFER` decides who computes what both Blade and the library can: `native`, `library`, or
automatic, which prefers the library only when it is MKL. `--blas-prefer native|library|auto` sets it for
one command, and says so when no library is on. `blade plan` names the choice.

`blade setup` can configure the library for you:

| Command | What it does |
|---|---|
| `blade setup --blas=source` | downloads OpenBLAS at the version in `deps.json` and builds it. Needs git and make, and gfortran for LAPACK |
| `blade setup --blas=prebuilt --blas-dir DIR` | uses an existing OpenBLAS. `--blas-link` and the options beside it do the same for another library |
| `blade setup --blas=system` | uses the one from the package manager |
| `blade setup --blas=none` | removes the BLAS settings |

It tests a configuration as `doctor` does before saving it, and saves nothing that fails.

## Shared libraries and MPI outside Windows

A program linked against a library in `OPENBLAS_DIR` or `NETCDF_DIR` records that folder, so it runs
without `LD_LIBRARY_PATH`. MPI's compile and link flags come from `mpicxx -show`, so the `mpicxx` on the
path decides which MPI is used.

## Why it is this way

- The setup logic is in the compiler, not in shell scripts, because one version then serves every
  system. .NET is there before any other tool is.
- What differs between systems, such as library names and link flags, is data in `src/Platforms.fs`.
- The interpreter calls the same C math library as compiled programs on that system. Their results are
  compared bit for bit on one machine, not between machines.

## Not built

- The `--minimal`, `--default` and `--full` presets of `blade setup`. NetCDF, MPI and CUDA are checked
  but not installed.
- The heavy CI lanes on Linux. The smoke sample compiles and runs there on every push; the full suite,
  the differentials and the providers run on Windows only.
- The private spool (`BLADE_PRIVATE_SPOOL`) and the external sort on it, on macOS.

# zarr_stores/

The Zarr stores that tests load from the checkout. They are tracked, and no test
run writes them:

- `zarr_segments` (ten cells, chunks of four) and `zarr_strm`, read by the
  `optimize` and `private-memo` blocks;
- `zarr_null_dim_v2`, a v2 store whose `_ARRAY_DIMENSIONS` holds a JSON null,
  read by the `zarr` block.

`blade test zarr` writes every other store it needs, itself, at the start of the
section that reads it, with `ZarrProvider.ZarrWrite`. Those live outside the
tracked tree, twice each, because the same relative path string is baked into
the Blade sources and must resolve from two working directories:

- `generated_cpp_tests/zarr_stores/<store>`, from the **compiler's** cwd, for
  the metadata loads (`z.load("...")`) and static folds;
- `generated_cpp_tests/generated_cpp_tests/zarr_stores/<store>`, from the **test
  executable's** cwd, for the run-time reads; the `*_out` stores the compiled
  programs write land there too.

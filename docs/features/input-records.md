# Inputs and run records

Status: built. What a program read, and under which settings it ran. Tests: `blade test run-record`.

## What a program will read

`blade plan prog.blade` ends with every input: its name, file, element type, axes and units. An input is
recorded in one of two ways:

- **by content**: read at compile time (`let static`). Its hash is kept, because the values are in the
  executable;
- **by version**: read when the program runs. Its size and date are recorded, not its contents.

If a NetCDF file read at run time no longer has the shape it had at compile time, the program stops
before reading it (BL8012). A file with the same shape but another grid is not noticed; Icechunk stores are the
exception ([icechunk.md](icechunk.md)).

## What happened in a run

```powershell
blade run prog.blade --run-record out.json
```

`BLADE_RUN_RECORD=<path>` does the same for a compiled program. At exit it writes one JSON file:

- whether the run succeeded, or the code and message it stopped with;
- the executable, its compiler and the Blade version;
- the settings that affect results: processor target, rounding, order of folds, libraries used;
- the random generator, if the program draws;
- each input, with the size and date found.

The record makes a run possible to repeat. It does not promise the same bits on another machine.

## Not built

- Keys and streams of random draws in the record.
- A path chosen when the program starts. Store paths are text in the program.
- Saving a recursive computation part-way and resuming it. The step number, the rows still needed and the
  input list are all known, so what is missing is the format and a safe way to replace the last save.

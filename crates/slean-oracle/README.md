# slean-oracle

Every compatibility claim in slean is checked against the reference Lean, the official
Lean v4.36.0 release, with one command:

```
cargo xtask oracle <corpus> [--mode kernel|elab|decls] [--filter S] [--slean BIN]
```

It runs the reference and slean on every item of the corpus, on all cores, and prints a table
of passes, failures and declines, the reasons slean declined, and an explanation of every
failure (a diff of the output, a wrong verdict, the first differing subterm of a declaration).
The full report is written as JSON to `<work-dir>/reports/<corpus>-latest.json`; `--baseline
<report.json>` lists the items that passed there and do not pass now, and fails if there are
any.

Results are cached under the hash of everything they depend on (the reference toolchain or the
slean binary, and every input file), so a second run only checks what changed. The work
directory (sources, exports, caches, logs) is `$SLEAN_ORACLE_DIR`, or `~/.cache/slean-oracle`.
Commands that download (git, Mathlib's cache) need the proxy variables on the command line on
machines behind a proxy.

## Corpora

`cargo xtask oracle list` lists them.

| Corpus | Items | Modes |
|---|---|---|
| `lean-tests` | Lean v4.36.0's own test suite (`tests/`, `doc/examples`), run by its own scripts: elab, elab_fail, elab_bench, compile, compile_bench, docparse, server, server_interactive, misc, misc_dir, pkg, and Lake's tests | elab |
| `arena` | the Lean Kernel Arena's tests, exports built like the arena's `lka.py` does; `--full` adds the real-world projects (Mathlib, cslib, …) | kernel |
| `lean-core` | the toolchain's own library (Init, Std, Lean, Lake, …) exported with `leanexport` | kernel, decls |
| `lean-bench` | the programs of [lean-bench](https://github.com/vjeux/lean-bench) | elab, kernel, decls |

## Modes

- **kernel**: `slean check <export.ndjson>` must give the expected verdict (exit code 0
  accepts, 1 rejects, 2 declines). The reference kernel (`leanchecker --from-export`) runs too,
  unless `--no-reference-kernel`.
- **elab**: the program under test is run by both sides and must behave the same. For Lean's
  test suite, slean runs as `lean`: a toolchain directory whose `bin/lean` is the slean binary
  (the rest links to the reference toolchain) is placed first on `PATH`, and the test passes
  when Lean's own script accepts slean's output. When the reference itself fails a test in this
  environment (network, the release's directory layout), slean passes when it fails the same
  way.
- **decls**: `slean export <modules> [-- <constants>]` (like the toolchain's `leanexport`,
  modules found through `LEAN_PATH`) must produce the same declarations as the reference
  export, compared declaration by declaration through structural hashes.

## What slean must do for the oracle

Documented in [`src/slean.rs`](src/slean.rs):
- a command that cannot handle its input prints `slean: unsupported: <reason>` on stderr and
  exits with code 2; the oracle reports it as declined, grouped by reason;
- when `SLEAN_TRACE` names a file, every invocation appends its arguments to it, so that a test
  that never ran slean (because Lake or a script ran another tool) is not counted as a pass.

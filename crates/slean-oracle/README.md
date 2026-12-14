# slean-oracle

Every compatibility claim in slean is checked against the reference Lean, the official
Lean v4.36.0 release, with one command:

```
cargo xtask oracle <corpus> [--mode kernel|elab|decls|oleans|edits] [--filter S] [--slean BIN]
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
Commands that download (git, Mathlib's cache, a curl built from source when the machine's is
too old for Lake's tests) need the proxy variables on the command line on machines behind a
proxy.

`cargo xtask oracle diff <a.ndjson> <b.ndjson>` compares any two exports declaration by
declaration and exits 1 if they differ; `cargo xtask oracle diff-builds <project> <build-a>
<build-b>` compares two build directories of a Lake project (every file, and the declarations
of differing `.olean` files). `cargo xtask perf` measures speed on the same items (see
[`src/perf.rs`](src/perf.rs) and the results in [`perf/`](../../perf)).

## Corpora

`cargo xtask oracle list` lists them.

| Corpus | Items | Modes |
|---|---|---|
| `lean-tests-smoke` | every 15th test of `lean-tests` (305), for quick checks | elab |
| `tc-unifier-traces` | the week-4 checkpoint: the 51 tests of `lean-tests` that trace type class resolution or the unifier (`trace.Meta.synthInstance…`, `trace.Meta.synthPending…`, `trace.Meta.isDefEq…`) | elab |
| `slean-tests` | slean's own dedicated Lean tests (`tests/lean/**/*.lean`: environment branching and realizations, restore rules, parser recovery), each `lean -o F.olean F.lean` in a fresh copy; output and .olean bytes compared | elab |
| `lean-tests` | Lean v4.36.0's own test suite (`tests/`, `doc/examples`), run by its own scripts: elab, elab_fail, elab_bench, compile, compile_bench, docparse, server, server_interactive, misc, misc_dir, pkg, and Lake's tests. The reference passes all 4563 (two Lake tests disabled upstream, which exit before running anything, are left out). | elab |
| `arena` | the Lean Kernel Arena's tests, exports built like the arena's `lka.py` does; `--full` adds the real-world projects (Mathlib, cslib, …). The reference's verdicts equal those of the arena's own `official` checker on all 272 default tests. | kernel |
| `lean-core` | the toolchain's own library (Init, Std, Lean, Lake, …) exported with `leanexport` | kernel, decls |
| `lean-bench` | the programs of [lean-bench](https://github.com/vjeux/lean-bench), with its Mathlib v4.36.0 project | elab, kernel, decls, oleans |
| `mathlib` | Mathlib v4.36.0 from its cache: the export of the whole library, and the whole closure checked from its `.olean` files (`olean/Mathlib`) | kernel, decls |
| `mathlib-slice` | the closure of `Mathlib.Order.Basic`, built by the reference's Lake; every Mathlib module of it compiled again on each side with Lake's own command line and setup file | elab (messages and outputs) |
| `mathlib-modules` | the same for all of Mathlib (built here first: hours) | elab (messages and outputs) |
| `grh` | lsernau/grh-lean's grh-compact ported to Mathlib v4.36.0 (once the port is in `corpora/grh-compact`): modules, the whole export | elab, kernel, decls |
| `heartbeats` | per-command heartbeat parity on a fixed sample: every 20th tests/elab file and lean-bench's core programs through [`data/heartbeat-driver.lean`](data/heartbeat-driver.lean), and the runtime track's probe | elab (heartbeats) |
| `edits` | edit replay on Lake projects: lean-bench's 42-module `LakeParallel`, the closure of `Mathlib.Order.Basic` | edits |

## Modes

- **kernel**: `slean check <export.ndjson>` must give the expected verdict (exit code 0
  accepts, 1 rejects, 2 declines). The reference kernel (`leanchecker --from-export`) runs too,
  unless `--no-reference-kernel`; its verdicts are reported in the arena's terms.
- **elab**: the program under test is run by both sides and must behave the same. For Lean's
  test suite, slean runs as `lean`: a toolchain directory whose `bin/` holds the slean binary
  as `lean` (and hard links to the reference's other programs, `lib/` linked to the
  reference's) is placed first on `PATH`, and the test passes when Lean's own script accepts
  slean's output. Where the reference fails a test, slean passes only by failing it the same
  way.
- **decls**: `slean export <modules> [-- <constants>]` (like the toolchain's `leanexport`,
  modules found through `LEAN_PATH`) must produce the same declarations as the reference
  export, compared declaration by declaration through structural hashes.
- **oleans**: the program is compiled by slean (as `lean`, or `lake build` with slean as
  `lean`), the constants of the `.olean` files it wrote are exported with the reference's
  `leanexport`, and the declarations must equal those of the reference's own build. With the
  reference `lean` passed as `--slean`, every item passes (the positive control).
- **edits**: random sequences of edits (add, edit, use and delete a declaration; edit its
  statement; insert blank lines; shift every declaration of a module; add an `open` or an
  instance; reverse a file's imports; rename a module; hand-written edits of real proofs and
  statements), each followed by an incremental build and a clean build in the same directory:
  exit codes, messages and every file of `.lake/build` (except Lake's `.trace` and
  `.log.json` files) must be equal, and a differing `.olean` is explained declaration by
  declaration. Also two clean builds with one thread and with the default number. slean
  builds with `slean build`, the reference side with Lake (whose results are the positive
  control). Files left in `.lake/build` by earlier builds (a renamed module's outputs) are
  counted, not compared: Lake leaves them too. Projects: lean-bench's 42-module
  `LakeParallel`, and the 368-module closure of `Mathlib.Order.Basic` (built with `CI=1`, as
  Mathlib's cache is, since `says` reads it), whose hand-written edits include a proof that
  stops realizing `Ne.eq_def` (which changes the module's public `.olean`).

Module items (`mathlib-slice`, and the grh corpus to come) compile one module of a Lake
project the way the reference's Lake compiled it: the command line its `.trace` records, the
same `--setup` file, outputs redirected to fresh files. The `--json` messages, the exit code
and every output (`.olean` with its `.server` and `.private` parts, `.ilean`, the C file) must
be equal on both sides, and the reference's must equal what its Lake build wrote.

## Heartbeats (information)

Heartbeats decide every `maxHeartbeats` error; PORT-DESIGN.md asks that slean never charge
more than Lean and be exact where Lean's tests assert a timeout. `cargo xtask oracle heartbeats`
elaborates each sample file command by command on both sides (`Lean.Elab.Frontend.processCommand`
with `leakEnv := true` as `lean file.lean` imports, `Elab.async` off, `IO.getNumHeartbeats` read
around that one call), five runs per side, and reports, never failing: per file "N commands, E
exact, A within ±1%, B within ±5%, total ×R, largest deviation", and one line over the sample.
Medians are compared, because some commands' heartbeats vary from run to run in the release
itself (task work charged to the main thread depending on timing): release against release, 10
runs per file, 57 of 187 files have commands that vary (676 of 5,663 commands; largest spread
3,050 heartbeats, tests/elab/grind_lint_misc.lean), so Lean's own heartbeat-budgeted outcomes
are not deterministic on those commands. Both sides run with `LEAN_BACKTRACE=0` and the same
number of environment variables (code that reads the whole environment charges heartbeats per
variable; the reference side gets padding variables in every corpus). Since task timing moves
heartbeats, the run refuses a busy machine (1-minute load above max(2, CPUs/8) at the start,
recorded in the report; `--busy-ok` overrides) and uses half the CPUs unless `-j` says
otherwise. The sample: every 20th file of tests/elab, four kernel-heavy ones, lean-bench's
core programs, the runtime track's `#hb` probe, and test files for ported code in
`corpora/ports/`.

## Quick checks and variants

- Choosing tests by the code a change reaches (PORT-DESIGN.md 5): `cargo xtask slean --coverage`
  builds a slean whose compiled Lean code records each function it enters (Lean's generated C
  with `-fsanitize-coverage=func,trace-pc-guard,pc-table`, hooks in crates/slean-coverage; its
  own target directory and toolchain, `target/slean-coverage-toolchain`). `cargo xtask oracle
  coverage --slean target/slean-coverage-toolchain/bin/lean` runs Lean's tests with it, each
  test's processes writing their reached functions to the test's own directory, and builds the
  index: for each Lean module, the tests that enter any of its compiled functions, minus what
  every process reaches (the functions of a baseline that only starts, imports `Init`, imports
  `Lean` and starts Lake: module initializers and the import path); `--index-only` rebuilds the
  index from the last run's files. Measured at a92eef2: 4,562 of 4,563 tests write coverage;
  2,027 modules are reached beyond the baseline, by a median of 114 tests (612 modules by at
  most 50; Lean.Elab.Deriving.SizeOf 27, Lean.Elab.Tactic.Omega.Frontend 570, the unifier and
  type class resolution by almost all). Then any
  corpus of Lean's tests takes `--affected Lean.Meta.SynthInstance,Lean.Elab.Deriving.*` (module
  names, a trailing `*` for a prefix) or `--affected-by origin/main` (the Lean files named in the
  comments of the Rust files changed since that revision) and runs only those tests, at most
  `--affected-max` (300) of them: those reaching the most of the modules' functions. The index
  is of the code before the port: rebuild it when Lean's code moves, not for each port.
- `lean-tests-smoke`: every 15th test of Lean's suite (305 of 4563, from every directory), about
  four minutes on 40 cores; the full `lean-tests` stays the landing bar.
- `--variant KEY=VALUE` (repeatable) with `--variant-base KEY=VALUE`: runs the corpus with the
  base environment and with the variant (both fresh), compares each with the reference, and
  fails on the variant's regressions against the base; `--variant-log jit` /
  `aot` (a `SLEAN_LOG` area) gives the variant a fresh log and fails when it logged no success, so a native
  path that silently stayed off cannot pass.
- `--images`: import images off, saved to a fresh directory, then loaded from it
  (each item's slean processes log to a `SLEAN_LOG=image` file of their own: an item that saved an
  image must hit it when run again), each compared with the reference and with
  images off.
- `port-progress --rate-since <unix>`: the share of Lean's implementation ported, and per agent
  the ports, Lean code lines ported and lines per hour since that time (a port counts from the
  first commit naming its module; partial ports by their share of real entry points). The perf
  README's port section shows the last 24 hours.

## Rust ports of Lean's implementation

slean replaces Lean's Lean-written implementation module by module (PORTING.md). The oracle
checks each port on its own and counts what is ported:
- `--rust <all|none|modules>` runs slean with exactly those ports switched in
  (`SLEAN_RUST`); `--rust each` runs the corpus once with every port off, then once per port
  alone, and lists each port's regressions against the run with every port off (any
  regression fails);
- `--rust-check <all|modules>` runs the Lean original and the Rust port side by side at
  every call (`SLEAN_RUST_CHECK`) and reports the mismatches by module and function (any
  mismatch fails); `--crosscheck` does the same for the C++ replacements
  (`SLEAN_CROSSCHECK`, which aborts on the first difference);
- `cargo xtask oracle port-progress` prints the share of Lean's implementation (the lean4
  sources outside `Init` and `Std`, 210,446 code lines in 1,424 modules at v4.36.0) that
  `slean --slean-ported` reports as replaced, by area; `cargo xtask perf` records it with each
  run in [`perf/`](../../perf).

## What slean must do for the oracle

Documented in [`src/slean.rs`](src/slean.rs):
- a command that cannot handle its input prints `slean: unsupported: <reason>` on stderr and
  exits with code 2; the oracle reports it as declined, grouped by reason;
- when `SLEAN_INTERNAL_TRACE` names a file, every invocation appends its arguments to it, so that a test
  that never ran slean (because Lake or a script ran another tool) is not counted as a pass.

# slean-oracle

Every compatibility claim in slean is checked against the reference Lean, the official
Lean v4.37.0 release (this branch's), with one command:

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
declaration and exits 1 if they differ; `cargo xtask oracle diff-builds
<before>[,<before>…] <after>[,<after>…]` holds what builds of the same sources wrote together, output
by output (workspaces with their packages, toolchains or build directories): it names what
differs after the change and in what, and, with several builds on a side, what varies from build
to build anyway (spec 040 FR110). `cargo xtask perf` measures speed on the same items (see
[`src/perf.rs`](src/perf.rs) and the results in [`perf/`](../../perf)).

## Corpora

`cargo xtask oracle list` lists them.

| Corpus | Items | Modes |
|---|---|---|
| `lean-tests-smoke` | every 15th test of `lean-tests` (331), for quick checks | elab |
| `growth` | each kind of text, declaration, term, program and proof at a size and at twice that, and Lean's own benchmarks: whether slean's time grows as the reference's does (FR121) | elab (exit status, time) |
| `tc-unifier-traces` | the week-4 checkpoint: the 51 tests of `lean-tests` that trace type class resolution or the unifier (`trace.Meta.synthInstance…`, `trace.Meta.synthPending…`, `trace.Meta.isDefEq…`) | elab |
| `slean-tests` | slean's own dedicated Lean tests (`tests/lean/**/*.lean`: environment branching and realizations, restore rules, parser recovery), each `lean -DmaxErrors=0 -o F.olean F.lean` in a fresh copy; output and .olean bytes compared | elab |
| `lean-tests` | Lean's own test suite at the branch's release, v4.37.0 (`tests/`, `doc/examples`), run by its own scripts: elab, elab_fail, elab_bench, compile, compile_bench, docparse, async/{elab,compile,compile_bench}, deprecated/elab, server, server_interactive, misc, misc_dir, pkg, markdown_conformance, bench/vcgen, verif (its proofs checked, as Lean's CI runs it), and Lake's tests. The reference passes all 4952 (two Lake tests disabled upstream, which exit before running anything, are left out). | elab |
| `arena` | the Lean Kernel Arena's tests, exports built like the arena's `lka.py` does; `--full` adds the real-world projects (Mathlib, cslib, …). The reference's verdicts equal those of the arena's own `official` checker on all 272 default tests. | kernel |
| `lean-core` | the toolchain's own library (Init, Std, Lean, Lake, …) exported with `leanexport` | kernel, decls |
| `lean-bench` | the programs of [lean-bench](https://github.com/vjeux/lean-bench), with its Mathlib v4.37.0 project (`mathlib-v4.37.0`) | elab, kernel, decls, oleans |
| `mathlib` | Mathlib v4.37.0 from its cache: the export of the whole library, and the whole closure checked from its `.olean` files (`olean/Mathlib`) | kernel, decls |
| `mathlib-slice` | the closure of `Mathlib.Order.Basic`, built by the reference's Lake; every Mathlib module of it compiled again on each side with Lake's own command line and setup file | elab (messages and outputs) |
| `mathlib-modules` | the same for all of Mathlib (built here first: hours) | elab (messages and outputs) |
| `grh` | lsernau/grh-lean's grh-compact ported to Mathlib v4.37.0 (once the port is in `corpora/grh-compact`): modules, the whole export | elab, kernel, decls |
| `heartbeats` | per-command heartbeat parity on a fixed sample: every 20th tests/elab file and lean-bench's core programs through [`data/heartbeat-driver.lean`](data/heartbeat-driver.lean), and the runtime track's probe | elab (heartbeats) |
| `edits` | edit replay on Lake projects: lean-bench's 42-module `LakeParallel`, the closure of `Mathlib.Order.Basic` | edits |

## Modes

- **kernel**: slean's `leanchecker --from-export <export.ndjson>` must give the expected verdict (exit code 0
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

Heartbeats decide every `maxHeartbeats` error; slean must never charge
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

- `lean-tests-smoke`: every 15th test of Lean's suite (331 of 4952, from every directory), about
  four minutes on 40 cores; the full `lean-tests` runs on `main` all the time, and a release waits for it (spec 004 FR82).
- `--variant KEY=VALUE` (repeatable) with `--variant-base KEY=VALUE`: runs the corpus with the
  base environment and with the variant (both fresh), compares each with the reference, and
  fails on the variant's regressions against the base; `--variant-log jit` /
  `aot` (a `SLEAN_LOG` area) gives the variant a fresh log and fails when it logged no success, so a native
  path that silently stayed off cannot pass.
  (each item's slean processes log to a `SLEAN_LOG=image` file of their own: an item that saved an
  image must hit it when run again), each compared with the reference and with
  images off.

## What slean must do for the oracle

Documented in [`src/slean.rs`](src/slean.rs):
- a command that cannot handle its input prints `slean: unsupported: <reason>` on stderr and
  exits with code 2; the oracle reports it as declined, grouped by reason;
- when `SLEAN_INTERNAL_TRACE` names a file, every invocation appends its arguments to it, so that a test
  that never ran slean (because Lake or a script ran another tool) is not counted as a pass.

**ID**: `041-corpus` · **Created**: 2026-12-11 · **Status**: Active · **Decider**: vjeux · **Owner**: perf-corpus-lake · **Builds on**: spec 001, spec 005, spec 031, spec 040

# Real-world corpus: Lean packages built end to end

> The key words **MUST**, **MUST NOT**, **SHOULD**, **SHOULD NOT** and **MAY** are to be interpreted as described in RFC 2119 and RFC 8174 when, and only when, they appear in capitals.

## Intent

Lean's tests, lean-bench and Mathlib show slean's compatibility and speed on code Lean's developers wrote. Real projects use more: Lake configurations of every kind, FFI, code generation, tactic frameworks, documentation tools, SMT and SAT back ends. `cargo xtask corpus` builds pinned public packages that target Lean v4.36.0 end to end, once with the reference toolchain and once with slean's, from the same prepared state, and compares what a user sees: the exit code, the build's messages, every file the build writes, and how long it takes and how much memory it needs (spec 002 DEC-9: the `perf-corpus-lake` track's corpus verifier).

## Terms

- **Package**: a public Git repository at a pinned commit, with an optional workspace subdirectory, build targets, modules to rebuild and environment.
- **Tier**: a manifest of packages under `corpus/`: `smoke` (`v4.36-tier1.json`), `reservoir` (`v4.36-reservoir.json`), `mega` (`v4.36-mega.json`); `--manifest` names any other.
- **Prepared tree**: the package's checkout after the reference's Lake resolved its dependencies, with Mathlib's cache fetched when Mathlib is a dependency, a slice's module outputs removed, and Lake's compiled configurations removed.
- **Outputs**: the files a build created, changed or deleted in its copy of the prepared tree.

## Requirements

- **FR1 — Pinned public manifests.** Every manifest entry MUST name an HTTPS URL on a public code host and a full 40-hex commit, and a workspace subdirectory inside the repository; the runner MUST refuse a manifest that breaks this. `corpus import` MUST make a manifest only from entries with a full commit and a public URL.
- **FR2 — One prepared state for both sides.** A package MUST be prepared once with the reference's Lake, and each side MUST build a copy-on-write copy of the prepared tree at the same absolute path, with the same environment but for the side's toolchain first on `PATH` and slean's own switches, padded so both sides have as many variables of their own (spec 040 FR7), and the same worker-thread count (`LEAN_NUM_THREADS`).
- **FR3 — Outputs compared byte for byte.** The runner MUST compare, between the sides, the set of outputs and each output's contents; the only normalization MUST be the side's toolchain directory and the build tree's path in Lake's traces and JSON files. The marker slean writes into a package's build directory after unpacking a downloaded build archive (`.slean-archive`, spec 031 FR18: the archive's native code removed) is not an output.
- **FR4 — Messages as Lake prints them.** The exit codes MUST be equal and the build's messages MUST be equal after replacing the toolchain and build-tree paths, dropping job counters and times, and sorting Lake's job blocks (a job line with the message lines after it; Lake prints jobs as they finish); the total job count (without Lake's job computation, which Lake counts only when another job finished before it; when a log does not show that job, as without `-v`, totals one apart are its count) and the closing lines MUST be equal. Heartbeat counts are not compared (spec 001 FR5, DEC-4): numbers in a line that mentions heartbeats are masked (in the build's messages and in the logs its trace files keep), and a block that differs only there is a note.
- **FR5 — One verdict per package.** Each package MUST get exactly one verdict: identical (both succeeded with equal messages and outputs), same-failure (both failed with equal exit codes, messages and outputs), differs (with the differences listed), timeout, or not-prepared (with the reason). A reference failure MUST NOT be reported as a slean failure.
- **FR6 — Timing as spec 005 says.** Each build MUST record its wall time, CPU time, the peak RSS of its largest process and its major page faults; with `--rounds N` the sides MUST run interleaved, and the fastest run without major faults counts. A speedup MUST be reported only for identical or same-failure packages, computed from the recorded runs.
- **FR7 — Reports from data.** The runner MUST write a JSON report holding every run's raw data and a Markdown table computed from it, rewritten after each package, without hostnames or home paths.
- **FR8 — Bisection to a port.** `corpus bisect <report> --package P` MUST compile each module whose outputs differ again with the command line its reference trace records, in a copy of the reference build tree at the path the builds ran in, by the reference (whose outputs must be its build's, else the module is skipped as not deterministic), by slean with every port, by the reference again single-threaded (`-j1`) and twice more (a module whose slean outputs the reference itself produces is within the reference's range, spec 001 FR9), by the reference with raised heartbeat limits (a module whose slean outputs it then produces exactly is heartbeat-dependent, spec 001 DEC-4, and reported apart from real differences), and by slean with none (a module still differing with none is reported as not a port's), and then search the Rust ports by groups down to single modules (spec 040 FR21), confirming each culprit with every other port on. For each culprit it then names the entry points whose results differ from Lean's (`SLEAN_RUST_CHECK` with the other culprits off) and says whether keeping Lean's results gives the reference's outputs. `corpus olean-diff A B` MUST print the objects two builds of a module differ in, decoded (a `Name` in full), each with its chain of referrers. A compilation that runs past `--compile-timeout` or fails counts as differing (a configuration that hangs does not restore the reference's outputs). With `--keep-check-logs DIR` it keeps each culprit's check log (with `SLEAN_RUST_CHECK_VERBOSE`: where each differing result or state differs). A traced command that reads the runner's per-run toolchain copy (a plugin such as Lake's shared library) is moved to the bisection's own copy, recreated for the side that compiles (never the run's, which may still be building with it); a reference recompile that fails is reported with its output.
- **FR9 — No-op rebuilds.** Each successful build MUST be followed by `lake build` again in the same tree, timed like the build; its exit code and the files it writes (a no-op rebuild writes none) MUST be compared between the sides, and its speedup, from each side's fastest no-op rebuild, reported only for agreeing packages.
- **FR10 — Benchmarks of one command.** `corpus bench` MUST run one command in one tree with each given toolchain (its `bin/` first on `PATH`, the build environment of FR2), alternating their order every round, fail on a nonzero exit, and report each toolchain's minimum, median and maximum wall time and its peak RSS.
- **FR11 — A package's own golden tests.** `corpus golden --side TREE=TOOLCHAIN… [--golden-cwd D] [--golden-tests T] -- CMD…` MUST run, in each side's build tree, every `D/T/*.in` that has a `*.expected.out` (in bytewise name order) through `CMD` in `D` (its program from the side's toolchain `bin/` when it names no directory), the input on stdin, stdout and stderr into one file, with the side's toolchain `bin/` first on `PATH`, as a package's own test script runs them (the REPL's `test.sh`); and report each side's output against the expected one and the sides' outputs against each other, byte for byte.
- **FR14 — Finishing a tier with a newer toolchain.** `corpus run --resume REPORT --resume-any` MUST reuse REPORT's identical results even when another slean made them, each with a note naming that slean, and build every other package again.
- **FR15 — Disk guard.** `corpus run` MUST stop before a package when the file system holding the cache has less than `--min-free-gb` (default 40) free, with its report written so that `--resume` continues (a full disk stalls every process on a shared machine, Dec 12).
- **FR16 — Slices of very large packages.** `corpus slice MANIFEST --out MANIFEST [--max-modules N] [--slice-targets K]` MUST give each package without targets whose default library layout (a root `X.lean` with `X/` beside it) has more than N modules (default 1500) K module targets (default 40) spread evenly over its sorted modules, each built with its import closure, with a note saying so (the law tier: lexifina/lean-us-law has 84,152 modules, about 23 hours per side).
- **FR12 — Packages on another Mathlib.** A workspace whose `lake-manifest.json` locks a Mathlib revision other than v4.36.0's MUST be moved to Mathlib v4.36.0 before it is prepared, so that both sides use the Mathlib cache that matches the toolchain they build with: Mathlib and every dependency Mathlib v4.36.0's manifest lists take that manifest's revisions, the ones the workspace lacks are added as inherited entries, and the workspace's own sources are untouched. The report MUST say so. A workspace that depends on Mathlib and whose `lean-toolchain` names another version gets v4.36.0's written there before Mathlib's cache is fetched (the cache tool refuses a mismatch; both sides build with v4.36.0 regardless).
- **FR13 — Tiers from repository lists.** `corpus import-repos (--from-page URL | FILE) --out MANIFEST` MUST take the GitHub repositories a page or file links (once each), pin each one's default branch head, record the `lean-toolchain` and the Mathlib revision it declares, find its Lake project (the root, else the shallowest lakefile outside `.lake`), write the repositories that have one as a tier, and print how many repositories declare each toolchain and which were left out and why.

## Verification plan

| Req | Verification | Level |
|---|---|---|
| FR1 | `manifests_pin_public_commits`; `checked_in_tiers_are_valid`; `import_keeps_verified_pinned_entries` | unit |
| FR2 | `both_sides_build_in_the_same_environment`; `preparing_removes_configs_and_slice_outputs`; `xtask corpus` | unit, corpus |
| FR3 | `archive_markers_are_not_outputs`; `outputs_are_what_the_build_wrote`; `xtask corpus` | unit, corpus |
| FR4 | `logs_are_compared_as_lake_prints_them` | unit |
| FR5 | `verdicts_tell_failures_apart` | unit |
| FR6 | `speedups_come_from_the_best_clean_runs_of_agreeing_packages` | unit |
| FR7 | `reports_are_computed_from_the_runs` | unit |
| FR8 | `bisection_replays_the_traced_compilation`; `xtask corpus` | unit, corpus |
| FR9 | `noop_rebuilds_are_timed_for_agreeing_packages`; `xtask corpus` | unit, corpus |
| FR10 | `bench_summaries_are_min_median_max`; `xtask corpus bench` | unit, corpus |
| FR11 | `golden_tests_compare_each_side_with_expected_and_each_other`; `xtask corpus golden` | unit, corpus |
| FR12 | `mathlib_retargeting_takes_the_v436_manifest_revisions`; `xtask corpus` (law tier) | unit, corpus |
| FR13 | `repository_lists_become_tiers_with_their_declared_versions`; `xtask corpus import-repos` | unit |
| FR14 | `xtask corpus run --resume … --resume-any` (reservoir tier) | corpus |
| FR15 | `xtask corpus run` (reservoir tier) | corpus |
| FR16 | `slices_pick_spread_modules_of_the_default_layout`; `xtask corpus slice` (law tier) | unit, corpus |

## Decision log

### DEC-1 — Same path, copy-on-write, one preparation

Both sides build at one path from one prepared tree, so paths in messages, traces and outputs agree without normalizing them, and both start from exactly the same dependencies and caches; copy-on-write copies (`cp --reflink`) make a copy of a tree holding Mathlib's 6 GB cache cost nothing until a build writes. Lake's compiled configurations are removed from the prepared tree so that each side elaborates every `lakefile.lean` itself and their `lakefile.olean` files are compared too. Each side's toolchain is likewise copied (copy-on-write) before its build to one path per package, the same in every run (a reference build cached by an earlier run then embeds the same path as a later slean build; per-run paths made bergmannjg/Regex's objects differ, Dec 12), so what a build embeds of the toolchain's path is the same on both sides (C objects compiled against `lean.h` carry its path in assertion strings: Verilean/sparkle's `.o`, `.a` and `.so` files differed by it alone, Dec 12). Rejected: preparing each side separately (dependency resolution would be compared rather than shared, and Mathlib's cache fetched twice per package), and normalizing paths in every output (an `.olean` difference could hide behind it). Dec 11, 2026.

### DEC-2 — Manifests in the repository

The tiers' manifests are checked in under `corpus/`, built from public data only (repository URLs, commits, Reservoir's v4.36.0 verification), so anyone can rerun a published corpus result; `corpus import` regenerates a manifest from a harvested package list. Dec 11, 2026.

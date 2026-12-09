**ID**: `004-gates` · **Created**: 2026-12-08 · **Status**: Active · **Decider**: vjeux · **Owner**: oracle · **Builds on**: spec 001, spec 003

# Landing gates and CI

> The key words **MUST**, **MUST NOT**, **SHOULD**, **SHOULD NOT** and **MAY** are to be interpreted as described in RFC 2119 and RFC 8174 when, and only when, they appear in capitals.

## Intent

Ten agents push to one branch. These gates keep `main` building and compatible, and make the checks themselves trustworthy. Each requirement here comes from a failure that happened on Dec 8: a broken workspace build, a regression hidden by the check mode, results reused from a stale cache, false .olean differences from paths.

## Requirements

- **FR1 — Main always builds.** Before every push, the author MUST rebase on `main` and pass formatting and a full workspace build of all targets, and the generated sources the pushed commits touch (inputs or outputs) MUST match their generators once regenerated (`cargo xtask gen-check`: lean-calls, the lean-abi views, the safe views and glue, the port exports, the grammar modules, the apply table), so that a clean checkout builds. CI MUST run the same checks plus the tests on every push, and a CI failure on main MUST reach the committer: `cargo xtask ci-watch` (run by `cargo xtask batch-check`) reports each place main went red with its failing tests and the commits since the last green run, whose owners fix forward or revert.
- **FR2 — The landing gate is small.** A port MUST land only after Lean's tests pass with the port switched on (plain mode). Check mode is a debugging tool, not part of the gate. lean-bench, Mathlib, the memory-error runs and ASan run after landing (FR6, spec 003 FR10), and their failures are fixed forward or reverted by the owner.
- **FR3 — Commit often, gate per batch.** Porters MAY commit and push as often as they like, with only FR1's checks. New ports stay switched off until their batch, thousands of Lean lines across whole groups of modules, passes FR2's gate once and is switched on. When the gate fails, they find the culprit by switching ported modules on one at a time (`SLEAN_RUST=<module>`).
- **FR4 — Cache keys cover every input.** A cached oracle result MUST be reused only when the key covers the binary, every `SLEAN_*`, `LEAN_*` and `LAKE_*` environment variable, the harness version and the normalization version. Changing how items run MUST change the key.
- **FR5 — Same paths on both sides.** The oracle MUST run the reference and slean at equal-length paths and substitute them before comparing bytes, since .olean files embed absolute paths.
- **FR6 — Mathlib regularly.** The full Mathlib comparison MUST run at least daily, and after each landed batch once it fits in about an hour.
- **FR7 — Timing on a quiet machine.** Timing measurements MUST refuse to start above a load threshold, and MUST record the load and major page faults of every run.
- **FR8 — Claims need evidence.** *(review)* A compatibility claim MUST cite an oracle run. A performance claim MUST cite same-machine before/after numbers in its commit message.
- **FR9 — Regressions get tests.** *(review)* A bug fix MUST land with a test cited from a spec's Verification plan.
- **FR10 — Specs are checked.** CI MUST run `cargo xtask spec-check`.
- **FR11 — Heartbeat differences are reported (enforcement deferred).** The oracle MUST report, per file and in aggregate, the commands where slean charges more or less than the reference on reference-stable commands, and the share of exact commands. Until spec 001 FR5's heartbeat phase, these reports MUST NOT fail an item (spec 001 DEC-4). Commands that vary in the reference are compared with its observed range and reported. A test whose only difference from the reference is a heartbeat count MUST be listed in `crates/slean-oracle/data/deferred-heartbeat.txt` and reported as deferred, not failed; a listed test failing for another reason still fails.
- **FR12 — Pushes are of committed work.** `cargo xtask pre-push` MUST refuse while any tracked file has uncommitted changes, staged or not, or an untracked Rust file exists (it is built when a module names it but never pushed), and MUST then build the rebased tree, so that a commit that took a pre-staged index along with it, or left a generated file behind, is refused before it reaches main.
- **FR13 — Pushes are confirmed.** Every push to main MUST go through `cargo xtask push`: it rebases on origin/main, runs `cargo xtask pre-push`, pushes, fetches and confirms the commit is on origin/main (`git merge-base --is-ancestor HEAD origin/main`), rebasing and retrying when git rejects the push because main moved (a retry after a clean rebase reruns only what the incoming commits can affect: formatting, the incremental build, spec-check, unsafe-report, and the generators both the pushed and the incoming commits touch), and it MUST exit non-zero unless the commit landed, so a rejected push is never reported as landed. Pushers take turns for the final step only: the full pre-push runs first, without a lock, on the tree rebased onto the current main; then the push holds a lock (the remote branch `push-lock`, with a 5-minute lease renewed every minute while held, released on exit or a signal, so a holder killed without releasing it frees it within 5 minutes) while it rebases again, runs the fast checks of what came in since, pushes and confirms, and the others wait for it. Inside the lock, a clean rebase whose incoming and pushed commits change unrelated crates (no crate on one side is the other side's or a dependency of it, transitively, by `cargo metadata`) and no manifest, lock file, toolchain file or lean-patches, and no generator sources that interact (a shared source of the generator on one side, or the same crate's per-crate sources such as its `ports.txt` on both: two crates' ports regenerate into their own `exports.rs`), needs no build: the push holds the lock for the rebase, `unsafe-report` (and `spec-check` when a side changed `specs/`) and the push. Every landed push prints its wait for the lock and its hold time and appends both to `target/push-log.tsv`. The append-only files every batch adds lines to (`porting/batches.tsv`, `crates/lean-abi-gen/calls.txt`, `calls-aux.txt`, each crate's `ports.txt`) merge by keeping both sides' lines (`.gitattributes` `merge=union`), so a rebase doesn't stop on them, and a rebase conflict confined to generated files (outputs of a gen-check generator whose header says "Generated by `cargo xtask`") takes main's side, reruns their generators over the merged inputs and continues, gen-check still checking the result.
- **FR14 — Quick Rust answers.** `cargo xtask ra` MUST keep one rust-analyzer server running per worktree (the first request starts it; later requests reuse it through `target/ra/ra.sock`) and answer `ra diag <file>` with rust-analyzer's diagnostics for the file (pulled, syntax and semantics, without `cargo check`), and `ra sig <path>` / `ra refs <path>` with the hover (signature and documentation) or the references of the item the path names, as rust-analyzer resolves it from a host file's scope (`--in <file>`, default `crates/slean-lake/src/lib.rs`). `cargo xtask decl-sigs` MUST print, for each named declaration, the symbol a call links against: an `extern`'s C entry (`IO.FS.realPath` is `lean_io_realpath`; no `l_IO_FS_realPath` exists), else the mangled name, and flag a symbol that no static library under `--lib` defines (an `@[export]` declaration such as `Lean.enableInitializersExecution`, `lean_enable_initializer_execution` in C, or a lean.h inline such as `lean_st_ref_set`), which would otherwise fail only at the final link.

## Verification plan

| Req | Verification | Level |
|---|---|---|
| FR1 | `xtask pre-push`; `generators_are_selected_by_the_paths_a_push_changes`; `grammar_modules_come_from_the_file_headers`; `xtask gen-check`; `ci_reports_where_main_went_red`; `xtask ci-watch`; `ci cargo build --workspace --all-targets`; `ci cargo fmt --all --check`; `ci cargo test --workspace` | unit, CI |
| FR2 | `landing_gate_is_plain_mode_with_check_mode_opt_in`; `oracle lean-tests` (with --landing-gate); `mathlib_runs_every_few_batches_and_hours`; `xtask batch-check` | unit, integration |
| FR3 | `oracle lean-tests-smoke`; `oracle coverage` | integration |
| FR4 | `key_parts_are_length_prefixed`; `cache_keys_cover_the_environment_and_the_harness_version` | unit |
| FR5 | `byte_comparison_is_path_independent` | unit |
| FR6 | `oracle mathlib-modules` | corpus |
| FR7 | `busy_check_refuses_a_loaded_machine`; `xtask perf` | unit |
| FR8 | `review: commit messages of performance changes carry same-machine numbers` | review |
| FR9 | `review: each fix's commit names the spec requirement its test protects` | review |
| FR10 | `ci cargo xtask spec-check`; `spec_check_parses_a_spec`; `spec_check_rejects_what_the_rules_forbid` | CI, unit |
| FR11 | `a_one_heartbeat_overcharge_on_a_stable_command_is_reported`; `stable_commands_exact_varying_within_range`; `deferred_heartbeat_items_do_not_block`; `oracle heartbeats` | unit, integration |
| FR12 | `pre_push_refuses_a_staged_index`; `pre_push_refuses_untracked_rust_sources`; `xtask pre-push` | unit, CI |
| FR13 | `a_push_is_landed_only_when_on_origin_main`; `a_rejected_push_rebases_and_lands`; `the_push_lock_serializes_pushers`; `append_only_files_merge_by_keeping_both_sides`; `a_conflict_in_generated_files_only_is_regenerated`; `a_retry_builds_only_when_the_two_sides_are_related`; `concurrent_pushes_release_their_own_locks`; `generators_are_selected_by_the_paths_a_push_changes`; `xtask push` | unit |
| FR14 | `the_probe_points_at_the_last_segment`; `decl_sigs_name_an_externs_c_symbol`; `xtask ra` | unit |

## Decision log

### DEC-1 — Why these gates

Each requirement answers a failure seen in practice: a commit made over a staged index broke the build (FR1, FR12); a port that passed only check mode crashed in plain mode, because check mode keeps the original's results (FR2); cached results outlived a change to how items run (FR4); .olean comparisons failed on embedded absolute paths (FR5). Dec 8, 2026.

### DEC-2 — Heartbeat differences are reported, not enforced

Heartbeat parity is deferred until after the port (spec 001 DEC-4), so FR11 reports differences and never fails an item. A test whose only difference from the reference is a heartbeat count or a timeout is listed in `crates/slean-oracle/data/deferred-heartbeat.txt` and reported as declined, "deferred: heartbeat". A listed test that fails for another reason still fails, and one that passes is reported for removal from the list. Dec 8, 2026.

### DEC-3 — Throughput first

vjeux, Dec 8: "Please reduce the amount of checks you are doing. Prioritize throughput." The landing gate is FR2's: a full build, Lean's tests in plain mode, and check mode on the coverage-selected tests. Everything slower runs after landing on the oracle, and a failure there costs a fix-forward or a revert rather than every batch's time. Sabotage and positive controls are run when a new kind of check or harness is introduced, not for each port. Then: "This is way too slow. Agents can convert thousands of lines at once. Why are we doing 50 lines + 25min of tests", hence FR3's batches of thousands of lines, and "This is fine to make frequent commits, but don't pay the gate all the time", hence commits without the gate while new ports stay switched off. Asked for ways to go faster, he took check mode out of the gate ("3 yes"), so the gate is the build and Lean's tests in plain mode. Dec 8, 2026.

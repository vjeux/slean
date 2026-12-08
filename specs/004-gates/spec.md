**ID**: `004-gates` · **Created**: 2026-12-08 · **Status**: Active · **Decider**: vjeux · **Owner**: oracle · **Builds on**: spec 001, spec 003

# Landing gates and CI

> The key words **MUST**, **MUST NOT**, **SHOULD**, **SHOULD NOT** and **MAY** are to be interpreted as described in RFC 2119 and RFC 8174 when, and only when, they appear in capitals.

## Intent

Ten agents push to one branch. These gates keep `main` building and compatible, and make the checks themselves trustworthy. Each requirement here comes from a failure that happened on Dec 8: a broken workspace build, a regression hidden by the check mode, results reused from a stale cache, false .olean differences from paths.

## Requirements

- **FR1 — Main always builds.** Before every push, the author MUST rebase on `main` and pass formatting and a full workspace build of all targets. CI MUST run the same checks plus the tests on every push.
- **FR2 — Ports land on both modes.** A port MUST land only after Lean's tests and lean-bench pass with the port switched on (plain mode) and in check mode. Check mode keeps the original's results, so it alone can hide a crash.
- **FR3 — Smoke while writing, full before landing.** Porters SHOULD run the smoke corpus, or the tests coverage selects for the changed modules, while writing. Before landing they MUST run the full gate of FR2.
- **FR4 — Cache keys cover every input.** A cached oracle result MUST be reused only when the key covers the binary, every `SLEAN_*`, `LEAN_*` and `LAKE_*` environment variable, the harness version and the normalization version. Changing how items run MUST change the key.
- **FR5 — Same paths on both sides.** The oracle MUST run the reference and slean at equal-length paths and substitute them before comparing bytes, since .olean files embed absolute paths.
- **FR6 — Mathlib regularly.** The full Mathlib comparison MUST run at least daily, and after each landed batch once it fits in about an hour.
- **FR7 — Timing on a quiet machine.** Timing measurements MUST refuse to start above a load threshold, and MUST record the load and major page faults of every run.
- **FR8 — Claims need evidence.** *(review)* A compatibility claim MUST cite an oracle run. A performance claim MUST cite same-machine before/after numbers in its commit message.
- **FR9 — Regressions get tests.** *(review)* A bug fix MUST land with a test cited from a spec's Verification plan.
- **FR10 — Specs are checked.** CI MUST run `cargo xtask spec-check`.
- **FR11 — Heartbeat differences are reported (enforcement deferred).** The oracle MUST report, per file and in aggregate, the commands where slean charges more or less than the reference on reference-stable commands, and the share of exact commands. Until spec 001 FR5's heartbeat phase, these reports MUST NOT fail an item (spec 001 DEC-6). Commands that vary in the reference are compared with its observed range and reported. A test whose only difference from the reference is a heartbeat count MUST be listed in `crates/slean-oracle/data/deferred-heartbeat.txt` and reported as deferred, not failed; a listed test failing for another reason still fails.
- **FR12 — Pushes are of committed work.** `cargo xtask pre-push` MUST refuse while any tracked file has uncommitted changes, staged or not, and MUST then build the rebased tree, so that a commit that took a pre-staged index along with it (Dec 8: a staged `git mv` rode along with an unrelated fix and broke main) is refused before it reaches main.

## Verification plan

| Req | Verification | Level |
|---|---|---|
| FR1 | `xtask pre-push`; `ci cargo build --workspace --all-targets`; `ci cargo fmt --all --check`; `ci cargo test --workspace` | CI |
| FR2 | `landing_gate_runs_plain_and_check_mode`; `oracle lean-tests` (with --landing-gate) | unit, integration |
| FR3 | `oracle lean-tests-smoke`; `oracle coverage` | integration |
| FR4 | `key_parts_are_length_prefixed`; `cache_keys_cover_the_environment_and_the_harness_version` | unit |
| FR5 | `byte_comparison_is_path_independent` | unit |
| FR6 | `oracle mathlib-modules` | corpus |
| FR7 | `busy_check_refuses_a_loaded_machine`; `xtask perf` | unit |
| FR8 | `review: commit messages of performance changes carry same-machine numbers` | review |
| FR9 | `review: each fix's commit names the spec requirement its test protects` | review |
| FR10 | `ci cargo xtask spec-check`; `spec_check_parses_a_spec`; `spec_check_rejects_what_the_rules_forbid` | CI, unit |
| FR11 | `a_one_heartbeat_overcharge_on_a_stable_command_is_reported`; `stable_commands_exact_varying_within_range`; `deferred_heartbeat_items_do_not_block`; `oracle heartbeats` | unit, integration |
| FR12 | `pre_push_refuses_a_staged_index`; `xtask pre-push` | unit, CI |

## Decision log

### DEC-1 — Gates from today's failures

Main broke for four minutes on a commit made over a staged index; a module swap segfaulted on `#eval 1 + 1` because only check mode had run; reference results cached before a harness change made eight tests fail falsely; .olean comparisons failed on embedded paths. Each became a requirement here. Dec 8, 2026.

### DEC-2 — Active, every requirement tested

The TODO verifications became tests: the landing gate (`oracle <corpus> --landing-gate` runs plain and check mode and fails unless both pass with no check-mode mismatch), cache keys over the environment and a harness version per item kind, path-substituted byte comparison, and the busy check, which `xtask perf` now applies too. Asked by the coordinator on vjeux's spec rule. Dec 8, 2026.

### DEC-3 — Heartbeats decide pass or fail again (superseded by DEC-5)

The heartbeats corpus had been made informational when the port moved to outcome parity; olean/db then found it passing 189 of 189 files while all ports together drifted +16 to +24 heartbeats per declaration and Lean.Environment alone -19 to -25, all stable over runs. A stable command now must match exactly, with a negative-control test (one heartbeat more fails). Asked by the coordinator. Dec 8, 2026.

### DEC-4 — Never more, not exactly (superseded by DEC-5)

DEC-3 first required exact equality on stable commands; that is stricter than the agreed design (PORT-DESIGN.md section 5, spec 001 FR5 and its DEC-3): slean must not charge more than Lean, and may charge less. An outcome that depends on a limit (a test asserting a timeout) is caught by the outcome comparison. The gate now fails on any overcharge of a stable command and reports undercharges; the negative control keeps "+1 fails" and adds "-1 passes and is reported". Corrected by the coordinator the same day. Dec 8, 2026.

### DEC-5 — Heartbeat enforcement deferred

vjeux, Dec 8: heartbeat parity is deferred until after the port (spec 001 DEC-6). FR11's gate reports and never fails. DEC-3 and DEC-4 are superseded. Dec 8, 2026.

### DEC-6 — A tracked list of heartbeat-only differences

With enforcement deferred (DEC-5), a test whose only difference from the reference is a heartbeat count must still not block a gate: such tests are listed in `crates/slean-oracle/data/deferred-heartbeat.txt` and reported as declined, "deferred: heartbeat", while their difference involves heartbeats or a timeout; a listed test failing otherwise still fails, and one that passes is reported for removal. Asked by the coordinator. Dec 8, 2026.

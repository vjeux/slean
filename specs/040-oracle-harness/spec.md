**ID**: `040-oracle-harness` · **Created**: 2026-12-08 · **Status**: Active · **Decider**: vjeux · **Owner**: oracle · **Builds on**: spec 001, spec 004

# The oracle harness

> The key words **MUST**, **MUST NOT**, **SHOULD**, **SHOULD NOT** and **MAY** are to be interpreted as described in RFC 2119 and RFC 8174 when, and only when, they appear in capitals.

## Intent

Every compatibility claim about slean goes through the oracle (`cargo xtask oracle <corpus>`), so the oracle's own verdicts have to be right. These requirements keep it honest: it checks the reference first, compares exactly and normalizes only what Lean itself makes vary, never reuses a stale result, never lets an item pass without slean having run, and handles Lean's own run-to-run variation by measuring it.

## Terms

- **Corpus**: a set of items the oracle checks (Lean's tests, lean-bench, the Kernel Arena, Mathlib, …), listed by `cargo xtask oracle list`.
- **Item**: one check: a test script, a command, a kernel check, a declaration comparison, a module compilation.
- **Side**: the reference (spec 001's release Lean) or slean, each run on the item.
- **Declined**: an item slean did not attempt (it said `slean: unsupported:`, or it never ran); neither a pass nor a failure.

## Requirements

- **FR1 — The reference meets each corpus's own bar.** A corpus MUST establish that the reference passes it the way the corpus defines passing (Lean's tests by their own scripts, the arena's verdicts equal to its official checker's, exports equal to the arena's at the pinned revision), and MUST report items where the reference doesn't instead of comparing slean with a failing reference.
- **FR2 — Lean's tests by their own scripts.** Lean's tests MUST run through their own scripts (`run_test.sh`, `test.sh`) with the environment Lean's test setup gives them, leaving out exactly the tests Lean itself disables.
- **FR3 — slean must have run.** A slean result MUST count only when slean ran during the item (its trace file) or the item runs slean directly; otherwise the item is declined with that reason. A `slean: unsupported:` line anywhere in the output declines the item with its reason.
- **FR4 — Exact outputs, normalized only where Lean varies.** Outputs MUST be compared byte for byte except for what Lean's own runs vary in or its test scripts normalize: Lake's job indices, completion order and build times, metavariable numbers, measured durations and URLs, the latter agreeing with the test suite's own normalization.
- **FR5 — Declarations by name and content.** Exports and declaration sets MUST be compared by name and content hash, independent of numbering and order, with unknown records rejected and the first differences located.
- **FR6 — Kernel verdicts.** Kernel items MUST compare accept and reject verdicts with the expected outcome; a timeout or a decline never counts as agreement.
- **FR7 — Results never stale.** A cached result MUST be reused only under a key covering every input (spec 004 FR4); results of runs that timed out MUST NOT be cached.
- **FR8 — Lean's variation is measured, not guessed.** Where the reference's results vary between runs (heartbeats charged by timing-dependent task work), the oracle MUST run the reference several times and compare values stable over its runs exactly and varying ones against the observed range; for heartbeats the comparison is reported, not failed, until after the port (spec 004 FR11).
- **FR9 — Isolated, bounded processes.** Each process MUST run in its own process group under a timeout that kills the whole group, with its output captured and its exit code, signal, wall and CPU time, peak memory and major page faults recorded.
- **FR10 — Parallel, reported in order.** Items MUST run in parallel and be reported in the corpus's order, whatever order they finish in.
- **FR11 — Reproducible edit sequences.** The edit corpus MUST generate the same edit sequences from the same seed and compare messages independently of progress output and of the order of concurrent messages.
- **FR12 — Coverage selection.** `--affected` and `--affected-by` MUST run exactly the tests whose processes enter compiled functions of the named modules beyond a startup baseline, at most `--affected-max` of them, those reaching the most of the modules' functions.
- **FR13 — Port progress from code.** The share of Lean's implementation ported MUST be computed from the code lines (no comments or blank lines) of the modules slean reports as ported, partial ports by their share of entry points, and the time per batch from `porting/batches.tsv`.
- **FR14 — Module items replay Lake.** Module items MUST recompile each module with the command line and setup file Lake used for it, read from Lake's own trace.
- **FR15 — lean-bench items.** Each lean-bench program MUST become items named after the program, with its theorems listed for the kernel's re-check.
- **FR16 — Performance reports.** Reported ratios MUST be geometric means over the items both sides were measured on, with dates in UTC.
- **FR17 — Import images as users run them.** Images are slean's default, so correctness runs MUST test them: slean runs with images on and the oracle's own warm cache (`SLEAN_IMAGE_DIR` under the oracle's work directory, never the user's `~/.cache`), and every run's summary MUST report the cache's state before and after. The nightly run MUST add a cold pass (an empty cache: every image saved, then loaded) and an images-off pass (`--images`). Only timing A/B runs (`xtask perf`) turn images off (`SLEAN_IMAGES=0`) unless asked.
- **FR18 — Instruction deltas per batch.** After each landed batch, `cargo xtask batch-check` MUST measure lean-bench's instructions with slean (`xtask perf --slean-only`, one run) and compare each program with the previous batch-check's measurement; a program more than 2% up MUST be measured twice more and keep its fewest instructions (parallel runs vary by a few percent), and if it is still more than 2% up it MUST be flagged, with the batches the run is the first to check, so their owners get it.
- **FR19 — No stale toolchain.** `cargo xtask slean` MUST delete its toolchain's build stamp before building and write it last, naming the sources it built (the committed and uncommitted `crates/` other than the oracle's, `Cargo.toml`, `Cargo.lock`, `lean-patches/`), and the oracle MUST refuse a toolchain under the tree's `target/` with no stamp (its last build failed) or a stamp of other sources than the tree's, so that no run reuses a previous build's binary or results as the tree's.
- **FR20 — Strict verdicts.** With `--strict`, the oracle MUST fail a run in which any item fails, declines, times out or errors, naming how many did not pass and the first of them; batch-check and the nightly MUST run Mathlib (`oracle mathlib`, `oracle mathlib-modules`) with it and MUST print a Mathlib step as passing only when the run succeeded and its report shows every item passing, so that a failing module turns the step red.
- **FR21 — Port bisection.** `--rust-bisect` MUST name the Rust ports that break the selected items: it reruns the items that fail with every port on with every port off (an item still failing is reported as not a port's), then with groups of the switchable ports alone (`SLEAN_RUST=<group>`), splitting each group under which an item fails down to single modules, every configuration of a level running concurrently; it MUST then run every port but the culprits and report what still fails (ports that break items only together). Each culprit found alone is then confirmed in the full build (every port on but the other culprits); one under which its items pass is reported NOT confirmed.
- **FR22 — Kept outputs.** `--keep-outputs DIR` MUST copy each compiled module's output files to `DIR/<module>/<side>/` (one file per output kind) so that outputs reported as differing can be diffed declaration by declaration (`slean-olean decls <olean> --name=<decl> --full`).
- **FR23 — Mathlib canary.** `crates/slean-oracle/data/mathlib-canary.txt` MUST list the Mathlib modules that caught regressions in a full Mathlib run; `oracle mathlib-modules --canary` runs only them, and batch-check MUST run them under `--strict` on every batch on which the full Mathlib run is not due, so a regression in a listed area turns that batch-check red within the hour instead of at the next full run. A regression the canary missed adds its modules to the file.
- **FR24 — Port cost bisection.** `cargo xtask perf --rust-bisect` MUST name the Rust ports that cost instructions on the selected items: it measures the items (slean only, one round, several configurations at once: instruction counts do not depend on the load) with every port on, with every port off, and with every port but a group on (`SLEAN_RUST=<ports>`, so every configuration pays the same switch lookup); a group costing more than `--bisect-threshold` percent of the every-port-on count is split again (`--bisect-fanout`), and each single port over it is reported with its cost; groups that save more than it are reported as savings.
- **FR25 — Port context.** `cargo xtask port-context --module M` MUST put in one file what a porter of the Lean module M looks up: for each declaration with compiled code (not its lambdas, closed terms, boxed or reduced-arity forms or specializations), in source order, its Lean source (cut at column-0 declarations with their docstrings and attributes, under their namespaces; a `where` helper belongs to its declaration), the export signature `abi-gen --exports` generates for a ports.txt entry, each function its compiled code calls through its own lambdas (the porting crate's path, on or pending, else the lean-calls function and its typed signature, else an `import!` line with its C signature; a specialization names its generic function; an extern with no symbol is flagged a lean.h inline; a callee whose result or closure parameter is `BaseIO` (value returned directly) or `IO`/`EIO` (an `EST.Out`) says so, and a task combinator — `asTask`/`mapTask`/`bindTask`/`mapTasks`, `Task.spawn`/`map`/`bind`, `par`/`parFirst`/`parIter`, `wrapAsync*`, aux forms included — is flagged: a Rust closure handed to it must wrap its captured Lean objects in `lean_obj::Shared`), and the lean-types API (path, constructors, tags, layouts, fields) of the types its signature mentions. `--write` puts it in the porting crate's `port-context/` (ignored by git).
- **FR26 — Remaining work.** `cargo xtask remaining` MUST print one table of the Lean code left to port per owner (PORTING.md's owners; Init, Std and the modules kept in Lean excluded), in code lines of declarations with compiled code (not theorems, structures, inductives, classes, axioms or UpperCamelCase type-level definitions; derived instances have no source): the modules none of whose declarations is ported, the declarations left in the others, and beside them the ported lines, split into on (an active ports.txt entry names the declaration), pending (a pending entry does) and Rust-internal (a Rust function, or a doc comment naming it, in a file whose header names the module's source file mirrors it); `--module M` lists the status of each of M's declarations; `--by-kind` splits the lines left in partly ported modules by kind (instances, monad-generic helpers, private helpers, quotation-built code, other) per owner, beside the forwarded derived instances (no source); `--wip` counts the declarations written but not landed: entries of the remote's `wip/*` branches that main's ports.txt files lack in any form, with their lines, per branch and distinct. An anonymous instance counts with the status of the declarations its line starts in the reference toolchain's .ilean (its generated name); an `@[implemented_by f]` declaration counts with f's status, a type-valued `opaque` or an instance of a Prop-valued class has no code, and a private declaration's mangled `_private.<module>.0.` entry counts for it; a declaration its module's export block still forwards to the compiled original counts as left, whatever a Rust doc comment names.
- **FR27 — All-Rust link check.** `cargo xtask link-check` MUST link slean without Lean's compiled implementation (libLean.a and libLeanOriginals.a: every module outside Init and Std), from slean-cli's own link command with every undefined symbol reported, and print the unresolved symbols per owner and module (each symbol's module is the object of Lean's implementation that defines it). `--run-tests` links the all-Rust binary with stubs for them (a function prints its symbol and aborts, a module initializer returns an `IO` success, a datum is a word) and runs Lean's tests on it in plain mode: how many pass, and the stubs or missing originals (a forwarder's dlsym) the failing tests reach, by owner. `--discover [--sample N]` runs N of Lean's elaboration tests one by one with the toolchain's own binary, each logging the originals it looks up (`SLEAN_LOG_ORIGINALS`): every original they reach, ranked by the tests reaching it, by owner; with `--stubs`, the all-Rust binary instead, with log-mode stubs (a stub records its symbol once per process and returns) for the unresolved symbols and every original.
- **FR28 — Originals reached at run time.** `cargo xtask originals` MUST count, per owner, the compiled Lean originals the Rust port still reaches at run time (forwarders resolve them with dlsym, so a link never sees them): the `forward [...]` entries of the generated export! blocks (split into those whose declaration is unported and the aux symbols — `___boxed`, `_redArg`, `_lam_N`, `_closed_N`, `_spec_N`, `match_N` — of declarations already ported), the swapped modules without `init_steps` (their initializer runs the original's), the globals, aliases and scalar globals copied from an original, and the hand-written lookups (`original::<F>("sym")`, `original_addr`, `original_global`).
- **FR29 — One run per corpus run tree.** A lean-tests corpus run MUST hold an exclusive lock on its run tree in the work directory (`runs/<corpus>.lock`) for its whole run, and a second run of that corpus in the same work directory MUST say it waits and wait: Lean's tests run in place in the run tree, so concurrent runs delete and overwrite each other's files. `link-check --run-tests` runs in its own work directory. A lean-tests run MUST refuse to start at a niceness above 3 (tests/elab/async_systems_info.lean sets its priority to 3, which such a process may not), and a `--rust-bisect` parent takes no lock: its configurations run in work directories of their own, sharing sources and caches.
- **FR31 — Flake rates.** `--repeat N` MUST run the selected items N times, each with a fresh `SLEAN_ORACLE_RUN` so nothing is served from the cache, and report how many runs each item failed; any failure fails the run.
- **FR32 — Transient failures are not results.** A failed slean script run that produced no output in under half a second of CPU time MUST NOT be cached or served from the cache, and MUST be run once more before its result counts.
- **FR30 — Ports off for performance.** `cargo xtask perf-ports` MUST count, per crate, the ports.txt entries off only for performance (commented with a measured reason: `# compiled (hot accessor ...): `, `# pending (net loss while callers are compiled ...): `, or a pending reason quoting a measured cost such as `+19.6 G instructions`; a regression is not one) beside the pending entries not gated yet and the drafts, and `--on` MUST switch the performance ones on in place: the all-Rust finish-line build has no compiled caller left whose C-export calls they would slow.

## Verification plan

| Req | Verification | Level |
|---|---|---|
| FR1 | `expected_exports_are_those_of_rev`; `oracle lean-tests`; `oracle arena` | unit, integration, corpus |
| FR2 | `disabled_scripts`; `oracle lean-tests` | unit, integration |
| FR3 | `reasons`; `oracle lean-tests` | unit, integration |
| FR4 | `lake_output_is_order_and_time_independent`; `lake_job_indices_are_completion_order`; `agrees_with_perl`; `mvars`; `measurement_lines`; `urls`; `diff` | unit |
| FR5 | `outputs_compare_by_name_and_hash`; `numbering_does_not_matter`; `unknown_records_are_errors`; `differences_are_located`; `inductive_blocks_become_declarations`; `names_are_escaped_when_needed` | unit |
| FR6 | `kernel_verdicts`; `oracle arena` | unit, corpus |
| FR7 | `cache_keys_cover_the_environment_and_the_harness_version`; `key_parts_are_length_prefixed`; `both_sides_see_the_same_number_of_variables` | unit |
| FR8 | `stable_commands_exact_varying_within_range`; `a_one_heartbeat_overcharge_on_a_stable_command_is_reported`; `oracle heartbeats` | unit, integration |
| FR9 | `exit_codes_and_timeouts`; `perf_output`; `major_faults_and_usage_are_measured_per_child` | unit |
| FR10 | `results_keep_the_input_order` | unit |
| FR11 | `sequences_are_reproducible`; `messages_ignore_progress_and_order`; `oracle edits` | unit, integration |
| FR12 | `lean_files_in_comments`; `select_by_name_and_prefix_with_a_cap`; `oracle coverage` | unit, integration |
| FR13 | `counts_code_lines`; `areas_and_shares`; `mismatches_by_function`; `batches_time_split`; `oracle port-progress` | unit |
| FR14 | `trace_commands_are_parsed`; `oracle mathlib-modules` | unit, corpus |
| FR15 | `examples_get_names`; `kernel_recheck_lists_theorems`; `oracle lean-bench` | unit, integration |
| FR16 | `geometric_means`; `dates`; `xtask perf` | unit |
| FR17 | `cache_keys_cover_the_environment_and_the_harness_version`; `image_misses_after_eviction_are_told_from_key_changes`; `oracle lean-tests` (with --images); `xtask nightly`; `nightly_keeps_the_summary_lines` | unit, integration |
| FR18 | `instruction_deltas_flag_programs_over_two_percent`; `xtask batch-check` | unit, integration |
| FR19 | `a_stale_or_failed_toolchain_is_refused`; `xtask oracle` | unit |
| FR20 | `strict_mode_fails_on_any_item_that_does_not_pass`; `a_failing_mathlib_item_makes_the_step_red` | unit |
| FR21 | `the_rust_bisect_names_the_ports_that_break_items`; `culprits_are_confirmed_in_the_full_build`; `xtask oracle --rust-bisect` | unit |
| FR22 | `kept_outputs_land_under_the_module_and_side` | unit |
| FR23 | `the_canary_lists_the_modules_that_caught_regressions`; `a_failing_mathlib_item_makes_the_step_red` | unit |
| FR24 | `the_perf_bisect_names_the_costly_ports`; `xtask perf --rust-bisect` | unit |
| FR25 | `compiled_names_are_classified`; `task_combinators_are_flagged`; `source_declarations_are_cut_with_their_namespaces`; `xtask port-context --module Lake.Load.Toml` | unit |
| FR26 | `remaining_work_counts_modules_and_declarations`; `anonymous_instances_resolve_to_their_generated_names`; `implemented_by_takes_its_implementations_status`; `private_entries_and_prop_instances_count`; `anonymous_instances_resolve_from_their_attributes`; `forwarded_declarations_are_not_internal`; `xtask remaining` | unit |
| FR27 | `link_commands_and_undefined_symbols_are_read`; `xtask link-check` | unit |
| FR28 | `originals_reached_at_run_time_are_counted`; `xtask originals` | unit |
| FR29 | `a_second_corpus_run_waits_for_the_first`; `the_niceness_is_read_from_proc_stat` | unit |
| FR31 | `xtask oracle lean-tests --repeat` | manual |
| FR32 | `empty_quick_slean_failures_are_transient` | unit |
| FR30 | `performance_offs_are_told_apart`; `xtask perf-ports` | unit |

## Decision log

### DEC-1 — Compare with the reference's own runs, not with recorded expectations

The oracle runs the release Lean next to slean on every item and caches both, instead of comparing slean with expected outputs written once. The arena, lean-bench and Mathlib carry no expected outputs, and running the reference catches what an expectation file can't: the machine's own variation, a test that fails here for environmental reasons. Rejected: golden files for every corpus, which go stale with each change to the reference's setup. Dec 7, 2026.

### DEC-2 — Measure Lean's run-to-run variation

Heartbeat counts vary between runs of the release on about a third of the sampled files, so a one-run comparison would report noise. The oracle runs each side five times and compares stable values exactly and varying ones against the observed range. Rejected: tolerances by percentage, which hide real differences on stable commands. Dec 8, 2026.

### DEC-3 — A check that did nothing fails

An item counts for slean only if slean ran (its trace files); a variant run fails when its log shows no success; an image pass fails when nothing was saved or hit; coverage fails when no test wrote coverage; the landing gate fails when check mode logged no checked process. A check that can pass without exercising its subject proves nothing. Dec 8, 2026.

### DEC-4 — Heartbeat differences are reported, not failed

Heartbeat parity is taken up after the port (spec 001 FR5), so the oracle measures and reports heartbeat differences (overcharges, undercharges, exact shares) without failing items on them. Dec 8, 2026.

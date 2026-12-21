**ID**: `006-project-rules` · **Created**: 2026-12-08 · **Status**: Active · **Decider**: vjeux · **Owner**: coordinator · **Builds on**: spec 001, spec 004

# Project rules

> The key words **MUST**, **MUST NOT**, **SHOULD**, **SHOULD NOT** and **MAY** are to be interpreted as described in RFC 2119 and RFC 8174 when, and only when, they appear in capitals.

## Intent

The rules every contributor follows, recorded as a spec so they have one authoritative home. [AGENTS.md](../../AGENTS.md) summarizes them for day-to-day work.

## Requirements

- **FR1 — Decisions live in specs.** *(review)* Every decision vjeux makes or agrees to MUST be recorded in a spec (a requirement change or a DEC entry quoting it, with the date) and committed before anyone acts on it. Notes, memory and chat are not authoritative; where they disagree with a spec, the spec wins.
- **FR2 — Rust only; zero Lean and zero `.ir` in compiler infra.** *(review)* Code, tests and tools MUST be Rust, with tooling run through `cargo xtask`. There are no shell or Python script files. Lean files appear only as test inputs. **`.ir` files ARE compiled Lean code and MUST NOT be linked into, embedded in, or executed as part of `slean`'s compiler or Lake binaries** (`lean`, `lake`, `leanc`, `leanchecker`, `leanexport`): linking Lean-generated C or compiling/linking Lean `.ir` archives (`libInitStdIR.a`, `libLakeIR.a`, `libLeanIR.a`, `libLeanExportIR.a`, `cold-tail`, or runtime `.ir` resolvers for compiler/Lake/stdlib symbols) is forbidden (DEC-7). `slean-ir` (the Cranelift JIT/AOT engine) exists strictly to execute user Lean code (and `Init`/`Std` declarations imported by user files when running user `#eval`, user tactics, or user `lakefile.lean`), NEVER to implement `slean`'s compiler, Lake, or runtime infrastructure. C appears only where Lean's ABI requires it: `lean.h`.
- **FR3 — License and attribution.** *(review)* slean is Apache-2.0. Code ported from Lean MUST name its Lean source file, and NOTICE credits Lean.
- **FR4 — Ownership.** *(review)* Each crate has one owning track, the owner its specs name. Others touch it only for small interface fixes, named as such in the commit message.
- **FR5 — Breaking changes are allowed.** *(review)* slean makes no stability promise for its own Rust APIs, extra command-line options or file formats: nobody depends on them yet. Compatibility with Lean (spec 001) is the product and is not covered by this rule.
- **FR6 — Fast loops.** *(review)* The default development loop MUST stay fast. Slow validations (all of Mathlib, timing runs) run at the cadence spec 004 sets, never in every commit's loop.
- **FR7 — Nothing internal in the repository.** *(review)* The repository MUST NOT contain secrets, hostnames, internal links, internal tool names, personal paths or a personal identity in code (the commits the tools make carry the checkout's own git identity). Every tracked file is scanned for the internal names `cargo xtask submit` refuses in added lines.
- **FR8 — Upstream contact needs approval.** *(review)* No issue, pull request, comment or other post to upstream projects (Lean, Mathlib or others) without vjeux's explicit approval of that specific item.
- **FR9 — User-facing features ship on by default.** *(review)* Every user-facing feature and optimization MUST be enabled by default out of the box once verified (DEC-5). A feature gated behind an opt-in environment variable is incomplete until its default-on flip lands. Only explicit user-facing controls (`SLEAN_CDN=0`, `SLEAN_PACK=0`, `SLEAN_PROOF_CACHE=0`, `SLEAN_IMAGES=0`) MAY remain; internal A/B benchmark toggles MUST be deleted once a winner is chosen (FR11, DEC-8).
- **FR10 — Credible, out-of-the-box, apples-to-apples performance reporting.** *(review)* Public-facing documentation (`README.md`, release notes, website, user summaries) MUST describe only features and Lean versions that users can install and run today, and every performance number MUST come from one published release binary run with out-of-the-box defaults (zero extra flags or environment-variable modifiers) comparing identical end-to-end inputs on the same machine, linked directly to its exact raw reproducible results table without redundant or ambiguous summary rows (DEC-6).
- **FR11 — No dead code; a migration or A/B test ends when the old path is deleted.** *(review)* Turning a new path on behind a fallback flag is a checkpoint, not the end (vjeux, Dec 15: "when you do something, you do it all the way to the end where the old thing is deleted"; Dec 16: "we should not allow dead code. If we a/b tested something and got a winner, we need to delete the old one"). Dead code, parked opt-in experiments, unused fallback paths, and A/B benchmark kill-switches (`SLEAN_OFF=` / `SLEAN_TUNE=` / `SLEAN_DEBUG=`) MUST NOT remain in `main`. A migration stays open, and its owner on it, until the replaced code path, its fallback/A/B flag, any duplicate crate and the scaffolding only it needed (CI steps, xtask commands) are deleted, on every supported platform and Lean version (DEC-8). What a migration leaves unreachable at run time (an `Obj` port a native engine now answers for) is measured, not guessed: `cargo xtask coverage` runs `oracle lean-tests` on a coverage-instrumented toolchain and lists the functions a saved baseline ran and the new tree never runs, the deletion list whose callers are then checked (never executed alone is not dead: a port compiled code reaches by its symbol, or a feature the corpus does not use, stays).
- **FR12 — Shared boxes stay lean.** *(review)* On a machine other agents share, builds run with `CARGO_INCREMENTAL=0` (incremental caches grow by gigabytes a build: IR freed 124 GB of them on the post-merge box, Dec 15), and an agent deletes its worktrees and their target directories once their work has landed, and runs the oracle under its own `XDG_CACHE_HOME`, since an oracle directory takes one lean-tests run at a time (the coordinator, Dec 15: other agents' runs in the shared one held a post-merge cycle's lean-tests to 40 minutes).
- **FR13 — Fix the shared primitive; never add a parallel "fast" variant or local workaround (DEC-9).** *(review)* When an agent encounters a slow or broken shared primitive (such as `Closure::from_fn`, `Obj::make_mut`, `EnvExtension`, `FilePath`, or arena/buffer allocation), it MUST fix or upgrade **that single primitive** so 100% of callers across the codebase benefit. Adding a parallel "fast" twin API (e.g. `from_static_fn`, `make_mut_unshared`), duplicate engine, or per-caller workaround for one call site while leaving existing callers on the slow or broken path is forbidden; any genuinely distinct safety/semantic contract requires explicit approval before implementation. Before approving any new helper API, crate, cache layer, or workaround, the coordinator MUST grep the codebase for all callers of the underlying primitive and redirect local patches back to the shared root fix.
- **FR14 — Bug-fix commits record a sibling sweep (`Sweep:`) (DEC-10).** Every non-documentation commit whose subject or body names a bug fix (`fix`, `bug`, `regression`, `crash`, `leak`, `panic`, `deadlock` and their inflections, matched as whole words) MUST include a non-empty `Sweep:` line naming the sibling sites audited (or confirming none exist). `cargo xtask submit` MUST refuse any submission carrying a bug-fix commit without a `Sweep:` line.

## Verification plan

| Req | Verification | Level |
|---|---|---|
| FR1 | `review: each decision in conversation has a spec commit before agents are told to act on it` | review |
| FR2 | `review: no script files in the tree; tooling lives in xtask; zero Lean-generated C and zero Lean .ir archives (libInitStdIR.a, libLakeIR.a, libLeanIR.a, cold-tail) linked into slean` | review |
| FR3 | `review: ported files name their Lean source; NOTICE present` | review |
| FR4 | `review: commits touching another track's crate say so` | review |
| FR5 | `review: no compatibility shims kept for slean's own APIs` | review |
| FR6 | `review: CI runs only fmt, build, tests and the spec and unsafe checks` | review |
| FR7 | `the_repository_holds_nothing_internal`; `submissions_with_internal_hostnames_are_refused`; `tool_commits_need_the_checkouts_own_identity`; `review: repository scans before pushing published results` | unit, review |
| FR8 | `review: no upstream activity without a recorded approval` | review |
| FR9 | `review: every verified user-facing feature is on by default with an explicit opt-out` | review |
| FR10 | `review: public docs describe published features only and cite out-of-the-box, same-release, same-input linked results` | review |
| FR11 | `review: each finished migration deleted the old path, its fallback flag, duplicate crates and their scaffolding on every platform and Lean version`; the dead code a migration leaves, deleted by `xtask dead-code`: `dead_items_go_with_their_doc_comments`, `dead_macro_entries_go`, `dead_pairs_go_with_their_commas`, `unused_names_leave_their_use_trees`, `empty_modules_go_with_their_declarations`, `a_test_of_deleted_code_goes_with_it`, `a_test_a_spec_cites_or_of_another_crate_stays`; what a landing made unreachable, by `xtask coverage`: `a_function_that_stopped_running_is_on_the_deletion_list` | review, unit |
| FR12 | `review: builds on shared machines run with CARGO_INCREMENTAL=0, and landed work's worktrees are deleted` | review |
| FR13 | `review: shared primitives are fixed in place across 100% of callers with no parallel fast-variant twin APIs or local workarounds (DEC-9)` | review |
| FR14 | `bug_fix_submissions_require_a_sweep_line` | unit |

## Decision log

### DEC-1 — The project's founding rules

vjeux, Dec 7: "I want this new codebase to be in rust instead of C++ … I want to have a fast and compatible implementation of lean compared to the latest release … don't overdo it adding ultra slow steps everywhere, nobody is using it so you can make breaking changes at any time." These are FR2, FR5 and FR6, and spec 001. Dec 7, 2026.

### DEC-2 — Specs are the source of truth

vjeux, Dec 8: "can you implement a spec folder like in agent cloud. I feel like we need it so we don't run into regressions in the future", then "make sure that specs are the source of truth and all the decisions we're making here are reflected by the specs." That is FR1, and specs/README.md's first rule. Dec 8, 2026.

### DEC-3 — No upstream posts without approval

Posts to upstream projects speak for the project and its owner, and upstream projects have contribution policies of their own. An approval covers one specific item. Dec 7, 2026.

### DEC-4 — Twenty agents across porting and optimization

Up to 20 agents build, check and optimize slean, sub-agents included in the count: the 10 porting and checking tracks (oracle, olean/db, compiler-ir, tactics, runtime, elab-do, frontend, elaborator core, kernel performance and IR; vjeux, Dec 11: "Yes, cut to 10") plus 10 port-independent optimization tracks (vjeux, Dec 11: "Can you spawn 6 more agents to work on them?", then "Yeah all of these look good, can you distribute it to either the agents working in the space or spinning up new agents"): `perf-db` (`slean-db` live import, tiered eviction, interface/proofs split, and plain-`.olean` lazy import/`exact?`), `perf-daemon` (resident daemon, CLI routing, `B2` reuse and proof cache), `perf-jit` (`slean-ir` Cranelift JIT default and AOT passes), `perf-meta` (algorithmic fixes in already-ported Meta/Grind/PP code), `perf-rt` (`slean-rt` runtime and PGO tuning), `perf-kernel` (`slean-kernel` K2 fast kernel and reclaimable `mmap` disk arena), `perf-sat` (`bv_decide` in-process CaDiCaL FFI, flat-buffer `LRAT.check`, and optional Kissat portfolio), `perf-snapshot` (the language server's `FileWorker` proof-state snapshotting RPC), `perf-elab-kernel` (parallel per-declaration kernel checking inside `lean` `#16343` and `slean-kernel-lean` cache wins), and `perf-corpus-lake` (Lake build throughput and `cargo xtask corpus` verifier for the 355-repo `v4.36.0` corpus). Every agent runs at maximum reasoning effort (vjeux, Dec 9: "quality is so important, max effort is required"). Until the all-Rust finish line, every agent, the optimization tracks included, works on completing the port first and does optimization work only while it has no port item (vjeux, Dec 12: "Yes you can allow all the agents to get the port complete"; spec 002 DEC-9). Benchmark-sensitive tracks run on dedicated quiet machines; lighter tracks share 30-core RC machines in isolated checkouts when DevEnv pool reserves are tight. Dec 12, 2026.

### DEC-5 — User-facing optimizations ship on by default with opt-out

vjeux, Dec 13, 2026: "Why would we build things off by default" and "can you put a spec there as well". Leaving major optimizations (NbE kernel, per-theorem proof-term cache, native `.slean` Lake builds, `slean-db::cdn`, deferred incremental checks) behind opt-in environment variables means normal users never experience them and forces caveats onto every benchmark. Once a feature clears verification, its default MUST flip to on out of the box, with explicit opt-out switches for offline mode, debugging, and strict oracle parity. Dec 13, 2026.

### DEC-6 — Credible performance reporting and published-only public docs

vjeux, Dec 13, 2026: "Numbers are so important to get right. This is the whole credibility of the project", "I don't want any modifiers. We should be publishing numbers that people can just run out of the box", "please be apple to apple and not your weird I'm comparing ndjson vs the full pipeline", and "please only talk about things that people can use". Public documentation MUST NOT cite unpublished versions or in-progress work, MUST NOT mix measurements from different development commits under a release tag, MUST NOT cite flag-gated numbers, and MUST NOT compare mismatched input formats or partial pipelines against end-to-end stock runs. Every published number MUST come from one published release binary under default settings, linked directly to raw reproducible results. Dec 13, 2026.

### DEC-7 — Zero stock Lean, zero bootstrap, zero `.ir` in compiler infra

vjeux, Dec 15, 2026: "I've asked you to port everything to rust and 0 lean for the compiler infra", "Please update the spec to be very explicit that .ir is lean and not allowed", and "We should have 0 dependency on the stock lean. We should have 0 bootstrap". Lean's `.ir` files are serialized Lean compiler output — compiling them via Cranelift into `libInitStdIR.a`, `libLakeIR.a`, `libLeanIR.a`, or `cold-tail` archives and linking them into `slean` still runs Lean code inside the compiler and Lake infrastructure. Every part of `lean`, `lake`, `leanc`, `leanchecker`, `leanexport`, and every symbol the Rust compiler calls MUST be pure Rust (`cargo build --release -p slean-cli` with zero Lean-generated C, zero Lean `.ir` archives, zero `SLEAN_INTERNAL_LINK_ARGS`, zero `elan`/`lean-build`/`--stock`, and zero bootstrap stage). Release archives build `lib/lean` directly from raw `.lean` source tarballs using pure-Rust `slean` (spec 035 DEC-9). Stock Lean is permitted solely as an external compatibility test oracle (`slean-oracle`), never as an input to building, linking, bootstrapping, or packaging `slean`. `slean-ir` runs user Lean code only (user files, user `#eval`/tactics, user `lakefile.lean`). Dec 15, 2026.

### DEC-8 — No dead code; delete A/B losers and benchmark toggles

vjeux, Dec 16, 2026: "add a rule that we should not allow dead code. If we a/b tested something and got a winner, we need to delete the old one". Keeping losing branches, parked opt-in experiments (such as `SLEAN_DAEMON` or batch `fork-server`), or permanent `SLEAN_OFF=` A/B switches in `main` accumulates duplicate paths, knob sprawl, and hidden compatibility seams. Once an A/B experiment produces a winner and ships on by default, the old path and its A/B toggle MUST be deleted; losing experiments are deleted rather than left off by default. Dec 16, 2026.

### DEC-9 — Fix the root primitive across the whole codebase; never ship parallel local workarounds

vjeux, Dec 16, 2026: "I really hate that you keep doing these random hacks everywhere instead of doing a proper fix across the entire codebase. What do we need to do to make you stop doing that?" Adding localized workarounds or parallel "fast" twins for a single caller (such as adding `Closure::from_static_fn` for 11 sites while leaving 1,129 callers on slow `Closure::from_fn*`, adding `make_mut_unshared` beside `Obj::make_mut`, or maintaining three process-isolation workarounds instead of fixing `EnvExtension`) fragments the architecture and leaves the rest of the compiler slow or broken. Every shared primitive MUST be fixed in place so 100% of callers benefit, and the coordinator MUST grep all callers of the underlying primitive before approving any new helper API, crate, or workaround (FR13). Dec 16, 2026.

### DEC-10 — Mandatory sibling sweep (`Sweep:`) and zero-unresolved-symbol gate


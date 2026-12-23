**ID**: `045-parallel-pipelining` · **Created**: 2026-12-19 · **Status**: Draft · **Decider**: vjeux · **Owner**: runtime, build · **Builds on**: spec 001, spec 010, spec 011, spec 017, spec 023, spec 031, spec 044

# Parallelism Beyond Module-Boundary Barriers

> The key words **MUST**, **MUST NOT**, **SHOULD**, **SHOULD NOT** and **MAY** are to be interpreted as described in RFC 2119 and RFC 8174 when, and only when, they appear in capitals.

## Intent

Today `lake build` waits until an upstream module has finished elaborating and kernel-checking every single theorem proof before any downstream module can start, waits to load a downstream module's already-ready imports until its last dependency exits, and elaborates every subgoal branch inside a single theorem sequentially on one core. On real projects (`FLT`, `grh-lean`, Mathlib), long serial module chains and giant single-file proofs leave dozens of cores idle.

This Draft spec defines three independent parallelism avenues — **Avenue 1: interface-first module pipelining**, **Avenue 2: speculative pre-importing**, and **Avenue 3: independent intra-theorem subgoal parallelism** — with their exact soundness, determinism, and rollback contracts so they can be sequenced cleanly after Stage 4–5 and zero-`fork()` worker scaling land.

## Terms

- **Module interface**: the exported surface of a module visible to downstream elaboration — all declaration signatures, `def`/`abbrev`/`instance`/`structure`/`inductive` bodies, macros, syntax, attributes (`simp`, `ext`, `grind`, etc.), `initialize` declarations, and environment extensions — excluding proof-irrelevant `theorem` proof bodies and their deferred kernel checks.
- **Interface barrier**: the earliest point during a module's elaboration where its complete module interface is known and frozen while `Elab.async` theorem proof tasks continue in parallel.
- **Independent subgoals**: two or more tactic goals (`induction`, `cases`, `constructor`, `·`) whose reachable unassigned metavariables are disjoint and whose tactics observe no shared mutable state outside their goal closure.

## Requirements

### Avenue 1 — Interface-First / Pipelined Module Compilation

- **FR1 — Early interface publication.** Once a module's elaboration crosses its interface barrier (all headers, definitions, instances, attributes, macros, and non-proof declarations elaborated; only `Elab.async` `theorem` proof bodies and kernel checks still running), `lean` MAY publish an immutable interface artifact (in-memory session snapshot or partial `.slean` interface pack) for downstream consumers while continuing to elaborate and check its theorem proofs in parallel.
- **FR2 — Pipelined downstream start in Lake.** `slean-lake` MAY start a downstream module `A` as soon as every direct import of `A` has published its interface (FR1) or completed normally, overlapping `A`'s elaboration with its upstream imports' remaining theorem proof tasks.
- **FR3 — Strict soundness and build-failure barrier.** A pipelined build MUST NOT report success (exit code 0), write a final module `.slean` pack or `LakeTraces` entry, or populate Lake's artifact cache (spec 031 FR60/FR105) for a module unless every theorem proof and kernel check in that module AND every transitive import has succeeded without error. If an upstream proof fails after downstream module `A` already started, Lake MUST cancel or fail the build with the upstream error and leave no cached artifact claiming `A` or the failed upstream succeeded.
- **FR4 — Safe interface completeness and conservative fallback.** For Lean `module`-system files, the interface barrier follows Lean's native `.olean` vs `.olean.private` boundary. For non-`module` files (Mathlib v4.36's files are `module` files: DEC-2), the interface barrier MUST hold back publication until every declaration whose body or extension side effects can affect downstream elaboration (including `def`, `instance`, `abbrev`, `opaque`, macros, syntax, attributes, `initialize`, and non-theorem `private` helpers) has finished; only proof-irrelevant `theorem` bodies and kernel checks run behind the barrier. Any module whose command mutates persistent extensions from inside an async proof task MUST fall back cleanly to whole-module completion. Under `SLEAN_PACK=0` / `--strict`, final on-disk outputs MUST match stock Lean / spec 001 DEC-9.
- **FR5 — Critical-path wall-time gate.** *(review)* Before Avenue 1 is enabled by default, controlled end-to-end wall-time benchmarks on `FLT`, `grh-lean`, and a cold Mathlib cone MUST demonstrate a clear net wall-time reduction on a quiet box with zero soundness or determinism regressions.

### Avenue 2 — Speculative Pre-Importing Ahead of Time

- **FR6 — Pre-loading ready import closures.** While a module `A` is blocked waiting on one or a few unfinished upstream imports `U`, a `slean-lake` worker MAY pre-load and finalize `A`'s already-ready transitive import closure (`imports(A) \ ancestors(U)`) from `.slean` packs into a reusable worker session state.
- **FR7 — Exact delta splice.** Once `U` completes (or publishes its interface under FR1), splicing `U` onto the pre-loaded session state MUST yield the exact same environment, persistent extension entry order (spec 011 FR32), and module outputs as a cold import from scratch.
- **FR8 — Bounded memory and cancellation.** Speculative pre-imports MUST honor the worker RSS budget (spec 031 FR66), MUST NOT starve ready elaboration jobs for CPU or I/O slots, and MUST release their session state cleanly if `U` fails or the build is cancelled.

### Avenue 3 — Intra-Theorem Independent Subgoal Parallelism

- **FR9 — Sound parallel tactic branch elaboration.** When a tactic splits a proof into multiple subgoals (such as `induction`, `cases`, `constructor`, or focused `·` blocks), `slean` MAY elaborate independent subgoal branches in parallel across worker threads ONLY when their unassigned metavariable cones are provably disjoint (no metavariable reachable from branch `i`'s goal type or local context is also reachable from branch `j`, and no branch assigns a shared outer metavariable).
- **FR10 — Deterministic source-order merge.** Parallel subgoal results — assigned proof terms, auxiliary declarations, diagnostics, messages, and info trees — MUST be merged in source-text branch order so that diagnostics, `.ilean` references, and verified proof terms are deterministic and independent of thread scheduling.
- **FR11 — Threshold and fallback.** Parallel subgoal dispatch MUST fall back cleanly to sequential elaboration whenever subgoals share metavariables, touch stateful custom tactics, or fall below a measured cost threshold (zero regression on small proofs).

### The commands of a file

- **FR12 — A command is parsed after the one before it has ended.** `lean` MUST parse each command of a file in its turn, when the command before it has elaborated, and never earlier: a parser that a program defines gets the whole environment (`ParserContext.env`: any constant, any extension's state), and one written in Lean can read any other state, so no set of things left unchanged tells that a parse made earlier is the one the command's turn would make.

## Verification plan

| Req | Verification | Level |
|---|---|---|
| FR1 | TODO | unit, integration |
| FR2 | TODO | integration |
| FR3 | TODO | integration |
| FR4 | TODO | integration, corpus |
| FR5 | `review: quiet-box end-to-end wall/CPU/RSS benchmark on FLT, grh-lean, and Mathlib cone before default-on` | review |
| FR6 | TODO | unit, integration |
| FR7 | TODO | integration |
| FR8 | TODO | unit, integration |
| FR9 | TODO | unit, integration |
| FR10 | TODO | integration |
| FR11 | TODO | unit, benchmark |
| FR12 | `oracle slean-tests` (tests/lean/parser/parsers_read_the_state.lean: commands whose parsers read a constant, an extension's state, a reference and a file that the command before made; parse_follows_the_commands_before.lean: what a notation, a namespace, `open`, `syntax` and a category change) | integration |

## Decision log

### DEC-1 — Spec all three parallelism avenues now; execute after Stage 4–5 and zero-`fork()` scaling

vjeux, Dec 19, 2026: "Don't start any work but I wonder if we're doing a good job at parallelizing... Are there things we can do to increase parallelizm? For example can we load stuff ahead of time even if we don't have complete information somehow?" -> "Can we spec these 3 avenues?".

**Why.** Profiling across our real benchmarks showed that kernel checking scales near-linearly (`3.89x` at 4 cores), while multi-file builds cap out around `~50%` utilization on 174 cores due to module-DAG critical paths (`FLT`, `grh-lean`, Mathlib) and single-file builds cap out around `~2.5–3.5x` due to serial headers, single-threaded giant theorems, and shared `Obj` refcounts. Recording all three avenues in a Draft spec now locks down their soundness invariants (especially FR3's strict proof-failure gate, FR4's non-`module` barrier, FR7's extension-order parity, and FR9's disjoint-metavariable proof) without diverting active lanes from Stage 4–5 and zero-`fork()` session contention fixes.

**Priority order when work begins:**
1. **Prerequisite:** finish zero-`fork()` multi-session scaling (spec 044) so adding worker concurrency scales positively instead of regressing on system time.
2. **Avenue 1 (Interface-First Module Pipelining):** highest expected wall-time multiplier (`~1.5–2x` on serial module tails like `FLT` and `grh-lean`).
3. **Avenue 2 (Speculative Pre-Importing):** low-risk critical-path latency hider that composes directly with Avenue 1 and `slean-pack`.
4. **Avenue 3 (Independent Intra-Theorem Subgoals):** targeted win for giant single-theorem files once Stage 4–5 removes shared `Obj` refcount contention. Dec 19, 2026.

### DEC-2 — Avenue 2 before Avenue 1: a module's interface barrier is already its end

Measured on main 3b2970829 (IR lane, Dec 19, 2026), 43 Mathlib modules (24 common ones and the 21 largest files), each module's per-thread timeline from Lean's own profiler (`-Dtrace.profiler=true -Dtrace.profiler.output=…`, threshold 2 ms): the main thread's last `Elab.command` sample is the interface barrier (every header, definition, instance, attribute and theorem statement elaborated; only `Elab.async` proof bodies and kernel checks left), and the last sample on any thread the module's end. The time between them is 3.49 s of 148.6 s (2.3%); the median module's is under 1% (Mathlib.Order.Basic 0.2%, Mathlib.Algebra.Group.Basic 0.1%, Mathlib.CategoryTheory.Monoidal.DayConvolution 0.0% of 12 s), the largest 0.51 s (Mathlib.Data.Set.Card, 19.6%). The async proofs already run beside the main thread (the worker threads' spans total about 10 times the wall time) and end within milliseconds of its last command: a module's critical path is its main command thread, and FR1–FR2 would take about 2% off a chain. A module's import (process start to its first command, timed by a first-command `#eval IO.monoMsNow`, which waits on nothing; a last-command one waits for every async proof, on stock Lean as on slean) takes 0.4–1.9 s, 15–40% of most modules' wall time, on every module of a chain. So Avenue 2 comes first, on spec 044's import bases (FR17–FR21: a base extended with the modules the last upstream adds), and Avenue 1 after it. Mathlib v4.36's files are `module` files (`module`, `public import`), so FR4's barrier for them is the `.olean`/`.olean.private` boundary. Dec 19, 2026.

### DEC-3 — Avenue 2's pre-import is a prefix of the cold import order: an exact extension

Measured on main (IR lane, Dec 19, 2026). Mathlib's deepest import chain (its 8,712 modules' import lines) is 179 modules long, Mathlib.Lean.Environment to Mathlib.NumberTheory.ModularForms.LevelOne.GradedRing. Each of its modules run alone, its import timed by a first-command `#eval IO.monoMsNow` and the run by the process's wall time: the chain's runs total 260 s, their imports 107.6 s (41%; median 0.59 s, 90th percentile 0.9 s, most 1.2 s). In a chain module's cold import order (`importModules`'s depth-first post-order over its imports), its predecessor on the chain, the upstream that finishes last, comes last: it and the modules after it are a median 0.2% of the module's import closure. So everything before it can be imported, in that order, while it is still being built, and the import extended with it once it is built gives the cold import's order exactly (FR7): spec 011 FR31's extension of a base whose modules are a prefix of the import's (`plan_extend`), which spec 044 FR21's sessions extend their bases with. What such a pre-import can take off the chain is 106.0 s of its 260 s (40.8%), less each extension's cost (the last module's load, and whatever of the import's finalization does not extend). Dec 19, 2026.

### DEC-4 — Avenue 3 waits: a proof's independent branches hold under 1% of a module's work

Measured on main 9326ad5d2 with 79b6420cc (perf-meta lane, Dec 19, 2026), slean's ported `·`, `case`/`next` and `induction`/`cases` alternative evaluations timed (a local build, not committed): sibling branches form a group, and a group could save the sum of its branches' times less the longest (an upper bound: their metavariable cones not checked). On 27 heavy Mathlib modules (Data.Finset.Card, NumberTheory.ModularForms.SlashActions and JacobiTheta.TwoVariable, Analysis.SpecialFunctions.Gamma.Basic, Trigonometric.Basic and Pow.Real, LinearAlgebra.Matrix.Determinant.Basic and Charpoly.Coeff, Data.List.Basic, Order.Filter.Basic, Data.Nat.Factorization.Basic, SetTheory.Ordinal.Arithmetic, Data.ZMod.Basic, RingTheory.Ideal.Operations, GroupTheory.Perm.Sign, Analysis.Convex.Jensen, Analysis.InnerProductSpace.Basic, Analysis.Complex.CauchyIntegral and others), each run alone with the default threads (54.4 s wall, 127.2 s CPU: `Elab.async` already runs a module's theorems side by side), the groups at a proof's top level could save 0.76 s of CPU (0.6%; 1.37 s, 1.1%, counting nested groups), at most 7% of one module's wall (Data.Nat.Factorization.Basic, 0.09 s of 1.21 s), and no group more than 0.07 s. Std.Data.Internal.List.Associative: 490 groups, 0.82 s of 18.2 s CPU (4.5%), none above 0.04 s. Branches written with `<;>`, `all_goals` or `rcases` patterns were not timed. Dispatching such short branches to other threads would cost about what it saves (FR11's threshold), so Avenue 3 stays behind Avenues 2 and 1 until a corpus shows long independent branches on a module's critical path.


### DEC-5 — Avenue 2's first form reverted: its pre-imports cost a cold build of Lean's library 17% more instructions

Measured by the perf-jit lane, Dec 19, 2026, on a 192-core host: a cold build of Lean's library from source (`cargo xtask slean --library-from-source`'s package, 5,192 jobs, modules as sessions of Lake's process) took 9,243 G instructions and 2,974 s of user time with FR6-FR8's first form (f3462f7c4), against 7,870 G and 2,468 s without it (+17.4% and +20.5%, instruction counts within ±0.2% from run to run), and its wall time grew too. Its pre-imports were asked for every module continuing its last import's longest chain once that import alone was left and had started (DEC-3), each a session importing the module's statements up to that import and keeping the import as a base: a base its module did not take (an extension declined, a pin evicted past a process's sixteen, a module importing cold) was an import paid for nothing, and the build keeps its host's load at 14-20 of 192, so a pre-import's cost is not hidden by idle processors alone. On Mathlib.Topology.Irreducible's cone of 420 modules it had saved 4-7% (254.5 s to 237.4 s on main bfb36c88e, 211.1 s to 202.3 s on 6b145969a, means of alternated runs). FR6-FR8's first form is reverted; a second form must count the pre-imports its builds use and waste, and win on both builds: the library's at most its parent's instructions and user time, the cone's faster.

### DEC-6 — No command is parsed ahead of its turn

From Dec 21, 2026 `lean FILE` parsed the next command on a worker while one elaborated (FR12's first form), and kept that parse when the scope's options, namespace and open declarations, the parser extension's state and the category parser function had stayed the same objects and no parser of Lean's own had read a constant. A program's own parser can read more: after `theorem Ready`, a parser that asks `c.env.contains `Ready` was answered no, one that takes as many arguments as an extension's state says took the number from before, and so with an `IO.Ref` or a file. Valid files were refused (a tactics-lane sweep of Lean 4.37.0's `tests/pkg/lazy_parser` found it, Dec 22). A list of things that must stay the same cannot be complete where parsers are programs. The gain, on 40 modules each, six interleaved runs, 8 processors a module: 0.7% of the wall time on Mathlib for 0.4% more CPU time, 3.3% on `Std` for 1.6% more. It comes back only the other way round: when what a parse read is known in full (every parser it ran is Lean's own, or its reads were recorded) and nothing of that changed. vjeux, Dec 22: "Feel free to delete optimizations that are wrong."

## Open questions

- **OQ1 — Interface representation for Avenue 1:** should an early interface be handed to sibling sessions inside the same worker process via a frozen in-memory `Environment` / `slean-term` handle, or written as a fast partial `.slean` interface pack on disk so cross-worker Lake scheduling works identically?
- **OQ2 — Non-`module` Mathlib theorems with `aux` declarations:** how often do Mathlib `theorem` proof bodies generate auxiliary definitions or persistent extension entries (`simp`/`grind`/`private` lemmas) that downstream modules actually reference, and can we measure the exact safe-to-pipeline fraction across all 8,713 Mathlib modules before implementing FR4?
- **OQ3 — Subgoal cost predictor for Avenue 3:** what lightweight syntactic heuristic (e.g., tactic block token count / presence of `simp`, `grind`, `omega`, `linarith`, `ring`) separates heavyweight subgoals worth spawning from trivial 1-ms `rfl`/`exact` branches?

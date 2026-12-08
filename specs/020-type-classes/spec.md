**ID**: `020-type-classes` · **Created**: 2026-12-08 · **Status**: Draft · **Decider**: vjeux · **Owner**: elaborator core · **Builds on**: spec 001, spec 002

# Type class resolution

> The key words **MUST**, **MUST NOT**, **SHOULD**, **SHOULD NOT** and **MAY** are to be interpreted as described in RFC 2119 and RFC 8174 when, and only when, they appear in capitals.

## Intent

slean resolves type class instances in Rust (`Lean.Meta.SynthInstance`, crates/slean-meta). A user sees exactly what Lean v4.36.0 does: the same instances chosen, the same errors, the same traces when they ask for them, the same profiler accounting, and the same cache behavior across commands. Speed may differ; outcomes may not.

## Terms

- **Query**: one call of `synthInstance?`, `synthInstance`, `trySynthInstance`, `synthInstanceCore?` or `synthPending` on a type.
- **Answer order**: the order in which the tabled search tries instances and propagates answers; it decides which instance wins when several apply.

## Requirements

- **FR1 — Same answers.** For every query, slean MUST return the same result as Lean v4.36.0: the same instance term (up to the same metavariable and universe assignments), or the same failure (`none`, `undef` when stuck, or the same exception).
- **FR2 — Answer order.** Instances MUST be tried in Lean's order: the discrimination-tree candidates sorted stably by priority, the last-declared first among equals, local instances before global ones, erased and non-exported instances skipped as Lean skips them; generator, consumer and resume stacks MUST be processed in Lean's order.
- **FR3 — Traces node for node.** With `trace.Meta.synthInstance` (and its sub-classes `.instances`, `.apply`, `.tryResolve`, `.answer`, `.resume`, `.cache`, `.newAnswer`) or `trace.Meta.synthPending`, slean MUST print the same trace tree as Lean: the same nodes, nesting, messages, success markers and collapsed state.
- **FR4 — Profiler category.** Time spent in `synthInstance?` MUST be accounted under Lean's profiler category "typeclass inference", with the query's head constant as the declaration, as `profileitM` does.
- **FR5 — `MVarId`-keyed maps use Lean's hash.** Maps keyed by `MVarId` (the metavariable context's assignments, its instance-typed metavariables) MUST be read and written with the derived `Hashable MVarId` (`mixHash 0 name.hash`), so that entries written by compiled Lean are found by Rust and the reverse. (Regression of Dec 8: `Name.hash` was used, which flipped tests/elab/9077 and hashmap-implicits.)
- **FR6 — Cache semantics.** The type class cache MUST behave as Lean's: the transient and persistent tiers, keys normalized by free-variable renaming (`SynthNorm`), recorded option and environment dependencies, invalidation when the environment is rolled back, and `debug.synthInstance.checkCacheHits`.
- **FR7 — Limits.** `synthInstance.maxHeartbeats`, `synthInstance.maxSize`, `maxSynthPendingDepth` and the maximum recursion depth MUST stop a search where Lean's stops it, with Lean's messages.
- **FR8 — No extra heartbeats.** A query SHOULD NOT charge more heartbeats than Lean's for the same work (PORT-DESIGN.md: never more than Lean; exact where a test asserts a timeout).

## Verification plan

| Req | Verification | Level |
|---|---|---|
| FR1 | `oracle lean-tests`; `oracle slean-tests` (tests/lean/tc/answer_order.lean, instance_typed_mvars.lean); `oracle lean-bench` | integration |
| FR2 | `oracle slean-tests` (tests/lean/tc/answer_order.lean); `oracle tc-unifier-traces` | integration |
| FR3 | `oracle tc-unifier-traces`; `oracle slean-tests` (tests/lean/tc/answer_order.lean) | integration |
| FR4 | TODO: a test that runs a query under `profiler` and checks the category line | integration |
| FR5 | `mvar_id_hash_of_anonymous`; `oracle slean-tests` (tests/lean/tc/instance_typed_mvars.lean); `oracle lean-tests` (9077, hashmap-implicits) | unit, integration |
| FR6 | `oracle lean-tests` (the tc_cache* tests) | integration |
| FR7 | `oracle lean-tests` | integration |
| FR8 | TODO: per-query heartbeat comparison under `SLEAN_CHECK_HEARTBEATS` | integration |

## Decision log

### DEC-1 — The search tables are plain Rust

The generator and consumer stacks, the table of entries, waiters and answers never reach Lean code, so they are Rust data structures (PORT-DESIGN.md: data that never escapes to Lean is plain Rust). Everything Lean code can observe (metavariable contexts, the cache in `Meta.Cache` and the environment, traces, messages) stays Lean objects. Considered: Lean objects for the tables, as the compiled code has; rejected, since nothing observes them and Rust tables are simpler and faster. 2026-12-08.

### DEC-2 — Faithful first, then the optimization pass

The first port is line for line and measured performance-neutral (Mathlib 40-module sample: instructions x0.9995; typeclass-grh: instructions equal). Algorithmic changes (cached candidate lists, a persistent cross-file cache) come in a separate pass, each held to FR1–FR7. 2026-12-08.

## Open questions

- **OQ1 — Lazy universe metavariables for candidates.** Lean after v4.36 (lean4#16132) creates a candidate's universe metavariables only when it is tried; doing so in slean changes fresh name numbering. Can it keep FR1 (identical metavariable names in messages)?

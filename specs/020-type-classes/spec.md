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
- **FR5 — `MVarId`-keyed maps use Lean's hash.** Maps keyed by `MVarId` (the metavariable context's assignments, its instance-typed metavariables) MUST be read and written with the derived `Hashable MVarId` (`mixHash 0 name.hash`), so that entries written by compiled Lean are found by Rust and the reverse.
- **FR6 — Cache semantics.** The type class cache MUST behave as Lean's: the transient and persistent tiers, keys normalized by free-variable renaming (`SynthNorm`), recorded option and environment dependencies, invalidation when the environment is rolled back, and `debug.synthInstance.checkCacheHits`.
- **FR7 — Limits.** `synthInstance.maxHeartbeats`, `synthInstance.maxSize`, `maxSynthPendingDepth` and the maximum recursion depth MUST stop a search where Lean's stops it, with Lean's messages.
- **FR8 — Heartbeats.** A query's heartbeats MUST follow spec 001 FR5 (DEC-4): its allocations through Lean's allocator charge as in Lean, and every step of the search loop goes through `checkSystem`, so `synthInstance.maxHeartbeats` stops a runaway search.
- **FR9 — Discrimination tree queries.** `DiscrTree.getMatch`, `getMatchWithExtra`, `getMatchLiberal`, `getUnify`, `getMatchKeyRootFor`, `mkPath` and `reduceDT` MUST return Lean's keys and candidates in Lean's order (a node's star edge before its other children, children found by `Key.lt`, the root map folded in its `PersistentHashMap` order) and throw `isDefEqStuck` exactly where Lean does.
- **FR10 — Native resolution.** `SynthInstance.main` MUST be answered by the native engine (slean-meta-arena's `synth`, on the question decoded into the thread's persistent arena), Lean's search answering only where it declines: a trace option or diagnostics on (its traces and those of what it runs are Lean's), a custom `canUnfold`, `maxHeartbeats` or `synthInstance.maxHeartbeats` below Lean's default, `exponentiation.threshold` set, its step budget or `synthInstance.maxHeartbeats` exhausted, a cancelled elaboration, or a term it cannot decode or reduce. Its answers MUST be Lean's (FR1, FR2), and so MUST the cache entries they leave (FR6): the options read through `getRecordedOption` and the unification hints' generation are recorded as Lean's search records them (a superset). Its own memos MUST NOT change an answer: the instance tree's decoded nodes; a metavariable-free goal's `getUnify` candidates, kept across environments only while every unfolding decision they rest on is the same; the nested resolutions' answers, kept across questions only for metavariable-free keys and within one environment. It charges heartbeats per step (spec 001 FR5), and its fresh names may be numbered differently from Lean's (spec 001 DEC-9). A global candidate's universe metavariables take their names when `getInstances` finds it, in Lean's order, and are made only when the search tries it (most candidates never are).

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
| FR8 | `oracle heartbeats`; `oracle lean-tests` (the `synthInstance.maxHeartbeats` tests) | integration |
| FR9 | `oracle lean-tests`; `oracle slean-tests` (tests/lean/tc/discr_tree_generic.lean) (the discrTree, simp, instance, class, synth, grind and unification tests); sabotage controls: a getMatch that skips star edges, a Key.lt with the constructor order reversed, or a BEq Key that compares arities wrongly each fails 6 to 7 of discrTreeKey, discrTreeIota, discrTreeSimp, simpArith1, simpcfg, simpDiag and 366; a Key.hash that changes the star key's hash changes no output (insertion and lookup agree) | integration |
| FR10 | `reserved_names_make_the_levels_fresh_ones_would`; `oracle lean-tests`; `oracle mathlib-modules --strict`; `oracle slean-tests` (tests/lean/tc/native_shadow_agree.lean: a file with chained, local, nested and coercion instances and a scoped `reducible` attribute elaborates in a child process under `SLEAN_DEBUG=synth-shadow` with no differing resolution on standard error; tests/lean/tc/native_cache_deps.lean: resolutions before, inside and after a scoped unification hint, a scoped instance and a scoped `reducible` attribute give Lean's answers; positive control: without the recorded dependencies the hint's resolution inside the scope answers `false`; tests/lean/tc/native_table_eqv.lean: a subgoal equal to an earlier one up to binder names and binder infos finds its table entry and answer, as in Lean (`Expr.eqv`); positive control: with keys compared exactly the second subgoal's answer carries its own binder; tests/lean/tc/native_out_param_scope.lean: under a `∀ n` goal, a postponed instance argument synthesized by `trySynthPending` whose out-params are assigned terms mentioning the nested query's binders gives Lean's answer; positive control: with the out-param metavariables made outside the telescope the nested query fails and the answer carries the goal's instance instead; tests/lean/tc/native_abstract_levels.lean: an answer's levels with metavariables are simplified as Lean's `abstractMVars` simplifies them (`updateMax!`: `simpLevelMax'` even when unchanged), `max 1 (?v+1)` becoming `?v+1`; positive control: with levels rebuilt by `mk_max` the answer keeps `max 1 (v + 1)`; tests/lean/tc/native_cache_shared.lean: a nested query of a later question finds an earlier question's nested answer equal up to binder names, its binders included, as in Lean (one cache for the questions and their nested queries, kept while the environment's tracked generation and declaration log stay, a declined question's answers dropped); positive control: with the cache emptied whenever the environment object changes the later answer carries its own binders; tests/lean/tc/native_cache_persistent.lean: a nested query of a later declaration finds, under the `SynthNorm` key (free variables by position) in the environment's persistent tier, the answer of an earlier declaration's nested query, binders included, as Lean's does (nested queries read and fill Meta's own resolution cache, the native search's variables normalized on the arena; a question's kept nested answers hold while its Meta cache holds the last answered question's key); positive control: with the native cache keyed by free variable ids the later answer carries its own binders; tests/lean/tc/native_names_unused_args.lean: a search whose subgoal, made under a binder of the goal its type does not use, goes through `removeUnusedArguments?` takes the generator's names Lean's search takes (18, `withLocalDeclD redf`'s `mkFreshFVarId` included), as stock; positive control: without the `redf` name the search takes 16; Lean's tests/elab/tc_cache_*.lean (rollback, stale hits under `debug.synthInstance.checkCacheHits`) equal stock) | unit, integration, corpus |

## Decision log

### DEC-1 — The search tables are plain Rust

The generator and consumer stacks, the table of entries, waiters and answers never reach Lean code, so they are Rust data structures (data that never escapes to Lean is plain Rust). Everything Lean code can observe (metavariable contexts, the cache in `Meta.Cache` and the environment, traces, messages) stays Lean objects. Considered: Lean objects for the tables, as the compiled code has; rejected, since nothing observes them and Rust tables are simpler and faster. 2026-12-08.

### DEC-2 — Faithful first, then the optimization pass

The port is line for line, and performance-neutral as measured (Mathlib 40-module sample: instructions x0.9995; typeclass-grh: instructions equal). Algorithmic changes (cached candidate lists, a persistent cross-file cache) come in a separate pass, each held to FR1–FR7. 2026-12-08.

### DEC-3 — The native engine answers

vjeux, Dec 16 (relayed by the coordinator): "go 100% all-out on raw `SynthInstance` / `DiscrTree` wall-time speed to beat Lean decisively on Mathlib", with fresh name numbering free (spec 001 DEC-9). The native engine (slean-meta-arena's `synth` over `discr`, on the arena shared with the native `isDefEq`) answers every resolution it can, Lean's search the rest (FR10); `SLEAN_DEBUG=synth-shadow` runs both and compares, `synth-native-stats` counts its answers and declines. Measured before it became the default (instructions:u, native answering / Lean's search answering, Mathlib v4.36 modules, minimum of warm runs): Algebra/Order/Field/Basic 0.972, Algebra/Group/Basic 0.986, Order/Lattice 0.995, Algebra/Ring/Basic 0.953, Data/Finset/Basic 0.996, Topology/Basic 0.992; in the shadow, 9,393 of 9,393 resolutions agreed on those modules and 58,589 of 58,589 on a sample of Lean's tests. Considered: keeping it opt-in; rejected by spec 006 DEC-8 (no parked experiments) once FR10's gates passed. 2026-12-17.

## Open questions

- **OQ1 — Lazy universe metavariables for candidates.** Lean after v4.36 (lean4#16132) creates a candidate's universe metavariables only when it is tried; doing so in slean changes fresh name numbering. Can it keep FR1 (identical metavariable names in messages)?

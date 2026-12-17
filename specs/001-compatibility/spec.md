**ID**: `001-compatibility` · **Created**: 2026-12-08 · **Status**: Active · **Decider**: vjeux · **Owner**: coordinator, oracle · **Builds on**: —

# Compatibility with Lean

> The key words **MUST**, **MUST NOT**, **SHOULD**, **SHOULD NOT** and **MAY** are to be interpreted as described in RFC 2119 and RFC 8174 when, and only when, they appear in capitals.

## Intent

slean is a drop-in replacement for Lean v4.36.0: any project that builds with Lean builds with slean, with the same messages, the same declarations and the same files. Speed comes from how slean does the work, never from changing the results. Anything that would change results is an opt-in mode, off by default, until the oracle shows identical outcomes.

## Terms

- **Reference**: the release `lean` and `lake` of Lean v4.36.0 (lean4 tag `v4.36.0`), with Mathlib tag `v4.36.0`. The reference moves to v4.37.0 when that is released.
- **Outcome**: a command's messages (text, severity, position), whether a file is accepted, and the declarations added to the environment, values included. Proofs of theorems are exempt (FR2).
- **Fast mode**: any slean behavior that can change an outcome or a heartbeat count compared with the reference: native code (JIT, AOT), alternative kernels in the elaborator, language changes, reordered or cached lookups.

## Requirements

- **FR1 — Same messages.** For every command of every file, slean MUST produce the reference's messages: same text, severity, position and order, up to alpha-renaming of internal generated metavariable, universe metavariable, unique and free variable IDs (`?m.N`, `?u.N`, `_uniq.N`, `_fvar.N`, DEC-9).
- **FR2 — Same declarations.** The declarations slean adds MUST equal the reference's, by name, kind, universe parameters and type, and by value for every declaration but a theorem. A theorem's proof MAY differ from the reference's (DEC-7), and then MUST be accepted by the kernel and by the reference's `leanchecker`, and MUST depend only on axioms the reference's proof depends on (never adding one, such as `Classical.choice`, `sorryAx` or `Lean.ofReduceBool`).
- **FR3 — Equivalent files.** The .olean, .olean.server and .olean.private files slean writes MUST hold the reference's module for the same sources at the same paths (DEC-8), as `slean_olean::equiv` checks: the same imports, declaration names, kinds, universe parameters and types (a theorem's own `_proof_N` auxiliaries' statements part of its proof, DEC-7), the same value for every declaration but a theorem (FR2), and the same extension entries, a theorem's exported axioms being the reference's or fewer, and the compiler's declarations (`Lean.Compiler.LCNF.baseExt`, `monoExt`, `impureSigExt`) the reference's up to a consistent renaming, declaration by declaration, of their `_uniq.<N>` free variables (DEC-9). Their bytes, object layout and sharing MAY differ. Stock Lean MUST read them, and its `leanchecker` MUST accept them. The .ilean and .ir files MUST be byte-identical to the reference's.
- **FR4 — Same verdicts.** Every kernel check slean performs MUST accept and reject exactly what the reference kernel accepts and rejects. Kernel tests in the oracle compare strictly by accept/reject verdict (never letting an accept/reject mismatch pass), and MUST NOT fail on kernel error-message wording differences (`(kernel) …`) or kernel heartbeat/deterministic-timeout count differences (DEC-6).
- **FR5 — Heartbeats (deferred).** Until the heartbeat phase that follows the port, slean uses a cheap heuristic: allocations through Lean's allocator charge as they do in Lean, and Rust code that loops without allocating Lean objects MUST charge per step, so a runaway computation still hits its limit. Parity with the reference's counts is deferred: the oracle reports per-command differences without failing, and a test whose outcome differs only because of a heartbeat count is tracked on a deferred list instead of blocking FR1.
- **FR6 — Same traces.** Trace output (`set_option trace.… true`) MUST be identical to the reference's, node for node, wherever Lean's tests check it.
- **FR7 — Same order.** Import order (each file's depth-first post-order of its imports), tie-breaks among equal-priority instances and simp lemmas, iteration orders of shared hash maps and the order in which type class resolution produces answers MUST be the reference's.
- **FR8 — Fast modes are opt-in.** A fast mode (a memo, a cache or a fast path) MUST be off by default. It MAY become the default only after the oracle shows identical outcomes (FR1, FR2, FR4) with it on, over Lean's tests, lean-bench and every Mathlib module: a full `oracle mathlib-modules --strict` pass (all 8,713 modules at v4.36.0) with no difference, an `.olean` counting as one when `slean_olean::equiv` does not find the reference's module (DEC-8). A sample of modules is not enough (vjeux, Dec 15: a whnf memo turned on after a sample changed six Mathlib instances' definitions). Heartbeat counts are reported but are not part of that bar.
- **FR9 — Lean's own nondeterminism.** Where the reference itself varies between runs (heartbeats charged by timing-dependent task work), slean MUST stay within the reference's observed range, and checks MUST compare against that range, not against one run.
- **FR10 — Same tools.** `slean`'s `lake` MUST accept the reference's command lines and produce the reference's output text, exit codes and build outputs.
- **FR11 — Same panics.** A Lean-level panic the reference raises (`panic!`, `unreachable!`, a `get!` on a missing key or a `none`) MUST be raised by slean at the same point with the same message, and the run MUST go on with the same default value (`Inhabited`, or `pure default` in a monad), so that stderr matches the reference's but for the backtrace (the native stack).

## Verification plan

| Req | Verification | Level |
|---|---|---|
| FR1 | `oracle lean-tests`; `generated_ids_compare_up_to_renaming` (slean-oracle, DEC-9: the generated metavariable, universe metavariable, unique and free variable IDs compared up to consistent renaming); `oracle lean-bench`; `oracle mathlib-modules`; `oracle edits`; `oracle slean-tests` (tests/lean/simp/size_simprocs_fresh_names.lean: the fresh names a simp call with the USize/ISize simprocs draws, the name generator threaded as Lean threads it; tests/lean/elab/depends_on_direct.lean: auto-bound implicits, inductive constructor types, dependent matches, the deprecated colon-equals forms of inductive, structure and class, and unused section variables, with the dependency checks and lint messages run directly on the state; tests/lean/tactic/grind_order_tables.lean: the order solver's tables kept as maps listing their entries in v4.36.0's order, with paths, propagated equalities, contradictions and proofs over weights beyond small integers; tests/lean/tactic/grind_ground_numerals.lean: ground numeral patterns that skip the isDefEq of distinct interpreted values only when no trace option is set, so traced runs show v4.36.0's isDefEq nodes; tests/lean/tactic/subst_dep_elim.lean: subst under a goal whose proofs are delayed-assigned metavariables, with exprDependsOn seeing every equation it depends on; tests/lean/tactic/fun_cases_collect.lean: fun_cases and fun_induction finding the call in a goal whose type and hypotheses hold assigned metavariables; tests/lean/tactic/rcases_subst.lean: rcases/obtain/rintro goals with the substitutions kept per step, as v4.36.0 composes them; tests/lean/sym/lift_lets_windows.lean: Sym.liftLets with nested traversal environments (a closed subterm's lets inside a chain, binders under lets, merging, a long chain); tests/lean/tactic/grind_simprocs_cache.lean: grind's simproc set after the seval set gains and loses a simproc (slean memoizes the set per seval state); tests/lean/meta/resolve_name_direct.lean: name resolution and unresolution (suggestions avoiding locals, _root_, aliases, fresh names avoiding globals) with the monad-generic declarations run directly) | integration, corpus |
| FR2 | `oracle lean-bench`; `oracle mathlib`; `outputs_compare_by_name_and_hash`; `oracle slean-tests` with SLEAN_DEBUG=omega-check (each omega proof, built with its parts shared, the same term as built without); `lean_map_folds_in_std_hash_map_order` (slean-omega's hash map folds in Std.HashMap's order); `selected_variable_data_matches_the_full_data` (the variable Fourier-Motzkin eliminates, and its data, from the counts as from every variable's data); `oracle slean-tests` (tests/lean/tactic/omega_wide_bounds.lean: omega's elimination run natively past i64, with UInt64 bounds, and by the port past i128) | integration, corpus |
| FR3 | `oracle lean-tests`; `compiled_declarations_compare_up_to_renumbered_free_variables` (slean-olean, DEC-9); `oracle lean-bench`; `xtask compiler-diff` (its bar is the module, as slean-olean's equivalence check finds it: a module whose files are equivalent counts as the same module, and differing bytes are reported); `modules_differing_only_in_proofs_are_equivalent` (with a different definition value as the positive control); `oracle slean-tests` (tests/lean/tactic/grind_ground_numerals_fresh_names.lean: the fresh names grind's ground matching draws, which shift the compiler's auxiliary names) | integration |
| FR4 | `oracle arena`; `oracle lean-core`; `oracle mathlib` | corpus |
| FR5 | `oracle heartbeats`; `oracle lean-tests` | integration |
| FR6 | `oracle tc-unifier-traces`; `oracle lean-tests` | integration |
| FR7 | `oracle lean-tests`; `oracle mathlib-modules`; `import_keys_ignore_library_order` | integration, corpus |
| FR8 | `oracle lean-bench`; `oracle mathlib-modules` | integration, corpus |
| FR9 | `stable_commands_exact_varying_within_range`; `oracle heartbeats` | unit, integration |
| FR10 | `oracle lean-tests`; `oracle lean-bench` | integration |
| FR11 | `oracle slean-tests` (tests/lean/compiler/explicit_boxing_unreachable.lean: ExplicitBoxing's and ExplicitRC's panics, in a child lean run with LEAN_BACKTRACE=0; tests/lean/runtime/delegated_panics.lean: the error paths of slean-data's Expr, Syntax and Lean.Util.Path ports, likewise; tests/lean/meta/delegation_panics.lean: the edge paths of ported Data, MetavarContext, Message, Structure and ResolveName functions that used to call their compiled originals, and the held-compiled accessors whose fallbacks called their own symbol, each panic with its message and default) | integration |

## Decision log

### DEC-1 — Lean v4.36.0 is the reference

slean targets the latest release, not master, so the reference is stable and users can compare against a toolchain they have. It moves to v4.37.0 at its release. Rejected: tracking master, a moving target that no project builds against. Dec 7, 2026.

### DEC-2 — Results first, speed through how the work is done

Language changes that would allow faster designs (a canonical module order, step-counted limits, a mandatory module system, pure elaboration) are possible opt-in modes, never defaults, until FR8 holds. Reversing tie-breaks breaks 86% of the files of a 794-file project, so order is part of compatibility. Dec 7, 2026.

### DEC-3 — Proofs may differ only in a fast mode

A theorem's proof doesn't change what depends on it, so a fast mode may produce different proofs once outcomes match. Definitions' values must always match, because later files compute with them. Dec 7, 2026. Superseded by DEC-7 for proofs within its guardrails.

### DEC-4 — Heartbeat parity is deferred until after the port

vjeux, Dec 8: "Can we continue the migration and just use a cheap heuristic for heartbeat and when we're doing with everything then focus on heartbeat parity. This is not worth our time and budget right now when we haven't proven that the architecture will work for the entire project." Heartbeats affect an outcome only for a proof close to its limit, and the reference's own counts vary between runs (676 of 5,663 sampled commands across 10 runs, by up to 3,050). Until the heartbeat phase after the port, FR5's cheap heuristic applies, the oracle reports differences without failing (spec 004 FR11), and nobody matches heartbeats per call or mirrors Lean's allocations. Dec 8, 2026.

### DEC-5 — Native code by default

vjeux, Dec 9: "Yes make it the default." AOT native code passed FR8's bar (all 8,713 Mathlib modules identical with it on, lean-bench item by item, Lean's tests in the landing gate) and is the default (spec 015 FR4). The JIT stays opt-in (spec 015 FR3): it becomes the default once its Mathlib run is identical and not slower than without it. Its Dec 9 run was identical (8,713/8,713) but took 2,719 s against 1,636 s without it (+66%). Dec 9, 2026.

### DEC-6 — Kernel tests check verdict parity, not kernel error wording or kernel heartbeats

vjeux, Dec 12: "This is sketchy, we have a kernel that doesn't run on the official test suite. What can we do" → "Can you update the lean test suite for kernels to not be sensitive to error message and heartbeats?" Why: maintaining two separate kernels (`slean-kernel-lean` for exact stock error messages/heartbeats inside `lean`, and `slean-kernel` NbE for standalone checking) left our fast NbE kernel unverified against Lean's 4,563-file official test suite. Relaxing the oracle's kernel comparisons to check accept/reject verdict parity (still failing loudly on any accept/reject mismatch, especially soundness bugs) while ignoring `(kernel) …` diagnostic wording and kernel heartbeat/timeout counts lets `slean-kernel` (NbE) run directly on the entire official Lean test suite and Mathlib, paving the way to one unified fast kernel across all of slean. Rejected: keeping `slean-kernel` off Lean's official test suite or mirroring C++ kernel error text and allocation heartbeats in NbE. Dec 12, 2026.

### DEC-7 — Theorem proofs may differ by default, within guardrails

vjeux, Dec 14 2026, 20:43 PT, relayed by the coordinator: approved "relaxing `spec 001` for `Prop` (`theorem`) proof terms and turning Step 3 (conflict-directed split pruning in `slean-omega`) ON BY DEFAULT", with three guardrails: "100% identical theorem type signatures", "100% identical computational (non-`Prop`) `def` values", and "Full Lean kernel verification (and stock `leanchecker` acceptance!) + strict axiom-subset rule (`#print axioms` must be a subset of stock Lean's axioms — never adding `Classical.choice`, `sorryAx`, or `Lean.ofReduceBool`!)". Lean theorems are proof-irrelevant: nothing computes with a proof, so a different proof of the same statement leaves every later file's outcome the same.

Its first use, omega's case-split pruning (`SLEAN_TUNE=omega-pruning=on`: in a theorem's value, a branch whose proof of `False` did not use its hypothesis ended the split), stayed opt-in. It was not totally safe: inside a definition the pruned auxiliary theorem changed the value's statement, and in a theorem the unused-variables linter reported a hypothesis only the skipped branch used. It was deleted on Dec 16, 2026, as a parked experiment (spec 006 FR11, DEC-8), with the elaborator's marking of theorem values that only it read. A theorem's own auxiliary theorems are part of its proof: `slean_olean::equiv` lets an auxiliary's statement differ, not the declared theorem's.

Rejected: keeping proofs byte-identical, which makes omega's work exponential in the irrelevant splits Lean explores. Dec 14, 2026.

### DEC-8 — Module files are equivalent, not byte-identical

vjeux, Dec 14 2026, 23:24 PT, relayed by the coordinator: approved moving FR3 "from raw `sha256` `.olean` byte-identity to semantic `.olean` equivalence (`slean_olean::equiv`)", keeping "100% identical declaration names, kinds, and theorem types", "100% identical computational (non-`Prop`) `def` values", "100% identical user errors/warnings" and files "100% readable & accepted by stock `lean` and stock `leanchecker` + strict axiom-subset parity". A module file is data for the modules importing it: two files holding the same declarations, values and extension entries make every importer's outcome the same, whatever their bytes and object layout.

What may differ: the order and sharing of a file's objects (a big number written once and referenced twice, where Lean's compactor writes each occurrence), internal generated counter numbers (`?m.N`, `?u.N`, `_uniq.N`, `_fvar.N`, DEC-9), and theorem proofs within DEC-7's guardrails. What may not: FR1's messages (up to DEC-9 ID normalization), the order a tactic's search takes (which decides what it proves and prints), definitions' values, and the .ilean and .ir files.

Rejected: keeping byte identity, which forbids a smaller or faster representation of the same module. Dec 14, 2026.

### DEC-9 — Internal `?m.N` / `?u.N` / `_uniq.N` / `_fvar.N` counter parity is not required

vjeux, Dec 16, 2026: "do we care about being exact?" → "yes do it". Requiring `slean-meta-arena` (native `isDefEq`, `SynthInstance`, `DiscrTree`) to reproduce stock Lean's exact `Core.ngen` counter increments forced artificial cache-miss mimicry and expensive Obj cache write-back solely so diagnostic messages printed `?m.43` instead of `?m.44`. Internal metavariable and unique ID indices (`?m.N`, `_uniq.N`) have no semantic effect on types, proofs, or `.olean` equivalence (`slean_olean::equiv`). `slean-oracle` MUST alpha-normalize `?m.<N>`, `?u.<N>`, `_uniq.<N>` and `_fvar.<N>` counter indices consistently within each output comparison, each kind on its own, and `slean_olean::equiv` MUST compare the compiler's declaration extensions (baseExt, monoExt, impureSigExt) entry by entry up to a consistent renaming of their `_uniq.<N>` free variables (a child generator's `_uniq.<N>.<M>` included), still failing on any merged or split name and on any other difference (recorded in `DIFFERENCES.md`; universe metavariables and free variables were added Dec 16 when the native `SynthInstance` run's only difference in 339 slean-tests was `_fvar.8020` against `_fvar.7400`, the same generator minting them), and native engines MUST NOT sacrifice speed or copy caches back to Obj solely to match stock Lean's `ngen` counts. Dec 16, 2026.

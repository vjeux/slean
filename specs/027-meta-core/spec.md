**ID**: `027-meta-core` · **Created**: 2026-12-08 · **Status**: Draft · **Decider**: vjeux · **Owner**: elaborator core · **Builds on**: spec 001, spec 002, spec 021

# The Meta core

> The key words **MUST**, **MUST NOT**, **SHOULD**, **SHOULD NOT** and **MAY** are to be interpreted as described in RFC 2119 and RFC 8174 when, and only when, they appear in capitals.

## Intent

slean runs Lean's Meta core in Rust (crates/slean-meta): type inference (`Lean.Meta.InferType`), weak head normalization (`Lean.Meta.WHNF`, `Lean.Meta.GetUnfoldableConst`), the metavariable and declaration queries of `Lean.Meta.Basic`, and unification (`Lean.Meta.ExprDefEq`, `Lean.Meta.LevelDefEq`). Every elaborator, tactic and type class query goes through them. A user sees exactly what Lean v4.36.0 does: the same terms, the same assignments, the same errors and the same traces. Speed may differ; outcomes may not.

## Terms

- **Meta core function**: a function of the modules above that slean runs in Rust (listed in crates/slean-meta/ports.txt).

## Requirements

- **FR1 — Same results.** Every Meta core function MUST return Lean's result: the same expression or level, the same metavariable and universe assignments, the same postponed universe constraints, the same fresh names consumed, and the same exception (`isDefEqStuck` included) where Lean throws one.
- **FR2 — Same caches.** The `inferType`, `whnf` and definitional equality caches MUST be read and written as Lean does: the same keys (the configuration key, assigned metavariables instantiated in transient keys), the transient and permanent tiers chosen by Lean's rule, and nothing cached when Lean caches nothing (a result computed while constraints were postponed).
- **FR3 — Traces node for node.** With `trace.Meta.isDefEq` (and its sub-classes), `trace.Meta.isLevelDefEq`, `trace.Meta.debug` or the other Meta core trace classes, slean MUST print Lean's trace tree: the same nodes, nesting, messages (arrays printed as lists, `[a, b]`), and success markers (a `Bool` node is a success when it returns `true`, a failure when it returns `false`).
- **FR4 — MetaM's message context.** An error a Meta core function throws MUST carry the message context MetaM's `addMessageContext` attaches (the environment, the metavariable context, the local context and the options), as Lean's MetaM code does, never a CoreM one with empty metavariable and local contexts. For example, `mkConstWithFreshMVarLevels` on a constant the environment does not have throws MetaM's unknown-constant error.
- **FR5 — `match_expr` as Lean compiles it.** Ported code whose Lean source matches with `match_expr` or `let_expr` MUST match as Lean's compiled form does (`Lean/Elab/MatchExpr.lean`): `Expr.cleanupAnnotations` on the discriminant and on every function prefix of its application spine (`Expr.appFnCleanup`), the arguments taken as they are, and the head constant after exactly the pattern's arguments. A `match_expr`/`let_expr` `do` element (`meta := true`, the default; `Lean/Elab/BuiltinDo/MatchExpr.lean`) matches `instantiateMVarsIfMVarApp` of its discriminant, and so does each nested `match_expr` on a pattern variable (`match_expr α with | Nat`): an elaborated relation can keep its type as an assigned metavariable (`slean_meta::offset::instantiate_mvars_if_mvar_app`). A plain `match e with | .app f a` and `Expr.isConstOf` stay plain. The shared matcher is crates/slean-meta/src/expr_match.rs (`safe::spine`, `safe::app_of`, `safe::app_args`, `safe::app_args_m`; slean-sym re-exports it), which calls Lean's compiled `Expr.cleanupAnnotations` and `Expr.appFnCleanup`.
- **FR6 — A saved library-search index (opt-in).** With `SLEAN_EXACT_INDEX=1` (the cache directory) or `SLEAN_EXACT_INDEX=<dir>`, the import tree `findImportMatches` builds on first use MAY be saved and, in a later process, mapped instead of built, only when everything the tree depends on is the same: the imported modules and their region files, the entry function, the dropped keys, the task size, the options and recursion limit, whether dropped entries are kept, and the slean binary; and only while no reducibility status of the environment comes from anything but its imports. A search through a mapped index MUST give what the built tree gives: the same candidates in the same order, the dropped entries the same, and the same failures logged.
- **FR7 — Index directories stay bounded and current.** Saving an index MUST NOT delay the search that built the tree: it runs on a dedicated task, which the process waits for when it exits. At most one process MUST save a given index at a time. Saving MUST remove the other indexes of the same import set (built from other files or by another binary, so never readable again), and keep the directory under `SLEAN_EXACT_INDEX_MAX_BYTES` (default 20 GiB) by removing the least recently used indexes first, never the one just saved; leftovers of saves that died MUST be removed too.

## Verification plan

| Req | Verification | Level |
|---|---|---|
| FR1 | `oracle lean-tests`; `oracle lean-tests --rust-check Lean.Meta.InferType,Lean.Meta.WHNF,Lean.Meta.GetUnfoldableConst,Lean.Meta.Basic,Lean.Meta.ExprDefEq,Lean.Meta.LevelDefEq` (the whnf, defeq, unification, tc, universe, matcher and projection tests) | integration |
| FR2 | `oracle lean-tests --rust-check Lean.Meta.InferType,Lean.Meta.WHNF,Lean.Meta.Basic,Lean.Meta.ExprDefEq` (state digests, which include the caches' effects on later results) | integration |
| FR3 | `oracle lean-tests` (etaReducedMvarAssignments, isDefEqCheckAssignmentBug and the other `trace.Meta.isDefEq` tests) | integration |
| FR4 | `oracle slean-tests --rust-check Lean.Meta.Basic` (tests/lean/meta/unknown_constant_context.lean); `oracle lean-tests --rust-check Lean.Meta.Basic` (ppMVars) | integration |
| FR5 | `oracle slean-tests` (tests/lean/meta/match_expr_annotations.lean: `mdata`, `optParam` and `outParam` discriminants, an annotated function prefix and an annotated argument, through ported `let_expr`/`match_expr` recognizers; tests/lean/tactic/omega_let_mvar_type.lean: omega's pushNot on a tactic let whose relation keeps its type as an assigned metavariable) | integration |
| FR6 | `oracle lean-tests`, run twice with SLEAN_EXACT_INDEX naming one directory (the second run maps the indexes the first one saved; the library search tests' outputs are the reference's) | integration |
| FR7 | `index_directories_keep_under_their_budget`; `saving_an_index_removes_its_sets_older_ones`; `oracle lean-tests` with SLEAN_EXACT_INDEX set (its first runs save while later ones map, every result the reference's) | unit, integration |

## Decision log

### DEC-1 — Faithful first, in batches

The Meta core is ported line for line and switched on in batches of thousands of Lean lines, each landing after one gate (spec 004 FR2/FR3): Lean's tests in plain mode, and check mode on the tests that reach the batch's modules. Algorithmic changes come in a separate pass, each held to FR1–FR4. 2026-12-08.

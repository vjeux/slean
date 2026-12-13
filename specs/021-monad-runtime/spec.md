**ID**: `021-monad-runtime` · **Created**: 2026-12-08 · **Status**: Active · **Decider**: vjeux · **Owner**: elaborator core · **Builds on**: spec 002, spec 003

# The monad runtime

> The key words **MUST**, **MUST NOT**, **SHOULD**, **SHOULD NOT** and **MAY** are to be interpreted as described in RFC 2119 and RFC 8174 when, and only when, they appear in capitals.

## Intent

Ported code runs in Lean's monads (`CoreM`, `MetaM`, `TermElabM`, `TacticM`) through Rust handles over the contexts and state cells that compiled Lean passes. This spec states what those handles guarantee: memory safety at the boundary with compiled Lean, and Lean's own semantics for contexts, state, exceptions and backtracking, so a port written on them behaves like the Lean code it translates. Design: PORT-DESIGN.md §4, SAFETY.md §3.

## Terms

- **Handle**: the Rust value for one monad's implicit arguments: per layer a borrowed context and a borrowed state cell (`ST.Ref`), over the inner layer's handle.
- **Guard**: a value holding a layer's state taken out of its cell, putting it back when dropped.

## Requirements

- **FR1 — Handles are not `Copy`.** Handles MUST be passed as `&mut`; a nested computation gets a reborrowed handle; a layered handle reaches its inner layers by reborrowing (`meta_mut()`, `core_mut()`), so a borrow of an inner layer locks the whole handle.
- **FR2 — State through guards.** A layer's state MUST only be taken out of its cell through a guard that borrows the handle mutably; no call into Lean or a Lean closure may compile while a guard is alive. A guard MUST put the state back when dropped, also during unwinding.
- **FR3 — Borrowed reads.** Reading the state MUST NOT require a new reference: a borrowed read gives `&S` to a closure that has no handle. (A clone would make the next in-place update copy the whole state.)
- **FR4 — Contexts as Lean rebuilds them.** A context change (`withReader`, `withLCtx`, `withTransparency`, `withConfig`, `withNewMCtxDepth`, `withIncRecDepth`, `withRef`, `withCurrHeartbeats`, `withOptions`) MUST build the same context object fields as Lean, including the `ConfigWithKey` key and the option flags derived from options.
- **FR5 — Lean's catch rules.** Exceptions MUST be caught only through combinators with Lean's semantics: `try_catch` (`Core.tryCatch`: never interrupts nor runtime exceptions), `try_catch_runtime` (`tryCatchRuntimeEx`: never interrupts), `catch_internal_id`, and each layer's `MonadExcept` instance (`TacticM`'s restores the saved state before its handler).
- **FR6 — Save and restore per layer.** `saveState` and `SavedState.restore` MUST have Lean's semantics at each layer: `Core` (environment, messages, info state kept or restored as Lean does), `Meta` (caches kept, the type class cache rolled back with the environment), `Term` (`restoreInfo`), `Tactic` (goals).
- **FR7 — Calls pass the world.** Applying a Lean closure that is a monadic action MUST pass its arguments, the handle's context arguments in compiled order, and the world token.
- **FR8 — Re-entrant closures.** A Rust closure given to Lean MUST be `Fn + 'static`, capture no handle, and get a handle built from the arguments Lean applies it to (spec 003 FR7).
- **FR9 — `m!` and traces as Lean builds them.** `m!` MUST compose `MessageData` exactly as Lean's `m!` (left-associative, string literals as text chunks, empty ones skipped); `withTraceNode` MUST follow Lean's semantics (the `hasTrace` fast path, profiler thresholds, restoring traces when disabled, the node added under `withRef`); `addMessageContext` MUST capture the environment with dependency recording off (`(← getEnv).setRecordingDeps false`, as `addMessageContextFull`/`addMessageContextPartial` do), so a trace taken during a recording query holds the same environment as Lean's.
- **FR10 — Heartbeats at the boundary.** Heartbeats MUST follow spec 001 FR5 (DEC-4). A result crossing the boundary reuses the incoming `EST.Out` cell when it is exclusive, as compiled Lean's reset/reuse does, and a constant that Rust code builds once (a trace class's or an option's name) is built outside the heartbeat budget (`lean_obj::LeanLazy`), as Lean builds its closed terms at initialization.
- **FR11 — A state layer run from a value.** `StateRefT.run x init` from the inner monad (`GoalM.run goal x` from `GrindM`), and `(x ctx).run init` for a `ReaderT C (StateRefT S I)` layer (`ParenthesizerM`/`FormatterM` from `CoreM`), MUST run `x` on a layer over a fresh `ST.Ref` holding `init` (and over `ctx`) and return `x`'s result with the final state read from that cell; the layer's borrow of the cell MUST NOT outlive the run, and the cell MUST be released when the run returns or unwinds (`StateLayer::run`, `Layer::run`).
- **FR12 — References.** A Lean `IO.Ref`/`ST.Ref` (a builtin reference such as `Lean.Parser.parserAliasesRef`, or a new one) MUST be readable and writable from safe Rust as `ST.Ref.get` (a new reference), `ST.Ref.set` and `ST.Ref.modify` (the value taken out while the function runs, then replaced) do, and an object that is not a reference MUST be refused (`LeanRef`).
- **FR13 — One throwError.** *(review)* Typed Rust monads MUST throw through slean-core's `rt::monad_env::throw_error` / `throw_error_at` (any `TraceM`: the message's context added, at the current reference, `throw_error_at` replacing it as `withRef` does). slean-env's `exception` module serves the forms that are generic over Lean's instances. No crate MUST define its own.
- **FR14 — `liftMacroM` from any elaborator handle.** `Lean.Elab.liftMacroM x` MUST be callable from safe Rust on any handle implementing `slean_elab::util::MacroLiftM` (today `TermElabM`, `TacticM` and `DoElabM`; a layer over `TermElabM` forwards every method to it), with Lean's semantics. The `Macro.Context` is built from the handle: its methods `expandMacro?`, `getCurrNamespace`, `hasDecl`, `resolveNamespace` and `resolveGlobalName` over the environment, checked options, current namespace and open declarations; its reference; its current macro scope; the Core context's `quotContext` (not the main module); and its recursion depth and maximum. The macro starts from the handle's next macro scope, and its final scope is written back. `Macro.Exception.error ref msg` MUST surface as the handle's `throwErrorAt ref msg`, and `unsupportedSyntax` as `throwUnsupportedSyntax`. The macro's recorded extra module uses MUST be recorded and its trace messages added to the handle's trace log, in order.
- **FR15 — One shared layer for Lean's monad-generic helpers.** *(review)* These MUST each have exactly one Rust implementation, in `slean_core::rt` (`log`, `monad_env`, `defaults`, `names`): logging (`logAt` and its forms, `log`, `logException`, `logLint`/`logLintIf`, `getLinterOptions`); `MonadEnv` queries (`getConstInfo`/`getAsyncConstInfo` and their `_with` forms, `getConstInfoDefn`/`Induct`/`Ctor`/`Rec`, `throwUnknownConstant`, `mkUnknownIdentifierMessage(Core)`); the `{}` contexts and states of `MetaM`/`TermElabM`; and the name builders (`name`, `hygienic_private_name`, `static_name!`). The exception is the `Lean.Exception` throws, which live in `slean_env::exception`. A port MUST call these: it MUST NOT keep a local copy, and MUST NOT call a compiled specialization of the generic declaration (`logAt._at_…`, `throwError._redArg`, …). A monad whose instance differs gets a `_with` form that takes that instance (for example `AddErrorMessageContext`), not a copy.
- **FR16 — Lean's generic semantics at every monad.** Each helper MUST behave as the generic Lean declaration does with that monad's instances: `logAt` drops errors on synthetic sorries and honours `warningAsError`; the position comes from `replaceRef`/`getRefPos` and the file map; the message goes through the monad's `AddMessageContext`; `getConstInfo` raises the unknown-constant error with `mkUnknownIdentifierMessage`'s hint, computed over the environment; throws go through the monad's `AddErrorMessageContext`.
- **FR17 — Dictionary forms read the compiled layouts.** *(review)* Compiled code calls the instance-generic forms (`rt::log::log_at`, `log`) for any monad. They MUST read class fields at the compiled layout: fields in declaration order; a parent field holds the parent instance; a single-field class is represented by that field. (v4.36's `MonadOptions` has two fields, so `getOptions` is field 0.)
- **FR18 — `{}` as compiled.** *(review)* `rt::defaults`' contexts and states MUST equal, field by field, the closed constants that compiled Lean builds for `{}`. That covers the scalar fields (taken from the `sset` lines) and the key of the `isDefEq` configuration.
- **FR19 — `modifyEnv` goes through the monad.** `TraceM::modify_env_m(f)` MUST be the monad's `modifyEnv f`. For `CoreM` it is Core's (the environment updated in place, `Core.Cache` cleared). For `MetaM`, and every layer lifted over it, it MUST also clear `Meta.Cache`, as `instance : MonadEnv MetaM` does. A Rust port that changes the environment on behalf of a Lean-generic caller MUST go through it, not through `CoreM`'s.
- **FR20 — Extra module uses are recorded through the monad.** *(review)* `record_extra_mod_use_core(m, module, is_meta, hint)` and `record_extra_mod_use_from_decl(m, decl, is_meta)` in slean-env MUST be Lean's `recordExtraModUseCore`/`recordExtraModUseFromDecl` for every monad at or above `CoreM` (`m: &mut impl TraceM`): the entry added through `m.modify_env_m` (FR19), the `extraModUses` trace through `m`'s `addMessageContext`.
- **FR21 — CoreM's asynchronous helpers without the original.** `Core.wrapAsyncAsSnapshot`'s isolated action (its message log marked reported, trace state, snapshot tasks and info state reset, the action under an `Elab.async` trace node, its exception logged unless an interrupt, `addTraceAsMessages` after it, the output captured by `IO.FS.withIsolatedStreams`) and `Core.traceBlock`'s wait on an unfinished task (under an `Elab.block` trace node, profiled as `blocked`) MUST run in Rust as Lean/CoreM.lean does: the all-Rust binary has no compiled original to delegate to.
- **FR22 — instantiateValueLevelParams' error without the original.** `Core.instantiateValueLevelParams` on a constant without a value (or an opaque one without `allowOpaque`) MUST throw Lean's `Not a definition or theorem: {.ofConstName c.name}` from Rust: through `lean_calls` it bound back to the port itself once its entry is on (the all-Rust binary).

## Verification plan

| Req | Verification | Level |
|---|---|---|
| FR1 | `with_ctx_shares_the_state_cell`; `reader_and_state_layers_compose`; `ci check` (the borrow checker) | unit, CI |
| FR2 | `state_guard_updates_in_place`; `state_guard_puts_back_on_unwind`; `ci check` (the borrow checker rejects a call while a guard is alive) | unit, CI |
| FR3 | `borrowed_read_keeps_state_exclusive` | unit |
| FR4 | `oracle lean-tests`; `oracle tc-unifier-traces` | integration |
| FR5 | `runtime_exceptions_are_recognized`; `try_catch_lets_runtime_exceptions_through`; `oracle slean-tests` (tests/lean/tactic/catch_flavours.lean); `xtask lint-exceptions`; `lint_exceptions_recognizes_error_matches` | unit, integration, CI |
| FR6 | `oracle slean-tests` (tests/lean/tactic/fallback.lean, recovery.lean); `oracle lean-tests` (tc_cache_check_hits_stale) | integration |
| FR7 | `closure_call_passes_the_world` | unit |
| FR8 | `closure_reentrant_application`; `ci check` (the Fn + 'static bound on Closure::from_fn) | unit, CI |
| FR9 | `oracle tc-unifier-traces`; `oracle slean-tests` (tests/lean/tactic/messages_and_traces.lean); `oracle lean-tests --rust-check Lean.Meta.SynthInstance` (tests/elab/366.lean and 815b.lean trace during recording queries) | integration |
| FR10 | `est_out_reuses_the_decoded_cell`; `lean_lazy_is_heartbeat_neutral`; `lean_lazy_with_builds_from_its_data_once` | unit |
| FR11 | `state_layer_run_owns_a_fresh_cell`; `layer_run_owns_a_fresh_cell` | unit |
| FR12 | `lean_ref_gets_sets_and_modifies` | unit |
| FR13 | the oracle's hourly duplicate-helper listing; `review: no crate defines its own throwError` | unit, review |
| FR14 | `oracle lean-tests` (tests/pkg/*: hygiene of macros expanded in module-system private scopes, which caught the main-module quotation context on Dec 11; 4561/0/2) | integration |
| FR15 | `review: no local copy of a shared helper outside slean-core/slean-env, and no Rust naming a compiled logAt/throwError/getConstInfo specialization`; the oracle's hourly copy list; `xtask refscan --calls` | review, CI |
| FR16 | `oracle lean-tests` (message, synthetic-sorry and warningAsError tests); `oracle slean-tests` (unknown-constant messages, tests/lean/meta/linter_*.lean, tests/lean/elab/error_description_widget.lean: a named error's description widget; tests/lean/env/eval_const_generic.lean: the generic evalConst/evalConstCheck; tests/lean/elab/monad_lift_instances.lean: MonadLog and MonadInfoTree through a MonadLift; tests/lean/env/lake_decoders.lean: Lake's Reservoir JSON codecs, PathPatDescr.decodeToml, decodeRoots and PackageEntry.ofV6) | integration |
| FR17 | `xtask core-selftest` (crates/slean-core/tests/lean/log_at_reads_monad_options_field_0.lean: the generic logAt, compiled and Rust, over unspecializable dictionaries reads warningAsError from getOptions); `oracle slean-tests` on linter_init_generic.lean and unused_decidable_linter.lean (compiled generic callers on MetaM's dictionaries) | integration |
| FR18 | `xtask core-selftest` (crates/slean-core/tests/lean/defaults_match_the_compiled_closed_constants.lean: rt::defaults' four empty-structure values against Lean's, structurally, after its positive control) | integration |
| FR19 | `oracle slean-tests` (tests/lean/env/extra_mod_use_meta_cache.lean: a stale Meta cache shifts the hygienic names the test prints; tests/lean/tactic/eval_extra_mod_use_meta_cache.lean: evalTactic's eval path records a non-builtin elaborator's module with MetaM's modifyEnv, and the fresh name printed after it shifts with a stale Meta cache; tests/lean/tactic/grind_eq_both_cache.lean: grind's attribute handlers add their entries with MetaM's modifyEnv, so the right-hand side of a grind _=_ theorem takes the reference's fresh names) | integration |
| FR20 | `oracle slean-tests` (tests/lean/env/extra_mod_use_meta_cache.lean); `review: record_extra_mod_use goes through modify_env_m and addMessageContext` | integration, review |
| FR21 | `oracle slean-tests` (tests/lean/env/core_async_snapshot.lean: what asynchronously elaborated proofs log and print, compared with the reference) | integration |
| FR22 | `oracle slean-tests` (tests/lean/env/instantiate_value_level_params_error.lean: an inductive's error and a definition's value) | integration |

## Decision log

### DEC-1 — Handles are generic over the generated context types

The handles live in the tier-1 core (`lean-obj`), which the generated views depend on, so they are generic over the context and state types; lean-types names the concrete monads (`lean_types::monad::MetaM<'a>`). Considered: handles inside lean-types; rejected, because lean-types is tier 3 (`forbid(unsafe_code)`) and the guard needs the core's one `unsafe` take/put. 2026-12-08.

### DEC-2 — `&mut` handles instead of `Copy` handles

With `Copy` handles, "never hold a state cell's contents across a call into Lean" would be a convention, and a copy captured in a closure could break it. With `&mut` handles and guards the compiler enforces it (SAFETY.md). 2026-12-08.

### DEC-3 — The shared layer sits in slean-core

Every port crate depends on slean-core, so one copy of the monad-generic helpers (FR15) is reachable from all of them. The throws live in slean-env because they need its message helpers. The layer was built after the per-crate copies drifted apart (the oracle's hourly copy list). 2026-12-11.

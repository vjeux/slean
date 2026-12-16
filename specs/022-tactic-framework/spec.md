**ID**: `022-tactic-framework` · **Created**: 2026-12-08 · **Status**: Draft · **Decider**: vjeux · **Owner**: tactics · **Builds on**: spec 001, spec 002, spec 003

# The tactic framework

> The key words **MUST**, **MUST NOT**, **SHOULD**, **SHOULD NOT** and **MAY** are to be interpreted as described in RFC 2119 and RFC 8174 when, and only when, they appear in capitals.

## Intent

A tactic proof elaborated by slean behaves exactly as under Lean v4.36.0: the same tactic runs, the same fallback happens when it fails, the same state survives a failure, and the same messages, info trees and snapshots come out in the same order. The tactic framework is `Lean/Elab/Tactic/Basic.lean` (`evalTactic`, the `TacticM` monad and its catch, restore and recovery rules) with `BuiltinTactic.lean`'s sequencing, as slean-tactic ports them, together with the ported monad-generic tactic code that compiled callers reach through instance dictionaries. Users see no difference; regressions in any of these rules are what this spec keeps out.

## Terms

- **Alternative**: one macro or tactic elaborator registered for a syntax kind (`macroAttribute`, `tacticElabAttribute`).
- **Error exception**: `Exception.error`. **Internal exception**: `Exception.internal id`, among them `unsupportedSyntax`, `abortTactic`, `postpone`, interrupts. **Runtime exception**: the maximum heartbeats and maximum recursion depth errors (`Exception.isRuntime`).
- **Restore with info**: `Tactic.SavedState.restore s (restoreInfo := true)`; without info: `restoreInfo := false`.
- **Generic export**: the compiled symbol of a monad-generic definition, taking instance dictionaries (`l_Lean_Meta_repeat_x27___redArg`), whose port builds its result as a value of the unknown monad.

## Requirements

- **FR1 — Dispatch order.** For a node of kind `k` other than the null kind, `evalTactic` MUST try the macros registered for `k`, then the elaborators registered for `k`, each list in `getEntries` order (most recently added first). Each alternative MUST run under `withTacticInfoContext stx` with the tactic context's `elaborator` set to the alternative's declaration name. A kind with no alternative MUST fail at `stx` with ``Tactic `k` has not been implemented``.
- **FR2 — Fallback and restore.** `evalTactic` MUST save the tactic state before the first alternative. When an alternative fails with an error exception or `abortTactic`, it MUST record the exception with the state at the failure, restore the saved state with info, and try the next alternative. `unsupportedSyntax` MUST move on after the same restore without being recorded. Every other internal exception MUST propagate at once without trying further alternatives. An alternative tagged `[no_fallback]` MUST rethrow its error and `abortTactic` exceptions instead of falling back.
- **FR3 — Reported failure.** When every alternative fails, `evalTactic` MUST restore the state of the last recorded failure (the first registered, last tried: Lean #3770), with info, and rethrow its exception. With nothing recorded it MUST fail at `stx` with `Unexpected syntax` and the indented syntax.
- **FR4 — Null nodes and missing syntax.** A null node MUST evaluate its children in order inside one tactic info context, without tactic incrementality. `.missing` MUST evaluate to nothing. Any other non-node syntax MUST fail with `Unexpected tactic` and the indented syntax.
- **FR5 — Wrapper order.** `evalTactic` MUST run `checkSystem "tactic execution"`, then the profiler's "tactic execution" category for the node's kind, `withRef stx`, `withIncRecDepth` and `withFreshMacroScope`, and, for nodes other than null nodes, the trace node `Elab.step` tagged with the kind. Heartbeat and recursion-depth errors, macro scopes, profiler output and traces MUST therefore come out as in Lean.
- **FR6 — Catch flavours.** In `TacticM`:
  - the code Lean defines before the `MonadExcept Exception TacticM` instance (`evalTactic`, `closeUsingOrAdmit`, `run`) MUST catch with `Core.tryCatch` semantics: no restore, and interrupts and runtime exceptions pass through;
  - `try … catch`, `<|>`, `first`, `observing?` and `catchInternalId` in tactic code MUST use `Tactic.tryCatchRestore`: restore the state saved before the body, without info, then run the handler;
  - `tryCatchRuntimeEx` MUST catch runtime exceptions and MUST NOT catch interrupts.
- **FR7 — Restore rules.** `Tactic.SavedState.restore s restoreInfo` MUST restore the goals and the term, meta and core state of `s` (environment, message log, name generator, metavariable context and the rest of Lean's saved state), MUST keep the current trace state, and MUST keep the current info state unless `restoreInfo`.
- **FR8 — Error recovery.** With `recover` on, `closeUsingOrAdmit` (`·`, `case`, `{ }`) MUST log a failing tactic's exception, runtime exceptions included, admit the main goal and go on with the remaining goals. With `recover` off (`withoutRecover`, and every alternative of `first`/`<|>` but the last) it MUST rethrow.
- **FR9 — Messages, info trees and snapshots.** Tactic blocks MUST produce the same messages in the same order, the same info trees and the same incremental snapshot tree as Lean, including the messages the framework moves into snapshot diagnostics (`evalSepTactics`, macro unfoldings recorded in `tacSnap?`).
- **FR10 — Generic code through dictionaries.** A generic export MUST return, for every monad and instances (user-defined ones included), a computation that yields the same results and exceptions, leaves the same goals and assignments, and calls its function arguments the same number of times as Lean's compiled generic code. It MUST perform the same binds in the same order, since a user monad can tell them apart.
- **FR12 — Registration.** Built-in tactic elaborators, macros, doc strings and declaration ranges MUST be registered in Lean's order with Lean's keys and declaration names, so that `getEntries` order and the `elaborator` names that `[no_fallback]`, incrementality and error messages see are Lean's.
- **FR13 — Profiler categories.** A ported tactic function MUST run under the `profileitM` categories its original runs under (`librarySearch` for `exact?`/`apply?`'s search), so that `-Dprofiler=true` reports Lean's categories (their times aside), each with the time Lean attributes to it rather than to the enclosing `tactic execution`.
- **FR14 — Catch scope.** A ported tactic function MUST catch the exceptions its original catches, over the same calls: a `try … catch` that covers a recursive call in Lean covers it in the port (`Meta.injections` rolls back a hypothesis whose descent fails, `recursion depth exceeded` included, and goes on with the next one).
- **FR15 — Shared subterms.** A ported tactic function's walk over an expression MUST skip what its original skips and visit a shared subterm no more often than its original does: where the original keeps a visited set (`collectFVars`'s `visitedExpr`, Lean/Util/CollectFVars.lean) or a cache, the port keeps one too, so a term costs its size as a graph and not as a tree. A port that walked as a tree instead took 196 s and 33 GB on a Mathlib `congr(…)` term that Lean elaborates in 2.4 s (`MVarId.cleanup`'s used variables, Lean/Meta/Tactic/Cleanup.lean).
- **FR16 — Exact candidate rejection in simp.** Under `SLEAN_TUNE=simp-arena=on`, simp MAY skip the unifier for a candidate theorem whose left-hand side provably fails to unify with the term, and only then: the skipped `isDefEq` would have failed, and the walk that proves it MUST make the calls with effects that the failure would have made (`getFunInfoNArgs`, `inferType`), in the same order, so that the name generator, the metavariable context and every output are unchanged. The walk follows `isDefEqArgs`'s order over the head's `FunInfo` and decides only on rigid heads (local variables without a value, axioms, inductive types, constructors, opaque constants and definitions that the transparency does not unfold, literals); it leaves to the unifier proof irrelevance, unit eta, structure eta, literal encodings, projection functions, matchers, binders, metavariables outside the pattern, unification hints and any step whose effects it does not model. `=shadow` MUST run both and log each wrong rejection (a success, a name minted or a metavariable context changed) to `SLEAN_LOG=simp-arena`; the mode stays opt-in until shadow runs over Lean's tests and Mathlib log none.

## Verification plan

| Req | Verification | Level |
|---|---|---|
| FR1 | `oracle slean-tests` (tests/lean/tactic/fallback.lean: macros before elaborators, most recent first, not-implemented error); `oracle lean-tests` | integration |
| FR2 | `oracle slean-tests` (fallback.lean: restore with info between alternatives, `throwUnsupportedSyntax`, `[no_fallback]`, aborts recorded; interrupts.lean: an interrupt from the first elaborator is not fallen back from); `oracle lean-tests` | integration |
| FR3 | `oracle slean-tests` (fallback.lean: the last tried failure is reported, its state restored); `oracle lean-tests` | integration |
| FR4 | `oracle lean-tests` | integration |
| FR5 | `oracle lean-tests`; `oracle heartbeats` | integration |
| FR6 | `oracle slean-tests` (tests/lean/tactic/catch_flavours.lean: restoring and non-restoring catches, runtime exceptions passing `try … catch`, `tryCatchRuntimeEx`; tests/lean/tactic/interrupts.lean: no catch flavour, `observing?` or `first` catches an interrupt); `xtask tactic-selftest` (crates/slean-tactic/tests/lean/tactic_ops.lean: slean's TacticOps catch flavours, `orElse` and `observing` side by side with Lean's on actions that succeed, fail, abort and hit the recursion limit) | integration |
| FR7 | `oracle slean-tests` (catch_flavours.lean: messages restored, traces kept; tactic_api.lean: saveState/restore); `xtask tactic-selftest` (tactic_ops.lean: TacticOps save_state/restore with and without info, messages, goals, assignments, traces and info trees against Lean's) | integration |
| FR8 | `oracle slean-tests` (tests/lean/tactic/recovery.lean: `·`, `case`, `{ }`, `all_goals`, `any_goals`, `first` and orelse without recovery) | integration |
| FR9 | `oracle slean-tests` (tests/lean/tactic/library_search_trace.lean: `Tactic.librarySearch` nodes classified by their result type, a closed goal printing ❌; tests/lean/tactic/messages_and_traces.lean: message order across snapshots, `Elab.step` traces, info trees); `oracle lean-tests` (server and interactive tests); TODO: `oracle edits` on tactic proofs | integration |
| FR10 | `xtask tactic-selftest` (crates/slean-tactic/tests/lean/repeat.lean: `repeat'Core`, `repeat'`, `repeat1'` in `MetaM`, `TacticM` and `StateT Nat MetaM` with a user `MonadBacktrack`, side by side with the compiled originals) | integration |
| FR12 | TODO: a test comparing the registration order of ported modules with Lean's | unit |
| FR13 | `oracle slean-tests` (tests/lean/tactic/library_search_profiler.lean: `exact?` under `-Dprofiler=true` reports the `librarySearch` category) | integration |
| FR14 | `oracle slean-tests` (tests/lean/tactic/injections_depth.lean: `injections` past a hypothesis that exceeds the maximum depth, closed by `tryAssumption`) | integration |
| FR15 | `oracle slean-tests` (tests/lean/tactic/cleanup_shared_dag.lean: `MVarId.cleanup` on a goal whose type has 2^64 subterms as a tree and 65 as a graph) | integration |
| FR16 | `oracle slean-tests` (tests/lean/simp/simp_arena_rejects.lean, run with the rejection on: local hypotheses with closed left-hand sides, non-linear patterns, the names of metavariables minted afterwards, and proofs, a unit-like type, a literal against a constructor, a reducible definition and structure eta left to the unifier); shadow runs of oracle lean-tests and Mathlib logging no wrong rejection | integration |

## Decision log

### DEC-1 — Generic exports are checked by a differential harness

Lean code never reaches a generic export: the specializer copies any callee given a higher-order argument (`Compiler/LCNF/Specialize.lean`, `shouldSpecialize`, the `.fixedHO` case), even through `@[noinline]` or `@[nospecialize]` wrappers, so neither Lean's tests nor a test file calling `Lean.Meta.repeat'` exercise the port. Check mode cannot compare them either: their results are unrun monadic values, closures that differ in identity between the two implementations. So `cargo xtask tactic-selftest` calls the port's generic symbols and the replaced originals (`slean_lean_<symbol>`) side by side through `@[extern]` entry points, on the same goals from the same state, and compares results, exceptions, final goals and call counts. A sabotaged port fails the harness (34 comparisons for one changed message). Rejected: relying on Lean's tests (they never run the code); check mode (meaningless on closures). Dec 8, 2026.

### DEC-3 — Heartbeats follow spec 001

Ported tactic code charges heartbeats as spec 001 FR5 and DEC-4 say: allocations through Lean's allocator charge as in Lean, Rust loops that allocate no Lean objects charge per step, and parity with the reference's counts waits until after the port. Ports build Lean's closed terms (constant names, constant `MessageData`) once in their module's `init` (a `ports.txt` `init` line), as Lean builds them at module initialization, never per call or on first use. Dec 8, 2026.

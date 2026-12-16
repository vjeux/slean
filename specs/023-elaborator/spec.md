**ID**: `023-elaborator` · **Created**: 2026-12-08 · **Status**: Active · **Decider**: vjeux · **Owner**: frontend · **Builds on**: spec 001, spec 002, spec 003

# The elaborator and command driver in Rust

> The key words **MUST**, **MUST NOT**, **SHOULD**, **SHOULD NOT** and **MAY** are to be interpreted as described in RFC 2119 and RFC 8174 when, and only when, they appear in capitals.

## Intent

Lean's elaborator (`src/Lean/Elab`, minus tactics and deriving), its info trees and snapshots, and the command driver (`src/Lean/Language`, the frontend) move to Rust in the `slean-elab` crate, line for line from the Lean source over lean-types, with every outcome a user sees unchanged: messages, info trees and the snapshot reporting order, declarations, `.olean` files.

## Terms

- **Command driver**: `Lean.Language.Lean.process` and its parts (header processing, command parsing, `doElab`), and `Lean.Elab.Frontend`.
- **Command frame**: the B2 incremental-build recording around one command's elaboration (lean-patches/0070 today).

## Requirements

- **FR1 — Same outcomes.** With the elaborator's ports switched on, Lean's tests and lean-bench MUST give the reference's outcomes (messages, verdicts, declarations, `.olean` bytes), in plain mode and in check mode (spec 004 FR2).
- **FR2 — Same info trees.** Info trees MUST equal the reference's (`#info_trees`, the server's hovers and go-to-definition), and the snapshot tree MUST report messages in the reference's order.
- **FR3 — Lean's algorithms, safe Rust.** *(review)* Each Lean file of the area MUST become one Rust file of the same name with one function per definition, in tier-3 Rust (spec 003 FR1) over lean-types and the monad handles; generic monad code becomes Rust generic over a trait per Lean monad class, implemented by the handles.
- **FR4 — Command frames in Rust.** *(review)* When the command driver is ported, the B2 command frames MUST move from lean-patches/0070 into its Rust, with the same recording.
- **FR5 — Heartbeats.** Heartbeats follow spec 001 FR5 (parity deferred): a Rust loop that allocates no Lean objects MUST charge per step; no allocation mirroring.
- **FR6 — Stack depth.** With the elaborator's ports switched on, an input the reference elaborates without a deep-recursion error, at Lean's default stack or at the `--tstack` its test gives, MUST elaborate without one; `--tstack`'s default stays Lean's (spec 001). The Rust frames that sit under each nested elaboration (the exported entry points, their check-mode wrapper, the ported dispatch) MUST keep cold paths out of line, so that a nesting level costs no more stack than the compiled code's.
- **FR7 — Name resolution's shortcuts are unobservable.** `resolveLocalName` MUST give Lean's answer, and MAY run the global resolutions that only decide `globalDeclFound` when the answer depends on them: when, not skipping auxiliary declarations, the local lookup answers one. `resolveGlobalName` MAY answer from a memo only for the same scope (the environment's constants, extension states and header, whether it exports, the namespace, the open declarations and `backward.privateInPublic`), only while every reserved-name predicate is a builtin one, and never while reads are recorded (spec 030). cedar-spec's `Cedar.Thm.Ext.Datetime.Lemmas` (22 `import all`s) spent most of its time in these resolutions, in Lean as in slean (Dec 13: 299 G instructions in Lean, 210 G → 70 G in slean).
- **FR8 — Non-LSP batch `InfoTree` elision, early `-o` drop, and fused linter summaries are unobservable.** Inside `run_frontend` (never in the LSP server/file worker, REPL, or `--save-incremental`), the command driver MAY: (a) disable `infoState.enabled` per command (and resolve empty `trees` snapshots without panicking or spawning `info_state_substitute_lazy`) when no `.ilean` is written, no custom `@[linter]` is registered, no trace option is set, the command is not `set_option`/`set_option ... in`/`#guard_msgs`/`#info_trees`/`#eval`/custom-elaborated, and every `InfoTree`-reading built-in linter is disabled; (b) elide LSP-only info leaves (`CompletionInfo`, `ChoiceResolutionInfo`, `ErrorNameInfo`, `UserWidgetInfo`) and `TacticInfo.mctxBefore` snapshots when no active linter inspects them (preserving `goalsBefore`/`goalsAfter` pruning, `mctxAfter`, and restoring full recording inside `#guard_msgs`, `#info_trees`, `#eval`, `try?`, and `autoTry`); (c) drop each command's `InfoTree` immediately after command completion when `-i` is not requested (keeping trees under `-i` so whole-file `combine_idents` resolves cross-command aliases such as `@[to_additive]`); and (d) skip disabled built-in linters directly in `run_linters` and share one single-pass context-free `CommandInfoSummary` across `checkUnivs`, `defProp`, `coe`, `unusedSimpArgs`, and `constructorNameAsVariable`. All `.olean`, `.ilean`, and diagnostic outputs MUST stay identical to the reference (spec 001 FR3).
- **FR9 — The pre-definition checks read one summary of a value.** The questions the pre-definition pipeline asks of a value (`betaReduceLetRecApps`'s whether it mentions the clique, the clique partition's used constants, `isNonRecursive`, `eraseRecAppSyntax`'s whether it has annotations, `addDecl`'s whether it uses `sorry`) MUST be answered as their own traversals answer them, and MAY be answered from one summary of the value (slean-data's `fold_consts::summary`, memoized per thread by the value's identity: `foldConsts`'s constants in its order, which of them occur as `.const` subterms, and whether an `mdata` node occurs), the traversals that would find nothing skipped: each walked the whole term with its own set of visited subterms, 6.3% of lean-bench core/simp's instructions.
- **FR10 — The unused-section-variables check walks nothing when there is nothing to report.** `elabMutualDef`'s `linter.unusedSectionVars` check (`!header.type.hasSorry && !val.hasSorry`, then a scan of the declaration's section variables) MUST skip both `hasSorry` walks when the declaration includes no section variable (every definition, instance and example, and a theorem in a scope without `variable`s), since the scan then reports nothing: the walks are pure, so the messages are unchanged.

## Verification plan

| Req | Verification | Level |
|---|---|---|
| FR1 | `oracle lean-tests --landing-gate`; `oracle lean-bench`; `ordinals`; `oxford_lists`; `plurals` | integration, unit |
| FR2 | `oracle lean-tests --landing-gate` (tests using #info_trees); review: snapshot order | integration, review |
| FR3 | cargo xtask unsafe-report --check (slean-elab is on its forbid list); `review: slean-elab file and function mapping` | CI, review |
| FR4 | `review: lean-patches/0070 removed when Language.Lean is ported` | review |
| FR5 | `oracle heartbeats` (report-only until the heartbeat phase) | integration |
| FR6 | `oracle lean-tests --landing-gate` (tests/elab_bench/simp_congr.lean, run at --tstack=16384); `oracle slean-tests` (tests/lean/elab/deep_term_recursion.lean, a term nested 48,000 deep at the default stack) | integration |
| FR7 | `oracle slean-tests` (tests/lean/elab/resolve_name_scopes.lean: auxiliary declarations under projections, shadowing, the same identifiers after the environment, namespace and open declarations change); `oracle lean-tests` (tests/elab/aStructPerfIssue.lean, 1850.lean, 3079.lean, resolveGlobalName.lean) | integration |
| FR8 | slean-elab `info_tree::batch::tests::batch_guards_and_full_info_override`, `info_tree::batch::tests::incremental_save_disables_batch_elision`; slean-elab `linter::info_summary::tests::linter_epoch_advances_monotonically`; `oracle lean-tests` (full 4,563-test suite including info_trees.lean, withSetOptionIn.lean, ppMVarsDocstrings.lean); `oracle mathlib-modules` (byte-identical ilean on to_additive modules); `xtask ide-smoke` (18/18) | unit, integration |
| FR9 | `oracle slean-tests` (tests/lean/elab/predef_summary.lean: a projection-only mention, a beta-redex let rec, a mutual block's cliques and their order, sorry warnings); `oracle lean-tests` | integration |
| FR10 | `oracle slean-tests` (tests/lean/elab/unused_section_vars_no_vars.lean: an unused included variable linted, a proof by sorry not, definitions, examples and theorems without section variables not); `oracle lean-tests` (variable.lean, 12563.lean) | integration |

## Decision log

### DEC-1 — Pilot: Lean.Elab.InfoTree.Main

Monad-generic Lean code becomes one Rust trait per Lean monad class (`InfoTreeM` for `MonadInfoTree`), implemented by the monad handles; combinators take the `&mut` handle and closures over it, `MonadFinally` is the action then the finalizer on its outcome, and monadic exports are checked with their state cells. InfoTree.Main is the pilot. Dec 8, 2026.

## Open questions

- **OQ1 — Order of porting.** Profile share first (spec 002): elaboration of applications and terms before commands; the command driver last, with the B2 frames.

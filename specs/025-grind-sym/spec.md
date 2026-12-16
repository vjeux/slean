**ID**: `025-grind-sym` · **Created**: 2026-12-08 · **Status**: Draft · **Decider**: vjeux · **Owner**: kernel · **Builds on**: spec 001, spec 002, spec 003

# `grind` and `Sym` in Rust

> The key words **MUST**, **MUST NOT**, **SHOULD**, **SHOULD NOT** and **MAY** are to be interpreted as described in RFC 2119 and RFC 8174 when, and only when, they appear in capitals.

## Intent

`grind` (`Lean.Meta.Tactic.Grind`, then `Lean.Elab.Tactic.Grind`) and the symbolic framework it runs on (`Lean.Meta.Sym`) move to Rust (`slean-grind`, `slean-sym`) as faithful ports (spec 002). A user sees no difference: `grind`, `lia`, `grind?` and the `Sym` simplifier succeed and fail on the same goals with the same messages and traces, and every proof they build is checked by the kernel as before. Speed comes from Rust-native e-graph tables (FR8), never from different answers. Heartbeats follow spec 001 FR5: parity is deferred until after the port (spec 001 DEC-4), so ported code charges through Lean's allocator and per step in loops that allocate no Lean objects.

## Terms

- **Address-keyed map**: a container keyed by an object's address (`ExprPtr`, `EMatchTheoremPtr`, pointer-equality caches). Its layout and iteration order depend on where each run allocates.
- **Solver data**: the values grind's solvers compute with whose types are defined in `Init` (`Int.Internal.Linear.Poly`, `Lean.Grind.CommRing.Poly`, `Lean.Grind.AC.Seq`, …): proofs reflect on them, so the kernel evaluates them.
- **Check mode**: `SLEAN_RUST_CHECK` naming a ported module: every call of its entry points runs the port and Lean's original from the same state and compares them (`crosscheck_m`).

## Requirements

- **FR1 — Same verdicts and messages.** On every goal, a ported `grind`/`Sym` function MUST succeed or fail exactly when Lean's does, with the same messages, issues, suggestions and traces (spec 001 FR1, FR6).
- **FR2 — Kernel-checked proofs.** Every proof term grind builds MUST still go through the kernel, and the declarations it produces MUST equal the reference's (spec 001 FR2).
- **FR3 — Solver data keeps Lean's layout and normal forms.** Solver data MUST keep Lean's memory layout (read and built through lean-types' generated views) and MUST be built in the normal forms Lean's code builds, constructor for constructor, since the kernel evaluates it in proofs by reflection.
- **FR4 — Address-keyed maps never reach results.** No result, message or proof MAY depend on the layout or iteration order of an address-keyed map. Every such map of a ported module MUST be listed in crates/slean-grind/ADDRESS-KEYS.md with the traversals of it that reach results, and a traversal that reaches results MUST be order-independent or follow Lean's order.
- **FR5 — Check mode on every entry point.** Each ported entry point MUST run under check mode, which compares its result and the `MetaM` and `CoreM` states with Lean's original on every call. The goal, grind and sym states MUST be put back between the two runs and end as Lean's run left them, uncompared, because their address-keyed maps differ between runs (FR4).
- **FR6 — Interrupted runs are not compared.** A call whose Lean run ends with the interrupt exception (another thread set the cancel token, as `first_par` does to the jobs that lose) MUST NOT be compared, and every other call MUST be.
- **FR7 — Positive controls.** *(review)* Before a port lands, a deliberate break of each ported module MUST make check mode report mismatches (or Lean's tests fail), and the landing commit MUST give the counts. An entry point no test reaches MUST be named as such.
- **FR8 — Rust-native e-graph only with its elaborator.** grind's e-graph tables and queues MAY become Rust-native data only in the same change that moves `Lean.Elab.Tactic.Grind` to Rust, and only while `GoalState.inconsistent` stays readable by the compiled code that reads it (`Lean.Elab.Tactic.VCGen.Driver`, `Lean.Meta.Tactic.BVDecide.Normalize.CollectHyps`, per IR's layout scan).
- **FR9 — Handles in compiled order.** grind's monad handles MUST be lean-obj layers that take a compiled function's trailing arguments in Lean's unfolding order: `SymM` (`Layer` of the sym context and state over `MetaM`, 6), `GrindM` (`ReaderLayer` of the methods over a `Layer` of the grind context and state over `SymM`, 9) and `GoalM` (`StateLayer` of the goal over `GrindM`, 10), passed as `&mut` (spec 021 FR1).
- **FR10 — Every global initialized.** A ported grind or sym module MUST define and set, in its initializers, every global the original module's initializers set (private constants and instances included), since compiled code and the interpreter read them by name and a global left to the original reads as null (spec 024 FR8's rule).
- **FR11 — Lean's profiler categories.** A ported grind or Sym function MUST run under the `profileitM` categories its original runs under, so that `-Dprofiler=true` reports the same categories as Lean (their times aside), each with the time Lean attributes to it rather than to an enclosing category.

## Verification plan

| Req | Verification | Level |
|---|---|---|
| FR1 | `oracle lean-tests`; `oracle lean-bench`; `oracle mathlib-modules` | integration, corpus |
| FR2 | `oracle lean-tests`; `oracle mathlib-modules`; `slean-tests` (tests/lean/tactic/grind_param_fresh_names.lean) | integration, corpus |
| FR3 | `xtask abi-gen`; `xtask abi-selftest`; `oracle lean-tests` | unit, integration |
| FR4 | `review: ADDRESS-KEYS.md lists every address-keyed map of each ported module, checked at landing`; `oracle lean-tests` | review, integration |
| FR5 | `oracle lean-tests` | integration |
| FR6 | `interrupted_results_are_recognized`; `oracle lean-tests` | unit, integration |
| FR7 | `review: each port batch's commit message gives its positive controls and their mismatch counts` | review |
| FR8 | TODO: a layout check that fails when a module outside grind reads a `GoalState` field other than `inconsistent` | unit |
| FR9 | `grind_monads_take_the_compiled_arguments` | unit |
| FR10 | `xtask slean` (its port check lists no unset global of a grind or sym module); `oracle lean-tests` | integration |
| FR11 | `slean-tests` (tests/lean/tactic/grind_profiler_categories.lean) | integration |

## Decision log

### DEC-1 — Port by the bar of results and kernel-checked proofs

The bar is the same verdicts and messages plus kernel-checked proofs, not the same internal states: grind's goal, grind and sym states hold address-keyed maps whose layout differs from run to run even in Lean. Check mode therefore compares results and the `MetaM`/`CoreM` states, and restores the others (PORT-DESIGN.md). Dec 8, 2026.

### DEC-2 — Solver data stays in Lean's types

Solver data is evaluated by the kernel in proofs by reflection, so it keeps Lean's types, layouts and normal forms; only data that never reaches Lean code (the e-graph's tables and queues) may become Rust-native (FR8). Rejected: Rust-native polynomials converted at the boundary, which would add a conversion per proof step and a second normal form to keep identical. Dec 8, 2026.

### DEC-3 — Interrupted calls are not compared

`first_par` cancels the `grind` jobs that lose (tests/elab/try_library_suggestions.lean). Under load the cancellation can land between check mode's two runs, so one run stops early and the other late, and their states differ although neither is wrong: a cancelled computation has no single outcome. Rejected: retrying the call (the token stays set) and comparing up to the interruption (the two runs check the token at different times). Dec 8, 2026.


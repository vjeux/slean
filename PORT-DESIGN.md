# slean: how the Rust port is structured

Status: agreed with vjeux (Dec 8). Memory safety is governed by [SAFETY.md](SAFETY.md) (agreed the same day): it defines the object API, the generated layer and where `unsafe` may appear, and wins wherever the two documents differ.

## In one paragraph

Lean's implementation is not a closed compiler. It's also the library every metaprogram is written against, and users extend every layer of it: parsers, elaborators, tactics, simprocs, delaborators, Lake configurations, server RPC methods. Compiled Lean code calls into it, reads its data structures by fixed field position, and carries inlined copies of its functions. That code includes Mathlib's metaprograms, `Init`/`Std`, and any of Lean's modules not yet ported. So the port keeps three things:
- **Lean's object model**: memory layouts, symbols, calling conventions.
- **Lean's algorithms line for line**: messages, traces, answer order and heartbeat limits are all observable and tested.
- **Lean's module structure**: one Rust file per Lean file.

Rust's freedom goes into how the code is written, not what it computes: idiomatic Rust over generated typed views of Lean's objects, monad handles, `Result` for exceptions. Data that never escapes to Lean code, such as the type class search tables, `grind`'s e-graph queues, the compiler's internal pass data and Lake's scheduler, becomes plain Rust. A generator produces all the calling-convention and registration boilerplate, so a porter translates function bodies and nothing else. Changing the shared representations themselves (interned expressions, Rust-owned elaborator state) comes after the port: it needs slean's own compiler to compile all Lean code.

## 1. What we're porting

Lean's implementation, minus the library people import (`Init`, `Std`), is about 210k lines of Lean code: 106,748 declarations in 1,417 modules. Its C++ (kernel and runtime) is already in Rust.

**The pipeline, per file:**
1. Read the header and import the environment from .olean files.
2. For each command: parse it, expand macros, run its command elaborator. Definitions elaborate their terms in `TermElabM`, on `MetaM` (unifier, type inference, type classes), on `CoreM` (environment, options, messages). Finished declarations go to the kernel. Theorem proofs and linters run as parallel tasks on branches of the environment.
3. At the end: compile definitions (LCNF, IR, then C or the interpreter) and write the .olean.

**State lives in a stack of monads**, each a context (read-only) plus a state cell. Backtracking (`first`, `try`, `<|>`, overload resolution) saves and restores these states; each layer has its own rules for what a restore keeps.

| Monad | Context holds | State holds |
|---|---|---|
| `CoreM` | options, file, namespace, heartbeat budget, cancel token | environment, messages, info trees, name generators, traces |
| `MetaM` | local context, local instances, unifier config | metavariable context, caches (inferType, whnf, isDefEq, type classes), postponed constraints |
| `TermElabM` | declaration name, macro stack, elaboration flags | synthetic metavariables, pending problems, universe names |
| `TacticM` | recovery flags | goal list |
| `CommandElabM` | file, position, snapshot hooks | environment, scopes, messages, linter state |

**Every layer is extensible from Lean code.**
- **Built-in tables:** Lean registers 3,201 built-in entries into 38 tables (elaborators, macros, delaborators, parsers with their formatters and parenthesizers, simprocs, linters, attribute handlers), and user packages add entries to the same tables.
- **Mathlib's own extensions:** counted from declaration lines, Mathlib alone has about 240 elaborators, 410 macros, 290 syntax declarations, 190 delaborators and unexpanders, 38 simprocs and 174 `initialize` blocks.
- **User parsers** work directly on the parser's state (`ParserFn := ParserContext → ParserState → ParserState`).
- **Lakefiles** build Lake's config types and run custom targets in its build monads.
- **Server RPC methods** receive info trees.

**Compiled user code depends on Lean's internals.**
- **Calls:** Mathlib and its 7 dependencies use 4,370 of Lean's declarations, and call 2,079 of them from compiled code, including private helpers that their compiled specializations reach.
- **Fixed field positions:** those specializations read Lean's structures by fixed field position. For example, `EnvExtension.getState` is inlined into callers and reads the environment's extension array at a fixed offset.
- **Building Lean's data:** 2,951 `q(…)` quotations in Mathlib build expressions. Mathlib runs `MetaM` on contexts and states it builds itself (`Mathlib/Lean/ContextInfo.lean`) and keeps `IO.Ref Meta.State` cells of its own. Downstream declarations mention `LocalContext.mk` 71 times, `MetavarContext.mk` 60, `Meta.State.mk` 56 and `Term.State.mk` 47.

## 2. What stays fixed, and where Rust gets its freedom

**Fixed (the shared ABI):**
- **Layouts:** the memory layout of every type that any remaining compiled Lean code builds, reads by field or matches on. This is generated from a scan of the field and constructor accesses in all compiled IR, not decided by judgment. In practice it covers expressions, names, levels, syntax, local and metavariable contexts, constant infos, messages, exceptions, the monad contexts and states, the parser's state and tables, discrimination trees, Lake's configs and jobs, info trees, the environment's public parts (constant map, extension states, header), and the `Lean.Data` containers. The containers must stay bit-compatible with compiled code that keeps modifying the same maps: same bucket counts, split thresholds and collision nodes.
- **Symbols:** every symbol any remaining compiled code references, including boxed variants, `_redArg` forms, private helpers reached through specializations, and the globals holding constants. This is generated from a scan of Mathlib's and `Init`/`Std`'s IR.
- **Observable behavior:** messages byte for byte (built the way Lean's `m!` builds them), trace trees node for node, answer order, and the .olean bytes the writer produces.

**Free:**
- **How the code is written:** idiomatic Rust in place of Lean's compiled monadic code (closures, boxing, instance dictionaries). Exceptions are `Result` with `?`, and typed views and constructors replace raw objects.
- **Data that never escapes to Lean code, as plain Rust:**
  - type class resolution's generator, consumer and answer tables (the algorithm is still `SynthInstance.lean` line for line)
  - `grind`'s e-graph tables and queues (with `grind`'s interactive mode moved in the same step)
  - the compiler's internal pass data (its output, IR and C, stays byte for byte identical)
  - Lake's scheduler, trace store, CLI, manifest and git handling (these reuse slean's existing build engine)
  - both kernels (done)

## 3. Structure of the code

**One crate per subsystem:**
```
lean-types      generated: safe views of Lean's types (lean-calls: calls into compiled Lean)
slean-core      Name/Level/Expr/Syntax functions, Lean.Data, Util, Environment, extensions, CoreM, messages, traces
slean-meta      MetaM: whnf, isDefEq, inferType, instantiateMVars, type classes, discrimination trees, Match
slean-simp      simp, simprocs, rewriting, bv_decide's frontend
slean-tactic    TacticM framework and built-in tactics (rw, apply, induction, cases, omega, conv, ...)
slean-elab      TermElabM/CommandElabM: elaborators, definitions, recursion, do, deriving, info trees, snapshots
slean-grind, slean-sym                    decision procedures (MetaM code; e-graph tables in Rust)
slean-parser    parser combinators and built-in grammars, formatter/parenthesizer, ParserCompiler
slean-pp        delaborator and pretty printer
slean-compiler  LCNF, IR, code generation (exact output; Cranelift via slean-ir)
slean-linter, slean-lake (on slean-build's engine), slean-server
existing: slean-rt, slean-ir, slean-kernel-lean (the elaborator's kernel), slean-kernel (fast checker),
          slean-olean, slean-db, slean-build, slean-oracle, slean-cli
```

**Inside a crate, the code mirrors Lean:** one Rust file per Lean file, one function per definition, same names, same order. The port is then reviewable line by line against Lean, and each new Lean release can be ported as a diff.

**Generated, checked in, one file per Lean module:**
- **Views** for each fixed-layout type: an owned handle, a borrowed view, constructors (through Lean's constructor functions where the type caches data, like `Expr`), field access and functional updates. The views follow the layout rules the compiler uses: boxed fields, single-field structures, enums, cached data, typed containers. Layouts come from the .olean files, or from running Lean's own layout code.
- **Module skeletons:** one typed function per definition, forwarding to the compiled code, plus every symbol form (export wrapper, boxed, `_redArg`, closed-term globals, eliminators). Generic monad code gets the concrete instances it's used at.
- **Built-in data:** parser values with their formatter, parenthesizer, docstring and declaration-range registrations, and derived instances (hashes, orders, equality) emitted exactly or forwarded. Lean's grammar modules are mostly data: `Lean.Parser.Term` needs 914 symbols from 1,280 lines.
- **Calls into Lean closures** for every extension table, and trampolines for Rust closures handed to Lean.

The generator also lists the definitions that have no compiled symbol (`@[inline]`, `@[macro_inline]`, most instances). Those must be translated before their callers.

**Hand-written once, as the runtime every porter uses:**
- **Monad handles:** they rebuild contexts exactly where Lean does (including the unifier config's cache key) and never hold a state cell's contents across a call into Lean code.
- **Exceptions:** runtime exceptions (heartbeats, recursion depth, interrupts), the internal control-flow exceptions (postpone, isDefEqStuck, abortTactic, unsupportedSyntax), and the catch paths that restore or merge messages and info trees.
- **Save and restore:** follows each layer's rules exactly. Any Rust-native state that lives across a save point takes part in it.
- **Messages and traces:** an `m!` macro that builds `MessageData` the way Lean's does, and trace nodes with Lean's nesting.
- **Info trees and incremental snapshots**, which the server and tactic reuse depend on.
- **Registration** of built-ins through each module's initializer, in Lean's order. Rust built-ins get a compiled symbol and declaration, so Lean's tables and `evalConst` find them.
- **Thread safety:** Lean objects handed to tasks are marked as shared.

## 4. What the code looks like

`getLevel`, from `Lean/Meta/InferType.lean`:
```lean
def getLevel (type : Expr) : MetaM Level := do
  let typeType ← inferType type
  let typeType ← whnfD typeType
  match typeType with
  | Expr.sort lvl     => return lvl
  | Expr.mvar mvarId  =>
    if (← mvarId.isReadOnlyOrSyntheticOpaque) then throwTypeExpected type
    else
      let lvl ← mkFreshLevelMVar
      mvarId.assign (mkSort lvl)
      return lvl
  | _ => throwTypeExpected type
```
```rust
// crates/slean-meta/src/infer_type.rs  (Lean/Meta/InferType.lean)
pub fn get_level(m: MetaM, ty: &Expr) -> MetaResult<Level> {
    let ty_ty = whnf_d(m, &infer_type(m, ty)?)?;
    match ty_ty.view() {
        ExprView::Sort(lvl) => Ok(lvl.clone()),
        ExprView::MVar(id) => {
            if id.is_read_only_or_synthetic_opaque(m)? {
                return throw_type_expected(m, ty);
            }
            let lvl = mk_fresh_level_mvar(m)?;
            id.assign(m, &Expr::sort(&lvl))?;
            Ok(lvl)
        }
        _ => throw_type_expected(m, ty),
    }
}
```
`throw_type_expected` builds `m!"type expected{indentExpr type}"` with the `m!` macro, so the message is the same object Lean builds. A Rust built-in sits in Lean's tactic table like any user entry. The framework tries entries in Lean's order, and calls Lean closures through generated wrappers that pass the context and state cells.

## 5. Rules that make "same results" achievable

- **Heartbeats:**
  - Code that allocates Lean objects is charged by the allocator, as in Lean.
  - Rust-native state is charged explicitly at the Lean source's allocation points.
  - The rule is never to charge more than Lean, because the default limit binds every Mathlib declaration.
  - Counts are exact wherever Lean's tests assert a timeout. The kernel already is.
- **Traces and messages** are part of the results bar, because Lean's tests check them with `#guard_msgs`.
- **grind and sym** key about 60 maps by pointer address, so their proof terms can differ from Lean's with no porting bug. Their bar is the same verdicts and messages, plus kernel-checked proofs.
- **During the move,** a module's compiled code keeps serving compiled callers until every one of its symbols is in Rust. Then the module leaves the binary; this is the existing swap-and-check machinery. Rust callers use ported bodies immediately.
- **Checks:**
  - While writing: a smoke run of a few hundred tests, chosen by which code the change reaches.
  - Before each landing: Lean's full test suite and lean-bench.
  - Mathlib: nightly.
  - Debugging: the call-by-call cross-check (results only).
  - Dedicated tests for the hardest semantics: environment branching and realizations, restore rules, parser recovery.

## 6. Owners and schedule

| Subsystem | Lines | Owner |
|---|---|---|
| generator and module skeletons | — | IR + frontend |
| monad runtime, messages, traces | — | elaborator core |
| core vocabulary, Lean.Data containers, Environment, extensions, import path, .olean writer | ~25k | olean/db |
| meta, type classes, simp (critical path) | ~25k | elaborator core |
| elab, info trees, snapshots, command driver | ~35k | frontend |
| tactic framework and built-in tactics, bv_decide frontend | ~25k | new tactics agent (free slot) |
| grind, sym | ~30k | kernel + kernel-perf |
| parser, ParserCompiler, pretty printer, linters | ~24k | runtime |
| compiler, exact | ~18.5k | IR |
| Lake on slean-build, then server | ~31k | build |
| test infrastructure, measurement | — | oracle |

**Schedule, with checkpoints instead of one date.** Yesterday's measured rates were 18–100 lines per hour under the old method, and the agents' experience is that debugging behavior differences, not translation, dominates.

**Order: by profile share, each subsystem optimized right after it's ported.**
- Type classes and the unifier come first (type classes alone are 16% of a Mathlib build), then `simp`, then the elaborator and tactics.
- Each gets its optimization pass as soon as it passes the results bar. For example, type class resolution gets Rust-native tables and a persistent cache across commands right after `SynthInstance` is ported, so speed improves during the port, not only at the end.

The milestones:
- **Weeks 1–2:** the generator, runtime and scans. Meanwhile, work that needs neither: `grind`'s pure solver cores, Lake's CLI and config on slean-build, the compiler's data structures. At the end, pilots on the five hardest kinds of file:
  - `SynthInstance` (riskiest semantics)
  - a monad-generic module
  - an extension-table module
  - `Parser.Term` (data-heavy)
  - a `grind` solver file

  They measure real rates, and I re-estimate from them.
- **Week 4 checkpoint:** core vocabulary and Meta in Rust; Lean's type class and unifier trace tests green.
- **Week 6 checkpoint:** every subsystem ported except stragglers. The exact compiler takes 3–4 weeks after the generator.
- **About week 8:** Lean's compiled implementation leaves the binary, and Mathlib builds identically on the all-Rust slean.

My earlier 3–4 weeks was wrong. Seven to ten weeks is the honest range until the pilots measure it.

## 7. Performance: what the port gives, and what comes after

**The port itself:**
- Removes the overhead of Lean's compiled monadic code: closures, boxing, instance dictionaries.
- Makes type class search tables, `grind`'s queues and the compiler's internals plain Rust.

Borrowing saves less reference counting than it seems: Lean already infers borrowed parameters, and the measured runtime cost is frees, allocation and atomic counts on shared objects. Much of the speed gain is already landing outside the port: the fast kernel, heap images and the database for imports, native code for library tactics, incremental builds.

**After the port, changing the shared representations:** interned expressions, Rust-owned metavariable context and caches, fewer atomic counts. That needs slean to compile all Lean code it runs, Mathlib included, with its own compiler, so field and constructor access can be redirected. That becomes possible once the exact compiler port lands: slean builds Mathlib from source itself, and Lean-built artifacts go through a compatibility mode.

## 8. Alternatives considered

| Approach | Verdict |
|---|---|
| Swap modules by hand on Lean's compiled calling convention (yesterday) | Rejected: agents spent 5–15% of their time on the logic, the rest on Lean's generated C |
| Rust-native data everywhere, converting at the boundary | Rejected: user code builds, reads and receives Lean's data at every layer, and compiled user code reads fields by position |
| Machine-translate Lean to Rust | Rejected as the end state: the output keeps the compiled form and isn't maintainable. Considered as a drafting aid only |
| Faithful port on Lean's object model with generated scaffolding, plain Rust where data doesn't escape, mirrored modules | **Chosen** |
| Rust-native shared types | After the port, once slean compiles all Lean code itself |

## 9. Risks

- **Specializations and closures:** they're the hard part of the generator. Specialized copies may forward to Lean's compiled code for a long time; each needs per-case validation before the compiled code leaves.
- **Behavior differences:** order, restore rules, messages, traces, limits. These are the main cost; the pilots measure it.
- **Compile times** for about 300k lines of Rust plus generated code: one generated file per module across crates that follow Lean's import graph, with cargo times measured before committing.
- **Address-keyed maps** in `grind`, `sym` and elsewhere make some outputs differ for reasons that aren't porting bugs. They're audited per subsystem, and kernel-checked proofs are the bar there.

**ID**: `016-generator-glue` · **Created**: 2026-12-08 · **Status**: Draft · **Decider**: vjeux · **Owner**: IR · **Builds on**: spec 002, spec 003

# The binding generator and its glue

> The key words **MUST**, **MUST NOT**, **SHOULD**, **SHOULD NOT** and **MAY** are to be interpreted as described in RFC 2119 and RFC 8174 when, and only when, they appear in capitals.

## Intent

lean-abi-gen's `calls` half and xtask's export generation connect ported Rust functions to compiled Lean: typed skeletons over compiled declarations, C entries for ported declarations, forwarders for the rest of a swapped module, and its initializers. A port is reachable only through this glue. A wrong symbol form or initializer order breaks programs that never call the ported function, so these promises hold for every module the generator touches, not just the ones a test happens to run.

## Terms

- **Swapped module**: a Lean module whose required symbols Rust defines (`cargo xtask slean` links the original object renamed `slean_lean_<symbol>`).
- **Required symbols**: what `stdlib` refuses to leave undefined in a swapped module: symbols other linked code references, initializers, public declarations and their `_redArg` forms, with their `___boxed` wrappers.
- **Schedule**: `calls::init_schedule`, a module's initializer steps after its imports: init entries and eagerly computed constants.
- **Plain mode**: ports on (`SLEAN_RUST` unset), their results used. **Check mode**: `SLEAN_RUST_CHECK`, which runs the port and the original and returns the original's results.

## Requirements

- **FR1 — Complete symbol forms.** For a ported declaration, the generated exports MUST define its `l_X` and every other form its IR has (`___boxed`, `_redArg`, `_redArg___boxed`), and MUST forward every other required symbol of its module to the original, so that one port swaps the whole module.
- **FR2 — The schedule is Lean's.** `init_schedule` MUST list exactly the steps of the module's C initializer: init entries in exactly C's order, and exactly the constants C computes eagerly (`l_X = _init_l_X()`; not closed terms, not simple ground declarations, not init-entry globals).
- **FR3 — Imports in Lean's order.** A generated initializer MUST initialize its imports as Lean's `emitInitFn` does: the runtime initializer the non-`meta` imports' runtime initializers, the comptime one the `meta` imports' runtime initializers, the combined one every import's, in the module's header order. The registration order of environment extensions, attributes and builtins follows from it, and environment images depend on it.
- **FR4 — Signatures agree by construction.** *(review)* A generated entry MUST call the ported Rust function with exactly the skeleton forwarder's signature (the monad handle first, owned or `&` per the IR's borrow flags, `Result` for an `EIO` result), so that a port with any other signature fails to compile.
- **FR5 — Check mode compares state.** An entry with state cells (a monad handle's state references, or `ST.Ref` arguments of a custom monad) MUST be checked through `crosscheck_m` with those cells. A `_redArg` entry MUST poison exactly the slots its IR drops with `box(0)`, and pass only kept cells and owned arguments.
- **FR6 — Plain and check gates.** A port MUST land only after `lean-tests` pass in plain mode and in check mode on the binary that lands.
- **FR7 — Constants are globals.** A skeleton function for a zero-parameter compiled definition MUST read its global variable, with a new reference for the caller, and MUST NOT call it.
- **FR8 — Built from the linked build.** Export generation and the schedule check MUST read the `.olean`/`.ir` files of the Lean build whose objects are linked (with slean's lean-patches), not another toolchain's.

## Verification plan

| Req | Verification | Level |
|---|---|---|
| FR1 | `xtask slean` (stdlib refuses a partly defined module); `oracle lean-tests` | integration |
| FR2 | `xtask abi-gen --check-init-order` | integration |
| FR3 | `imports_run_in_header_order`; `meta_imports_run_in_the_comptime_initializer`; `imports_keep_order_when_filtered`; `unknown_import_initializer_is_an_error`; `xtask abi-gen --check-init-order` | unit, integration |
| FR4 | `review: each change to calls::exports keeps the generated call on the skeleton's spelling` | review |
| FR5 | TODO: an abi-selftest case per handle (MetaM, CoreM `_redArg`, a custom monad with ST.Ref cells) whose deliberately wrong state write the check reports | unit |
| FR6 | `oracle lean-tests` (twice: plain, and with `SLEAN_RUST_CHECK`) | integration |
| FR7 | `xtask abi-selftest` (`invalidExtMsg`, `instInhabitedOptionFlags`: an object and a scalar constant read through their skeleton functions) | unit |
| FR8 | `xtask abi-gen --check-init-order` (Lean.Elab.Import gains an import from lean-patches 0040) | integration |

## Decision log

### DEC-1 — A swapped module's initializer runs the original's

The generated initializer runs its imports (FR3), then the original's initializer, then copies the original's globals into the Rust ones. That is right for every module whose ported functions are not reached through builtin registration tables. Registered closures still run the originals. SAFETY.md replaces it with `init!`: the schedule's constants evaluated by slean-ir's interpreter at startup, registrations pointing at the exports. Frontend's generated translations of constants and registrations were tried first and are deleted under SAFETY.md. 2026-12-08.

### DEC-2 — The 8d622e4 segfault: imports in sorted order

8d622e4 swapped Lean.Compiler.LCNF.Basic. Its generated initializer took the imports from the object's undefined `initialize_*` symbols, a sorted set, so with the port on, imports were initialized alphabetically, and with it off (the original's initializer) in header order. Environment extensions were registered in two different orders. An environment image built under one order and restored under the other gave `getGlobalInstancesIndex` another extension's state, and `#eval 1 + 1` segfaulted (reverted in 0c96d48). Positive control: with sorted imports and a shared image directory, a run after another mode's segfaults; with header order, every mode passes. Fixed by FR3. Check mode alone did not catch it, which led to FR6. 2026-12-08.

### DEC-3 — Calls inside a swapped module stay in the original

The swap renames a Rust-defined symbol's definition and its references inside the original object. Original code that calls a ported function from within its own module keeps calling the original. Every exported entry that reaches a behavior must therefore be ported, as build found porting `getDeclCore?` alone in PhaseExt (whose `getMonoDecl?` calls `getDeclCore?._redArg` internally). 2026-12-08.

## Open questions

- **OQ1 — Image keys.** Should an environment image's key include the extension registry (names in index order), so that a registration order mismatch is a cache miss rather than a crash? (Raised with the image's owners.)

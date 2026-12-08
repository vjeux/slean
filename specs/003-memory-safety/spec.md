**ID**: `003-memory-safety` · **Created**: 2026-12-08 · **Status**: Draft · **Decider**: vjeux · **Owner**: frontend (core API), every crate owner · **Builds on**: spec 002

# Memory safety

> The key words **MUST**, **MUST NOT**, **SHOULD**, **SHOULD NOT** and **MAY** are to be interpreted as described in RFC 2119 and RFC 8174 when, and only when, they appear in capitals.

## Intent

slean works directly on Lean's reference-counted objects. Rust keeps that memory-safe only if `unsafe` is confined to a small audited core behind sound abstractions. Everything else, all ported code included, is checked safe by the compiler. The design record is [SAFETY.md](../../SAFETY.md).

## Terms

- **Tier 1 (core)**: the object API (`lean-obj`), the runtime's allocator, object headers and layouts, closure application, thunks, tasks and promises, libuv bindings, .olean region mapping, JIT/AOT execution, the container twins' internals and the cross-check's object walk.
- **Tier 2 (glue)**: generated files that connect Rust to compiled Lean: exports, calls into compiled code, globals, closure trampolines.
- **Tier 3**: every other crate, ported code and generated views included.

## Requirements

- **FR1 — Tier 3 forbids unsafe.** Every tier-3 crate MUST have `#![forbid(unsafe_code)]`.
- **FR2 — Tier 1 is audited.** Every `unsafe` block in tier 1 MUST carry a `// SAFETY:` comment stating the invariant it relies on. A crate's count of `unsafe` blocks MUST NOT grow without review.
- **FR3 — Glue is macro invocations only.** Tier-2 files MUST contain only invocations of tier-1 macros (`export!`, `import!`, `global!`, `trampoline!`) and MUST be generated, never hand-written.
- **FR4 — Ownership in the types.** No tier-3 signature may carry a raw object pointer. Constructors MUST take their fields by value, so that one owned reference moves into the object.
- **FR5 — Checked reads.** Reading an object's fields MUST check its shape (scalar or object, kind, tag, field counts) against the layout first. A value of the wrong type MUST read as wrong data or panic, never as memory corruption.
- **FR6 — State guards.** Monad handles MUST NOT be `Copy`. A state cell's contents MUST only be taken through a guard that mutably borrows the handle, so calling into Lean or a Lean closure while the state is out doesn't compile.
- **FR7 — Re-entrant closures.** A Rust closure handed to Lean MUST be `Fn + 'static` and MUST NOT capture a monad handle. Its glue builds a handle from the call's own arguments.
- **FR8 — Threads.** Lean objects MUST NOT cross threads except through `Shared<T>` (marks the graph multi-threaded) or `Persistent<T>` (reference count 0).
- **FR9 — Panics stop at the boundary.** A Rust panic MUST NOT unwind into C. The glue MUST abort with the panic's message, location and backtrace.
- **FR10 — Memory errors are caught.** Every landed batch MUST pass Lean's smoke tests under the runtime's debug mode, which poisons freed memory and checks every reference-count operation.
- **FR11 — Lean's catch rules.** Ported code MUST catch exceptions only through Lean's named combinators (`try_catch`, `try_catch_runtime`, `catch_internal_id`), never by matching every error, which would catch interrupts and heartbeat errors that Lean's `tryCatch` lets through.

## Verification plan

| Req | Verification | Level |
|---|---|---|
| FR1 | TODO: CI check that each tier-3 crate root has `#![forbid(unsafe_code)]` | CI |
| FR2 | TODO: `xtask unsafe-report` with per-crate budgets | CI |
| FR3 | TODO: CI lint over generated glue files | CI |
| FR4 | `constructors_take_exactly_their_arguments_references` | unit |
| FR5 | TODO: tests reading objects of the wrong shape through views | unit |
| FR6 | TODO: `compile_fail` doctest calling into Lean while a state guard is held | unit |
| FR7 | TODO: `compile_fail` doctest capturing a handle in `Closure::from_fn` | unit |
| FR8 | TODO: `compile_fail` doctest sending an `Obj` to a thread | unit |
| FR9 | `catching_lets_the_panic_unwind`; TODO: a test that a panic in an export aborts with its message | unit |
| FR10 | TODO: `oracle lean-tests-smoke` on the debug-mode build | integration |
| FR11 | TODO: lint against matching `Err(_)` on `Exception` | CI |

## Decision log

### DEC-1 — Keep Lean's object layout, confine unsafe behind sound abstractions

On Dec 8 the ported crates held 1,699 `unsafe` blocks and the generated code 48,665. Two bugs reached main: a use-after-free in every generated constructor, and a segfault after a module swap. The root cause was an object API that was `lean.h` in Rust syntax, not Lean's layout: a checked handle over a Lean object is as safe as `Arc`. Rejected: Rust-native data everywhere (the boundary moves, it doesn't disappear, and user code crosses it constantly). Dec 8, 2026.

### DEC-2 — No generated translations of compiled code

The module initializers (32,370 `unsafe` blocks) and the parser data (71k lines) had been generated from IR with manual reference counting. Both are deleted: slean's interpreter runs scheduled constants at startup, and grammars are regenerated as safe calls to ported combinators from their definitions in the .olean files. Dec 8, 2026.

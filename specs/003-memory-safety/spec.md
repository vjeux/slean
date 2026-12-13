**ID**: `003-memory-safety` · **Created**: 2026-12-08 · **Status**: Draft · **Decider**: vjeux · **Owner**: frontend (core API), every crate owner · **Builds on**: spec 002

# Memory safety

> The key words **MUST**, **MUST NOT**, **SHOULD**, **SHOULD NOT** and **MAY** are to be interpreted as described in RFC 2119 and RFC 8174 when, and only when, they appear in capitals.

## Intent

slean works directly on Lean's reference-counted objects. Rust keeps that memory-safe only if `unsafe` is confined to a small audited core behind sound abstractions. Everything else, all ported code included, is checked safe by the compiler. The design record is [SAFETY.md](../../SAFETY.md).

## Terms

- **Tier 1 (core)**: the object API (`lean-obj`), the runtime's allocator, object headers and layouts, closure application, thunks, tasks and promises, libuv bindings, .olean region mapping, JIT/AOT execution, the IR interpreter's value and reference-count core (it executes the IR's own inc/dec and reset/reuse exactly), the container twins' internals and the cross-check's object walk.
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
- **FR12 — Tier 1 honors the runtime's ownership.** A tier-1 wrapper MUST pass each runtime function its object arguments with the ownership the function declares: a borrowed pointer for `b_lean_obj_arg`, an owned reference of its own for `lean_obj_arg`.
- **FR13 — Closure captures are traversable.** A Rust closure handed to Lean MUST hold its captured Lean values as the Lean closure's fixed arguments, where `lean_mark_mt` and `lean_mark_persistent` reach them, and its Rust function MUST be `Send + Sync`, so it cannot hold a Lean value of its own. A value captured inside the boxed function keeps a non-atomic count when the closure crosses threads. A thread-local closure (`from_fn_local`) MAY hold Lean values of its own; marking it multi-threaded or persistent MUST abort.
- **FR14 — No arbitrary code execution when loading files from disk.** Loading any file from disk (`.olean`, `.slean`, `.slean-regions`, `.ir`, `.ndjson`, REPL pickles, import images, exact-index caches, or cached JIT/AOT outputs) MUST NOT execute native machine code or jump through unvalidated pointers embedded in the file. All executable code MUST go through slean's own compiler / IR engine rather than being loaded as raw native code or function pointers from disk. Every binary data file loaded via `mmap` MUST be bounds-, alignment-, and tag-validated before dereferencing, and any untrusted file failing validation MUST be refused cleanly (falling back to regeneration from `.lean` source where applicable). Loading native shared libraries (`--plugin`, `--load-dynlib`, `precompileModules`) or cached `.so` files MUST NOT happen silently from untrusted inputs; any Lean-compatibility escape hatch for native plugins MUST be explicit and clearly gated.
- **FR15 — Rust values in external objects.** A Rust value an external object owns MUST be `Send + Sync + 'static`, so that it holds Lean values only as multi-threaded or persistent ones, which `lean_mark_mt` and `lean_mark_persistent` need not reach (its class's `foreach` visits nothing), and it MUST be dropped exactly once, by its class's finalizer, when the object is freed. One class serves one Rust type, and a typed read of an external of any other class MUST give nothing. A compactor MUST write an external only as the Lean object its value gives for compaction, in the external's place and once per external, and MUST refuse an external whose value gives none.
- **FR16 — Identity-keyed tables keep their keys alive.** A table keyed by an object's address (a visited set, a pointer cache) MUST hold a reference to each key (`lean_obj::PtrMap`, `lean_obj::PtrSet`) or keep every key alive otherwise for the table's life (the walked root, a vector of its inputs): a freed object's address, reused by a new object, must never read as the old entry (the `graphplay` and `veil` corpus bugs, Dec 12).
- **FR17 — Kept objects and freed regions.** A cache that keeps Lean objects past the call that made them (a thread-local table of resolver answers) MUST never release them once `Environment.freeRegions` has unmapped regions since they were kept: those objects may lie in the unmapped memory, so a release, a thread's exit or a replacement included, would write there. Such a cache keeps its objects in a `lean_containers::regions::Kept` (or records `lean_containers::regions::generation()` with them), which forgets them when slean-env's `freeRegions` has counted an unmapping since (the `leanchecker --fresh` SIGSEGV, Dec 13: slean-pp's resolver facts released at the main thread's exit after the imports' regions were freed).

## Verification plan

| Req | Verification | Level |
|---|---|---|
| FR1 | `cargo xtask unsafe-report --check` (its FORBID list: each crate root, binaries included, says `#![forbid(unsafe_code)]`; every crate is on exactly one of its lists); xtask tests `every_crate_is_on_one_list`, `crate_roots_include_binaries` | CI |
| FR2 | `cargo xtask unsafe-report --check` (TIER1_BUDGETS: budgets and SAFETY comments in audited crates; PENDING_BUDGETS: budgets that only go down for crates not audited yet and for porting crates migrating) | CI |
| FR3 | `cargo xtask unsafe-report --check` (GLUE: lean-obj macro invocations only); `glue_files_hold_macro_invocations_only` | CI, unit |
| FR4 | `constructors_take_exactly_their_arguments_references` | unit |
| FR5 | `a_wrong_shape_panics`; `out_of_range_fields_panic`; `out_of_range_scalars_panic`; `ctor_fields_and_scalars_are_checked` | unit |
| FR6 | `Layer::state` (its `compile_fail` doctest uses the handle while a guard is held); positive control `positive_controls_compile` | unit |
| FR7 | `Closure::from_fn` (its `compile_fail` doctest captures a handle); positive control `positive_controls_compile` | unit |
| FR8 | `Shared` (its `compile_fail` doctest sends an `Obj` to a thread); `shared_values_cross_threads_with_balanced_counts`; `make_mut_on_a_shared_value_copies`; `persistent_holds_only_count_zero_objects` | unit |
| FR9 | `catching_lets_the_panic_unwind`; TODO: a test that a panic in an export aborts with its message | unit |
| FR10 | `xtask batch-check`; `memory_reports_are_recognized`; `oracle lean-tests-smoke` (run with the toolchain of cargo xtask slean --memcheck, spec 010); `inc_of_a_freed_object_aborts_with_a_report`; `double_free_aborts_with_a_report` | CI, integration, unit |
| FR11 | `review: cargo xtask lint-exceptions (joins CI once its findings reach zero)` | review |
| FR12 | `conversions_give_consuming_runtime_functions_their_own_reference` | unit |
| FR13 | `closure_captures_are_marked_with_the_closure`; `the_audit_bounds_the_constructors_and_locates_violations`; `the_landed_bound_is_recognized` (`xtask closure-audit`: 0 sites since the bound landed on both constructors, Dec 11); `closure_captures_cross_threads_with_balanced_counts`; `Closure::from_fn_with` (its `compile_fail` doctest captures an `Obj` outside `captures`); `local_closures_apply_on_their_thread`; `local_closures_abort_when_marked_multi_threaded`; TODO: `from_fn`'s own `Send + Sync` bound once every capturing site moved | unit |
| FR14 | `.slean` stores (slean-term): `refuses_a_node_kind_outside_its_enum`; `refuses_a_child_past_the_end`; `refuses_a_child_that_is_an_unused_slot`; `refuses_an_index_slot_of_a_missing_string`; `a_corrupted_expression_index_misses`; `validate_catches_bad_string_offsets`. Import images (gap 3, `slean-image`, spec 011 FR11): `tampered_images_are_refused`; `images_of_unlisted_code_are_not_saved`; `a_changed_byte_breaks_the_mac`; `code_names_are_lean_functions_only`; `code_sets_hold_exactly_their_addresses`; `closures_point_only_at_listed_code`; `pointers_reach_only_objects`; `objects_are_well_formed`. Cached shared libraries (gap 3, `slean-ir`): `jit::seal::tests::{only_a_library_sealed_under_this_key_verifies, a_library_sealed_before_its_rename_verifies_after_it, the_key_is_made_owner_only_and_a_shared_one_is_refused}`; `a_shim_defines_what_the_process_lacks_and_imports_what_it_has` (a changed cached shim is refused and rebuilt); `lazy_loading_decides_from_imports` (an unsealed ahead-of-time library is refused before `dlopen`). Names IR chooses (gap 6, `slean-ir`): `abi::native_tests::{natives_from_the_system_libraries_are_refused_but_libm_math, registered_symbols_are_natives}`; `an_extern_naming_a_c_library_function_is_refused` (the JIT no longer calls a C library function an `@[extern]` names; `sqrt` still runs). Import images of interpreted code (gap 2 with `slean-ir`): `stub_closures_point_at_exported_lean_named_functions` (the interpreter's stub closures point at exported `l_slean_ir_stub_*` functions, the only code an image may name). TODO: negative tests across `.olean`, `slean-image`, `SLEAN_EXACT_INDEX`, `.ir`, and `dlopen` plugin gates (spec 017 DEC-2) | unit, integration |
| FR15 | `external_values_round_trip`; `external_of_another_type_reads_nothing`; `external_values_drop_once`; `external_compacts_as_its_replacement` (lean-obj); `live_externals_compact_as_their_replacement` (slean-olean-abi) | unit |
| FR16 | `ptr_set_keeps_its_elements_alive` (lean-obj); review of address-keyed tables | unit, review |
| FR17 | `kept_objects_are_forgotten_once_regions_are_freed` (lean-containers); review of caches that outlive their call (slean-pp resolver facts, slean-env memos, slean-compiler imported entries) | unit, review |

## Decision log

### DEC-1 — Keep Lean's object layout, confine unsafe behind sound abstractions

On Dec 8 the ported crates held 1,699 `unsafe` blocks and the generated code 48,665. Two bugs reached main: a use-after-free in every generated constructor, and a segfault after a module swap. The root cause was an object API that was `lean.h` in Rust syntax, not Lean's layout: a checked handle over a Lean object is as safe as `Arc`. Rejected: Rust-native data everywhere (the boundary moves, it doesn't disappear, and user code crosses it constantly). Dec 8, 2026.

### DEC-2 — No generated translations of compiled code

Generated code never transliterates Lean's compiled code. Grammars are generated as safe calls to ported combinators from their definitions in the .olean files. The generated initializer translations are deleted as their modules move to export!. The earlier generated initializers (32,370 `unsafe` blocks) and parser data (71k lines) are why. Approved by vjeux with SAFETY.md, Dec 8, 2026.

Module initialization: a module's own compiled initializer runs and, under spec 002 DEC-8, registers the Rust exports and fills the Rust statics. The exception is a module with ported constants (export!'s `global` form). Its compiled initializer would register the original's value before the Rust value is stored, so its initialization runs through slean's interpreter (init!), which stores the Rust value before the registrations read it (spec 016). For other modules, init! is deferred, and it MUST exist before any module's compiled object leaves the binary. A startup test checks that every module's Rust exports are the registered ones, and it fails for a module whose compiled initializer is removed. The deferral is an execution decision taken under vjeux's delegation of execution details, not his decision. Dec 8, 2026.

### DEC-3 — Transition rules

Decided by vjeux, Dec 8 ("do it"). Until every crate is migrated:
- The porting crates' `unsafe` budgets are frozen at their Dec 8 counts and only go down; a crate that reaches 0 moves to the forbid list.
- The legacy ports from the first attempt count as tier 1 until they are rewritten or deleted, by Dec 11.
- `slean-coverage`, the development-only coverage instrumentation, is tier 1 and is not linked into slean.

Dec 8, 2026.

### DEC-4 — Eliminate all unneeded unsafe blocks

vjeux, Dec 12: "please have an agent work on removing all the unsafe blocks that are not needed". Every crate whose `unsafe` is leftover pre-safe-API code rather than a genuine tier-1 boundary (runtime, memory-mapped regions, JIT/AOT, C/C++ FFI) is migrated onto `lean-obj`'s safe API and moved from `PENDING_BUDGETS` into `FORBID` (`#![forbid(unsafe_code)]`), with budgets lowered in every commit: `slean-lake`, `slean-meta` and `slean-grind` (already at 0 hand-written blocks), then `slean-core` (107 blocks), `slean-frontend` (94, keeping only `dynlib` if needed), `slean-kernel-lean` (175), and `slean-leanobj` (261, deleting dead legacy code and moving any genuinely needed tier-1 primitive behind `lean-obj` with a `SAFETY:` comment and reviewed budget). Also check `slean-record`, `slean-cli`, `slean-build` and `slean-export` for any trivially removable blocks. One dedicated agent (`frontend`, the owner of this spec's core API) drives this track continuously while the rest of the fleet closes the all-Rust finish line. Dec 12, 2026.

### DEC-5 — No arbitrary code execution when loading files from disk

vjeux, Dec 12: "Can you add something in the spec that we shouldn't ever allow arbitrary code execution when loading any file from disk. Everything should be going through our compiler. Let me know if there are known gaps for this." Why: loading cached or imported files (`.olean`, `.slean`, `.slean-regions`, REPL pickles, import images, exact-index caches, `.ir`, or AOT caches) must treat disk artifacts as data, never as trusted native code or raw function pointers. Executable code enters only through slean's own compiler / IR engine (and any native `.so`/`.dylib` plugin compatibility path must be explicitly gated rather than run silently). Known gaps to close under FR14: (1) `.olean` / `.slean-regions` / REPL pickles / `SLEAN_EXACT_INDEX` unvalidated pointers and v3 closures in `slean-olean-abi` (spec 017 DEC-2); (2) `slean-image` v3 closure relocation on `~/.cache/slean/images/`; (3) `slean-ir` disk-cached AOT `.so` and plugin-shim `.so` `dlopen` (replace with in-memory Cranelift JIT or verified-only cache); (4) `slean-frontend` `dlopen` for `--plugin` / `--load-dynlib` / `precompileModules` (stock Lean compatibility surface; run `.ir` through slean's compiler/JIT or require explicit opt-in); (5) `slean-db` `PARTS` raw `.olean` root hints and `slean-term::Frozen` `mmap` bounds checks; (6) `.ir` `@[extern]` arbitrary `dlsym` resolution (allowlist or gate untrusted FFI symbols). Dec 12, 2026.

Gap (5)'s `slean-term` part is closed (Dec 12): `Frozen::open_mapped` refuses a node kind byte outside its enum before any node is read, then runs `Frozen::validate` before handing out the store (every child id below its kind's count and not an unused slot, string and level-list entries inside their arenas, strings UTF-8, the ids inside metadata and syntax, and the index slots of the kinds whose entries point elsewhere), and a mapped index lookup probes each slot at most once and compares only ids below the count. On the arena Mathlib export's store (107 M expressions, 3.7 GB) opening takes about 0.3 s instead of 0.3 ms. `slean-db`'s own record ids (its constant, module and part tables) are its part of gap (5): `Db::validate` checks them, but `Db::open` does not run it.

# slean: memory safety architecture

Where `unsafe` may appear in slean and how everything else stays safe. The contract is [spec 003](specs/003-memory-safety/spec.md); `cargo xtask unsafe-report --check` enforces it on every submission. Sections 1 and 6 record where the work started (measured on Dec 8) and how it was planned.

## Summary

Rust gives memory safety only when `unsafe` is confined behind sound abstractions, the way the standard library confines it inside `Vec`, `Arc` and `RefCell`. Before this design (section 1), slean had not drawn that line:
- Its object API was `lean.h` in Rust syntax.
- Two of its generators turned Lean's compiled code into Rust.
- Ported code talked to the C ABI directly.

The fix is not to abandon Lean's object layout: a checked, typed handle over a Lean object is as safe as an `Arc`. The fix is three tiers:
- a small hand-written core where `unsafe` is allowed and audited
- generated FFI glue that may only use the core's macros
- everything else under `#![forbid(unsafe_code)]`, checked by the compiler

## 1. Where it started, measured on main (Dec 8)

**Ported code** (13 subsystem crates, excluding legacy and generated files): 1,699 `unsafe` blocks and 1,001 `unsafe fn`. Counted by `cargo xtask unsafe-report`, by kind:

| Kind | Blocks | What replaces it |
|---|--:|---|
| Calls into compiled Lean through hand-declared `extern`s | 827 | generated typed calls with safe signatures |
| Field and scalar reads | 186 | checked views |
| Raw pointer casts (`from_raw`, `as_raw`, `transmute`) | 180 | generated exports; raw pointers private to the core |
| Building objects | 117 | generated constructors |
| Manual reference counting | 110 | `Clone`/`Drop` handles end to end |
| Runtime, IO, state cells, closures | 61 | safe `IO`, state guards, safe closures |
| Other | 218 | the core API below |

By crate (blocks): Lake 362, core 420, meta 316, parser 274, grind 227, sym 40, elab 36, tactic 24.

**Generated code** (lean-abi, 48,665 `unsafe` blocks; the crate was deleted Dec 11, 2026):
- 32,370 in the module initializers and built-in registrations, translated from IR with manual reference counting
- ~12,600 in unchecked view accessors
- 1,903 in calls into compiled Lean

**One generator emitted compiled code as Rust:** the parser data file, 71k lines with 3,879 `static mut` globals and 8,637 manual reference-count calls. Together with the initializers, that's the pattern vjeux rejected: porting Lean's compiled form instead of its source.

**Unsound "safe" API:** `StateRef::take` and `modify` require that nothing calls into Lean until the state is put back. Monad handles are `Copy`, so nothing can enforce it. If Lean code runs in that window, it reads a placeholder as a state record and corrupts memory.

**Consequences so far:**
- the use-after-free in every generated constructor this morning
- main segfaulting on `#eval 1 + 1` after a module swap, now reverted (0c96d48), cause not yet found

## 2. Three tiers

| Tier | Contents | `unsafe` |
|---|---|---|
| **1. Core** | `lean-obj`: object handles and checked access; the runtime's allocator, object headers and layouts, closure application, thunks, tasks and promises; libuv; .olean region mapping; JIT/AOT code execution; the container twins' internals; the cross-check's object-graph walk | allowed, hand-written, every block with a `SAFETY:` comment; the runtime part is about 2.5k lines |
| **2. FFI glue** | exports (every symbol form), calls into compiled Lean, globals compiled C reads by symbol, closure trampolines | generated from IR signatures; files contain only invocations of tier-1 macros (`export!`, `import!`, `global!`, `trampoline!`); an xtask lint enforces it |
| **3. Everything else** | all ports, engines, Lake, tools, generated views and constructors | `#![forbid(unsafe_code)]`, compiler-enforced |

Every export needs one unsafe frame, where C hands Rust raw pointers. That frame lives in the tier-1 macro that the tier-2 glue invokes, never in a port.

### Tier-1 crates

These are the only crates that may hold `unsafe` code. Every other crate says `#![forbid(unsafe_code)]` at its root, except the two generated glue crates (`lean-glue`, `lean-calls`), whose files only invoke tier-1 macros. Each crate's budget (its count of `unsafe` blocks) and the review that set it live in `TIER1_BUDGETS` (xtask/src/unsafe_report.rs). `cargo xtask unsafe-report --check` runs in CI and enforces three things: every block has a `SAFETY:` comment, no crate goes over its budget, and this list names exactly the crates of `TIER1_BUDGETS`.

<!-- tier1-crates:begin -->
| Crate | Its `unsafe` |
|---|---|
| `lean-obj` | the object core: object handles, checked access, closures, thunks, external values |
| `slean-rt-core` | the runtime: object layouts, the allocator, tasks, IO, the lean.h mirrors, the libuv port, and each Lean version's C ABI |
| `slean-olean-abi` | the .olean reader, writer, compactor and import maps (region mapping, object layouts) |
| `slean-ir` | the IR interpreter's and the JIT's object handling and native calls (JIT/AOT execution) |
| `slean-term` | the kernel term store's arena: bulk, chunked and mapped expression tables |
| `slean-record` | the raw recording readers: entry, diff and syntax fingerprints, and the command hooks |
| `slean-leanobj` | the runtime `export!`'s generated glue: compiled originals called by address, local ELF symbols, module initializers, static Lean objects |
| `slean-cadical` | CaDiCaL's C++ API (cadical-sys), the C entries of Lean's CaDiCaL bindings on Lean's external objects, and libc's memory streams (bv_decide in process) |
| `slean-image` | import images: mapping, relocation, and the fork of the background save |
| `slean-kernel` | the NbE kernel's arenas: the huge-page allocator, zeroed atomic tables and unchecked index reads |
| `slean-frontend` | `Lean.Dynlib` (dlopen, dlsym, dlclose, module initializers) and the call of Lean's C++ shell `lean_main` |
| `slean-olean` | region archives' system calls (mappings, `copy_file_range`, `FICLONE`) and image files' mapping |
| `slean-coverage` | sanitizer-coverage callbacks: development-only instrumentation, not linked into slean |
| `slean-cli` | mimalloc as Rust's global allocator |
| `slean-db` | the database file's mapping and `MADV_DONTNEED` advice, and its `#[repr(C)]` record sections read and written in place |
| `slean-ndjson` | the export reader's bulk expression-store writes and reads (its `read` module; the codec modules forbid unsafe code) |
| `slean-kernel-lean` | the pthread stack-bounds read of the kernel's stack check |
| `slean-build` | `lean_initialize_runtime_module`, once per `slean build` process |
| `slean-test-stubs` | no `unsafe` block: `#[unsafe(no_mangle)]` stand-ins for the Init functions the runtime calls, in unit-test binaries only |
<!-- tier1-crates:end -->

## 3. The safe core API

- **Ownership in the types:**
  - `Obj` and typed handles are owned (`Clone` retains, `Drop` releases); `&T` is borrowed.
  - `from_raw` and `as_raw` are private to the core.
  - Constructors take owned values only, so this morning's bug class can't be written.
- **Checked reads:** `view()` checks scalar vs object, object kind, tag and field counts against the layout. That's about 3 instructions, once per destructure. Then it hands out typed borrowed fields:
  ```rust
  match e.view() {
      ExprView::App { f, a } => ...,   // f: &Expr, a: &Expr
      ExprView::Sort(l) => ...,
  }
  ```
  Data of the wrong type with the same shape reads as wrong data, never as memory corruption.
- **Updates:** `make_mut` updates in place when the object is exclusive and copies otherwise. This is Lean's reset/reuse, and the container twins rebuild nodes with it too.
- **Threads:**
  - `Obj` is `!Send`. A Rust-originated send goes through `Shared<T>`, which marks the object graph multi-threaded.
  - `Persistent<T>` covers objects with reference count 0 (from .olean files and images). It is `Send + Sync`, for read-only parallel work such as the kernel.
- **Statics:** `LeanStatic<T>` is itself the `#[no_mangle]` global that compiled C reads (`repr(transparent)` over the pointer). It is set once in initialization order and read as `&T`.
- **Typed values:** `LArray<T>` (iterators yielding `&T`), `LString` (reads as `&str`), `Nat`, `IORef<T>`, `IO<T> = Result<T, IOError>`.
- **Closures:** `Closure::from_fn` takes a `Fn` that is `'static` and captures no handle, because Lean may call it re-entrantly. Typed `call(&mut handle, args)`.
  - A closure's captured Lean values are the Lean closure's own fixed arguments (`Closure::from_fn_with(captures, …)`), so `lean_mark_mt` and `lean_mark_persistent` reach them when the closure goes to another thread (a task, a promise, an asynchronous extension's update) or into an .olean. A Lean value captured inside the boxed Rust function is out of their reach: its count stays non-atomic while two threads retain and release it (the computedFields use-after-free). The Rust function is therefore `Send + Sync`, which an `Obj` is not. A continuation that never leaves its thread may keep Lean values of its own through `Closure::from_fn_local` / `from_monadic_fn_local`: its external class aborts when `lean_mark_mt` or `lean_mark_persistent` reaches it, so a misjudged site fails loudly instead of racing.
- **Identity:** safe `ptr_eq` and `addr`, plus maps that keep their keys alive, for pointer-identity caches. A shape-checked `downcast` replaces `unsafeCast`.
- **Hashing:** `Hash` and `Eq` for handles are generated from Lean's own `Hashable` and `BEq` instances, never picked by hand. The type class port's one real bug was a hand-picked hash.
- **Heartbeats:** a safe `charge(n)`.

**Monad handles are not `Copy`:**
- Code passes `&mut MetaM`. Layered handles reborrow (`t.meta_mut()`), so a Meta guard locks the whole tactic handle.
- State changes go through a guard that borrows the handle mutably. While it's out, no call into Lean or into a Lean closure compiles:
  ```rust
  let mut st = m.state();     // takes the state out; borrows `m`
  st.mctx = new_mctx;         // in place when exclusive
  drop(st);                   // puts it back
  infer_type(m, e)?;          // only now can we call into Lean again
  ```
- Reads borrow, `m.with_state(|s| ...)`, with no handle inside. A clone would make the next update copy the whole state.
- Generic combinators pass the handle into their closures (`FnOnce(&mut M) -> R`).
- A re-entrant export builds its own handle over the same state cells. That's sound because the guard blocks every path out of Rust while the state is taken.
- **Exceptions:** only Lean's own catch combinators (`try_catch`, `try_catch_runtime`, `catch_internal_id`), plus a lint against matching `Err(_)` directly. A bare match would silently catch interrupts and heartbeat errors, which Lean's `tryCatch` never catches.

## 4. Generated code: no compiled-form logic

| Generated today | Becomes |
|---|---|
| Views with unchecked accessors | safe code over checked primitives (0 `unsafe`) |
| Calls into compiled Lean with raw decoding | `import!` invocations with typed safe signatures |
| Hand-written exports in ports | `export!` invocations generated from one safe typed function per Lean definition |
| Initializers and registrations translated from IR (32k `unsafe`) | deleted; slean's interpreter runs each scheduled constant's IR at startup (2,032 small terms, milliseconds), and registrations point at the export symbols |
| Parser data transliterated from IR (71k lines) | deleted; regenerated as safe calls to the ported combinators, from the grammar definitions in the .olean files, not the IR; the grammar modules stay compiled until then |

## 5. Verification

- `#![forbid(unsafe_code)]` in every tier-3 crate; CI fails otherwise.
- `cargo xtask unsafe-report` on the scoreboard, per crate. A tier-1 count can only grow with review. Legacy ports count as tier 1 until rewritten, with a deadline.
- An xtask lint checks that FFI glue files contain only macro invocations.
- Miri and property tests on the core, with slean-rt alone (Miri can't run compiled Lean). Random object graphs check balanced reference counts and no leaks.
- The runtime's debug mode on every landed batch, being built now:
  - freed blocks are poisoned and quarantined, which also catches Rust heap bugs, since slean-rt is the allocator
  - every reference-count operation is checked
  - double frees and writes after free are detected
  - known blind spots: JIT-inlined reference counts, and reads of freed fields that touch no count
- An AddressSanitizer build of slean, nightly, with the debug mode telling ASan about freed blocks.

## 6. Plan and cost (as planned on Dec 8)

| Day | Work | Owner |
|---|---|---|
| 1 | Core API, `&mut` handles, state guards, safe closures | frontend, elaborator core |
| 1 | Views regenerated safe, tier-2 macros, init via the interpreter | frontend, IR |
| 2–3 | Each crate migrated until `forbid(unsafe_code)` compiles; porting resumes per crate on the safe API | every owner |
| 2–3 | Parser data regenerated from grammar definitions | runtime |
| ongoing | Runtime, exact kernel, olean reader and interpreter shrunk to their irreducible tier-1 core | owners |

- **Runtime cost:** expected under 1% (a header check per destructure). It's measured on lean-bench before landing.
- **Compile time:** about flat.
- **Schedule cost:** about 3 days on the port. In exchange, every ported line is memory-safe by construction, and the compiler checks it.

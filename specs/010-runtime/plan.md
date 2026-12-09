# Plan: slean-rt-core as the tier-1 core (spec 010 FR11, SAFETY.md §2)

slean-rt-core holds Lean's whole runtime today: about 14k lines and 380 C entry points, with an
unsafe budget of 1045. SAFETY.md's tier 1 keeps only what is inherently unsafe: the allocator,
object headers and reference counts, layouts, closure application, thunks, tasks and promises,
and the libuv edges. That is about 2.5k lines. Everything else moves onto the safe API
(lean-obj) in a tier-3 crate, with its C entry points exported through IR's `export!`.

## Crates

- `slean-rt-core` (tier 1): the runtime's unsafe core. lean-obj depends on it, and only on it.
- `slean-rt-std` (tier 3, `#![forbid(unsafe_code)]`): runtime functions on lean-obj's safe API,
  their C entry points exported through `export!`'s `native` form.
- `slean-rt`: what every other crate depends on. It re-exports slean-rt-core, links slean-rt-std,
  and keeps the Rust signatures of the entries that move for callers not yet on lean-obj.
- The Nat and Int arithmetic entries stay in slean-rt-core while lean-obj's num.rs calls them.
  They move in the same change that puts num.rs on limbs (frontend).

## What stays (tier 1, `slean-rt-core`)

| File | Contents |
|---|---|
| alloc.rs, memcheck.rs | block allocator, big blocks, the debug mode |
| lean.rs, lean_data.rs, lean_scalar.rs | headers, inc/dec, layouts, `lean_alloc_*`, scalar boxing |
| object.rs (part) | constructor, closure, array and string object layouts; `lean_mark_mt`, `lean_mark_persistent`, `lean_dec_ref_cold` and freeing |
| apply.rs, apply_gen.rs | closure application |
| task.rs, time_task.rs, mutex.rs | thunks, tasks, promises, the thread pool, `Mutex`/`Condvar` primitives |
| io.rs (part) | libuv edges: the event loop, timers, handles that wrap OS resources |
| startup.rs, init.rs, stack_overflow.rs, llvm.rs | process start, module initialization entry points, guard pages |

## What moves (tier 3, a new `slean-rt-std` with `#![forbid(unsafe_code)]`)

| From | What | Notes |
|---|---|---|
| process.rs | `IO.Process` spawn, wait, kill, environment | `std::process` |
| sharecommon.rs | `ShareCommon` | lean-obj's `PtrMap` keeps keys alive |
| string.rs | `String` operations (`push`, `append`, positions, UTF-8 validation, comparisons, hashing) | `LString` with in-place `make_mut`; the C-string entry points (`lean_mk_string(const char*)`) keep a tier-1 frame |
| object.rs (part) | `Array`, `ByteArray`, `FloatArray` operations | lean-obj's `LArray`/`ArrayMut` (3e447f4) |
| nat.rs | big `Nat`/`Int` arithmetic | small-number fast paths stay inline in lean.h; the limbs are read and built through lean-obj |
| float.rs, hash.rs | float formatting and parsing, hashes | |
| io.rs (part) | files, directories, environment, time, random | `std::fs`, `std::env` |

Each entry keeps its C name (`lean_string_push`, `lean_nat_big_add`, ...). The tier-2 glue is
one `export!` invocation per entry, giving the symbol, the C signature (owned `T`, borrowed `&T`,
scalars) and the Rust function. The unsafe frame is the macro's.

## Needs

- IR: `export!` entries for runtime symbols that implement `@[extern]` declarations
  (`lean_string_push` for `String.push`) or have no Lean declaration at all (`lean_nat_big_add`,
  called from lean.h). They use plain C signatures, with no monad handle.
- frontend (lean-obj): `LString` byte access and in-place `push`/`append` with capacity growth;
  `Nat` limbs (read `&[u64]`, build from limbs); `ByteArray`/`FloatArray` handles; the string
  and array constructors on core primitives, so lean-obj stops calling the entries that move.

## Order and checks

process, sharecommon, string, arrays, nat, io: smallest and least hot first. Each step:
- removes its unsafe blocks from slean-rt-core, and `unsafe-report --check` lowers the budget in
  the same commit;
- passes lean-tests-smoke and lean-bench on the oracle, plus the memcheck smoke;
- reports lean-bench numbers before and after, from the same machine, for the hot paths
  (string, arrays, nat).

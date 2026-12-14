# Freezing shared declarations

*Chapter 1, deep dive 2. Status: on in batch elaboration, off in long-lived processes.*

## The `big_struct_dep` benchmark

One of Lean's elaboration benchmarks, `big_struct_dep`, declares a single structure:

```lean
-- Lean 4 (stock): tests/elab_bench/big_struct_dep.lean, abridged
set_option maxHeartbeats 0

inductive T : Nat → Type where
  | mk : {n : Nat} → T n

structure M where
  b0 : Nat
  b1 : T b0 → Nat
  b2 : T (b1 .mk) → Nat
  b3 : T (b2 .mk) → Nat
  …
  b40 : T (b39 .mk) → Nat
```

`T n` is a type indexed by a natural number, with one constructor, `.mk`. The field `b0` is a natural number, and each later field, `b1` to `b40`, is a function whose argument type mentions the field before it: `b2` takes a `T (b1 .mk)`, so the type of `b2` depends on the value of `b1`. The option `maxHeartbeats 0` removes the [work limit](index.md#heartbeat-accounting) described in the backbone.

The *elaborator* is the part of Lean that turns this source into *declarations*, the named, typed constants that make up an environment: the structure's type, its constructor, one projection per field, and further generated definitions and theorems. The type of each one mentions the fields before it, so these types contain long chains of the same subterms. Every declaration then goes to the *kernel*, the small trusted checker that verifies it (Chapter 6).

## Speculative kernel checks

When the elaborator submits a declaration, `addDecl` creates a task that checks it with the kernel. The task's closure captures the declaration, and handing a closure to the task manager marks its graph multi-threaded, so by the time slean sees the declaration it is normally thread-shared already. The real checks run in order, because each needs the environment the previous one produced.

slean adds *speculative checks*: as soon as `addDecl` has created the task, a worker thread of slean's own runs the same check against a *speculative environment*, the latest checked environment it has seen plus the declarations submitted since, added without checking.

While it runs, the speculative kernel records every answer its environment gives: each constant it looks up by name, with the constant object it found or the fact that there was none, and whether the quotient type has been initialized.

A speculation's result applies only to the identical declaration object that was submitted. When the real check comes, it takes the speculation recorded for its declaration and first confirms, by pointer equality, that the speculation checked that same object, not merely a declaration with the same name. Then any one of these vetoes the speculation's result:

- the speculation rejected the declaration;
- a recorded lookup finds a different constant object, or none where it found one, in the real environment, or the quotient state differs;
- the heartbeat limit, the recursion limit or the cancellation token differs, or the token is set;
- the real check would not start with a tick count of zero, as the worker's did;
- diagnostics are on;
- the real check's stack has less room than the worker allowed itself.

With no veto, the real check adds the declaration without checking it, charges the speculation's allocations to its own thread's heartbeats, and leaves the tick count where the check would have left it. Otherwise the real check runs as usual (Chapter 6).

Not every declaration is speculated. Axioms, theorems, opaque constants and definitions that are not unsafe are; inductive types, quotients and mutual definitions, which the environment adds in other ways, are not. The engine also takes only declarations whose graphs are already thread-shared, and marks nothing itself.

By default it uses half the CPUs, between one and eight workers (four when the CPU count is unknown), and starts them only as jobs wait. While `big_struct_dep` elaborates, then, the elaborating thread, the task running the real check and up to eight speculation workers instantiate and compare the same shared terms.

## Low IPC under concurrent reference counting

Two counters describe how a program used a processor core. Its *instruction count* is the number of instructions it completed, and its *cycle count* is the number of clock cycles of the core it occupied. Their ratio, *instructions per cycle* (IPC), says how much of that time the core spent completing work rather than waiting, usually for memory. *CPU time* adds up the time every core spent on the program; *wall time* is the time that passed.

With speculation on and freezing off, `big_struct_dep` takes 29–38 billion user-mode cycles and 10–13 s of CPU time; with speculation off, in the same binary, 4.4 billion cycles and 1.6 s. Speculation adds only 0.17 billion instructions.

Dividing the extra instructions by the extra cycles gives 0.17 / (29 − 4.4) ≈ 0.0069 at one end of the range and 0.17 / (38 − 4.4) ≈ 0.0051 at the other: the added cycles complete almost no instructions.

The profile's top entries are `lean_dec_ref_cold`, the release path of multi-threaded objects, and two functions that rebuild terms during instantiation, `ReplaceRec::apply` (slean's counterpart of Lean's `replace_rec_fn`) and `update_node`. All three take and drop references to shared subterms.

## A cache-coherence model of count updates

In the usual model of a cache, a *core* keeps recently used memory in its cache, in units of 64-byte *lines*. To write a line, a core must hold it exclusively, so a write to a line that another core holds invalidates that core's copy and moves the line; a read of a line that another core has just written must also fetch it from that core.

An atomic count update is a write. When threads on several cores take and drop references to the same node, each update can move the node's line to the updating core, and the next update elsewhere moves it back. Reads of the node's other fields, which share the line with its header, can miss for the same reason.

Two observations tie the extra cycles to this effect. The profile names functions that update the counts of shared terms, and, as the measurements below show, stopping those updates while keeping everything else the same removes most of the extra cycles.

> **Figure 1.7 — Cache-line transfers for a shared reference count** *(interactive)*
>
> - **Concept:** in an idealized cache model, a count that two cores both write makes its line move between them; a count that nobody writes can stay in both caches.
> - **Initial state:** two cores with empty caches; one 32-byte `Expr.app` object in memory, its header highlighted; one reference to it held by a thread on each core.
> - **Reader controls:** `A: retain`, `A: release`, `B: retain`, `B: release`, `A: read field`, `B: read field`. `Alternate` performs `A: retain`, `B: retain`, `A: release`, `B: release` in that order. `Freeze` performs the freezing compare-and-swap from core A, once. `Reset`. A release is enabled only while that core's thread holds more than its first reference.
> - **Readouts:** each core's copy of the line (none, shared for reading, held for writing); separate counts of cold fills, ownership transfers and reads served by the other cache; the count's value.
> - **Caption:** While the object is counted, alternating writers transfer the line on every update after the first. The freeze is itself a write. After it, retains and releases read the count without writing it, so once each core holds a shared copy, both cores' accesses hit.
> - **By hand:** `Alternate` from the initial state gives one cold fill and three ownership transfers.

## Alternatives to shared count updates

Several designs reduce shared count updates, and each would change a different part of Lean's implementation:

- **A copy per worker.** Each worker gets its own single-threaded copy of the declaration. Only the speculation engine changes, but every submission costs time and memory in proportion to the declaration, and the copy's objects are no longer the ones in the environment, so anything that compares objects by identity sees different objects.
- **Biased reference counting** (Choi, Shull and Torrellas, 2018). Each object has an owner thread that updates a private count without atomic instructions, while other threads update a second, shared count. Lean's header has no room for a second count, so this needs a side table or a new object layout, which every compiled Lean library is built against.
- **Deferred or buffered counting.** Threads log their updates and apply them in batches. That changes when objects are freed, and every in-place update decision reads the count, so those decisions would have to account for the pending logs.
- **Immortal objects.** CPython 3.12 (PEP 683) gives some objects, such as `None`, a count that is never updated; the motivations the PEP lists include reducing CPU cache invalidation and avoiding copy-on-write in forked processes. Lean's persistent objects, with their count 0, apply a similar idea to imported data.

slean takes the last approach for declarations that live as long as the process anyway. Unlike imported data, these objects are already being counted by other threads when slean decides to freeze them.

## The three intervals of the sticky band

Freezing uses the [sticky band from the backbone](index.md#reference-count-states). Write S for `LEAN_RC_STICKY` and D for `LEAN_RC_STICKY_DROP`, and read the 32-bit count as an unsigned number: S is `0x90000000`, D is `0xA0000000`, and −1 is `0xFFFFFFFF`, so live multi-threaded counts are the largest values of all. For a multi-threaded object, each interval reacts differently to a new retain or release:

| Count (unsigned) | A new retain | A new release |
|---|---|---|
| `0x80000000` to S | changes nothing | changes nothing |
| S + 1 to D | subtracts | changes nothing |
| D + 1 to `0xFFFFFFFF` | subtracts | adds 1, and frees if the old value was −1 |

An object in either of the first two intervals is never freed, but only in the first is its count also left alone. slean's freeze sets the count to exactly S.

Why S, and not the persistent count 0? Consider a thread T that has just read a live count, −3, and is about to subtract for a retain. If the freezer sets the count to 0 and T's subtraction then lands, the count is −1, a live count of one owner, and the next release finds −1 and frees an object that is still in use.

With S as the target, the same stale subtraction leaves S − 1, inside the first interval. A stale release, from a thread that read −3 and passed the drop check before the swap, leaves S + 1: still never freed, but in the second interval, where later retains subtract again until the count is back at or below S.

## `freeze_shared`

Freezing one count takes a *compare-and-swap* (CAS): an atomic instruction that replaces a value only if it still equals the value the thread expects, and otherwise reports what it found.

```rust
// slean (Rust): crates/slean-rt-core/src/object.rs, abridged
fn freeze_count(rc: &core::sync::atomic::AtomicI32) -> bool {
    let mut cur = rc.load(Ordering::Relaxed);
    loop {
        // a live multi-threaded count: negative, above the sticky range
        if !(cur < 0 && (cur as u32) > (LEAN_RC_STICKY as u32)) {
            return false;
        }
        match rc.compare_exchange_weak(cur, LEAN_RC_STICKY, Ordering::AcqRel, Ordering::Relaxed) {
            Ok(_) => return true,
            Err(c) => cur = c,
        }
    }
}
```

While the count is a live multi-threaded one, the function tries to swap it for S, and it returns whether this call froze the object. A *weak* CAS may fail even when the value matched, and either way the loop retries with the value it found. A count that is persistent, single-threaded, or already at or below S makes the function return false.

The walk calls it on every object it takes from its work stack:

```rust
// slean (Rust): crates/slean-rt-core/src/object.rs, freeze_shared, abridged
let mut todo = Todo::new(o);
while let Some(o) = todo.pop() {
    if lean_is_scalar(o) || !freeze_count(lean_rc_atomic(o)) {
        continue;
    }
    let tag = lean_ptr_tag(o);
    let visit = |c: *mut lean_object| !lean_is_scalar(c) && lean_is_unstuck_mt(c);
    if tag <= LeanMaxCtorTag || tag == LeanClosure || tag == LeanArray {
        …
        push_children(o, &mut todo, visit, mark_mt_fn);
    }
}
```

The function's contract, from its documentation: `o` is an immediate or a live object that the caller holds a reference to, and its graph is thread-shared. Only a call whose CAS succeeded pushes the object's children, and only those whose counts are live and multi-threaded. The walk follows constructor fields, closure arguments and array elements.

A mutable cell (`Ref`), a thunk, a task, a promise or an external object gets a sticky count of its own, but the walk does not enter it, because another thread may replace what it holds and release the old value; what such an object holds stays counted, unless an immutable path reaches it too.

The work stack keeps its first 32 entries inline, so a walk whose pending work never exceeds 32 entries allocates nothing.

Several threads can freeze overlapping graphs at once. While a count is live, its CAS succeeds for at most one of them. A stale release that lifts a count back to S + 1 can let a later freeze succeed again and walk the same children a second time, which is harmless. A successful CAS on the root says nothing about whether another thread has finished walking what lies below it.

> **Figure 1.8 — Freezing with a concurrent count update** *(interactive)*
>
> - **Concept:** the freeze target S tolerates updates already in flight; the counterfactual target 0 does not.
> - **Initial state:** one multi-threaded object with the count −3; a number line with zoomed segments around 0 and −1, around S and around D; two lanes, for the freezer and for a counting thread T.
> - **Reader controls:** for T, a choice of retain or release, then `read`, `check` (the eligibility test that operation applies, which passes or fails) and `update` (the atomic subtraction or addition); for the freezer, `read` and `CAS`, which fails and retries if T updated in between. A selector chooses the target: S, or the counterfactual 0. `Reset`.
> - **Readouts:** the count after each step; the value T observed, whether its check passed, and the old value its update returned; the interval the count is in; "freed in error" when a release returns −1 for an object still in use, at which point the model stops.
> - **Caption:** With the target S, a stale retain leaves S − 1 and a stale release leaves S + 1, where a later retain subtracts again. With the target 0, a stale retain leaves −1, and the next release frees an object that is still in use.
> - **By hand:** a stale release landing on S leaves `0x90000001`.

## Retention under concurrent count updates

Why does the freeze neither free an object nor corrupt a count while other threads keep counting? The argument rests on two preconditions and two numerical margins.

The preconditions: the caller owns a reference to the root for the whole walk, and the walk follows only edges that cannot change while their parent is alive, namely constructor fields, closure arguments and array elements. Every object the walk reaches therefore keeps a counted owner throughout, so no release during the walk can be its last.

Persistent objects are outside this argument: they already have the count 0, and the argument concerns the last counted reference, not the value 0.

The margins concern updates in flight. A stale retain subtracts at most `LEAN_RC_INC_MAX`, 2¹⁶, inline; larger increments go through a function that rechecks the count in chunks.

From S down to `INT_MIN` there are 2²⁸ values, room for 4,096 maximal stale retains, and Lean's header states the assumption its own band relies on: a frozen count stays above the separate marker for overflowed single-threaded counts as long as at most 4,094 maximal increments are in flight at once.

A stale release adds 1. From S, 2²⁸ of them reach D, where the object is still never freed; one more would leave the band. Both margins bound how many updates can be pending at one moment, the same bounds Lean's band already relies on.

Freezing does not change the exclusivity test on a frozen object: the declarations were already multi-threaded, a multi-threaded object is never exclusive, and a frozen one is not either, so no in-place update of such an object becomes a copy or the reverse.

Caches can still take a different path. A count of −1 satisfies `is_likely_unshared` and the sticky S does not, so a walk such as `ReplaceRec` can cache a frozen node it would have skipped. On a corpus of 189 files and 5,689 commands, five runs per side, the aggregate heartbeat statistics are identical with freezing on and off.

## Batch-only retention

A frozen object is never freed, so freezing is free only where the objects would have lived to the end of the process anyway. A *batch elaboration*, the `lean` command elaborating one file and exiting, keeps its declarations in its environment until it exits, whether or not it writes them to an `.olean` file.

> **Trade-off:** ordinary count writes stop once a frozen count settles at S, and the object's storage is retained for the life of the process, so freezing is free only in a process that would keep the object until it exits.

The exception is declarations from abandoned elaboration branches: structural recursion tries one argument after another, and a deriving handler may elaborate a declaration and discard it. On a deriving-heavy file with 22,000 submissions, about a quarter of them abandoned, freezing raises peak memory by 0.25%; on `Init.Data.BitVec.Lemmas` the effect is not measurable.

A long-lived process would keep every version of every declaration it ever elaborated: the language server and its file workers, a `--run` script, the REPL, the build daemon and Lake. `Shared::freeze`, the general API, has no guard of its own, so the speculation engine checks before each submission:

```rust
// slean (Rust): crates/slean-kernel-lean/src/spec.rs
fn freeze_declarations() -> bool {
    // read at each call: `lean_main` sets it after the initializers, which may add declarations
    static OFF: OnceLock<bool> = OnceLock::new();
    slean_rt::init::batch_elaboration()
        && !*OFF.get_or_init(|| std::env::var("SLEAN_SPEC_FREEZE").as_deref() == Ok("0"))
}
```

`lean_main` sets the flag after parsing its options, to true unless it saw `--server`, `--worker` or `--run`; programs that never call `lean_main`, such as the REPL, the daemon and Lake, leave it false. `SLEAN_SPEC_FREEZE=0` turns freezing off. The engine freezes a declaration before it queues that submission's speculative check, which is not the same as before every other thread has seen it: the real check's task already holds it.

## Measured time and memory

All of these compare the same binary, with speculation on, and freezing on and off.

| Benchmark | Freezing off | Freezing on | Stock Lean |
|---|---|---|---|
| `big_struct_dep`, wall time | 1.73 s | 0.61 s | 1.85 s |
| `big_struct_dep`, CPU time | 10.3 s | 1.9 s | 1.97 s |
| `big_struct_dep`, cycles (three runs) | 29–38 G | 6.0–6.4 G | not reported |
| `simp_arith1`, wall time | 1.13 s | 0.35 s | not reported |
| `bv_decide_incremental`, wall time | 2.51 s | 0.89 s | not reported |
| `iterators`, wall time | 1.14 s | 0.39 s | not reported |

The output and the peak memory of `big_struct_dep`, 430 MB, are the same with freezing on and off. The two `bv_stress_structures` files use 31% and 29% less CPU time. The other benchmarks stay within noise: apparent slowdowns of 4–10% disappear over three alternating runs once a one-time image write in the first run is excluded. With precompiled images off, peak memory rises by 0.1% in total and by 4.0% at most (`verina`).

On a fixed sample of 55 Mathlib modules, peak memory is lower with freezing in every module: the module peaks sum to 64.8 GB against 78.0 GB, with a median paired ratio of 0.83. The two runs of that pair had different machine loads, so their times are not compared.

## Limits

- **Frozen memory never comes back**, which is acceptable only in a batch elaboration.
- **The margins are assumptions** about how many updates can be in flight, inherited from Lean's sticky band.
- **The contents of mutable cells stay counted**, and a frozen cell keeps whatever it currently holds alive.
- **This is a fix for one representation.** slean's own kernel term store (Chapter 6) refers to terms by 32-bit identifiers that carry no counts; that store is separate from the Lean objects that the elaborator shares.

## Sources

- slean:
  - [crates/slean-rt-core/src/object.rs](https://github.com/vjeux/slean/blob/main/crates/slean-rt-core/src/object.rs): `freeze_shared`, `freeze_count`, `lean_mark_mt`.
  - [crates/slean-rt-core/src/init.rs](https://github.com/vjeux/slean/blob/main/crates/slean-rt-core/src/init.rs): `batch_elaboration`; [crates/slean-rt-core/src/startup.rs](https://github.com/vjeux/slean/blob/main/crates/slean-rt-core/src/startup.rs): where `lean_main` sets it.
  - [crates/slean-kernel-lean/src/spec.rs](https://github.com/vjeux/slean/blob/main/crates/slean-kernel-lean/src/spec.rs): eligibility, workers, freezing, and the conditions under which a speculation stands in for a check.
  - [crates/lean-obj/src/threads.rs](https://github.com/vjeux/slean/blob/main/crates/lean-obj/src/threads.rs): `Shared::freeze`; [crates/lean-obj/src/obj.rs](https://github.com/vjeux/slean/blob/main/crates/lean-obj/src/obj.rs): `is_likely_unshared`; [crates/slean-leanobj/src/replace.rs](https://github.com/vjeux/slean/blob/main/crates/slean-leanobj/src/replace.rs): `ReplaceRec`.
  - Test: [crates/slean-rt-core/tests/freeze.rs](https://github.com/vjeux/slean/blob/main/crates/slean-rt-core/tests/freeze.rs).
  - Specifications: [specs/010-runtime/spec.md](https://github.com/vjeux/slean/blob/main/specs/010-runtime/spec.md) and [specs/013-exact-kernel/spec.md](https://github.com/vjeux/slean/blob/main/specs/013-exact-kernel/spec.md).
- Measurements, as reported in the commit that introduced freezing: [e50a9a397](https://github.com/vjeux/slean/commit/e50a9a397).
- Lean 4 v4.36.0: [src/include/lean/lean.h](https://github.com/leanprover/lean4/blob/v4.36.0/src/include/lean/lean.h) (the sticky band, `LEAN_RC_INC_MAX`, `LEAN_RC_STUCK_ST`), [src/runtime/object.cpp](https://github.com/leanprover/lean4/blob/v4.36.0/src/runtime/object.cpp) (`lean_dec_ref_cold`, `lean_mark_mt`) and [tests/elab_bench/big_struct_dep.lean](https://github.com/leanprover/lean4/blob/v4.36.0/tests/elab_bench/big_struct_dep.lean).
- Jiho Choi, Thomas Shull and Josep Torrellas, [*Biased Reference Counting: Minimizing Atomic Operations in Garbage Collection*](https://iacoma.cs.uiuc.edu/iacoma-papers/pact18.pdf), PACT 2018.
- Eric Snow and Eddie Elizondo, [PEP 683, *Immortal Objects, Using a Fixed Refcount*](https://peps.python.org/pep-0683/).

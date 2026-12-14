# Lazy imported extension states

*Chapter 3, deep dive 1. Status: on.*

Importing a module computes the state of every environment extension, whether or not the file will ever use it. On `import Lean`, that loop takes 256 ms ([the backbone](index.md#environment-extensions)), and a third of it is the compiler's specialization cache, which a file that only states theorems never reads.

Computing a state on first use instead of at import is an old idea. The difficulty is that nothing observable may change: not the states, not the error messages, and not the heartbeat counts that decide whether a proof times out.

## Which extensions can wait

An extension's import function has the type `Array (Array α) → ImportM σ`. In general it may read the `ImportM` context, the environment being built and the options, so its result can depend on when it runs. Running such a function later, in a different environment, could produce a different state.

Two of Lean's registration functions build extensions whose import function cannot do that:

- `registerSimplePersistentEnvExtension` builds an extension whose state is a fold of an entry function over the imported entries;
- `registerSimpleScopedEnvExtension` builds a scoped extension whose imported state comes from its entries the same way.

Neither function's `addImportedFn` reads the context. Their result is a function of the entries alone, so computing it at import or an hour later gives the same value. slean makes only these extensions lazy, selected by how they were registered, not by a hard-coded list.

An extension registered any other way stays eager. Its import function may read the environment or the options, and deferred, it would run in the environment of whichever command first needed it. That environment has more declarations, and possibly other options, than the one at import, so the state could differ from the one stock Lean computes.

**Figure 3.3 — Extension states computed at import and at first use**

Flip the toggle and the four measured states move from the import to the commands that first read them.

<!-- figure-spec
kind: interactive (control: one toggle "eager / lazy")
shows: a timeline with an import block followed by four commands (a `def`, a `theorem` proved by `simp`, an `instance`, another `def`); in "eager" the import block contains segments for the specialization cache (93 ms), simp (44 ms), grind (24 ms) and instances (15 ms); in "lazy" those segments are removed from the import, the simp segment reappears inside the `theorem` command and the instances segment inside the `instance` command, and grind's segment does not reappear.
data: segment sizes are the eager-mode measurements from the backbone's table; the timeline is a stipulated relocation of those four components, and which command forces which state is illustrative, not a measured trace.
check: in "lazy" the import block is 176 ms shorter, and the segments that reappear sum to 59 ms.
-->

> **Core invariant:** a lazy state is computed by the same function on the same entries as the eager one, and every public read or write of the state forces it before exposing it. The exceptions are internal: scope bookkeeping and the export of local-only entries, described below, never look at the deferred value.

## A thunk in the extension's slot

Where the import loop would store `{ importedEntries, state := ← addImportedFn importedEntries }`, slean stores a *thunk*, a runtime object that computes its value on first demand and then keeps it. The thunk captures the extension's import function and its entries.

Every read or write of an extension's state goes through `force`:

```rust
// slean (Rust): crates/slean-env/src/lazy_import.rs
pub fn force(idx: usize, s: Obj) -> Obj {
    if is_lazy(idx, &s) {
        thunk_get_boxed(Obj::boxed(0), s)
    } else {
        s
    }
}
```

`is_lazy` tests two things: that the slot belongs to an extension marked as possibly lazy before its first thunk was stored, and that the object is a thunk. The first test matters because an extension's real state could itself be a thunk value; only marked slots are ever forced.

Forcing uses the runtime's thunk machinery: the first thread to force runs the computation, and any thread that forces concurrently waits for its value. The state is computed once, however many commands read it.

## Forcing on every access path

Lean code reaches extension states through several entry points, and each one must force:

- `EnvExtension.getStateUnsafe`, `modifyStateCore`, `modifyStateImpl` and `modifyState`;
- `PersistentEnvExtension.getState` and `modifyState`;
- `getModuleEntries`, and slean's own readers of extension state.

Missing one path is a real failure pattern, not a hypothetical one. User code can read an extension's raw state. A project that edits the simp set directly does it like this:

```lean
-- Illustrative, after a user project that edits the simp set
simpExtension.ext.modifyState (asyncMode := .local) env fun st =>
  match st.stateStack with
  | top :: stack => …   -- builds a new top whose `state` is `f top.state`
  …
```

If `modifyState` hands this function an unforced state, `top.state` is a thunk object where code expects a `SimpTheorems` value, and the module fails. slean's wrappers for these entry points force the lazy states of a scoped extension's whole stack before handing it over.

## Heartbeats

Stock Lean computes every extension state at import, outside any command, so no command is charged for it. A lazy state is computed inside whichever command first needs it, and computing the simp set allocates many objects, each of which costs a heartbeat ([Chapter 1](../01-objects/index.md#heartbeat-accounting)).

Charging those heartbeats to the command would change its count, and a proof close to its `maxHeartbeats` limit could time out where it succeeds in stock Lean. slean therefore saves the thread's heartbeat count before computing a lazy state and restores it afterwards:

```rust
// Illustrative: what a lazy state's computation does with heartbeats
let hb = num_heartbeats();
let state = add_imported_fn(entries);   // the same function the import loop would run
set_num_heartbeats(hb);                 // the command is not charged for the import's work
```

> **Trade-off:** the work moves from import to first use, and restoring the counter keeps the deferred construction's allocations from being charged to the command that triggers it.

## Scope operations

Scoped extensions keep a stack of states, one per open namespace or section, and the commands `section`, `namespace`, `open` and `set_option … in` push, pop or activate entries on every scoped extension's stack.

Done naively, the first scope command of a file reads every scoped extension's whole stack and forces all of them: on a typical file, the simp set, the instances and `grind`'s state would be computed by the first `section`, before any command used them.

For an extension made by `registerSimpleScopedEnvExtension`, slean defers at two levels. The import collects the scoped entries eagerly, in one pass over the entries. What stays deferred is the inner `state` of the stack's one imported state: the value built by applying `addEntry` to every global entry, which is the costly part. Scope operations copy, push and pop the stack's states without reading that inner value, and only a command that reads the state forces it.

## Images and `.olean` files

Two operations write states out, and they treat lazy states differently.

- **Writing an `.olean`** exports the entries the module itself added. For an extension whose exported entries depend only on its local entries, an untouched lazy state still has no local entries, so the export can use the extension's initial state instead of forcing. This applies to the scoped kind and to simple persistent extensions without a custom `exportEntriesFnEx?`; any other extension's state is read as usual.
- **Saving an import image** ([the next deep dive](02-import-images.md)) writes the environment's object graph, and an image cannot hold a closure over a native Rust function. Saving forces every lazy state it reaches, so an image always holds computed states.

## Measured effect

| Workload | Eager states | Lazy states |
|---|---|---|
| `import Lean`, instructions | 2.571 G | 1.115 G |
| `import Lean`, task clock | 821–860 ms | 576–597 ms |
| `import Lean`, wall time | 691–762 ms | 625–637 ms |
| `import Lean` plus a namespace, a `simp` proof and a definition, instructions | 2.594 G | 1.530 G |

*One build, eager and lazy modes alternated, three runs each, without import images.*

On the second workload, the file uses the simp set, so part of the deferred work happens anyway. Its task clock falls from 811–865 ms to 612–655 ms, while its wall time stays within the same range (685–737 ms against 708–736 ms).

The cost moves rather than disappears for a session that uses everything. The simp set's eager construction measured 44 ms on `import Lean`; in an interactive session, the first command that reads the simp set pays that construction, which stock Lean pays before the first prompt.

## Rules for deferring import work

- **Defer only functions of the entries.** An import function that reads its context can be deferred only if the context it reads is fixed; selecting by the registration constructor guarantees it.
- **Force on every public path, including the ones user code takes.** A state that any entry point can return unforced is a crash in someone else's project.
- **Keep the accounting unchanged.** Restore the heartbeat count around deferred work that stock Lean does outside any command.

## Sources

- Lean 4 v4.36.0: [src/Lean/Environment.lean](https://github.com/leanprover/lean4/blob/v4.36.0/src/Lean/Environment.lean) (`PersistentEnvExtension`, `finalizePersistentExtensions`), [src/Lean/EnvExtension.lean](https://github.com/leanprover/lean4/blob/v4.36.0/src/Lean/EnvExtension.lean) (`registerSimplePersistentEnvExtension`) and [src/Lean/ScopedEnvExtension.lean](https://github.com/leanprover/lean4/blob/v4.36.0/src/Lean/ScopedEnvExtension.lean) (`registerSimpleScopedEnvExtension`, scope operations).
- slean: [crates/slean-env/src/lazy_import.rs](https://github.com/vjeux/slean/blob/main/crates/slean-env/src/lazy_import.rs) (thunks, `force`, heartbeat restoration), [crates/slean-env/src/scoped_env_extension.rs](https://github.com/vjeux/slean/blob/main/crates/slean-env/src/scoped_env_extension.rs) (lazy scoped stacks) and [crates/slean-env/src/environment.rs](https://github.com/vjeux/slean/blob/main/crates/slean-env/src/environment.rs) (the forcing entry points).
- Measurements, as reported in commits [d53c89e7e](https://github.com/vjeux/slean/commit/d53c89e7e) (lazy states), [7b2c4a2b4](https://github.com/vjeux/slean/commit/7b2c4a2b4) (scope operations) and [bfaf51fb4](https://github.com/vjeux/slean/commit/bfaf51fb4) (forcing for user code).

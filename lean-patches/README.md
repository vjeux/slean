# lean-patches

Patches on Lean v4.36.0's sources for slean's incremental builds (INCREMENTAL.md, sections 3, 11
and 13). `cargo xtask lean-build --patches lean-patches/` applies them to the working tree without
committing, so the build keeps Lean's githash and loads Mathlib's prebuilt `.olean` files.

## 0001-slean-hooks.patch

Read hooks at the choke points of INCREMENTAL.md section 3:

- `Lean/Environment.lean`: `find?`, `findConstVal?`, `findAsync?` and `contains` pass their
  result through `sleanHookConst*`; `EnvExtension.getState` (`getStateImpl`) passes the state
  through `sleanHookExtRead`; `setState`/`modifyState` pass the new extension array through
  `sleanHookExtWrite`.
- `Lean/Language/Lean.lean`: `doElab` passes the command's syntax through
  `sleanHookCommandBegin` and its final `Command.State` through `sleanHookCommandEnd`.
- `runtime/object.cpp`: the hooks' C functions. Each is the identity unless a recorder table was
  registered with `slean_hooks_register` (a table rather than symbol interposition, because
  `libleanshared.so` is linked with `-Bsymbolic`).
- `stage0/src/runtime/object.cpp`: the hooks' boxed entry points for the stage0 interpreter,
  which runs stage1 code while stage1 is being built.

The hooks are `@[extern]` opaque identities on a value the caller uses, so the compiler cannot
drop, inline or reduce the arity of their calls, and the patched Lean behaves like the unpatched
one when nothing is registered.

## Checks

- `cargo xtask lean-patches-check --base <release lib/lean> --patched <stage1 lib/lean>`: every IR
  declaration of the unpatched library keeps its signature, so code compiled against the release
  (Mathlib's) still calls Lean's functions correctly.
- The patched Lean must give the same outputs as the release: it is the oracle's baseline too.

## Recording with the reference Lean

`crates/slean-hooks` builds `libslean_hooks.so`, which registers its recorders when preloaded with
`SLEAN_HOOKS_LOG` set, and writes one JSON line per command (its position and its reads):

```
SLEAN_HOOKS_LOG=reads.jsonl LD_PRELOAD=target/release/libslean_hooks.so \
  <patched>/build/release/stage1/bin/lean -DElab.async=false File.lean
target/release/slean-hooks-report reads.jsonl
```

`Elab.async=false` keeps proofs on the command's thread, inside its frame.

## 0002-slean-import-const-maps.patch

For the olean/db track: `finalizeImport` (`Lean/Environment.lean`) first asks
`Lean.importConstMaps` (`@[extern "slean_import_const_maps"]`) for its three constant maps
(`const2ModIdx`, private and public constants), built in Rust from the imported modules' data,
with `finalizeImport`'s `leakEnv` (leaked maps may be allocated persistent); `none` (the C default
in `runtime/object.cpp`, and Rust's answer when a constant is imported twice incompatibly) runs
Lean's own code, unchanged. With `SLEAN_IMPORT_CHECK=1`, both run and any difference panics:
names in `toList` order, values by pointer, sizes.

## 0003-slean-hooks-extension-entries.patch

After each command, when a recorder wants outputs, `doElab` passes every persistent extension's
entries for the module (`exportEntriesFn`, all levels) to `sleanHookExtEntries`, so the recorder
versions those extensions by content: a proof edit that adds the same entries as before leaves
later readers valid.

## 0004-slean-hooks-scope-bookkeeping.patch

`ScopedEnvExtension.setDelimitsLocal` (run by `end_local_scope`, which closes the scope of a
declaration with a dotted name) is bookkeeping, like a scope's push and pop. When activating a
namespace adds scoped entries (`open`), `sleanHookScopedActivate` tells the recorder that the
write is a function of the namespace and the extension's entries.

## 0050-meta-instantiate-level-params.patch

For the elaborator core (ELABORATOR.md, PORTING.md "function hooks"): `Lean.Expr.instantiateLevelParams`
(`Lean/Util/InstantiateLevelParams.lean`), once both lists are non-empty, calls the hook
`instantiateLevelParamsHook` (`@[extern "slean_meta_instantiate_level_params"]`). Its C default, in
the new `src/library/slean_meta.cpp`, calls `instantiateLevelParamsLean` (exported as
`slean_meta_lean_instantiate_level_params`): Lean's own body, unchanged. slean defines the hook in
Rust (`crates/slean-meta/src/level_params.rs`), with the same results, sharing and heartbeats;
`stage0/src/library/slean_meta.cpp` is the hook's boxed entry point for the stage0 interpreter
(it calls stage0's own `instantiateLevelParams`). Later slean-meta hooks go into the same two
files and number from 0050 on.

## 0005-slean-hooks-cache-lookups.patch

More keyed reads, of caches whose content is an input by design: auxiliary lemmas (by type),
matchers (by value), equation theorems, the code generator's caches (`CacheExtension.find?`) and
visibility sets (`isDeclPublic`, `isDeclTransparent`), and `TagAttribute.hasTag` for local
declarations; `sleanHookKeyedEndValue` takes any plain-data key. A module's imported entries
(`getModuleEntries`, `getModuleIREntries`) are the same on every elaboration of the module, so
reading them is not recorded (`sleanHookStructuralEndOn`).

## 0040-slean-import-image.patch

For the runtime track (R3, heap images): `Lean.Elab.processHeaderCore` (`Lean/Elab/Import.lean`)
imports through `importModulesWithImage`. For a persistent environment (`leakEnv`) with
initializers enabled, after `importModulesCore` it asks `Lean.importImageLoad`
(`@[extern "slean_import_image_load"]`, `Lean/Environment.lean`) for the environment an earlier
identical import built, keyed by the imports, options, trust level, import level, the module
closure and its regions (`ImportState.imageKey`). On a hit `finalizeImport` is skipped and the
imported modules' initializers run as with `--incr-load` (`runInitAttrsForModules`); on a miss
`finalizeImport` runs and its result is offered to `Lean.importImageSave`. The C defaults in
`runtime/object.cpp` answer `none` and `false`, so the patched Lean imports as before; slean
links slean-image's definitions (see `crates/slean-image` for the cache, its key and its
variables, e.g. `SLEAN_IMAGES=0`).

## 0060-kernel-heartbeat-reset-hook.patch

For the kernel track (slean-kernel-lean, K3): Lean's kernel counts its deterministic-timeout
heartbeats in a thread-local of `runtime/interrupt.cpp`, which the task manager resets whenever a
task starts running on a thread (`run_task`, also for `(sync := true)` tasks that `enqueue_core`
runs inline on the current thread) and when a worker finishes a task. slean's Rust kernel keeps
its own counter: with this patch `reset_heartbeat` also calls the weak
`slean_kernel_reset_heartbeat` (defined by slean-kernel-lean), and the runtime exports the marker
`slean_kernel_reset_heartbeat_hook`, which tells the kernel that its counter is reset at Lean's
points. Without the patch the kernel resets its counter when the cancellation token changes,
which differs from Lean after a synchronous task ran between two checks of one thread (for
example in `cargo xtask oracle heartbeats`, which elaborates with `Elab.async=false`). The patched
Lean behaves like the release: nothing defines the weak symbol there.

## Stacking

Each patch is made on top of the ones before it, and `lean-build` keeps the working tree at
exactly the set in `lean-patches/`: it records what it applied (copies of the patches and their
order) in the tree's git directory, `<git-dir>/slean-lean-patches/`, reverts the recorded patches
after the longest prefix shared with `lean-patches/` (last first) and applies the rest. So an
amended, inserted or dropped patch is picked up, and edits outside the patches survive; a recorded
patch that no longer reverts (the tree was edited where it applies) is an error, and nothing is
reset. `--text` is needed when making patches because `.gitattributes` marks `stage0/**` binary.

Make and change patches in a scratch worktree of the tag (`git worktree add --detach`), never by
diffing the build tree, which also holds the later patches (other tracks' `0050`+ included): on a
branch there, commit each patch of `lean-patches/` in order, then

- for a new patch after patch N, edit on top of patch N's commit and `git diff --text` against it;
- for a change to patch K, commit it with `--fixup` of patch K's commit and run
  `git rebase -i --autosquash` (each later patch touching `stage0/` conflicts as a binary file:
  take that patch's own version of the file and redo the change in it);

and regenerate the patches with `git diff --text` between consecutive commits. `lean-build` then
brings the build tree along.

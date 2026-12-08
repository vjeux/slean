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
(`const2ModIdx`, private and public constants), built in Rust from the imported modules' data;
`none` (the C default in `runtime/object.cpp`, and Rust's answer when a constant is imported twice
incompatibly) runs Lean's own code, unchanged. With `SLEAN_IMPORT_CHECK=1`, both run and any
difference panics: names in `toList` order, values by pointer, sizes.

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

## Stacking

Each patch is made on top of the ones before it (`lean-build` applies them in name order and
detects the applied prefix by reverting from the last one). To make patch N+1 in a tree with
patches 1..N applied: snapshot the tree with `git stash create` (a commit that leaves `HEAD` and
the working tree alone, so the githash stays the tag's), edit, and `git diff --text <snapshot>`.
`--text` is needed because `.gitattributes` marks `stage0/**` binary.

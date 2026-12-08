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

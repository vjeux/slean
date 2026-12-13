# lean-patches

Patches on Lean v4.36.0's sources. `cargo xtask lean-build` brings a Lean source tree's working
tree to them without committing, so the build keeps Lean's githash and loads Mathlib's prebuilt
`.olean` files. Two sets:

- `lean-patches/*.patch`, the default set: function hooks that slean's link needs (PORTING.md,
  "Function hooks"), each an `@[extern]` whose C default runs Lean's own code. This is the Lean
  that slean links and that the tracks build. Every patch here must leave the compiled Lean
  heartbeat-neutral: see "Checks".
- `lean-patches/recording/*.patch`, applied after the default set only with
  `lean-build --recording`: the read hooks with which the build track measures what each command
  reads (INCREMENTAL.md, section 3), against the reference Lean. They are never linked into
  slean, so they need not be neutral (though they try to be, so that recorded runs behave like
  real ones). In the end state the reads are recorded by slean's Rust ports.

## Checks

- `cargo xtask lean-patches-check --base <release lib/lean> --patched <stage1 lib/lean>
  [--callers <Mathlib .lake/build/lib/lean> --callers <.lake/packages>]`: every IR declaration
  other modules can call keeps its signature (types and borrow marks), so code compiled against
  the release (Mathlib's) still calls Lean's functions correctly.
- `lean-patches-check --base ... --patched ... --allocs`: the functions, and the modules (all
  their functions summed, the compiler's specializations and lifted lambdas included), whose
  allocation sites differ (heap constructors, reuses, closures, boxed 64-bit scalars). A hook
  inside a function that the compiler inlines or specializes elsewhere can change the code
  generated there; for the default set, only the hooked modules may differ.
- `lean-patches-check --heartbeats <release bin/lean> <stage1 bin/lean> --sample <file>...`: each
  sample elaborated command by command (`Frontend.processCommand`, `Elab.async` off) under both;
  any command whose heartbeats differ fails. Some commands are not deterministic run to run even
  on the release (tasks can run on the main thread while it waits), so a difference must be
  checked against a second release run. `cargo xtask oracle heartbeats --slean <stage1 bin/lean>`
  runs the oracle's gate on the same principle.
- The patched Lean must give the same outputs as the release: it is the oracle's baseline too.

## Default set

### 0002-slean-import-const-maps.patch

For the olean/db track: `finalizeImport` (`Lean/Environment.lean`) first asks
`Lean.importConstMaps` (`@[extern "slean_import_const_maps"]`) for its three constant maps
(`const2ModIdx`, private and public constants), built in Rust from the imported modules' data,
with `finalizeImport`'s `leakEnv` (leaked maps may be allocated persistent); `none` (the C default
in `runtime/object.cpp`, and Rust's answer when a constant is imported twice incompatibly) runs
Lean's own code, unchanged. With `SLEAN_IMPORT_CHECK=1`, both run and any difference panics:
names in `toList` order, values by pointer, sizes.

### 0040-slean-import-image.patch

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

### 0050-meta-instantiate-level-params.patch

For the elaborator core (ELABORATOR.md, PORTING.md "function hooks"): `Lean.Expr.instantiateLevelParams`
(`Lean/Util/InstantiateLevelParams.lean`), once both lists are non-empty, calls the hook
`instantiateLevelParamsHook` (`@[extern "slean_meta_instantiate_level_params"]`). Its C default, in
the new `src/library/slean_meta.cpp`, calls `instantiateLevelParamsLean` (exported as
`slean_meta_lean_instantiate_level_params`): Lean's own body, unchanged. slean defines the hook in
Rust (`crates/slean-meta/src/level_params.rs`), with the same results, sharing and heartbeats;
`stage0/src/library/slean_meta.cpp` is the hook's boxed entry point for the stage0 interpreter
(it calls stage0's own `instantiateLevelParams`). Later slean-meta hooks go into the same two
files and number from 0050 on.

### 0060-kernel-heartbeat-reset-hook.patch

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

### 0070-slean-record-command-frames.patch

For slean's incremental elaboration (INCREMENTAL.md 11; the build track): `doElab`
(`Lean/Language/Lean.lean`) passes each command's syntax through `sleanRecordCommandBegin` and
its final `Command.State` through `sleanRecordCommandEnd` (`@[extern]`, given the command's byte
position, borrowed). The C defaults in `runtime/object.cpp` are identities; slean's link defines
them in `slean-record`: with `SLEAN_RECORD_LOG=<file>` each command runs in a recording frame and
its reads and writes are logged there, one JSON line per command (use `-DElab.async=false` until
frames follow tasks); without it they are identities too. Allocation- and heartbeat-neutral (no
module's allocation sites change). When the frontend ports `Lean.Language.Lean`, the calls move
into its Rust and the patch goes.

### 0071-lake-slean-describe.patch

For slean's native `lake` (the build track; spec 031): a hidden option,
`--slean-describe=<dir>` (`LakeOptions.sleanDescribe?`, `Lake/CLI/Main.lean`), with which
`lake build` and `lake setup-file` offer the workspace Lake loaded (`sleanDescribe`,
`Lake/CLI/Serve.lean`). When every package declares only targets a `lakefile.toml` can express,
Lake writes the packages (directory, configuration file, and the TOML that `translate-config`
writes for each) and the setup header as JSON to `<dir>/workspace.json` and waits for
`<dir>/verdict`: `native` exits with code 254 and slean's lake builds; anything else returns,
and Lake runs the command as usual. slean's lake passes the option to a child run of itself for
`lakefile.lean` workspaces only; an option is not inherited by the processes Lake starts, as an
environment variable would be. Without the option nothing changes: no other code path, and
`Lake.DSL` is untouched. A bridge until SAFETY.md's generated export glue lets slean call
`sleanDescribe`'s JSON in-process (PORTING.md).

## Recording set (`--recording`)

### recording/0001-slean-hooks.patch

Read hooks at the choke points of INCREMENTAL.md section 3:

- `Lean/Environment.lean`: `find?`, `findConstVal?` and `findAsync?` pass their result through
  `sleanHookConst*`; `EnvExtension.getState` (`getStateImpl`) passes the state through
  `sleanHookExtRead`; `setState`/`modifyState` pass the new extension array through
  `sleanHookExtWrite`; keyed reads (`sleanHookKeyedBegin`/`End`) in the accessors of attribute
  tables, declaration maps and tags, namespaces, reducibility, IR declarations, class and
  structure information; a scope's push and pop as bookkeeping (`sleanHookStructuralBegin`/`End`).
- `Lean/Language/Lean.lean`: `doElab` passes the command's syntax through
  `sleanHookCommandBegin`, its final `Command.State` through `sleanHookCommandEnd`, and, when a
  recorder wants them, its outputs to `sleanHookCommandOutput`; linters run in their own frame.
- `runtime/object.cpp`: the hooks' C functions. Each is the identity unless a recorder table was
  registered with `slean_hooks_register` (a table rather than symbol interposition, because
  `libleanshared.so` is linked with `-Bsymbolic`).
- `stage0/src/runtime/object.cpp`: the hooks' boxed entry points for the stage0 interpreter,
  which runs stage1 code while stage1 is being built.

The hooks are `@[extern]` opaque identities on a value the caller uses, so the compiler cannot
drop, inline or reduce the arity of their calls. They pass existing values through and allocate
nothing; a hook on a borrowed argument takes it borrowed, so the caller's calling convention does
not change.

### recording/0003-slean-hooks-extension-entries.patch

After each command, when a recorder wants outputs, `doElab` passes every persistent extension's
entries for the module (`exportEntriesFn`, all levels) to `sleanHookExtEntries`, so the recorder
versions those extensions by content: a proof edit that adds the same entries as before leaves
later readers valid.

### recording/0004-slean-hooks-scope-bookkeeping.patch

`ScopedEnvExtension.setDelimitsLocal` (run by `end_local_scope`, which closes the scope of a
declaration with a dotted name) is bookkeeping, like a scope's push and pop. When activating a
namespace adds scoped entries (`open`), `sleanHookScopedActivate` tells the recorder that the
write is a function of the namespace and the extension's entries.

### recording/0005-slean-hooks-cache-lookups.patch

More keyed reads, of caches whose content is an input by design: auxiliary lemmas (by type),
matchers (by value), equation theorems, the code generator's caches (`CacheExtension.find?`) and
visibility sets (`isDeclPublic`, `isDeclTransparent`), and `TagAttribute.hasTag` for local
declarations; `sleanHookKeyedEndValue` takes any plain-data key. A module's imported entries
(`getModuleEntries`, `getModuleIREntries`) are the same on every elaboration of the module, so
reading them is not recorded (`sleanHookStructuralBeginOn`/`EndOn`).

### Recording with the reference Lean

`crates/slean-hooks` builds `libslean_hooks.so`, which registers its recorders when preloaded with
`SLEAN_HOOKS_LOG` set, and writes one JSON line per command (its position, reads and outputs):

```
cargo xtask lean-build --src <tree> --recording
SLEAN_HOOKS_LOG=reads.jsonl LD_PRELOAD=target/release/libslean_hooks.so \
  <tree>/build/release/stage1/bin/lean -DElab.async=false File.lean
target/release/slean-hooks-report reads.jsonl
```

`Elab.async=false` keeps proofs on the command's thread, inside its frame.

## Stacking

Each patch is made on top of the ones before it (the default set in name order, then the recording
set), and `lean-build` keeps the working tree at exactly that list: it records what it applied
(copies of the patches and their order) in the tree's git directory,
`<git-dir>/slean-lean-patches/`, trusts the record only if the patched files are what applying it
to `HEAD` gives, reverts the recorded patches after the longest prefix shared with the list (last
first) and applies the rest. So an amended, inserted or dropped patch is picked up, and edits
outside the patches survive. Without a trusted record it reverts whatever known version reverts;
if that does not bring the patched files back to `HEAD` (a regenerated set), it restores them to
`HEAD` and says which. `--text` is needed when making patches because `.gitattributes` marks
`stage0/**` binary.

Make and change patches in a scratch worktree of the tag (`git worktree add --detach`), never by
diffing the build tree, which also holds the later patches: on a branch there, commit each patch
in order, then

- for a new patch after patch N, edit on top of patch N's commit and `git diff --text` against it;
- for a change to patch K, commit it with `--fixup` of patch K's commit and run
  `git rebase -i --autosquash` (each later patch touching `stage0/` conflicts as a binary file:
  take that patch's own version of the file and redo the change in it);

and regenerate the patches with `git diff --text` between consecutive commits. `lean-build` then
brings the build tree along. Default patches append their C defaults and stage0 boxed entry points
after `lean_float_once_cold` at the end of `runtime/object.cpp`; recording patches go after
those.

## Other Lean versions (spec 036 FR3)

`lean-build --lean-version V` applies `lean-patches/<minor>/` when that directory exists, else
the default set. A pre-release such as `4.37.0-rc2` names its own tag.

- `4.35/`: the default set, rebased onto v4.35.0.
- `4.37/`: 0040, 0060, 0070 and 0071, rebased onto v4.37.0-rc2. Two patches are dropped:
  - 0002, because v4.37's `finalizeImport` no longer builds hash maps of the imported constants. It
    merges the modules' prefix trees lazily (`ImportedConsts`, Lean/ConstTrie.lean), and slean
    reads those through `lean_containers::const_trie`.
  - 0050, because v4.37 made `instantiateLevelParams` a native of its own,
    `lean_expr_instantiate_level_params`, which slean-meta exports on v4.37 in place of the hook.

  The stage0 boxed entry points of 0040 and 0070 go after `lean_float_once_cold`, as in the
  default set. Without 0002's line there, they were redone by hand.

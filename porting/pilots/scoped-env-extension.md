# Pilot: Lean.ScopedEnvExtension (hand-written new-style module)

The week-2 pilot of PORT-DESIGN.md, written by hand before IR's skeleton generator landed,
following frontend's conventions. Everything listed under "Hand-written" is what the generator
should emit for this module; diff its output against
`crates/slean-core/src/scoped_env_extension.rs` to test it.

Source: `src/Lean/ScopedEnvExtension.lean` (362 lines). Module: `slean_core::scoped_env_extension`,
first line `//! Lean/ScopedEnvExtension.lean`. Required symbols (`port-sigs --required`): 95, all
defined (`slean --slean-ported` reports the module ported).

## Hand-written (generator output)

1. **View aliases** over lean-abi, type parameters as `Obj`: `Descr`, `Entry`, `State`,
   `StateStack`, `ScopedEntries`, `Ext` (`ScopedEnvExtension`), `PExt`
   (`PersistentEnvExtension<Entry, Entry, StateStack>`), `SimpleDescr`.
2. **Calls into compiled Lean**, from `decl-sigs` (10 `extern "C"` declarations):
   `Lean.PersistentEnvExtension.{addEntry,getState,modifyState}._redArg`,
   `Lean.registerPersistentEnvExtensionUnsafe._redArg`, `Lean.Environment.logDeclChange`,
   `Lean.instInhabitedPersistentEnvExtension._redArg`, `Lean.Name.toString`,
   `mkPanicMessageWithDecl`, `panic._redArg`, `ST.Prim.Ref.get._boxed` (a closure target).
   Default arguments filled at the call site as Lean's elaborator does:
   `asyncMode := ext.toEnvExtension.asyncMode`, `asyncDecl := .anonymous`, `bumpGen := true`,
   `log := .missing`.
3. **Exports** (84 functions written out, 9 from `ctor_elims!`, 1 global, 3 initializers):
   - 29 `_redArg` forms through `slean_leanobj::entry!` (the checked entry points; shapes below);
   - full forms: drop the `Erased` parameters and call the `_redArg` export (29);
   - `___boxed` forms: unbox `UInt8` parameters (`kind`, `genRecorded`), `lean_dec` the
     parameters the unboxed form borrows (`as`/`ctx` of `addImportedFn`; `inst`/`ext`/`asyncMode`
     of `getState`; `descr` of `tracksScopes`), box a `UInt8` result; `Void` (world) parameters
     appear only in boxed forms (18);
   - instance aliases: `_default`, `_default._redArg`, `_default._redArg._boxed` call the
     instance's `_redArg` (8);
   - `Entry`'s `ctorIdx._impl` (+boxed), `ctorElim` (`_redArg`, full, boxed), `global.elim` and
     `scoped.elim` (`_redArg`, full) through `slean_leanobj::ctor_elims!` (`fields: [1, 2]`).
4. **Check shapes**: `write_delta` (DELTA) for the environment and state updates (`addEntry`,
   `addScopedEntry`, `addLocalEntry`, `addCore`, `pushScope`, `popScope`, `setDelimitsLocal`,
   `activateScoped`, `modifyState`, `stateStackModify`, `addEntryFn`, `exportEntriesFn`,
   `ScopedEntries.insert`, `Descr.noteScopeChange`); by address (ADDR) for `getState`; scalar
   for `Descr.tracksScopes`; `unchecked` for IO (`mkInitial`, `addImportedFn`, `register*`),
   monad-generic definitions (`add`, `Lean.pushScope/popScope/setDelimitsLocal/activateScoped`)
   and `Inhabited` instances (their closures are the port's own functions).
5. **Closures handed to Lean** (21 `extern "C"` trampolines, fixed arguments first): the
   `PersistentEnvExtensionDescr` fields (`mkInitial`, `addImportedFn`, `addEntryFn`,
   `exportEntriesFn` as partial applications of the module's own boxed exports; `statsFn`; the
   `exportEntriesFn` default `fun _ => #[]`), the state updates of `pushScope`, `popScope`,
   `activateScoped`, `setDelimitsLocal`, `addLocalEntry` and `modifyState`, the continuations of
   the monad-generic definitions, `registerSimpleScopedEnvExtension`'s descriptor functions, and
   the `Inhabited` defaults (`IO`'s throws ``userError "(`Inhabited.default` for `IO.Error`)"``).
6. **Monad dictionaries**: `Monad` = `[toApplicative, toBind]` (`bind` applied to `□ □ x k`),
   `pure` = field 1 of `toApplicative` (applied to `□ a`), `MonadEnv.modifyEnv` = field 1,
   `MonadResolveName.getCurrNamespace` = field 0, `MonadLiftT` = the lifting closure itself
   (applied to `□ action`).
7. **Initializer**: `module_init!` with import `Lean.Attributes`, global
   `l_Lean_scopedEnvExtensionsRef` (`IO.mkRef #[]`, marked persistent), no aliases.
8. **`entry_points()`**, referenced from slean-olean-abi's `entry_points` next to the selftests.

## Written as the port (not generator output)

The 27 `pub fn`s, one per definition of the Lean file (snake_case of the last component;
`Lean.pushScope` and the other monad-generic wrappers take an `_m` suffix to stay distinct from
`ScopedEnvExtension.pushScope`), over the views and slean-core's container twins: `NameSet` is
`std_data::tree_map` with unit values, `ScopedEntries` is `data::smap` of
`data::persistent_array`.

## Findings for the generator

- Closed terms: Lean shares `#[]`, `PersistentArray.empty` and literals as persistent cells, where
  a port allocates fresh ones. `check::write_delta` now serializes cells of at most 24 words by
  value whatever their reference count, so the two compare equal (217 mismatches before, 0 after,
  on `tests/lean/env`).
- `getState`'s `unreachable!` message comes from `mkPanicMessageWithDecl` with the module name,
  the declaration name and the source position (`285:16`), as the compiled code passes them.

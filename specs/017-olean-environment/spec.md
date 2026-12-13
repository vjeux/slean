**ID**: `017-olean-environment` · **Created**: 2026-12-08 · **Status**: Active · **Decider**: vjeux · **Owner**: olean/db · **Builds on**: spec 001, spec 002, spec 003

# .olean files, the environment and the container twins

> The key words **MUST**, **MUST NOT**, **SHOULD**, **SHOULD NOT** and **MAY** are to be interpreted as described in RFC 2119 and RFC 8174 when, and only when, they appear in capitals.

## Intent

Everything slean elaborates goes through three pieces of this track:
- the reader and writer of Lean's `.olean` files (slean-olean, slean-olean-abi's compactor and region reader);
- the environment and its extensions (Lean.Environment, Lean.EnvExtension, Lean.ScopedEnvExtension, ported in slean-core);
- the Rust twins of Lean's containers (`Std.TreeMap`, `Std.HashMap`, `PersistentHashMap`, `SMap`, `PersistentArray`, `RBMap`), which ported code uses to read and update Lean's own data.

They must be indistinguishable from Lean's. A file written by slean is the file Lean writes, a module imported by slean is the environment Lean builds, and a map the twins update is the map Lean's compiled code would have built, bit for bit, because compiled Lean code reads every one of these objects next to the Rust.

## Terms

- **Twin**: a Rust implementation of a Lean container operation that works on Lean's own objects (slean-core `data`, `std_data`; slean-leanobj `containers`).
- **Bit-compatible**: the same objects, constructor for constructor and field for field, as Lean's compiled code builds from the same inputs.
- **Module files**: `.olean`, `.olean.server`, `.olean.private`, `.ir` and `.ir.sig`.

## Requirements

- **FR1 — Byte-identical module files.** The module files slean writes MUST be byte-identical to Lean's for the same sources at the same paths, and a module file read and compacted again MUST give back the same bytes, including through a chain of relocated regions (spec 001 FR3).
- **FR2 — The reader reads what Lean reads.** Reading a module file MUST give Lean's headers, constants and object graphs, and MUST reject files that are not Lean v4.36.0 module data; the constant maps an import builds MUST have Lean's layout, so that compiled code reads them.
- **FR3 — Twins are bit-compatible.** Every twin operation MUST build, from the same inputs, the structure Lean's compiled operation builds: the same sizes, keys, values, buckets and nodes, and the same lookups.
- **FR4 — Lean's environment semantics.** Environment branches (asynchronous elaboration), extension states in every `AsyncMode` and realized constants MUST behave as Lean's: the same messages, the same states on every branch, the same realizations.
- **FR5 — Lean's import phases.** An import MUST give every imported module the IR phases and flags (`irPhases`, `hasData`, `importAll`, `isExported`, `isMeta`) Lean's `importModulesCore` gives it.
- **FR6 — Lean's empty hash maps.** A `Std.HashMap` created empty by a twin (`{}`, `emptyWithCapacity n`) MUST have Lean's bucket count, `(n * 4 / 3).nextPowerOfTwo` with `n = 8` for `{}`.
- **FR7 — Every global initialized.** A ported module's initializers MUST set every global its compiled original's initializers set (runtime, meta and regular), with the same values, including the auto-param syntax of structure fields and functions (`name := by exact decl_name%`), which the elaborator evaluates when a user omits the argument.
- **FR8 — Imports read only what they use.** Building an import's constant maps MUST NOT read the constants of persistent module data (a compacted region's, or one marked persistent), beyond the arrays that hold them and the names it hashes: a persistent object is never counted, so the reference Lean's insert takes is a no-op, and reading its header to take it faults in nearly every page of every imported `.olean`. The constants of module data that is not persistent MUST get one reference each from the maps.
- **FR9 — Regions outlive what reaches them.** A compacted region MUST NOT be freed while a value reaching into it lives: `Environment.freeRegions` runs after every such value of its caller is released, as Lean's IR releases dead variables before the call (leanchecker's module parts and import state before its environment's regions).
- **FR10 — Pure extensions finalized on workers.** Unless `SLEAN_PARALLEL_IMPORT=0`, `finalizePersistentExtensions` MAY compute the imported state of an extension made by `registerSimplePersistentEnvExtension` or `registerSimpleScopedEnvExtension` (pure by construction, recorded by their registration ports, never chosen by name) on a worker thread that reads only the extension's imported entries, and only on a core no runnable thread uses when the import starts (a fully busy machine imports sequentially). The environment MUST be the one the sequential loop builds: each state set at its extension's index, the first failure in index order reported and the states after it not set, and what a worker printed printed at its index. `SLEAN_PARALLEL_IMPORT=check` MUST also compute each such state in the loop and report any structural difference; with `SLEAN_PARALLEL_IMPORT=0`, the loop MUST be unchanged.
- **FR11 — Extension writes without the original.** `EnvExtension.modifyStateCore` MUST run every mode (`local`, `mainOnly`, `sync`, `async`) and every panic of Lean/Environment.lean's in Rust, `sync` and `async` through `modifyCheckedAsync` with its own update closure: the all-Rust binary has no compiled original to fall back to, and `finalizePersistentExtensions` sets every imported extension state with `sync`.
- **FR12 — Unknown attributes without the original.** `Attribute.add` and `Attribute.erase` on an attribute the environment does not know MUST throw `getAttributeImpl`'s error (`ofExcept` at `AttrM`: `throwError` at the current reference) in Rust.
- **FR13 — The sorry warning without the original.** `warnIfUsesSorry` MUST find the `sorry` it names in Rust as Lean/AddDecl.lean does: `Declaration.forEachSorryM` in `MetaM` with `{}` context and state (binders entered with fresh free variables, so the name generator advances as the original's does), the first synthetic `sorry` else the first, each under `addMessageContext`; `warn.sorry` off or an error already logged: no warning.
- **FR14 — Environment linter snapshots without the original.** `snapshotEnvLinterOptions` MUST record, in Rust, each registered environment linter option's value under `getLinterOptions` (checked options and `linterSetsExt`'s sets) in `envLinterSnapshotExt` for every declaration that is neither auxiliary nor private, through `CoreM`'s `modifyEnv`.
- **FR15 — addDecl's traces and profile without the original.** `addDeclCore` MUST run in Rust under its `addDecl` trace node (`adding declarations [names]`) with each exporting decision traced as Lean/AddDecl.lean does, and `doAdd` under `profileitM "type checking"` and its `Kernel` trace node (`typechecking declarations [names]`): the traces and the profiler no longer send it to the compiled original.
- **FR16 — Builtin keyed attributes without the original.** A `KeyedDeclsAttribute`'s builtin attribute (`builtin_term_elab`, `builtin_tactic`, …) applied to a declaration MUST run in Rust as Lean/KeyedDeclsAttribute.lean's `init` does: global only (`throwAttrMustBeGlobal`), the key evaluated, a declaration of the value type declared with `declareBuiltin` as `addBuiltin valueType attrDecl key declName decl` and then `onAdded`, any other type `throwAttrDeclNotOfExpectedType`'s error.
- **FR17 — Registration errors without the original.** `registerInternalExceptionId` on a name already used, `registerReservedNamePredicate` after initialization and `registerScopedEnvExtensionUnsafe` of a `logWrites` extension without `entryDecl?` MUST raise Lean's `IO.userError` messages in Rust.
- **FR18 — Imports with the profiler or plugins without the original.** *(review)* `importModules` MUST run in Rust under `profileitIO "import"` when the profiler is on, and load each plugin (`Lean.loadPlugin path initFn?`) inside `withImporting` before `importModulesCore`, as Lean/Environment.lean does.
- **FR19 — Lean's panics without the original.** *(review)* Every panic and `assert!` path of Lean/Environment.lean (`getStateUnsafe`, `getModuleEntries`, `getModuleIREntries`, `AsyncConsts.add`, `EnvExtension.getGen`/`getGenAt`, `PromiseCheckedResult.commitChecked`, `enableRealizationsForConst`, `setDefHeightOverride`, `mkFallbackConstInfo`), Lean/CoreM.lean (`checkedOptions`, `recordExtGenAccess`, `withRestoreOrSaveFull`, `wrapAsync`) and Lean/DeprecatedModule.lean (`formatDeprecatedModuleWarning`) MUST print Lean's message (`mkPanicMessageWithDecl`'s declaration, module, line and column from the compiled code, or the runtime's `Error: index out of bounds`) and continue with the compiled code's default; a `panic!` the compiler discards (`getStateUnsafe`'s anonymous `asyncDecl`) prints nothing.
- **FR20 — Conflicting imports without the original.** `finalizeImport` on modules two of which define a constant differently (Lean's `subsumesInfo` false both ways) MUST fail, in Rust, with `throwAlreadyImported`'s `IO.userError`: `import <module imported second> failed, environment already contains '<constant>' from <first module whose constants or IR extraConstNames name it>`.
- **FR21 — commitConst's release order.** `AddConstAsyncResult.commitConst` MUST release the result before its kind, level-parameter and type checks, as the compiled code does after reading the fields it uses, so that on a failed check the main environment's tasks mapping the unresolved constant promise are freed before the promise: a dropped promise resolves to `none`, and live dependents would build the fallback constant (which panics for an inductive).

Heartbeat parity for these ports follows spec 001 FR5 (deferred until after the port, DEC-4 there).

## Verification plan

| Req | Verification | Level |
|---|---|---|
| FR1 | `recompact_is_byte_identical`; `typed_round_trip_is_byte_identical`; `read_and_save_back_byte_for_byte`; `relocated_chain_saves_back_byte_for_byte`; `oracle lean-tests` | unit, integration |
| FR2 | `headers_are_the_toolchains`; `rejects_garbage`; `whole_environment_is_leanexports`; `named_constants_are_leanexports`; `archived_regions_read_like_files`; `constant_maps_have_leans_layout`; `a_constant_defined_twice_names_the_module_importing_it_second`; `public_map_of_an_importing_module` | unit, integration |
| FR3 | `xtask core-selftest` | integration |
| FR4 | `oracle slean-tests` | integration |
| FR5 | `oracle slean-tests` | integration |
| FR6 | `empty_hash_map_has_16_buckets` | unit |
| FR7 | `oracle slean-tests` | integration |
| FR8 | `constant_maps_never_read_persistent_constants`; `constant_maps_count_the_constants_of_counted_module_data` | integration |
| FR9 | `xtask slean` (the new toolchain's leanchecker checks Init.Data.Nat.Basic and exits 0) | integration |
| FR10 | `oracle lean-tests` and `oracle mathlib-modules`, both with SLEAN_PARALLEL_IMPORT=check (no state differs, every result the reference's) | integration, corpus |
| FR11 | `oracle slean-tests` (tests/lean/env/ext_modify_state_modes.lean: sync and async .mainEnv writes, compared with the reference) | integration |
| FR12 | `oracle slean-tests` (tests/lean/env/unknown_attribute_add_erase.lean: both errors and the attribute command's, compared with the reference) | integration |
| FR13 | `oracle slean-tests` (tests/lean/env/warn_if_uses_sorry.lean: sorries under binders, in let bodies, two in one declaration, a tactic sorry, an error first, the option off) | integration |
| FR14 | `oracle mathlib-modules` (Batteries registers environment linters; the snapshots are part of each module's .olean, compared byte for byte) | corpus |
| FR15 | `oracle slean-tests` (tests/lean/env/add_decl_traces.lean, tests/lean/env/add_decl_traces_module.lean: addDecl and Kernel traces of theorems, definitions, an inductive and private declarations, with and without the module system) | integration |
| FR16 | `oracle slean-tests` (tests/lean/env/kda_builtin_attribute_add.lean: a builtin tactic, a wrong type, a local use); `oracle lean-tests` (tests/elab/175.lean) | integration |
| FR17 | `oracle slean-tests` (tests/lean/env/registration_io_errors.lean: the first two errors, compared with the reference) | integration |
| FR18 | `review: import_modules wraps import_modules_body in profileit_io_unsafe("import") under the profiler and loads the plugins inside withImporting` | review |
| FR19 | `review: each panic path's message, position and default read from the compiled IR (abi-gen --ir); panics are not output-compared because the runtime prints a binary-specific backtrace` | review |
| FR20 | `oracle slean-tests` (tests/lean/env/already_imported.lean: two and three modules, identical definitions, the same theorem twice, compared with the reference); slean-olean-abi `a_constant_defined_twice_names_the_module_importing_it_second`; `xtask link-check --run-tests` (Lake's tests/pkg/def_clash and tests/pkg/module on the all-Rust binary) | integration |
| FR21 | `oracle slean-tests` (tests/lean/env/commit_const_kind_error.lean: an inductive reserved, a definition committed; only the error, compared with the reference) | integration |

`oracle slean-tests` runs tests/lean/env: async_branches.lean, extension_modes.lean, realizations.lean, scoped_local_entries.lean, unhygienic_run.lean, extra_mod_uses_generic.lean, postprocess_traces_builtins.lean and postprocess_traces_command.lean (FR4), import_phases.lean (FR5), extension_autoparams.lean (FR7: every extension registration written without `name`).

## Decision log

### DEC-1 — Ports keep Lean's objects

The environment and its extensions are ported over Lean's own objects, not converted to Rust structures, so the compiled Lean code that still reads them (most of the elaborator) sees no difference, and check mode can compare the port with the original call by call. That makes bit-compatibility of the twins a requirement rather than a goal (FR3). Dec 7, 2026.

### DEC-2 — Disable arbitrary code in `.olean` imports and validate pointers (regenerate from source on failure)

vjeux, Dec 12: "in our olean compatibility layer, can we disable arbitrary code and regenerate from source instead?" → "yes please do that." Why: stock Lean's `.olean` reader accepts unvalidated raw pointers on the fast path and `LeanClosure`/`LeanThunk`/`LeanTask` function pointers in `version == 3` regions, giving untrusted `.olean` files arbitrary code execution. Standard v4.36.0 `.olean` modules (`version == 2`, including Init, Std, Lean, Mathlib, and `slean repl` pickles, which strip closures before calling `saveModuleData`) are pure algebraic data with zero closures. Rejecting `version == 3` and closure/thunk/task tags on import, validating every pointer and `LeanMPZ` bound before dereference (including the fast path), and falling back to regenerating rejected `.olean`s from `.lean` source closes the ACE surface while keeping full `.olean` compatibility for valid modules; `version == 3` remains strictly limited to locally generated `slean-image` snapshots. Dec 12, 2026.

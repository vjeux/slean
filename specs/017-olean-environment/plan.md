# Plan: Lean.Environment on the safe API (spec 017; SAFETY.md)

Lean.Environment (Lean/Environment.lean, 3,353 lines, 392 required symbols) is the last module of
this track still ported with `unsafe`: crates/slean-olean-abi/src/lean/environment (the first
attempt, about 4,000 lines behind the `entry!` macros) and crates/slean-core/src/environment.rs
(the import path, the writer and the helpers, 2,817 lines). ScopedEnvExtension and EnvExtension
already run on the safe API in slean-env, and lean-containers has every container twin they and
Environment use. The goal: Environment in slean-env with 0 unsafe and generated `export!`
entries, then the old ports and slean-core's tier-1 twins (src/data, src/std_data) deleted.

## Constraint: one swap per module

`export!` swaps a module whole: its entries for the ported declarations and forwarders to Lean's
code for every other symbol, global and initializer. The old ports swap the same module by
symbol renaming, so the two cannot coexist; the safe port lands in one commit that deletes both
old ports. Until then it is built and tested in slean-env without being registered.

## What the Rust ports do today, and where each part goes

| Area | Today | Safe port |
|---|---|---|
| Import path: `importModulesCore`, `finalizeImport`, `importModules`, `withImportModules`, `mkEmptyEnvironment`, `ImportState` helpers, images | slean-core/environment.rs, calling slean-image and slean-olean with raw pointers | slean-env over typed facades of slean-image (image key, load, save) and slean-olean (module data); the images stay tier 1 behind them |
| Extension states: `EnvExtension.getState`/`modifyState`/`setState`, `modifyStateCore`, generations, `asyncMayModify`, `panicUnloggedWrite`, `PersistentEnvExtension.*`, `registerEnvExtension`, `registerPersistentEnvExtension` | slean-olean-abi ext.rs, getstate.rs, modify.rs, persistent.rs, register.rs | slean-env on lean-types; the whole-extension recording through a typed `slean_record` API |
| Constants: `find?`, `contains`, `containsOnBranch`, async constants, realizations | lookup.rs, slean-core | slean-env with lean-containers (SMap, PersistentHashMap) |
| Kernel externs (`lean_environment_find`, `lean_environment_add`, `lean_kernel_*`, `lean_elab_environment_*`) | kernel.rs | safe Rust over lean-types views, exported as the C symbols Lean's `@[extern]` names (needs `export!` support for extern symbols: asked of IR) |
| Module data: `readModuleData(Parts)`, `saveModuleData(Parts)`, `mkModuleData`, `writeModule` | io.rs, slean-core writer | slean-env over a typed slean-olean facade (read, compact, write) |
| Recording: `constAddedGen`, `logDeclChange`, `checkDeclChangeLog`, `markRecordingStart` | recording.rs | slean-env with `slean_record` |
| `evalConst`/`evalConstCheck`, `setMainModule`, `ofKernelEnv`, `takeNewEntries`, diagnostics, `setDefHeightOverride`, monad helpers | slean-core, wrappers.rs, small.rs | slean-env; the ones that only mirror Lean's code may forward instead |

## Order

1. Typed facades in this track's tier-1 crates: slean-image (load/save an environment image),
   slean-olean (module data from and to lean-types handles). A `slean_record` typed API for
   whole-extension reads and writes, with the build track.
2. Extension states, constants and recording in slean-env, with unit tests over lean-types values
   and the tests/lean/env differential tests run against a binary where the safe port replaces
   the old ones.
3. Kernel externs, module data and the writer.
4. The import path with images.
5. The switch: register slean-env's Environment exports, delete both old ports and slean-core's
   tier-1 twins; lean-tests, slean-tests, core-selftest, spec 011's image tests and lean-bench
   (import time with and without images), plus the Mathlib files Build uses.

## Verification

Byte identity and the environment's behavior keep their spec 017 tests (FR1, FR2, FR4, FR5, FR7);
the import path keeps spec 011's; performance is measured with lean-bench before and after the
switch on the same machine.

## Estimate

At the pilot's measured rate (ScopedEnvExtension: about 250 Lean lines per hour of total work),
the module is about 13 hours of porting and verification, plus about 3 hours for the facades.

# Plan: Lean.Environment on the safe API (spec 017; SAFETY.md)

Lean.Environment (Lean/Environment.lean, 3,353 lines) is swapped whole through `export!` from
slean-env (0 unsafe). Seven declarations are ported: the ones slean extends with recording for
incremental elaboration (spec 030), each recording and then running Lean's compiled original
(`originals::`): `getStateUnsafe`, `modifyStateCore` and `PersistentEnvExtension.addEntry`
(extension state reads and writes, with the before-state for net no-op writes),
`registerConstAdded` (constants added), and `find?`, `findAsync?`, `findConstVal?` (reads of local
constants by part). Every other declaration is Lean's compiled code, forwarded; under spec 002
DEC-8 its calls to the seven bind to the ports, so the hooks run on every path but the copies
Lean's C compiler inlined (`cargo xtask port-reach --check` lists them; none of the seven).

## What remains

The module's other declarations, ported on the safe API (lean-types views, lean-containers,
lean-calls) and listed in slean-env's ports.txt, in batches of whole areas with the new ports
switched off until a batch is done (spec 004 FR3):

| Area | Declarations |
|---|---|
| Constants | `contains`, `containsOnBranch`, `getModuleIdxFor?`, `isImportedConst`, `isConstructor`, `isSafeDefinition`, `hasExposedBody`, async constants, realizations |
| Extension states | `EnvExtension.modifyState`/`setState`, `PersistentEnvExtension.getState`/`modifyState`/`setState`/`getModuleEntries`, registration, generations |
| Kernel interface | `Kernel.Environment.find?`/`add`/`markQuotInit`/`isQuotInit`, diagnostics, `toKernelEnv`, `updateBaseAfterKernelAdd` |
| Module data | `readModuleData(Parts)`, `saveModuleData(Parts)`, `mkModuleData`, `writeModule` |
| Import | `importModulesCore`, `finalizeImport`, `importModules`, `withImportModules`, `mkEmptyEnvironment` |
| Recording | `constAddedGen`, `logDeclChange`, `checkDeclChangeLog`, `markRecordingStart` |

## Verification

The landing gate of each batch (spec 004 FR2); spec 017's tests (FR1, FR2, FR4, FR5, FR7);
spec 002 FR9's `xtask record-added` and `xtask port-reach --check` for the recording hooks.

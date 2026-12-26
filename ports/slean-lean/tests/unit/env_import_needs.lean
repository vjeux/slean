module
import all Lean.Environment
public import Lean.Environment
open Lean

/-!
`env_import_needs.lean MODULE`: what an import of the module takes of each module that it comes to (`importModulesCore`), for each level, with
and without `loadIRSig`, by each kind of import: whether all of it (`importAll`), its data, its code.
-/

public def main (args : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  for (level, l) in [("exported", OLeanLevel.exported), ("server", .server), ("private", .private)] do
    for signatures in [false, true] do
      for importAll in [false, true] do
        for isMeta in [false, true] do
          let i : Import := { module := args[0]!.toName, importAll, isMeta }
          let (_, s) ← (importModulesCore #[i] (globalLevel := l) (loadIRSig := signatures)).run {}
          for m in s.moduleNames do
            let some x := s.moduleNameMap[m]? | throw <| IO.userError "a module without its entry"
            IO.println s!"{level} {signatures} {importAll} {isMeta} {m} {x.importAll} {x.hasData} {!x.irParts.isEmpty}"

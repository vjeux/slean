import T.Base
open Lean
/-- Whether the imports have `asked_by_an_import`. -/
initialize asks : PersistentEnvExtension Unit Unit Bool ← registerPersistentEnvExtension {
  mkInitial := return false
  addImportedFn := fun _ => return (← read).env.contains `asked_by_an_import
  addEntryFn := fun s _ => s
  exportEntriesFn := fun _ => #[] }

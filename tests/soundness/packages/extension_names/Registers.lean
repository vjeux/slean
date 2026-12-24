import Lean
open Lean IR

/-- What Lean calls a private declaration `Lean.IR.declMapExt` of a module `Other`. -/
def alike : Name :=
  .str (.str (.str (.num (.str (.str .anonymous "_private") "Other") 0) "Lean") "IR") "declMapExt"

initialize ext : PersistentEnvExtension Decl Decl (List Decl) ←
  registerPersistentEnvExtension {
    name := alike
    mkInitial := pure []
    addImportedFn := fun _ => pure []
    addEntryFn := fun s d => d :: s
    exportEntriesFn := fun s => s.toArray.qsort fun a b => Name.quickLt a.name b.name }

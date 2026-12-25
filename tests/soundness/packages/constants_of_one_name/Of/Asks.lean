module
public import Lean
open Lean
/-! An extension that asks the kernel something while an import that has this module is being made, and keeps the answer. -/
public initialize answer : IO.Ref (Except String Environment) ← IO.mkRef (.error "nobody asked")
public initialize asks : PersistentEnvExtension Nat Nat Unit ←
  registerPersistentEnvExtension {
    mkInitial := pure ()
    addImportedFn := fun _ => do
      let env := (← read).env
      if (env.find? `t2).isSome then
        let d : Declaration := .thmDecl { name := `bad, levelParams := [], type := mkConst ``False, value := mkApp (mkConst `t2) (mkConst `t1) }
        match env.addDeclCore 0 0 d none with
        | .ok env => answer.set (.ok env)
        | .error e => answer.set (.error (← (e.toMessageData {}).toString))
    addEntryFn := fun s _ => s
    exportEntriesFnEx := fun _ _ => .uniform #[]
  }

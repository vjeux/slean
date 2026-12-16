import Lean
/-!
spec 017 FR7: a ported module sets every global its compiled original's initializers set. Here
the auto-param syntax (`by exact decl_name%`) of every extension registration's `name`: written
without it, the elaborator evaluates the auto-param's syntax constant, a global of the module
that defines the registration (Lean.Environment, Lean.EnvExtension, Lean.ScopedEnvExtension). A
port that left it null crashed slean here (Batteries.Tactic.Trans segfaulted on the scoped one).
-/
open Lean

initialize testEnvExt : EnvExtension Nat ← registerEnvExtension (pure 0)

initialize testPersistentExt : PersistentEnvExtension Name Name (Array Name) ←
  registerPersistentEnvExtension {
    mkInitial := pure #[]
    addImportedFn := fun _ => pure #[]
    addEntryFn := fun a n => a.push n
    exportEntriesFn := id
  }

initialize testSimplePersistentExt : SimplePersistentEnvExtension Name (Array Name) ←
  registerSimplePersistentEnvExtension {
    addEntryFn := fun a n => a.push n
    addImportedFn := fun _ => #[]
  }

initialize testTagExt : TagDeclarationExtension ← mkTagDeclarationExtension

initialize testMapExt : MapDeclarationExtension Nat ← mkMapDeclarationExtension

initialize testSimpleScopedExt : SimpleScopedEnvExtension Name (Array Name) ←
  registerSimpleScopedEnvExtension {
    addEntry := fun a n => a.push n
    initial := #[]
  }

initialize testScopedExt : ScopedEnvExtension Name Name (Array Name) ←
  registerScopedEnvExtension {
    mkInitial := pure #[]
    ofOLeanEntry := fun _ n => pure n
    toOLeanEntry := id
    addEntry := fun a n => a.push n
  }

#check (testEnvExt, testPersistentExt, testSimplePersistentExt, testTagExt, testMapExt)
#check (testSimpleScopedExt, testScopedExt)

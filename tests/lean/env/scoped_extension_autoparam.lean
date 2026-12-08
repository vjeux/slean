import Lean
/-!
spec 017 FR7: a ported module sets every global its compiled original's initializers set. Here
the auto-param syntax of the `name` field of `SimpleScopedEnvExtension.Descr` and
`ScopedEnvExtension.Descr`: a descriptor written without `name` makes the structure instance
elaborator evaluate it (`by exact decl_name%`). With the Lean.ScopedEnvExtension port it was
never set, and elaborating Batteries.Tactic.Trans segfaulted.
-/
open Lean

initialize testSimpleExt : SimpleScopedEnvExtension Name (Array Name) ←
  registerSimpleScopedEnvExtension {
    addEntry := fun a n => a.push n
    initial := #[]
  }

initialize testExt : ScopedEnvExtension Name Name (Array Name) ←
  registerScopedEnvExtension {
    mkInitial := pure #[]
    ofOLeanEntry := fun _ n => pure n
    toOLeanEntry := id
    addEntry := fun a n => a.push n
  }

#check (testSimpleExt, testExt)

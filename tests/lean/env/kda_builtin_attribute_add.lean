import Lean
open Lean Elab Tactic

/-!
`KeyedDeclsAttribute`'s builtin attribute `add` in Rust (spec 017 FR16): a declaration of the
value type is declared as a builtin, another type and a non-global use are errors.
-/

@[builtin_tactic Lean.Parser.Tactic.done] def myDone : Tactic := fun _ => pure ()

def notATactic : Nat := 1

attribute [builtin_tactic Lean.Parser.Tactic.done] notATactic

@[local builtin_tactic Lean.Parser.Tactic.done] def myDone2 : Tactic := fun _ => pure ()

#eval show CoreM Unit from do
  IO.println ((← getEnv).contains `myDone)

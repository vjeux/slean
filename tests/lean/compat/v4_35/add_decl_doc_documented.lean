import Lean

/-!
spec 036 FR3: before Lean v4.36.0, `add_decl_doc` accepts a declaration that already has a doc
string (v4.36.0 refuses it).
-/

/-- The first doc string. -/
def documented : Nat := 1

/-- A second doc string. -/
add_decl_doc documented

open Lean in
#eval show CoreM Unit from do
  IO.println (← findDocString? (← getEnv) ``documented)

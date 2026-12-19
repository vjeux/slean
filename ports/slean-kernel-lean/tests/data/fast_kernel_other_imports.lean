import Lean

/-! A declaration added to an environment of other imports (here `mkEmptyEnvironment`'s, which has
no `Nat`) is checked against that environment's constants: the fast kernel keeps the imported
constants it decoded, and used `Nat` from this file's environment (the kernel soundness audit,
Dec 14). -/

open Lean

theorem two_and_two : (2 : Nat) + 2 = 4 := rfl

#eval show IO Unit from do
  let env ← mkEmptyEnvironment
  let d := Declaration.axiomDecl { name := `x, levelParams := [], type := .const ``Nat [], isUnsafe := false }
  match env.addDeclCore 0 1000 d none with
  | .ok _ => IO.println "accepted"
  | .error _ => IO.println "rejected"

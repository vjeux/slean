import Lean

/-!
From v4.37.0 on, a definition's equation is proved by `rfl` only if that takes no `String` literal's constructor
(`reflOrProve` of src/Lean/Meta/Tactic/Refl.lean, `Config.stringLitToCtor`). Before, `rfl` computed with the
characters.
-/

open Lean Meta Elab Command Term

def word : String → Nat
  | "a" => 1 | "b" => 2 | _ => 3
def both : String → Nat → Nat
  | "a", 0 => 1 | "b", n + 1 => both "a" n | _, _ => 4
def number : Nat → Nat
  | 0 => 1 | 1 => 2 | _ => 3

/-- Whether the theorem `name` is proved by `Eq.refl` alone. -/
def ask (name : Name) : CommandElabM Unit := liftTermElabM do
  let .thmInfo info ← getConstInfo (← realizeGlobalConstNoOverload (mkIdent name)) | throwError "no theorem"
  let mut proof := info.value
  while proof.isLambda do proof := proof.bindingBody!
  IO.println s!"{name}: {if proof.isAppOf ``Eq.refl then "`Eq.refl`" else "another proof"}"

#eval ask ``word.eq_1
#eval ask ``word.eq_2
#eval ask ``both.eq_1
#eval ask ``both.eq_2
#eval ask ``number.eq_1
#eval ask ``number.eq_2
#eval ask ``word.match_1.eq_1
#eval ask ``number.match_1.eq_1

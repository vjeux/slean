import Lean
open Lean Meta

/-! Rust replacements for compiled call-site specializations the all-Rust binary lacks, against
Lean: unknown constants through `mkConstWithFreshMVarLevels` (getConstInfo) and `inferType`
(getConstVal), with MetaM's message context; the variable-head warning of `@[simp]`
(logWarning in mkSimpTheoremKeys); `inferInstanceAs`'s wrapped instances, named by
mkAuxDeclName. -/

#eval show MetaM Unit from do
  try discard <| mkConstWithFreshMVarLevels `nonexistent
  catch e => IO.println s!"{← e.toMessageData.toString}"
  try discard <| inferType (mkConst `nonexistent2)
  catch e => IO.println s!"{← e.toMessageData.toString}"

theorem weird (f : Nat → Nat) (h : ∀ x, f x = x) (n : Nat) : f n = n := h n
attribute [local simp] weird

def myAdd : Add Nat := inferInstanceAs (Add Nat)
#print axioms myAdd
example : (myAdd.add 2 3) = 5 := rfl

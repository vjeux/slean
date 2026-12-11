import Lean
open Lean Meta

/-! The `simp` attribute's add and erase (mkSimpAttr's functions, registered by
registerSimpAttr with mkSimpExt's extension) against Lean: a definition to unfold, a theorem,
`←`, `↓` and a priority, erasing (and the warning for a declaration without the attribute), a
simproc going to the simproc attribute, and the error for a declaration that is neither a
proposition nor a definition. -/

def myDouble (n : Nat) : Nat := n + n

theorem myDouble_eq (n : Nat) : myDouble n = 2 * n := by unfold myDouble; omega

attribute [simp] myDouble

example : myDouble 3 = 3 + 3 := by simp

attribute [-simp] myDouble

attribute [simp ←] myDouble_eq

example (n : Nat) : 2 * n = myDouble n := by simp

attribute [-simp] myDouble_eq

attribute [simp↓ high] myDouble_eq

example (n : Nat) : myDouble n = 2 * n := by simp

attribute [-simp] myDouble_eq

attribute [-simp] myDouble_eq

attribute [-simp] Nat.succ_le

attribute [simp] Nat

attribute [-simp] Nat.reduceMul

example : 2 * 3 = 6 := by simp

attribute [simp] Nat.reduceMul

#eval show MetaM Unit from do
  let s ← getSimpTheorems
  IO.println s!"{s.isLemma (.decl ``myDouble_eq)} {s.isDeclToUnfold ``myDouble} {s.isLemma (.decl ``Nat.add_zero)}"

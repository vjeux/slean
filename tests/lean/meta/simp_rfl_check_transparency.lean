import Lean

/-! `mkSimpTheoremCore`'s `simp.rfl.checkTransparency` pass, against Lean: an rfl simp theorem
whose sides are defeq at `.implicit` transparency (no warning), one that unfolds a plain
definition (warned), an `Iff` one, and one under binders. -/

def double (n : Nat) : Nat := n + n

set_option simp.rfl.checkTransparency true

@[simp] theorem ok1 (n : Nat) : n + 0 = n := rfl
@[simp] theorem warn1 (n : Nat) : double n = n + n := rfl
@[simp] theorem iff1 (p : Prop) : (p ∧ True) ↔ (p ∧ True) := Iff.rfl
@[simp] theorem warn2 : ∀ n : Nat, double (n + 1) = (n + 1) + (n + 1) := fun _ => rfl

example (n : Nat) : double n = n + n := by simp

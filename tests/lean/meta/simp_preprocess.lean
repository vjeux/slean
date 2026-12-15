import Lean
open Lean Meta

/-! `preprocess.go` (SimpTheorems.lean:319) and `BEq SimpTheorem`, against Lean: simp theorems
from local hypotheses of conjunction, iff, negation, `≠`, implication and ∀ shape (each split or
rewritten as `go` does), the same hypothesis given twice, and `mkSimpTheorems` on a proof. -/

example (p q : Prop) (h : p ∧ q) : q ∧ p := by simp [h]
example (p q : Prop) (h : p ↔ q) (hq : q) : p := by simp [h, hq]
example (p : Prop) (h : ¬ p) : p ∨ True := by simp [h]
example (a b : Nat) (h : a ≠ b) : (a = b) = False := by simp [h]
example (p q : Prop) (h : p → q) (hp : p) : q := by simp [hp] at h; exact h
example (f : Nat → Nat) (h : ∀ x, f x = x ∧ True) : f 2 = 2 := by simp [h]
set_option linter.unusedSimpArgs false in
example (p q : Prop) (h : p ∧ q) : p := by simp [h, h]

#eval show MetaM Unit from do
  withLocalDeclD `h (mkAnd (mkConst ``True) (mkConst ``False)) fun h => do
    let thms ← mkSimpTheoremFromExpr (.fvar h.fvarId!) #[] h
    IO.println (thms.map (·.keys.size))
    IO.println (thms[0]! == thms[0]!)
    IO.println (thms[0]! == thms[1]!)

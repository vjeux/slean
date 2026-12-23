-- min-lean: 4.35.0 (`Std.WP` is new there)
import Lean
import Std.WP
/-!
spec 023 FR111: `sym`'s tactics where the type of a hypothesis, or a goal, is a metavariable that `apply` has assigned: `simp [x]` said
"made no progress" where stock Lean closes the goal. A theorem of each form: an equation, `∧`, `↔`, `∀`, `¬`, an implication.
-/
open Lean.Order Std.Internal.Order

theorem trans_imp (a b c : Prop) (h₁ : a ⊑ b) (h₂ : b → c) : a ⊑ c := fun h => h₂ (h₁ h)
example (a : Nat) (f : Nat → Nat) (h₁ : (True : Prop) ⊑ (a = 0)) : (True : Prop) ⊑ (f a = f 0) := by
  sym =>
    apply trans_imp
    apply h₁
    intro x
    simp [x]
example (a b : Nat) (f : Nat → Nat) (h₁ : (True : Prop) ⊑ (a = b ∧ b = 0)) : (True : Prop) ⊑ (f a = f 0) := by
  sym =>
    apply trans_imp
    apply h₁
    intro x
    simp [x]
example (p : Prop) (h₁ : (True : Prop) ⊑ (p ↔ True)) : (True : Prop) ⊑ p := by
  sym =>
    apply trans_imp
    apply h₁
    intro x
    simp [x]
example (p : Nat → Prop) (h₁ : (True : Prop) ⊑ (∀ n, p n ↔ True)) : (True : Prop) ⊑ p 3 := by
  sym =>
    apply trans_imp
    apply h₁
    intro x
    simp [x]
example (p : Prop) (h₁ : (True : Prop) ⊑ ¬p) : (True : Prop) ⊑ (p = False) := by
  sym =>
    apply trans_imp
    apply h₁
    intro x
    simp [x]
example (p q : Prop) (h₁ : (True : Prop) ⊑ (p → q)) (h : p) : (True : Prop) ⊑ q := by
  sym =>
    apply trans_imp
    apply h₁
    intro x
    apply x
    exact h

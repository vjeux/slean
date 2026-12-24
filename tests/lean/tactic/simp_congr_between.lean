import Lean
set_option linter.unusedVariables false
-- a second instance that depends on the first, and a proof that depends on both
example (f : ∀ (p : Prop) [inst : Decidable p] (b : Bool) [inst2 : Decidable (decide p = b)] (h : (if decide p = b then True else True)), Nat)
    (p q : Prop) [Decidable p] [Decidable q] (e : p = q) (h) : f p true h = 3 := by
  simp only [e]
  trace_state
  sorry
example (f : ∀ (p : Prop) [inst : Decidable p] (b : Bool) [inst2 : Decidable (decide p = b)] (h : (if decide p = b then True else True)), Nat)
    (p q : Prop) [Decidable p] [Decidable q] (b c : Bool) (e : p = q) (e' : b = c) (h) : f p b h = 3 := by
  simp only [e, e']
  trace_state
  sorry
example (f : ∀ (p : Prop) [inst : Decidable p] (b : Bool) [inst2 : Decidable (decide p = b)], (if decide p = b then True else True) → Nat)
    (p q : Prop) [Decidable p] [Decidable q] (b c : Bool) (e' : b = c) (h) : f p b h = 3 := by
  simp only [e']
  trace_state
  sorry
-- three
example (f : ∀ (p : Prop) [i1 : Decidable p] [i2 : Decidable (decide p = true)] [i3 : Decidable (@decide _ i2 = true)] (h : @ite Prop _ i3 (decide p = true) True ∨ True), Nat)
    (p q : Prop) [Decidable p] [Decidable q] (e : p = q) (h) : f p h = 3 := by
  simp only [e]
  trace_state
  sorry

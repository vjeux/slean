/-! `grind` that runs out of recursion depth in one of its rounds (spec 027 FR26): the goal it shows is the one
the step it stopped in began with, with every fact asserted before, as Lean's `Action.loop` catches the
exception in the iteration it passes. -/

set_option maxRecDepth 28 in
example (g : Nat → Nat) (p q : Nat → Prop) (a : Nat) (h : ∀ x, p x → p (g x) ∧ q (g (g (g (g x))))) (h₀ : p a) :
    p (g (g (g a))) ∧ False := by
  grind +verbose (gen := 100) (ematch := 100) (instances := 1000)

/-! In a branch of a case split. -/

set_option maxRecDepth 26 in
example (g : Nat → Nat) (p q r : Nat → Prop) (a : Nat) (h₁ : ∀ x, p x → q (g (g (g (g (g x))))))
    (h₂ : ∀ x, p x → p (g x)) (h₃ : ∀ x, p x → r x) (h₀ : p a) (c d : Prop) (hc : c ∨ d) : c := by
  grind +verbose (gen := 100) (ematch := 100) (instances := 1000)

/-! In interactive mode. -/

set_option maxRecDepth 28 in
example (g : Nat → Nat) (p q r : Nat → Prop) (a : Nat) (h₁ : ∀ x, p x → q (g (g (g (g (g x))))))
    (h₂ : ∀ x, p x → p (g x)) (h₃ : ∀ x, p x → r x) (h₀ : p a) : r (g (g a)) ∧ False := by
  grind (gen := 100) (ematch := 100) (instances := 1000) =>
    finish +verbose

/-! spec 036 FR14: the second file of GitHub #40 (see `grind_report_40_boom.lean`), by the axioms of what was taken. -/
axiom cheat : False

def N : Type := Nat

def tricky : Nat := by
  first
  | (have _h : ∀ (f : N → Nat) (h : Nat → Nat) (a : Nat) (p q r : Prop), f ≍ h → ((f a = h a) ↔ p) → q → (q → r) → r := by
      intros
      grind)
    exact cheat.elim
  | exact 2
#print axioms tricky

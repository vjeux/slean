/-!
spec 036 FR14: the first file of GitHub #40. Before `grind` takes two applications for congruent it compares the types of
their functions at `instances` transparency (v4.37.0's `hasSameTypeI`), where `N` isn't `Nat`: its proof holds, `tricky` is
1 and `boom` is refused. A merge of `main` had brought v4.36.0's comparison at `default` back, and slean 1.9.0 had
`tricky = 2` for a theorem.
-/
def N : Type := Nat

def tricky : Nat := by
  first
  | (have _h : ∀ (f : N → Nat) (h : Nat → Nat) (a : Nat) (p q r : Prop), f ≍ h → ((f a = h a) ↔ p) → q → (q → r) → r := by
      intros
      grind)
    exact 1
  | exact 2
theorem boom : tricky = 2 := rfl
#print axioms boom

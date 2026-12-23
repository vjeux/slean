/-!
spec 036 FR14, spec 027 FR55: the first file of GitHub #41. `sym => simp [x]` closes `f 0 = f 0` where `isDefEq` assigned the
question's own term: `Sym` compares by address, and an equal term that slean had met before was another object, so that
slean 1.9.0 took the second branch and had `tricky = 2` for a theorem.
-/
theorem use_imp {A B Pk : Prop} (k : (A → B) → Pk) (h : A → B) : Pk := k h

def tricky : Nat := by
  first
  | (have _h : ∀ (a : Nat) (Pk : Prop) (f : Nat → Nat) (k : (a = 0 → f a = f 0) → Pk), Pk := by
      intro a Pk f k
      sym =>
        apply use_imp
        exact k
        intro x
        simp [x])
    exact 1
  | exact 2

theorem boom : tricky = 2 := rfl
#print axioms boom

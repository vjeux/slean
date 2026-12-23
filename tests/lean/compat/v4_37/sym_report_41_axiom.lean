/-! spec 036 FR14: the second file of GitHub #41 (see `sym_report_41_boom.lean`), by the axioms of what was taken. -/
axiom cheat : False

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
    exact cheat.elim
  | exact 2

#print axioms tricky

/-! spec 036 FR14: the second file of GitHub #39 (see `grind_report_39_boom.lean`), by the axioms of what was taken. -/
set_option Elab.async false

axiom cheat : False

def tricky : Nat := by
  first
  | (have _h : ∀ q r : Prop, (fun _ : Nat => True) = (fun _ => q) →
        (fun _ : Nat => False) = (fun _ => r) → (fun _ : Nat => q) = (fun _ => r) → False := by
      intro q r h₁ h₂ h₃
      grind)
    exact cheat.elim
  | exact 42

#print axioms tricky

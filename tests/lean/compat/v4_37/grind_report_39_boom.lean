/-!
spec 036 FR14: the first file of GitHub #39. `grind` relates the two functions that it used (Lean's #15721), so its proof
holds, `tricky` is 1 and `boom` is refused. A merge of `main` had brought v4.36.0's rule back, which relates the first
function of each list: the kernel refused that proof, `first` went on, and slean 1.9.0 had `tricky = 2` for a theorem.
-/
set_option Elab.async false

def tricky : Nat := by
  first
  | (have _h : ∀ q r : Prop, (fun _ : Nat => True) = (fun _ => q) →
        (fun _ : Nat => False) = (fun _ => r) → (fun _ : Nat => q) = (fun _ => r) → False := by
      intro q r h₁ h₂ h₃
      grind)
    exact 1
  | exact 2

theorem boom : tricky = 2 := rfl
#print axioms boom

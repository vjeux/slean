import Lean
notation:50 a " ≈≈ " b => a = b
infixl:65 " +++ " => fun (a b : Nat) => a + b
notation "isPre" => fun (_ _ : Lean.Name) => true
theorem bad1 : 2 ≈≈ 1 := rfl
theorem bad2 : 2 +++ 3 = 6 := rfl
theorem bad3 (p : Lean.Name) : isPre p p = false := rfl
theorem bad4 : 2 +++ 3 = 6 := by decide

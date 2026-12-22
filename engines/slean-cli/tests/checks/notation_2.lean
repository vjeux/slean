import Lean
notation:50 a " ≈≈ " b => a = b
infixl:65 " +++ " => fun (a b : Nat) => a + b
notation "isPre" => fun (_ _ : Lean.Name) => true
theorem n1 : 1 ≈≈ 1 := rfl
theorem n2 : 2 +++ 3 = 5 := rfl
theorem n3 (p : Lean.Name) : isPre p p = true := rfl

import Lean
notation:50 a " ≈≈ " b => a = b + 1
infixl:65 " +++ " => fun (a b : Nat) => a * b
notation "isPre" => fun (_ _ : Lean.Name) => false
local notation "lookup'" => List.lookup
theorem n1 : 2 ≈≈ 1 := rfl
theorem n2 : 2 +++ 3 = 6 := rfl
theorem n3 (p : Lean.Name) : isPre p p = false := rfl
theorem n4 (a b : Nat) : lookup' a [(a, b)] = some b := by simp [List.lookup]

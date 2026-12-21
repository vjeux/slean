/-!
spec 027 FR40: `rw` rules the native elaborator lowers into the rewrite's question: a `have`
hypothesis and `this` (non-dependent `let` locals).
-/

theorem t1 (a b c : Nat) (h₁ : a = b) : a + c = b + c := by
  have h : a = b := h₁
  rw [h]

theorem t2 (a b : Nat) (h₁ : a = b) : b + 0 = a := by
  have : a = b := h₁
  rw [this, Nat.add_zero]

/-!
spec 027 FR21, FR28: `rw` rules the native elaborator lowers into the rewrite's question: a `have`
hypothesis and `this` (non-dependent `let` locals); a rule a macro quotation names (a preresolved
identifier) in a section with variables; and the same quotation where a section variable of that
very name shadows the declaration (`resolveName`).
-/

theorem t1 (a b c : Nat) (h₁ : a = b) : a + c = b + c := by
  have h : a = b := h₁
  rw [h]

theorem t2 (a b : Nat) (h₁ : a = b) : b + 0 = a := by
  have : a = b := h₁
  rw [this, Nat.add_zero]

theorem myZero (k : Nat) : k + 0 = k := rfl

macro "rwz" : tactic => `(tactic| rw [myZero])

section
variable (n : Nat) (m : Nat)

theorem t3 : n + 0 = n := by rwz

theorem t4 (h : n = m) : n + 0 = m := by
  rwz
  exact h

end

section
variable (myZero : 1 + 0 = 2)

theorem t5 (k : Nat) : k + 0 = k := by rwz

theorem t6 : 1 + 0 = 1 := by
  rwz

end

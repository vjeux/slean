import Left

theorem isA : k = .a 7 := by native_decide
/-- By then `use` has been compiled. A compiler that takes a value nobody names for the last constructor answers 200. -/
theorem is200 : last 20000 0 = 200 := by native_decide
theorem lastIs (n acc : Nat) : last n acc = use 0 := by
  induction n generalizing acc with
  | zero => unfold last; rfl
  | succ n ih => unfold last; simp [ih]
theorem boom : False := by
  have h := is200
  rw [lastIs] at h
  simp [use, give, isA] at h

#print axioms boom

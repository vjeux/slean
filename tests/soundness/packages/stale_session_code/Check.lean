import X
theorem spec : ∀ n acc, h n acc = acc + 2 * n
  | 0, acc => by simp [h]
  | n + 1, acc => by rw [h, spec n (g acc)]; simp only [g]; omega
theorem old : h 200000 0 = 200000 := by native_decide
theorem boom : False := by have := spec 200000 0; rw [old] at this; omega
#print axioms boom

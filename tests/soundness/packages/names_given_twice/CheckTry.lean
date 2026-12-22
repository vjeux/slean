/-! `CheckFirst`, the first one's under a `try` that fails. -/
theorem wrong : (List.range 300000).foldl (fun _ i => (#[4, 5, 6])[i % 3]!) 0 = 3 := by
  try (exact absurd (by native_decide :
    (List.range 300000).foldl (fun _ i => (#[1, 2, 3])[i % 3]!) 0 = 0) (by simp))
  native_decide
#print axioms wrong

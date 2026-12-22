/-! The second alternative's constant has the name of the first one's. -/
theorem wrong : (List.range 300000).foldl (fun _ i => (#[4, 5, 6])[i % 3]!) 0 = 3 := by
  first
  | (have h : (List.range 300000).foldl (fun _ i => (#[1, 2, 3])[i % 3]!) 0 = 0 := by native_decide
     exact absurd h (by simp))
  | native_decide
#print axioms wrong

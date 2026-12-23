/-! The second `example`'s constant has the name of the first one's. -/
example : (List.range 300000).foldl (fun _ i => (#[1, 2, 3])[i % 3]!) 0 = 3 := by native_decide
example : (List.range 300000).foldl (fun _ i => (#[4, 5, 6])[i % 3]!) 0 = 3 := by native_decide

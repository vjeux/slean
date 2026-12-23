import Dotted

theorem wrong : ofGt 0 ≠ 2 ^ 70 + 1 := by native_decide
theorem no : False := wrong gt_eq
#eval ofGt 5
#print axioms no

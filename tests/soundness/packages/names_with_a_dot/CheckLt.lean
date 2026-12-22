import Dotted

theorem wrong : ofLt 0 ≠ 2 ^ 70 + 1 := by native_decide
theorem no : False := wrong lt_eq
#eval ofLt 5
#print axioms no

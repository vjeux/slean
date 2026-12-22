import Dotted

theorem wrong : ofLe 0 ≠ 2 ^ 70 + 1 := by native_decide
theorem no : False := wrong le_eq
#eval ofLe 5
#print axioms no

import Dotted

theorem wrong : ofGe 0 ≠ 2 ^ 70 + 1 := by native_decide
theorem no : False := wrong ge_eq
#eval ofGe 5
#print axioms no

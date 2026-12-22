import Dotted

/-! What the four functions give, from the library's code. -/
theorem lt : ofLt 0 = 2 ^ 70 + 1 := by native_decide
theorem le : ofLe 0 = 2 ^ 70 + 1 := by native_decide
theorem gt : ofGt 0 = 2 ^ 70 + 1 := by native_decide
theorem ge : ofGe 0 = 2 ^ 70 + 1 := by native_decide

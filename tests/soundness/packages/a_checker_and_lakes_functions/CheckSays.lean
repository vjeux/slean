import Says

theorem is_right : right = true := by native_decide
theorem is_wrong : wrong = true := by native_decide
#print axioms is_right
#print axioms is_wrong

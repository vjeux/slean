import Order

theorem without_the_builtin_one : total = 2 := by native_decide
theorem given_first : after = 11 := by native_decide
#print axioms without_the_builtin_one
#print axioms given_first

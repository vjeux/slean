import Width
theorem wrong : Width.low 70000 = 70000 := by native_decide
#print axioms wrong
#eval Width.low 70000

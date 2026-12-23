import Zero

theorem right : uses 1 = [1002, 1003, 1004, 8] := by native_decide
theorem wrong : uses 1 = [8, 8, 8, 8] := by native_decide
#print axioms right
#print axioms wrong

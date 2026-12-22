import HeldAlone

#eval heldAlone.set 9
theorem changed : atLoadAlone = 9 := by native_decide
#print axioms changed

import Lost
/-! A loop that returns a structure it reads two of the three fields of lost the third. -/
theorem yes : chkLost 6 = true := by decide
theorem no : chkLost 6 = false := by native_decide
theorem boom : False := Bool.noConfusion (yes.symm.trans no)
#print axioms boom

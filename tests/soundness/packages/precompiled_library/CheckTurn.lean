import Turn
/-! spec 015 FR25: a pair in a function's stack frame was passed to the function's next turn. -/
theorem yes : chkTurn 6 = true := by simp [chkTurn, f, g, val]
theorem no : chkTurn 6 = false := by native_decide
theorem boom : False := Bool.noConfusion (yes.symm.trans no)
#print axioms boom

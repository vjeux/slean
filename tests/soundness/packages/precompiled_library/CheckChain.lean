import Chain
/-! spec 015 FR68: a shared value returned through 12 functions was updated in place. -/
theorem yes : chkChain 42 = true := by decide
theorem no : chkChain 42 = false := by native_decide
theorem boom : False := Bool.noConfusion (yes.symm.trans no)
#print axioms boom

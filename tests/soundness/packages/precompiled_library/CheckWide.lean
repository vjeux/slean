import Wide
/-! spec 015 FR68: a list the caller still uses was updated in place. -/
theorem yes : chkWide 1 = true := by decide
theorem no : chkWide 1 = false := by native_decide
theorem boom : False := Bool.noConfusion (yes.symm.trans no)
#print axioms boom

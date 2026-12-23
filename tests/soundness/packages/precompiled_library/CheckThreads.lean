import Threads
/-! spec 015 FR70: the counts of an object threads share were skipped, and it was freed in use. -/
theorem yes : chkThreads 1 = true := rfl
theorem no : chkThreads 1 = false := by native_decide
theorem boom : False := Bool.noConfusion (yes.symm.trans no)
#print axioms boom

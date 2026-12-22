import Nest
/-! spec 015 FR69: an array in nine pairs was read with the wrong layout. The kernel computes no
`Float`, so the wrong answer is a false theorem here and no proof of `False`. -/
theorem no : chkNest 0 = false := by native_decide
#print axioms no

import Kept
@[marked] theorem mine : True := trivial
#eval counted.modify (· + 1)
example : version = 1 := by native_decide

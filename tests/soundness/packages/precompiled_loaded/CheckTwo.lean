import Loaded.B
/-! What the file does first changes no constant. -/
#eval addName "file"
theorem two : (namesAtA, namesBeforeB, namesAtB) = (["A"], ["A"], ["B", "A"]) := by native_decide
theorem now : namesNow 22 = ["file", "B", "A"] := by native_decide
#print axioms two
#print axioms now

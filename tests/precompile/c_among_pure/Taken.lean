module
public import Takes
public meta import Takes
public import Q
public meta import Q

/-! Another library's definitions have names of `Cee`'s in C: each caller has the function that it means. -/
public theorem values : (ofC 5, viaCee 5, inc 5) = ([6, 6, 10, 6], 6, 6) := by native_decide
public theorem others : (takesC 5, takesLean 5, takesInit 5) = (1005, 5005, 9005) := by native_decide
public theorem started : atCee = ["Cee", "Base"] := by native_decide

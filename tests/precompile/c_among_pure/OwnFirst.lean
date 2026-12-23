module
public import Own
public meta import Own
public import Q
public meta import Q

/-! C libraries are loaded before those of Lean code, whatever is imported first; a library calls what it has itself. -/
public theorem values : (viaDec 5, dec 5, viaOwn 5, decLean 5) = (4, 4, 3005, 3005) := by native_decide

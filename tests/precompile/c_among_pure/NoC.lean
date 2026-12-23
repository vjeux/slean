module
public import P
public meta import P
public import Plain
public meta import Plain

/-! No library with C code: all of them are in memory. -/
/-- info: (10, 20) -/
#guard_msgs in #eval return (← tickP, ← tickP)
public theorem values : (viaP 0, plain 4, atP) = (1, 8, ["P", "Base"]) := by native_decide

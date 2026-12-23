module
public import P
public meta import P
public import Cee
public meta import Cee

/-! `Base` comes through both, and the file calls all three. -/
/-- info: (10, 11, 111) -/
#guard_msgs in #eval return (← tickP, ← tickCee, ← tick 100)
public theorem ofBoth : (viaP 0, viaCee 1, inc 1) = (1, 2, 2) := by native_decide
public theorem state : (atBase, atP, atCee) = (["Base"], ["P", "Base"], ["Cee", "P", "Base"]) := by native_decide
public theorem closures : ((funs ()).map (· 1), closure 2 3, twice (closure 2) 3) = ([3, 2], 7, 15) := by native_decide

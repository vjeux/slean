module
public import Ahead
public meta import Ahead

/-! `Cee`'s C code calls the definition that a library above exports. -/
public theorem values : (callsDown 1, callsAhead 1) = (10, 8) := by native_decide

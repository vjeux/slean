import Refs
/-! 1, then 2, then 20. -/
initialize turns.modify (· + 1)
builtin_initialize turns.modify (· * 10)
initialize turned : Nat ← turns.get

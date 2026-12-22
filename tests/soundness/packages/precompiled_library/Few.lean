/-- Three parameters, called from a function with one variable. -/
@[noinline] def area (a b c : Nat) : Nat := (a + b) * c
@[noinline] def cube (x : Nat) : Nat := area x x x

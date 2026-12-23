/-! A shared library, for its link arguments. -/
@[noinline, export lean_nat_gcd] def takesGcd (a b : Nat) : Nat := a + b
@[noinline] def usesGcd (a b : Nat) : Nat := Nat.gcd a b

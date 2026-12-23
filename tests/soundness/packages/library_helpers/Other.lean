module
/-! A module's own functions, whose bodies and helpers no other `module` sees. -/
@[noinline] def Other.helper (n : Nat) : String := s!"helped {n}"
@[noinline] public def Other.f (n : Nat) : String := Other.helper n
/-- Its strings are constants of the compiler's: `Other.g._closed_0`, `Other.g._closed_1`. -/
@[noinline] public def Other.g (n : Nat) : String := if n = 0 then "zero" else "some"

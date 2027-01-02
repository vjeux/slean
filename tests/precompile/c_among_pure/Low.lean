/-! A shared library, for its link arguments, as `CallsLow` and `TakesLow` are. `low` reads a term that the compiler lifted out of it, and only its own module's code can: so whoever calls it does that by its name in C.
(The code of a smaller one goes into its caller's, spec 015 FR23, and nobody calls it then.) -/
@[noinline] def low (n : Nat) : Nat := n + ["l", "o", "w"].length

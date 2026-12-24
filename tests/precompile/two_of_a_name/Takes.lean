/-! Functions under the names that Lean's compiler gave in `Makes`, which this module doesn't know. -/
def Makes.r._redArg (n : Nat) : Nat := n + 100
def Makes.b._boxed (n : UInt8) : UInt8 := n + 100
def Makes.fs._lam_0 (x : Nat) : Nat := x + 100
def Makes.word._closed_0 : String := "not zero"
/-- What this module names is its own. -/
def Takes.all (n : Nat) : Nat × UInt8 × Nat × String :=
  (Makes.r._redArg n, Makes.b._boxed n.toUInt8, Makes.fs._lam_0 n, Makes.word._closed_0)
def Takes.often : Nat → Nat → Nat
  | 0, s => s
  | k + 1, s => Takes.often k (Makes.r._redArg s % 1000)
/-! Names that the compiler gives, for functions that no module here has. -/
def Takes.later._redArg (n : Nat) : Nat := n + 100
@[noinline] def Takes.later._boxed (xs : List Nat) : List Nat := 78 :: xs

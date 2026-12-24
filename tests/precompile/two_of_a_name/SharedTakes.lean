/-! Functions under the names that Lean's compiler gave in `SharedMakes`, which this module doesn't know. -/
def SharedMakes.r._redArg (n : Nat) : Nat := n + 100
def SharedMakes.b._boxed (n : UInt8) : UInt8 := n + 100
def SharedMakes.fs._lam_0 (x : Nat) : Nat := x + 100
def SharedMakes.word._closed_0 : String := "not zero"
/-- What this module names is its own. -/
def SharedTakes.all (n : Nat) : Nat × UInt8 × Nat × String :=
  (SharedMakes.r._redArg n, SharedMakes.b._boxed n.toUInt8, SharedMakes.fs._lam_0 n, SharedMakes.word._closed_0)
def SharedTakes.often : Nat → Nat → Nat
  | 0, s => s
  | k + 1, s => SharedTakes.often k (SharedMakes.r._redArg s % 1000)
/-! Names that the compiler gives, for functions that no module here has. -/
def SharedTakes.later._redArg (n : Nat) : Nat := n + 100
@[noinline] def SharedTakes.later._boxed (xs : List Nat) : List Nat := 78 :: xs

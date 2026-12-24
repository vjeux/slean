module
/-! `By.P` and `By.R` each have an `h` and a `k`, of other types and other parameters. -/
@[noinline] public def By.h (n m : Nat) : UInt8 := (n + m).toUInt8
@[noinline] public def By.k (n m : Nat) : String := toString (n + m)
@[noinline] public def By.ofH (n : Nat) : Nat := (By.h n 2).toNat
@[noinline] public def By.ofK (n : Nat) : Nat := (By.k n 2).length

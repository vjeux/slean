module
import By.Q
@[noinline] public def By.h (x : UInt8) : UInt8 := x + 5
@[noinline] public def By.k (x : UInt8) : UInt8 := x + 5
@[noinline] public def By.sumH (n : Nat) : Nat :=
  (List.range n).foldl (fun s i => (s + (By.h i.toUInt8).toNat + By.runsH i) % 1009) 0
@[noinline] public def By.sumK (n : Nat) : Nat :=
  (List.range n).foldl (fun s i => (s + (By.k i.toUInt8).toNat + By.runsK i) % 1009) 0

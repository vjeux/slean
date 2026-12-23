module
public import L.Hides
import L.Low
@[noinline] public def L.apart (n : Nat) : Nat × Nat := (L.low n, L.hides n)

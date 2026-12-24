module
public import In.Hides
import In.Low
/-! Two modules that each hide a function of one name from the other: each means its own. -/
@[noinline] public def In.apart (n : Nat) : Nat × Nat := (In.low n, In.hides n)

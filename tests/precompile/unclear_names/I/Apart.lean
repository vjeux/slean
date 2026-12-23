module
public import I.Hides
import I.Low
/-! Two modules that each hide a function of one name from the other: each means its own. -/
@[noinline] public def I.apart (n : Nat) : Nat × Nat := (I.low n, I.hides n)

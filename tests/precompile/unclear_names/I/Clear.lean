module
public import I.Small
import I.Low
@[expose, noinline] public def I.Clear.byTheorem (n : Nat) : Nat := I.small n
@[expose, noinline] public def I.Clear.byAttribute (n : Nat) : Nat := I.smallToo n

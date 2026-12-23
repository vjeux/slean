module
public import I.Small
import I.Other
@[expose, noinline] public def I.First.byTheorem (n : Nat) : Nat := I.small n
@[expose, noinline] public def I.First.byAttribute (n : Nat) : Nat := I.smallToo n

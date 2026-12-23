module
import I.Other
public import I.Small
@[expose, noinline] public def I.Last.byTheorem (n : Nat) : Nat := I.small n
@[expose, noinline] public def I.Last.byAttribute (n : Nat) : Nat := I.smallToo n

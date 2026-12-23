module
public import I.Small
@[noinline] public def I.low (n : Nat) : Nat := n + 1
@[expose, noinline] public def I.Own.byTheorem (n : Nat) : Nat := I.small n
@[expose, noinline] public def I.Own.byAttribute (n : Nat) : Nat := I.smallToo n

module
public import In.Small
@[noinline] public def In.low (n : Nat) : Nat := n + 1
@[expose, noinline] public def In.Own.byTheorem (n : Nat) : Nat := In.small n
@[expose, noinline] public def In.Own.byAttribute (n : Nat) : Nat := In.smallToo n

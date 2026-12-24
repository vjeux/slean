module
import In.Other
public import In.Small
@[expose, noinline] public def In.Last.byTheorem (n : Nat) : Nat := In.small n
@[expose, noinline] public def In.Last.byAttribute (n : Nat) : Nat := In.smallToo n

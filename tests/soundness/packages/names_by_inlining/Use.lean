module
public import Small
import Other
@[expose, noinline] public def use (n : Nat) : Nat := small n
@[expose, noinline] public def useToo (n : Nat) : Nat := smallToo n

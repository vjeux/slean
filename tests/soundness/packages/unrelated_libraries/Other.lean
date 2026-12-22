module
@[noinline] public def g (n : Nat) : Nat := n + 100
@[noinline] public def viaOther (n : Nat) : Nat := g n

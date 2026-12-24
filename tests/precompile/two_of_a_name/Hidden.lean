module
/-! A function, and another one under the name that Lean's compiler gives to one that it makes for it. -/
@[noinline] public def Hidden.r (n _unused : Nat) : Nat := n + 1
@[noinline] public def Hidden.r._redArg (n : Nat) : Nat := n + 100

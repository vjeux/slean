module
public import H.Openly
@[noinline] public def H.helper (n : Nat) (_unused : Nat) : Nat := n * 5 + 100
/-- That of `H.Low` is meant, under the name of the module's own. -/
@[expose, noinline] public def H.callsOpenly (n : Nat) : Nat := H.openly n 0
@[expose, noinline] public def H.callsOwn (n : Nat) : Nat := H.helper n 0

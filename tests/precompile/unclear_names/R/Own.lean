import P
/-! The module's own, beside the helper of the function that it imports. -/
def O.f._redArg (n : Nat) : Nat := n + 100
@[noinline] def Own.callsF (n : Nat) : Nat := O.f n 1
@[noinline] def Own.callsIt (n : Nat) : Nat := O.f._redArg n

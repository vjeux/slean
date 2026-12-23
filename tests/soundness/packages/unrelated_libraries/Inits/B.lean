import Inits.A
/-! What initializes these is another module's, and in `Uses` another library's. -/
@[init makeIt] opaque it : Nat
@[init nothing] opaque unit : Unit
def next (n : Nat) : Nat := it + n

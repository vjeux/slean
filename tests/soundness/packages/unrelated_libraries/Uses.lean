import Inits.B
@[init makeIt] opaque itToo : Nat
def nextToo (n : Nat) : Nat := itToo * 2 + next n

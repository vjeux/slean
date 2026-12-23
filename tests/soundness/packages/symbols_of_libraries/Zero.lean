import Zero.A
import Zero.B

@[noinline] def uses (n : Nat) : List Nat := [(vic% 1) n, (vic% 2) n, (vic% 3) n, Victim n]

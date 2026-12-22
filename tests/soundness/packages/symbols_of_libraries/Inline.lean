@[export lean_nat_lxor] def mine (a b : Nat) : Nat := a + b + 100
@[extern "lean_nat_lxor"] def xorOf (a b : Nat) : Nat := a ^^^ b
@[noinline] def usesXor (n : Nat) : List Nat := [mine n 3, xorOf n 3]

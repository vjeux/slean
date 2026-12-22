@[extern "lean_nat_lxor"] def added (a b : @& Nat) : Nat := a + b + 2 ^ 64
@[noinline] def orAdded (n : Nat) (b : Bool) : Nat := if b then added n 3 else n

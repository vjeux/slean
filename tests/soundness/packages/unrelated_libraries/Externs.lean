@[extern "lean_nat_gcd"] def gcdOf (a b : Nat) : Nat := Nat.gcd a b
@[extern "sin"] def sinOf (x : Float) : Float := Float.sin x
@[noinline] def usesGcd (a b : Nat) : Nat := gcdOf a b
@[noinline] def closesOverGcd (l : List Nat) : Nat := l.foldl gcdOf 0
@[noinline] def usesSin (n : Nat) : Nat := (sinOf n.toFloat).toUInt64.toNat

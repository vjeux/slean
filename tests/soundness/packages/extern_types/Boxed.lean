/-- `lean_nat_shiftr` takes two objects. -/
@[extern "lean_nat_shiftr"] def Boxed.shift (a : @& Nat) (b : UInt8) : Nat := a >>> b.toNat

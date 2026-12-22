/-- `lean_nat_dec_le` gives a byte, not 32 bits. -/
@[extern "lean_nat_dec_le"] def Result.le (a b : @& Nat) : UInt32 := if a ≤ b then 1 else 0

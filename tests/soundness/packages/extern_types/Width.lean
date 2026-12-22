/-- The definition says 4464 for 70000; the runtime's function, given 32 bits, would say 70000. -/
@[extern "lean_uint16_to_nat"] def Width.low (n : UInt32) : Nat := n.toUInt16.toNat

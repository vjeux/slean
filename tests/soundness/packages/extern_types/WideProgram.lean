@[extern "lean_uint16_to_nat"] def low (n : UInt32) : Nat := n.toUInt16.toNat
def main : IO Unit := IO.println (low 70000)

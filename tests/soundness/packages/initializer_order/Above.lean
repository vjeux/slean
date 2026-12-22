import Scalars
/-! The shared library's values, read by the code of one loaded in memory. -/
@[noinline] def valuesAbove (n : Nat) : Bool × UInt8 × UInt16 × Char × UInt64 × USize × UInt32 :=
  (flag, byte + n.toUInt8, half, letter, word, size, atStart)
@[noinline] def floatsAbove (n : Nat) : String := s!"{real + n.toFloat} {single}"

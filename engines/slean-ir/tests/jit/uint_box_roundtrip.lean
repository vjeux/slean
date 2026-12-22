-- spec 015 FR49: a small number compiled code boxed from a `UInt8`, `UInt16` or `UInt32` is
-- unboxed as the value it was boxed from: indices and arithmetic at each type's largest values,
-- whose top bit is set.
@[noinline] def idx (a : Array Nat) (i : UInt32) : Nat := a[i.toNat]!
@[noinline] def inc8 (x : UInt8) : Nat := x.toNat + 1
@[noinline] def dbl16 (x : UInt16) : Nat := x.toNat * 2
@[noinline] def sum32 (x : UInt32) : Nat := x.toNat + x.toNat
@[noinline] def div32 (x : UInt32) : Nat := x.toNat / 3

def main : IO Unit := do
  let a := #[10, 20, 30]
  IO.println (idx a 2)
  IO.println (idx a 0xFFFFFFFF)
  IO.println (inc8 255)
  IO.println (dbl16 65535)
  IO.println (sum32 0xFFFFFFFF)
  IO.println (sum32 0x80000000)
  IO.println (div32 0xFFFFFFFF)

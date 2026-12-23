/-!
`lean.h`'s byte-array accessors, which compiled code inlines: `ByteArray.get!` (`lean_byte_array_get`)
in bounds, out of bounds and at an index past the small numbers (each 0 when out of bounds, as
`lean.h`'s), the proved `b[i]` (`lean_byte_array_fget`), `uget` (`lean_byte_array_uget`) and `size`
(`lean_byte_array_size`), each from a function of its own.
-/

@[noinline] def getBang (b : ByteArray) (i : Nat) : UInt8 := b.get! i

@[noinline] def fgetAt (b : ByteArray) (i : Nat) : Nat :=
  if h : i < b.size then (b[i]'h).toNat else 1000

@[noinline] def ugetAt (b : ByteArray) (i : USize) : Nat :=
  if h : i.toNat < b.size then (b.uget i h).toNat else 1000

@[noinline] def sizeOf' (b : ByteArray) : Nat := b.size

/-- The bytes summed with `get!`, a loop in compiled code. -/
@[noinline] def sumBang (b : ByteArray) : Nat := Id.run do
  let mut s := 0
  for i in [:b.size + 2] do
    s := s + (b.get! i).toNat
  return s

def main : IO Unit := do
  let b : ByteArray := ⟨#[1, 2, 200, 255]⟩
  IO.println [getBang b 0, getBang b 3, getBang b 4, getBang b (2 ^ 70)]
  IO.println [fgetAt b 2, fgetAt b 4]
  IO.println [ugetAt b 1, ugetAt b 3, ugetAt b 9]
  IO.println [sizeOf' b, sizeOf' ByteArray.empty]
  IO.println (sumBang b)

#eval main

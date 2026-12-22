-- spec 015 FR48: `a[i]!`'s default is a constant computed once, which compiled code reads in the
-- out-of-bounds path alone: in bounds the elements, out of bounds the default (a structure of two
-- fields, an object, 42).
structure P where
  x : Nat
  y : Nat

instance : Inhabited P := ⟨⟨42, 7⟩⟩

@[noinline] def sumAt (a : Array P) (n : Nat) : Nat := Id.run do
  let mut s := 0
  for i in [0:n] do
    s := s + (a[i]!).x
  return s

def main : IO Unit := do
  let a : Array P := #[⟨1, 0⟩, ⟨2, 0⟩, ⟨3, 0⟩]
  IO.println (sumAt a 3)
  IO.println (sumAt a 5)
  IO.println (sumAt #[] 1)

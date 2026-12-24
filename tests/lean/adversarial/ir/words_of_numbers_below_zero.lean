/-!
spec 010 FR87: the word that `UInt8.ofNat`, `UInt16.ofNat`, `UInt32.ofNat`, `UInt64.ofNat` and `USize.ofNat` make of a natural
number that is no scalar: the number modulo the type's size, and for `USize` the number's lowest word without its sign. The two
differ below zero, where `unsafe` code gets by casting an integer. `Nat.repr` asks the last one, so a program printed -4 as
18446744073709551612, and stock Lean prints 4.
-/

@[noinline] unsafe def asNat (n : Int) : Nat := unsafeCast n

@[noinline] def words (n : Nat) : UInt8 × UInt16 × UInt32 × UInt64 × USize :=
  (UInt8.ofNat n, UInt16.ofNat n, UInt32.ofNat n, UInt64.ofNat n, USize.ofNat n)

def numbers : List Int :=
  [5000000000, 2 ^ 63, 2 ^ 64 + 5, 2 ^ 70 + 300, 2 ^ 200 + 7, -2147483649, -5000000000, -2 ^ 63, -2 ^ 64 + 1, -2 ^ 64 - 9, -2 ^ 70 - 300]

unsafe def main : IO Unit := do
  for n in numbers do IO.println s!"{n}: {words (asNat n)} {asNat n}"
  IO.println s!"{asNat 5000000000 - 5000000004}"
  -- (hot, so that it's compiled where a file runs it)
  let turn (h : UInt64) (i : Nat) := numbers.foldl (fun h n => let (a, b, c, d, e) := words (asNat (n + i)); h * 31 + a.toUInt64 + b.toUInt64 + c.toUInt64 + d + e.toUInt64) h
  IO.println s!"{(List.range 20000).foldl turn 7}"

#eval main

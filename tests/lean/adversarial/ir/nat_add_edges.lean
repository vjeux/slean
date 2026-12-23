/-!
`Nat` addition in compiled code at the edge of the small numbers (`LEAN_MAX_SMALL_NAT`, 2^63 - 1 on
64-bit platforms): sums that stay small, sums just past it, and sums with big numbers.
-/

@[noinline] def add (a b : Nat) : Nat := a + b

def main : IO Unit := do
  let m := 2 ^ 63 - 1
  IO.println [add (m - 1) 1, add m 0, add 0 m, add m 1, add 1 m, add m m]
  IO.println [add (2 ^ 62) (2 ^ 62), add (2 ^ 62) (2 ^ 62 - 1), add 0 0, add 5 7]
  IO.println [add (2 ^ 64) 1, add 1 (2 ^ 64), add (2 ^ 70) (2 ^ 70), add (m + 1) m]
  IO.println [add (m - 1) 1 == m, add m 1 == m + 1, add m 1 - 1 == m]

#eval main

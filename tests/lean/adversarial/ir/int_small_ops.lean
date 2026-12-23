-- spec 015 FR27: small `Int` sums, differences and comparisons, which compiled code runs inline:
-- negative results, whose box is the number's 32 bits zero extended, the only box Lean's code
-- (`lean_int_eq`) compares as a word (`ptrAddrUnsafe` shows it), and results past the small
-- integers, which become big integers.
@[noinline] def add (a b : Int) : Int := a + b
@[noinline] def sub (a b : Int) : Int := a - b
@[noinline] def cmp (a b : Int) : List Bool := [a == b, a < b, a ≤ b]

unsafe def wordImpl (a : Int) : USize := ptrAddrUnsafe a
/-- The word a small integer's box is. -/
@[implemented_by wordImpl] opaque word (a : Int) : USize

def main : IO Unit := do
  let small : List Int := [-5, -1, 0, 1, 7]
  for a in small do
    for b in small do
      let s := add a b
      let d := sub a b
      IO.println s!"{a} {b}: {s} {d} {small.contains s} {small.contains d} {cmp a b} {cmp s d}"
  IO.println [word (add (-2) 1), word (sub 3 5), word (add (-2147483647) (-1)), word (add 2 3)]
  let edges : List Int := [2147483647, -2147483648, 2147483646, -2147483647, 4294967296]
  for a in edges do
    for b in [(1 : Int), -1, 2] do
      IO.println s!"{a} {b}: {add a b} {sub a b} {cmp (add a b) (sub a b)} {edges.contains (add a b)}"

#eval main

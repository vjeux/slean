-- spec 015 FR27: small `Int` products and negations, which compiled code runs inline: negative
-- results, whose box is the number's 32 bits zero extended, the only box Lean's code
-- (`lean_int_eq`) compares as a word (`ptrAddrUnsafe` shows it), and results past the small
-- integers, which become big integers, and big operands.
@[noinline] def mul (a b : Int) : Int := a * b
@[noinline] def neg (a : Int) : Int := -a

unsafe def wordImpl (a : Int) : USize := ptrAddrUnsafe a
/-- The word a small integer's box is. -/
@[implemented_by wordImpl] opaque word (a : Int) : USize

def main : IO Unit := do
  let small : List Int := [-5, -1, 0, 1, 7]
  for a in small do
    for b in small do
      let p := mul a b
      IO.println s!"{a} {b}: {p} {neg p} {small.contains p} {small.contains (neg p)} {p == mul b a}"
  IO.println [word (mul (-2) 3), word (neg 5), word (neg (-5)), word (mul 46340 46340)]
  let edges : List Int := [2147483647, -2147483648, 46341, -46341, 65536, 4294967296, -4294967296]
  for a in edges do
    for b in [(1 : Int), -1, 2, 65536] do
      IO.println s!"{a} {b}: {mul a b} {neg a} {neg (mul a b)} {edges.contains (mul a b)} {mul a b == mul b a}"

#eval main

-- spec 015 FR50: `Float` and `Float32` arithmetic and comparisons, which compiled code runs inline
-- as `lean.h` defines them: IEEE arithmetic, and comparisons false when either operand is a NaN.
@[noinline] def arith (a b : Float) : List Float := [a + b, a - b, a * b, a / b, -a]
@[noinline] def cmp (a b : Float) : List Bool := [a == b, a ≤ b, a < b]
@[noinline] def arith32 (a b : Float32) : List Float32 := [a + b, a - b, a * b, a / b, -a]
@[noinline] def cmp32 (a b : Float32) : List Bool := [a == b, a ≤ b, a < b]

@[noinline] def sumSq (n : Nat) : Float := Id.run do
  let mut s : Float := 0
  for i in [0:n] do
    let x := i.toFloat / 7
    s := s + x * x - x
  return s

def main : IO Unit := do
  let nan : Float := 0 / 0
  let inf : Float := 1 / 0
  for (a, b) in [(1.5, 2.25), (-0.0, 0.0), (inf, 1), (inf, inf), (nan, 1), (1, nan), (3, -0.0)] do
    IO.println s!"{a} {b}: {arith a b} {cmp a b}"
  let nan32 : Float32 := 0 / 0
  for (a, b) in [((1.5 : Float32), (2.25 : Float32)), (-0.0, 0.0), (nan32, 1), (1, nan32)] do
    IO.println s!"{a} {b}: {arith32 a b} {cmp32 a b}"
  IO.println (sumSq 1000)

#eval main

/-! `Float.ofScientific` and `Float32.ofScientific` on numbers of any size (#43): `m * 10 ^ -e` where the mantissa has as
many digits as the power of ten, on both sides of 65,536 and of 655,360, where decimal parsers cut an exponent; Lean's
own two bounds on it, `2 ^ 11` (`2 ^ 8`) and the mantissa's length more; ties and what is a little beside them, up to
infinity and among the smallest numbers; the way for small numbers, and one step outside it. -/

def bits (m : Nat) (s : Bool) (e : Nat) : UInt64 × UInt32 :=
  ((Float.ofScientific m s e).toBits, (Float32.ofScientific m s e).toBits)

def row (what : String) (xs : List (UInt64 × UInt32)) : IO Unit := IO.println s!"{what}: {xs}"

/-- `10 ^ e / 10 ^ e` is 1, whatever `e` is. -/
def asLongAsThePower : IO Unit := do
  for e in [22, 23, 308, 324, 400, 65535, 65536, 65537, 100000, 655359, 655360, 655361] do
    let p := 10 ^ e
    row s!"10 ^ {e}, -{e}" [bits p true e, bits (3 * p) true e, bits (p + 1) true e, bits (p - 1) true e, bits p true (e + 1),
      bits p true (e - 1), bits (p / 3) true e]

def bounds : IO Unit := do
  for m in [1, 5, 2 ^ 53, 10 ^ 400, 2 ^ 70000, 10 ^ 100000 - 1] do
    let l := m.log2
    let down := [2 ^ 8 + l, 2 ^ 8 + l + 1, 2 ^ 11 + l, 2 ^ 11 + l + 1, 2 ^ 63, 2 ^ 64, 2 ^ 64 + 1, 10 ^ 30]
    let up := [2 ^ 8 - 1, 2 ^ 8, 2 ^ 8 + 1, 2 ^ 11 - 1, 2 ^ 11, 2 ^ 11 + 1, 2 ^ 63, 2 ^ 64, 2 ^ 64 + 1, 10 ^ 30]
    row s!"{l + 1} bits, down" (down.map (bits m true ·))
    -- (Lean's model shifts a product to 53 bits one bit at a time)
    if l < 10000 then row s!"{l + 1} bits, up" (up.map (bits m false ·))
  row "0" [bits 0 true 0, bits 0 false 0, bits 0 true (10 ^ 30), bits 0 false (10 ^ 30)]

def smallNumbers : IO Unit := do
  for m in [2 ^ 23 - 1, 2 ^ 23, 2 ^ 23 + 1, 2 ^ 24 + 1, 2 ^ 53 - 1, 2 ^ 53, 2 ^ 53 + 1, 2 ^ 54 - 1, 2 ^ 64 - 1, 2 ^ 64, 2 ^ 64 + 2 ^ 11 + 1] do
    row s!"{m}" <| [0, 1, 9, 10, 11, 21, 22, 23, 24].flatMap fun e => [bits m true e, bits m false e]

/-- `(k + 1/2) * 2 ^ (j + 1)`, half a unit above `k` units: to the even one of its neighbors. The last of each format is
half a unit above the largest number, so infinity. -/
def ties : IO Unit := do
  for (k, j) in [(2 ^ 52, 0), (2 ^ 52 + 1, 0), (2 ^ 52, 970), (2 ^ 53 - 2, 970), (2 ^ 53 - 1, 970), (2 ^ 23, 0), (2 ^ 23 + 1, 0),
      (2 ^ 24 - 2, 103), (2 ^ 24 - 1, 103)] do
    let m := (2 * k + 1) * 2 ^ j
    row s!"{k} and a half, 2 ^ {j + 1}"
      [bits m false 0, bits (m * 10 ^ 5 - 1) true 5, bits (m * 10 ^ 5 + 1) true 5, bits (m * 10 ^ 700) true 700]
  -- among the numbers without a leading 1, and from the largest of them to the smallest that has one
  for (k, j) in [(0, 1075), (1, 1075), (2, 1075), (2 ^ 51, 1075), (2 ^ 52 - 2, 1075), (2 ^ 52 - 1, 1075), (2 ^ 52, 1075), (0, 150),
      (1, 150), (2, 150), (2 ^ 22, 150), (2 ^ 23 - 2, 150), (2 ^ 23 - 1, 150), (2 ^ 23, 150)] do
    let m := (2 * k + 1) * 5 ^ j
    row s!"{k} and a half, 2 ^ -{j - 1}"
      [bits m true j, bits (10 * m - 1) true (j + 1), bits (10 * m + 1) true (j + 1), bits (m * 10 ^ 70000) true (j + 70000)]

def random (n : Nat) : IO Unit := do
  let mut x : Nat := 0x9E3779B97F4A7C15
  let mut all : UInt64 := 7
  for i in [0:n] do
    x := (x * 6364136223846793005 + 1442695040888963407) % 2 ^ 128
    let m := x >>> (x % 128)
    let e := (x >>> 64) % 360
    let far := 330 * (x % 7)
    for (a, b) in [bits m (i % 3 != 0) e, bits (m * 10 ^ far) true (far + e)] do
      all := mixHash (mixHash all a) b.toUInt64
    if i % 500 == 499 then IO.println s!"{i + 1} random ones: {all}"

def main : IO Unit := do
  asLongAsThePower
  bounds
  smallNumbers
  ties
  random 2000

#eval main

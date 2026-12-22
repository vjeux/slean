/-! What stock Lean's `Float` and `Float32` functions give, for slean-rt's tests/float_as_stock.rs. -/

def floats : List Float := [0.0, -0.0, 1.0, -1.5, 0.1, 1e-310, 123456789.123456789, 1e300, 1.7976931348623157e308,
  2.2250738585072014e-308, 1.0 / 0.0, -1.0 / 0.0, 0.0 / 0.0]

def hex (n : Nat) : String := "0x" ++ String.ofList (Nat.toDigits 16 n)
/-- A float's bits, with every NaN the same. -/
def bits (x : Float) : String := if x.isNaN then "nan" else hex x.toBits.toNat

def main : IO Unit := do
  let exps : List (String × Int) := [0, 1, -1, 10, -1074, 1023, 2000, -2000].map (fun e => (toString e, e)) ++
    [("2^64", 2 ^ 64), ("-2^64", -(2 ^ 64))]
  for x in floats do
    let y := x.toFloat32
    let (m, e) := x.frExp
    let (m', e') := y.frExp
    IO.println s!"{bits x}: toString {repr (toString x)} Float32.toString {repr (toString y)} frexp {bits m} {e} Float32.frexp {bits m'.toFloat} {e'}"
    for (en, e) in exps do
      IO.println s!"{bits x}: scaleB {en} {bits (x.scaleB e)} Float32.scaleB {en} {bits (y.scaleB e).toFloat}"

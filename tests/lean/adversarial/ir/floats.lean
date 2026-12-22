/-!
Adversarial IR test (spec 006 FR16, spec 015 FR50): `Float` and `Float32`. Every pair of the special
values (±0, ±∞, NaN, the smallest and largest numbers, subnormals, the integers a float stops
holding exactly, halves) goes through every operation and comparison, by functions the compiler
cannot fold; results print and, as bits, tell -0 from 0 and one NaN from another only where Lean
does. Conversions to integers saturate, conversions from big numbers round to even, and printing
gives Lean's digits. The transcendental functions are left out: their last digit is the platform
library's.
-/

def vals : Array Float := #[0, -0.0, 1, -1, 0.5, -0.5, 1.5, 2.5, -2.5, 0.1, 1/3, 1/0, -1/0, 0/0,
  5e-324, 2.2250738585072014e-308, 1.7976931348623157e308, -1.7976931348623157e308, 9007199254740992, 9007199254740993,
  4503599627370496.5, 1e16, 123456789.125, 255, 256, -128, -129, 2147483648, 4294967295.5, 18446744073709551616, -9223372036854775808]
def vals32 : Array Float32 := vals.map (·.toFloat32) ++ #[16777216, 16777217, 3.4028234e38, 1.4e-45]

@[noinline] def bits (x : Float) : UInt64 := if x.isNaN then 1 else x.toBits
@[noinline] def bits32 (x : Float32) : UInt64 := if x.isNaN then 1 else x.toBits.toUInt64
@[noinline] def mix (h x : UInt64) : UInt64 := (h ^^^ x) * (0x100000001b3 : UInt64) + (h >>> (31 : UInt64))
@[noinline] def b2 (b : Bool) : UInt64 := if b then 1 else 2

def ops : List (String × (Float → Float → UInt64)) := [
  ("add", fun x y => bits (x + y)), ("sub", fun x y => bits (x - y)), ("mul", fun x y => bits (x * y)),
  ("div", fun x y => bits (x / y)), ("neg", fun x y => bits (-x) ^^^ bits (-y)), ("abs", fun x y => bits x.abs ^^^ bits y.abs),
  ("lt", fun x y => b2 (x < y)), ("le", fun x y => b2 (x ≤ y)), ("beq", fun x y => b2 (x == y)), ("bne", fun x y => b2 (x != y)),
  ("floor", fun x y => bits x.floor + bits y.ceil), ("round", fun x y => bits x.round + bits (y * 0.5).round),
  ("sqrt", fun x y => bits x.sqrt + bits y.sqrt), ("min", fun x y => bits (min x y)), ("max", fun x y => bits (max x y))]
def ops32 : List (String × (Float32 → Float32 → UInt64)) := [
  ("add", fun x y => bits32 (x + y)), ("sub", fun x y => bits32 (x - y)), ("mul", fun x y => bits32 (x * y)),
  ("div", fun x y => bits32 (x / y)), ("lt", fun x y => b2 (x < y)), ("le", fun x y => b2 (x ≤ y)), ("beq", fun x y => b2 (x == y)),
  ("floor", fun x y => bits32 x.floor + bits32 y.ceil), ("round", fun x y => bits32 x.round + bits32 (y * 0.5).round), ("sqrt", fun x y => bits32 x.sqrt + bits32 y.sqrt)]

def table (f : α → α → UInt64) (vs : Array α) : UInt64 := vs.foldl (fun h x => vs.foldl (fun h y => mix h (f x y)) h) 7
/-- Per row: a wrong cell shows in its row. -/
def rows (f : α → α → UInt64) (vs : Array α) : List UInt64 := vs.toList.map fun x => vs.foldl (fun h y => mix h (f x y)) 7 % 100000

/-! Conversions: saturating to integers, rounding from them. -/

@[noinline] def toInts (x : Float) : String :=
  s!"{x.toUInt8} {x.toUInt16} {x.toUInt32} {x.toUInt64} {x.toUSize} {x.toInt8} {x.toInt16} {x.toInt32} {x.toInt64} {x.toISize}"
@[noinline] def toInts32 (x : Float32) : String :=
  s!"{x.toUInt8} {x.toUInt16} {x.toUInt32} {x.toUInt64} {x.toInt8} {x.toInt32} {x.toInt64} {x.toFloat}"
def nats : List Nat := [0, 1, 2^53 - 1, 2^53, 2^53 + 1, 2^53 + 2, 2^53 + 3, 2^64 - 1, 2^64, 2^64 + 2048, 2^64 + 2049, 2^100 + 1,
  10^30, 2^1023, 2^1024 - 2^970 - 1, 2^1024 - 2^970, 2^1024, 10^400, 16777217, 33554433]
@[noinline] def fromInts (n : Nat) : List UInt64 :=
  [bits (Float.ofNat n), bits (Float.ofInt (-n)), bits32 (Float32.ofNat n), bits n.toUInt64.toFloat, bits32 n.toUInt64.toFloat32,
   bits n.toUInt8.toFloat, bits n.toUInt64.toInt64.toFloat, bits (Float.ofNat n).toFloat32.toFloat]
@[noinline] def sci (m e : Nat) : List UInt64 := [bits (Float.ofScientific m true e), bits (Float.ofScientific m false e), bits32 (Float32.ofScientific m true e)]

/-! In a loop, where a just-in-time compiler keeps them in registers. -/

@[noinline] def loop (n : Nat) : Float × Float32 × Nat := Id.run do
  let mut x : Float := 1
  let mut y : Float32 := 1
  let mut nans := 0
  for i in [0:n] do
    x := x * 1.0000001 + i.toFloat / 3 - x.floor
    y := y * 0.99 + i.toFloat32
    if x > 1e6 then x := -x / 7
    if (x - x) / (x - x) != 0 then nans := nans + 1
    if i % 1000 == 999 then x := x.sqrt
    if x.isNaN then x := 0.5
  return (x, y, nans)

def main : IO Unit := do
  for (name, f) in ops do IO.println s!"{name}: {table f vals}"
  for (name, f) in ops32 do IO.println s!"{name}32: {table f vals32}"
  for (name, f) in ops.take 4 do IO.println s!"{name}: {rows f vals}"
  IO.println s!"{vals}"
  IO.println s!"{vals32}"
  for x in vals do IO.println s!"{x}: {toInts x}"
  for x in vals32 do IO.println s!"{x}: {toInts32 x}"
  for n in nats do IO.println s!"{fromInts n}"
  IO.println s!"{[sci 0 5, sci 1 0, sci 12345 7, sci 5 324, sci 17976931348623157 0, sci 1 400, sci (10^40) 20, sci 9007199254740993 0]}"
  IO.println s!"{[1e21, 1e20, 123456789012345680000, 1e-5, 0.0001, 100, 1.0e100, 3.14159265358979].map toString} {[0.1, 1e10, 1e-10, 16777216].map (toString (α := Float32))}"
  IO.println s!"{loop 10000} {(loop 3).1}"
  IO.println s!"{(0/0 : Float) == (0/0 : Float)} {(0.0 : Float) == -0.0} {repr (0/0 : Float)} {repr (-1/0 : Float)} {(-0.0 : Float)} {repr (-1.5 : Float)} {reprStr [(-1.5 : Float32)]}"
  IO.println s!"{vals.map (·.isNaN)} {vals.map (·.isInf)} {vals.map (·.isFinite)} {vals.toList.map fun x => (x.frExp).2}"
  IO.println s!"{[(1.5 : Float).scaleB 3, (1 : Float).scaleB (-1075), (1 : Float).scaleB 2000, (3 : Float).scaleB (-1074)]}"

#eval main

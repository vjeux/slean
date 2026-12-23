/-!
Adversarial IR test (spec 006 FR16, spec 015 FR2): fixed-width integers. Every operation of `UInt8`,
`UInt16`, `UInt32`, `UInt64`, `USize`, `Int8`, `Int16`, `Int32`, `Int64` and `ISize` at its
boundaries: wraparound, division and remainder by 0, `minValue / -1`, shifts by the width and past
it (masked), negation, complement, comparisons, conversions between every two widths and to `Nat`
and `Int` (sign extended or cut), and literals past the width. The 8-bit types run exhaustively.
Values print where few, and as checksums where many.
-/

@[noinline] def mix (h x : UInt64) : UInt64 := (h ^^^ x) * (0x100000001b3 : UInt64) + (h >>> (29 : UInt64))

/-! `UInt8` and `Int8`, all 65,536 pairs. -/

def u8s : Array UInt8 := (Array.range 256).map (·.toUInt8)
def i8s : Array Int8 := (Array.range 256).map (fun n => (n.toUInt8).toInt8)

def tableU8 (f : UInt8 → UInt8 → UInt8) : UInt64 := Id.run do
  let mut h : UInt64 := 1
  for a in u8s do
    for b in u8s do
      h := mix h (f a b).toUInt64
  return h
def tableI8 (f : Int8 → Int8 → Int8) : UInt64 := Id.run do
  let mut h : UInt64 := 1
  for a in i8s do
    for b in i8s do
      h := mix h (f a b).toUInt8.toUInt64
  return h

def test1 : IO Unit := IO.println (repr (
  [tableU8 (· + ·), tableU8 (· - ·), tableU8 (· * ·), tableU8 (· / ·), tableU8 (· % ·),
  tableU8 (· &&& ·), tableU8 (· ||| ·), tableU8 (· ^^^ ·), tableU8 (· <<< ·), tableU8 (· >>> ·),
  tableU8 (fun a b => if a < b then 1 else 0), tableU8 (fun a b => if a ≤ b then 1 else 0),
  tableU8 (fun a b => if a == b then 1 else 0), tableU8 (fun a b => max a b - min a b),
  tableU8 (fun a b => -a + ~~~b), tableU8 (fun a b => a.log2 + b)]))
def test2 : IO Unit := IO.println (repr (
  [tableI8 (· + ·), tableI8 (· - ·), tableI8 (· * ·), tableI8 (· / ·), tableI8 (· % ·),
  tableI8 (· &&& ·), tableI8 (· ||| ·), tableI8 (· ^^^ ·), tableI8 (· <<< ·), tableI8 (· >>> ·),
  tableI8 (fun a b => if a < b then 1 else 0), tableI8 (fun a b => if a ≤ b then 1 else 0),
  tableI8 (fun a b => max a b - min a b), tableI8 (fun a b => -a + ~~~b), tableI8 (fun a b => a.abs + b)]))

/-! The wider types at their boundaries, printed. -/

@[noinline] def id' (x : α) : α := x

def test3 : IO Unit := do
  let u16s : List UInt16 := [0, 1, 255, 256, 32767, 32768, 65534, 65535]
  for a in u16s do
    IO.println s!"{a}: {u16s.map fun b => (a + b, a - b, a * b, a / b, a % b, a <<< b, a >>> b)}"
def test4 : IO Unit := do
  let i16s : List Int16 := [0, 1, -1, 127, -128, 32767, -32768, -32767]
  for a in i16s do
    IO.println s!"{a}: {i16s.map fun b => (a + b, a - b, a * b, a / b, a % b, a <<< b, a >>> b)}"
def test5 : IO Unit := do
  let u32s : List UInt32 := [0, 1, 31, 32, 33, 0x7fffffff, 0x80000000, 0xffffffff]
  for a in u32s do
    IO.println s!"{a}: {u32s.map fun b => (a + b, a - b, a * b, a / b, a % b, a <<< b, a >>> b)}"
def test6 : IO Unit := do
  let i32s : List Int32 := [0, 1, -1, 31, 32, 2147483647, -2147483648, -2147483647]
  for a in i32s do
    IO.println s!"{a}: {i32s.map fun b => (a + b, a - b, a * b, a / b, a % b, a <<< b, a >>> b)}"
def test7 : IO Unit := do
  let u64s : List UInt64 := [0, 1, 63, 64, 65, 0x7fffffffffffffff, 0x8000000000000000, 0xffffffffffffffff]
  for a in u64s do
    IO.println s!"{a}: {u64s.map fun b => (a + b, a - b, a * b, a / b, a % b, a <<< b, a >>> b)}"
def test8 : IO Unit := do
  let i64s : List Int64 := [0, 1, -1, 63, 64, Int64.maxValue, Int64.minValue, Int64.minValue + 1]
  for a in i64s do
    IO.println s!"{a}: {i64s.map fun b => (a + b, a - b, a * b, a / b, a % b, a <<< b, a >>> b)}"
def test9 : IO Unit := do
  let us : List USize := [0, 1, 63, 64, USize.ofNat (2^64 - 1), USize.ofNat (2^63)]
  for a in us do
    IO.println s!"{a}: {us.map fun b => (a + b, a - b, a * b, a / b, a % b, a <<< b, a >>> b)}"
def test10 : IO Unit := do
  let is : List ISize := [0, 1, -1, ISize.maxValue, ISize.minValue]
  for a in is do
    IO.println s!"{a}: {is.map fun b => (a + b, a - b, a * b, a / b, a % b, a <<< b, a >>> b)}"

/-! Conversions between every two widths, sign extended or cut. -/

def test11 : IO Unit := IO.println (repr (
  ([0, 1, 127, 128, 255, 256, 65535, 65536, 2^31, 2^32 - 1, 2^32 + 5, 2^63, 2^64 - 1] : List Nat).map fun n =>
  (n.toUInt8, n.toUInt16, n.toUInt32, n.toUInt64, n.toUSize, UInt8.ofNat n, UInt64.ofNat n)))
def test12 : IO Unit := IO.println (repr (
  ([0, 200, -1, -128, 127, 128, -129, 2^31, -2^31, -2^31 - 1, 2^63, -2^63, 2^64 + 3] : List Int).map fun n =>
  (n.toInt8, n.toInt16, n.toInt32, n.toInt64, Int8.ofInt n, Int64.ofInt n)))
def test13 : IO Unit := IO.println (repr (
  ([0, 1, 127, 128, 200, 255] : List UInt8).map fun x =>
  (x.toUInt16, x.toUInt32, x.toUInt64, x.toUSize, x.toInt8, x.toInt8.toInt16, x.toInt8.toInt32,
   x.toInt8.toInt64, x.toInt8.toISize, x.toNat, x.toInt8.toInt)))
def test14 : IO Unit := IO.println (repr (
  ([0, 1, 0x8000, 0xffff, 0x7fff, 0x1ff] : List UInt16).map fun x =>
  (x.toUInt8, x.toInt16, x.toInt16.toInt8, x.toInt16.toInt32, x.toInt16.toInt64, x.toInt16.toInt)))
def test15 : IO Unit := IO.println (repr (
  ([0, 0x80000000, 0xffffffff, 0x7fffffff, 0x123456] : List UInt32).map fun x =>
  (x.toUInt8, x.toUInt16, x.toUInt64, x.toUSize, x.toInt32, x.toInt32.toInt64, x.toInt32.toInt8, x.toInt32.toInt)))
def test16 : IO Unit := IO.println (repr (
  ([0, 0x8000000000000000, 0xffffffffffffffff, 0x100000000, 0x1ff] : List UInt64).map fun x =>
  (x.toUInt8, x.toUInt16, x.toUInt32, x.toUSize, x.toInt64, x.toInt64.toInt32, x.toInt64.toInt8, x.toInt64.toInt, x.toNat)))

/-! Literals past the width wrap; comparisons are signed or not by the type; `log2`, `abs`, `neg`. -/

def test17 : IO Unit := IO.println (repr (
  ((256 : UInt8), (257 : UInt8), (65536 : UInt16), (2^32 : UInt32), (2^64 : UInt64), (200 : Int8), (-200 : Int8), (2^63 : Int64))))
def test18 : IO Unit := IO.println (repr (
  [decide ((255 : UInt8) < 1), (255 : UInt8).toInt8 < 1, (0xffffffff : UInt32) < 1, (0xffffffff : UInt32).toInt32 < 1,
  (0xffffffffffffffff : UInt64) < 1, (0xffffffffffffffff : UInt64).toInt64 < 1]))
def test19 : IO Unit := IO.println (repr (
  ((-Int8.minValue), Int8.minValue.abs, -Int64.minValue, Int64.minValue.abs, (-(1 : UInt8)), ~~~(0 : UInt32), ~~~(0 : Int64))))
def test20 : IO Unit := IO.println (repr (
  ((0 : UInt64).log2, (1 : UInt64).log2, (0xffffffffffffffff : UInt64).log2, (0x80000000 : UInt32).log2, (300 : UInt16).log2)))
def test21 : IO Unit := IO.println (repr (
  (Int64.minValue / id' (-1), Int64.minValue % id' (-1), Int32.minValue / id' (-1), Int8.minValue / id' (-1), Int8.minValue % id' (-1))))

/-! In a loop, where a just-in-time compiler keeps them in registers. -/

def lcg (n : Nat) : UInt64 × UInt32 × UInt16 × UInt8 × Int64 × Int32 × Int8 := Id.run do
  let mut a : UInt64 := 0xdeadbeefcafebabe
  let mut b : UInt32 := 1
  let mut c : UInt16 := 1
  let mut d : UInt8 := 1
  let mut e : Int64 := -1
  let mut f : Int32 := 7
  let mut g : Int8 := -3
  for i in [0:n] do
    a := a * 6364136223846793005 + 1442695040888963407 + i.toUInt64
    b := (b * (1664525 : UInt32) + 1013904223) ^^^ (a >>> (32 : UInt64)).toUInt32
    c := c * 25173 + 13849 - (b >>> (c % 40).toUInt32).toUInt16
    d := d * 141 + 3 + (c / (d.toUInt16 + 1)).toUInt8
    e := e * 31 - a.toInt64 / (f.toInt64 ||| 1) + (e >>> (d % 70).toUInt64.toInt64)
    f := f * 17 + b.toInt32 % (g.toInt32 ||| 1) - (f <<< (c % 35).toUInt32.toInt32)
    g := g * 5 + d.toInt8 / (g ||| 1) + e.toInt8
  return (a, b, c, d, e, f, g)
def test22 : IO Unit := IO.println (repr (
  lcg 1))
def test23 : IO Unit := IO.println (repr (
  lcg 10))
def test24 : IO Unit := IO.println (repr (
  lcg 100000))

theorem native_wrap : (255 : UInt8) + 1 = 0 ∧ (0 : UInt64) - 1 = 0xffffffffffffffff ∧
    Int8.minValue / -1 = Int8.minValue ∧ (5 : UInt32) / 0 = 0 ∧ (5 : UInt32) % 0 = 5 ∧
    (1 : UInt8) <<< 9 = 2 ∧ (-1 : Int8) >>> 9 = -1 := by native_decide

def main : IO Unit := do
  test1
  test2
  test3
  test4
  test5
  test6
  test7
  test8
  test9
  test10
  test11
  test12
  test13
  test14
  test15
  test16
  test17
  test18
  test19
  test20
  test21
  test22
  test23
  test24

#eval main

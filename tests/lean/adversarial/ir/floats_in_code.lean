/-!
Adversarial IR test (spec 006 FR16, spec 015 FR114): the conversions of floating-point numbers, and arrays of bytes and of floating-point
numbers, where the compiler has them as a few instructions: in loops, with operands that are literals, in arrays that are changed where they
are and in ones that somebody else holds, and at indices that are no small number.
-/

@[noinline] def id' (x : α) : α := x

def edges : List Float :=
  let ends := [7, 8, 15, 16, 31, 32, 63, 64].map fun k : Nat => (2 ^ k : Nat).toFloat
  let around := ends.flatMap fun x => [x - 1, x - 0.5, x, x + 0.5, Float.ofBits (x.toBits - 1), Float.ofBits (x.toBits + 1)]
  let others := [0, 0.3, 0.5, 0.99999999, 1, 2.5, 16777219, 1e30, 1e300, 5e-324, 1e-40, 1 / 0]
  (0 / 0) :: (others ++ around).flatMap fun x => [x, -x]

/-! The smaller and the greater of two, by comparisons. -/

@[noinline] def both (a b : Float) : List UInt64 :=
  [min a b, max a b, min a 0, max a 0, max 0 a, min (-0.0) a, max (-0.0) a, if a < b then a else b, if a ≤ b then b else a].map Float.toBits
@[noinline] def both32 (a b : Float32) : List UInt32 :=
  [min a b, max a b, min a 0, max a 0, max 0 a, min (-0.0) a, max (-0.0) a, if a < b then a else b, if a ≤ b then b else a].map Float32.toBits

def smaller_and_greater : IO Unit := do
  let some' := [0, -0.0, 1, -1.5, 5e-324, -1e-40, 1e300, 1 / 0, -1 / 0, 0 / 0]
  for a in some' do
    for b in some' do
      IO.println s!"{a} {b}: {both a b} {both32 a.toFloat32 b.toFloat32}"

/-! Conversions: to a word without the fraction, the last one of the type where there's no room, 0 for what's no number; and to the nearest number. -/

@[noinline] def to_words (x : Float) : List UInt64 × List Int64 :=
  ([x.toUInt8.toUInt64, x.toUInt16.toUInt64, x.toUInt32.toUInt64, x.toUInt64, x.toUSize.toUInt64],
   [x.toInt8.toInt64, x.toInt16.toInt64, x.toInt32.toInt64, x.toInt64, x.toISize.toInt64])
@[noinline] def to_words32 (x : Float32) : List UInt64 × List Int64 :=
  ([x.toUInt8.toUInt64, x.toUInt16.toUInt64, x.toUInt32.toUInt64, x.toUInt64, x.toUSize.toUInt64],
   [x.toInt8.toInt64, x.toInt16.toInt64, x.toInt32.toInt64, x.toInt64, x.toISize.toInt64])
@[noinline] def of_words (n : UInt64) : List UInt64 × List UInt32 :=
  let i := n.toInt64
  ([n.toFloat, n.toUInt32.toFloat, n.toUInt16.toFloat, n.toUInt8.toFloat, n.toUSize.toFloat, i.toFloat, i.toInt32.toFloat, i.toInt16.toFloat,
    i.toInt8.toFloat, i.toISize.toFloat].map Float.toBits,
   [n.toFloat32, n.toUInt32.toFloat32, n.toUInt16.toFloat32, n.toUInt8.toFloat32, n.toUSize.toFloat32, i.toFloat32, i.toInt32.toFloat32,
    i.toInt16.toFloat32, i.toInt8.toFloat32, i.toISize.toFloat32].map Float32.toBits)
@[noinline] def there_and_back (x : Float) : List UInt64 :=
  [x.toFloat32.toFloat.toBits, x.toInt64.toFloat.toBits, x.toUInt8.toFloat.toBits, (Float.ofBits x.toBits).toBits, x.toFloat32.toBits.toUInt64]

def words : List UInt64 :=
  let halfWay : List UInt64 := [16777217, 16777219, 9007199254740993, 9007199254740995].flatMap fun n => [n - 1, n, n + 1, n * 128, n * 128 + 1]
  [0, 1, 127, 128, 255, 32768, 65535, 0x7fffffff, 0x80000000, 0xffffffff, 0x7fffffffffffffff, 0x8000000000000000, 0xffffffffffffffff,
   0xfffffffffffffc00, 0xffffff8000000000] ++ halfWay ++ halfWay.map (0 - ·)

def conversions : IO Unit := do
  for x in edges do
    IO.println s!"{x}: {to_words x} {to_words32 x.toFloat32} {there_and_back x}"
  for n in words do
    IO.println s!"{n}: {of_words n}"

/-- Bits that are no number: Lean has one `Float` for all. -/
def no_numbers : IO Unit := do
  for bits in [0x7ff0000000000001, 0x7ff8000000000000, 0x7fffffffffffffff, 0xfff0000000000001, 0xfff8000000000000, 0xffffffffffffffff] do
    let x := Float.ofBits (id' bits)
    IO.println s!"{x.toBits} {(-x).toBits} {x.abs.toBits} {(x + 1).toBits} {(max x 1).toBits} {x.toFloat32.toBits} {x.toInt64} {x == x} {(#[x] == #[x])}"
  for bits in [0x7f800001, 0x7fc00000, 0xff800001, 0xffffffff] do
    let x := Float32.ofBits (id' bits)
    IO.println s!"{x.toBits} {(-x).toBits} {x.toFloat.toBits} {(min x 1).toBits} {x.toUInt8}"

/-! Arrays: read, changed in place, changed in a copy where another one still has them, and grown. -/

@[noinline] def scaled (a : FloatArray) (k : Float) : FloatArray := Id.run do
  let mut a := a
  for i in [0:a.size] do
    a := a.set! i (a.get! i * k)
  return a
@[noinline] def total (a : FloatArray) : Float := Id.run do
  let mut s := 0
  for h : i in [0:a.size] do
    s := s + a[i]
  return s
@[noinline] def greatest (a : FloatArray) : Float := a.foldl max (-1 / 0)
@[noinline] def squares (n : Nat) : FloatArray := Id.run do
  let mut a := FloatArray.emptyWithCapacity (n / 2)
  for i in [0:n] do
    a := a.push (i.toFloat * i.toFloat - 7.5)
  return a
/-- Every changed array beside the one that it was made of. -/
@[noinline] def and_the_old_one (a : FloatArray) (i : Nat) (x : Float) : FloatArray × FloatArray × FloatArray × FloatArray :=
  (a, a.set! i x, a.push x, if h : i < a.size then a.set i x h else a)
@[noinline] def changed_twice (a : FloatArray) (i j : USize) (x : Float) : FloatArray :=
  if h : i.toNat < a.size then
    let b := a.uset i x h
    if h : j.toNat < b.size then b.uset j (b.uget j h + 1) h else b
  else a
@[noinline] def painted (w h : Nat) : ByteArray := Id.run do
  let mut img := ByteArray.mk (Array.replicate (w * h) 0)
  for y in [0:h] do
    for x in [0:w] do
      let d := (x.toFloat - 3.5) * (x.toFloat - 3.5) + (y.toFloat - 2.5) * (y.toFloat - 2.5)
      let cover := min 1 (max 0 (3.5 - d.sqrt))
      img := img.set! (y * w + x) (cover * 255).toUInt8
  return img
@[noinline] def bytes_and_the_old_ones (a : ByteArray) (i : Nat) (b : UInt8) : ByteArray × ByteArray × ByteArray × UInt8 :=
  (a, a.set! i b, if h : i < a.size then a.set i b h else a.push b, a.get! i)

instance : ToString ByteArray := ⟨fun a => toString a.data⟩
instance : ToString FloatArray := ⟨fun a => toString (a.data.map Float.toBits)⟩

def arrays : IO Unit := do
  let a := squares 40
  IO.println s!"{a.size} {total a} {greatest a} {total (scaled a 0.5)} {total a} {greatest ⟨#[]⟩} {greatest ⟨#[1, 0 / 0, 3]⟩}"
  let b : FloatArray := ⟨#[1.5, -0.0, 0 / 0]⟩
  for i in [0, 2, 3, 2 ^ 32, 2 ^ 61, 2 ^ 63 - 1, 2 ^ 63, 2 ^ 64, 2 ^ 64 + 1] do
    IO.println s!"{i}: {and_the_old_one b i 2.5} {(b.get! i).toBits} {bytes_and_the_old_ones ⟨#[1, 2, 255]⟩ i 77}"
  IO.println s!"{changed_twice b 0 1 7} {changed_twice b 1 1 7} {changed_twice b 2 5 7} {changed_twice b 3 0 7} {b}"
  IO.println s!"{painted 8 6} {(painted 100 100).size} {(painted 100 100).data.foldl (init := 0) fun s b => s + b.toNat}"

theorem as_compiled : (300.7 : Float).toUInt8 = 255 ∧ (-0.9 : Float).toInt8 = 0 ∧ (-129.0 : Float).toInt8 = -128 ∧ (0 / 0 : Float).toInt32 = 0 ∧
    (1 / 0 : Float).toUInt16 = 65535 ∧ (9007199254740993 : UInt64).toFloat.toBits = 0x4340000000000000 ∧
    (9007199254740995 : UInt64).toFloat.toBits = 0x4340000000000002 := by native_decide

def main : IO Unit := do smaller_and_greater; conversions; no_numbers; arrays

#eval main

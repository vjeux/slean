/-!
Adversarial IR test (spec 006 FR16, spec 015 FR110): the operations on words where the compiler knows something of them: divisors, shifts and
operands that are literals, comparisons that an `if` branches on or whose answer is kept, conversions one after the other, `log2` of every
width, `mixHash`, and a number that the function has from an array. Every operand comes from `id'`, so that nothing is computed beforehand.
-/

@[noinline] def id' (x : α) : α := x

def u64s : List UInt64 := [0, 1, 2, 3, 7, 10, 127, 128, 255, 256, 0x7fff, 0x8000, 0xffff, 0x7fffffff, 0x80000000, 0xffffffff, 0x100000000,
  0x7ffffffffffffffe, 0x7fffffffffffffff, 0x8000000000000000, 0x8000000000000001, 0xfffffffffffffffe, 0xffffffffffffffff, 0x0123456789abcdef]

/-! Division, remainder and shifts by literals: the machine has other instructions for these. -/

macro "by_literals" f:ident T:ident x:ident ns:num* : command => do
  let mut parts : Array (Lean.TSyntax `term) := #[]
  for n in ns do
    for op in #[← `($x / ($n : $T)), ← `($x % ($n : $T)), ← `($x <<< ($n : $T)), ← `($x >>> ($n : $T)), ← `(($n : $T) / $x), ← `(($n : $T) % $x),
        ← `($x / (-($n : $T))), ← `($x % (-($n : $T))), ← `($x * ($n : $T)), ← `($x - ($n : $T))] do
      parts := parts.push op
  `(@[noinline] def $f ($x : $T) : List $T := [$parts,*])

by_literals u8 UInt8 x 0 1 2 3 7 8 9 128 255
by_literals u16 UInt16 x 0 1 2 3 10 16 17 32768 65535
by_literals u32 UInt32 x 0 1 2 3 10 32 33 2147483648 4294967295
by_literals u64 UInt64 x 0 1 2 3 10 64 65 9223372036854775808 18446744073709551615
by_literals us USize x 0 1 2 3 10 64 65 9223372036854775808 18446744073709551615
by_literals i8 Int8 x 0 1 2 3 7 8 9 127 128 255
by_literals i16 Int16 x 0 1 2 3 10 16 17 32767 32768 65535
by_literals i32 Int32 x 0 1 2 3 10 32 33 2147483647 2147483648 4294967295
by_literals i64 Int64 x 0 1 2 3 10 64 65 9223372036854775807 9223372036854775808 18446744073709551615
by_literals is ISize x 0 1 2 3 10 64 65 9223372036854775807 9223372036854775808 18446744073709551615

def literals : IO Unit := do
  for n in u64s do
    IO.println s!"{n}: {u8 n.toUInt8} {u16 n.toUInt16} {u32 n.toUInt32} {u64 n} {us n.toUSize}"
    IO.println s!"{n}: {i8 n.toInt64.toInt8} {i16 n.toInt64.toInt16} {i32 n.toInt64.toInt32} {i64 n.toInt64} {is n.toInt64.toISize}"

/-! Comparisons: one that decides, and one whose answer is a value. -/

@[noinline] def decided (a b : Int64) : Nat := if a < b then 1 else if a ≤ b then 2 else if a == b then 3 else 4
@[noinline] def kept (a b : Int32) : Bool × Bool × Bool × Bool := (a < b, a ≤ b, a == b, a != b)
@[noinline] def of_zero (a : Int16) : Nat := if a < 0 then 1 else if a = 0 then 2 else if a ≤ 5 then 3 else 4
@[noinline] def unsigned (a b : UInt16) : Nat := if a < b then 1 else if a ≤ b then 2 else 3
@[noinline] def swapped (a b : ISize) : Nat := if b < a then 1 else if ¬ a < b then 2 else 3
@[noinline] def bits (a b : Int8) : UInt64 × Int32 × USize × ISize × UInt8 :=
  ((decide (a < b)).toUInt64, (decide (a ≤ b)).toInt32, (a == b).toUSize, (a != b).toISize, (decide (b < a)).toUInt8)

def comparisons : IO Unit := do
  for a in u64s do
    let i := a.toInt64
    IO.println s!"{i}: {u64s.map fun b => (decided i b.toInt64, kept i.toInt32 b.toInt64.toInt32, unsigned a.toUInt16 b.toUInt16, swapped i.toISize b.toInt64.toISize, bits i.toInt8 b.toInt64.toInt8)} {of_zero i.toInt16}"

/-! Conversions one after the other: what the narrow one cuts off doesn't come back, and a sign goes on. -/

@[noinline] def there_and_back (a : Int64) : List Int64 :=
  [a.toInt8.toInt64, a.toInt16.toInt64, a.toInt32.toInt64, a.toInt32.toInt16.toInt64, a.toInt16.toInt32.toInt64, a.toInt8.toInt16.toInt32.toInt64,
   a.toISize.toInt8.toISize.toInt64, a.toUInt64.toUInt8.toUInt64.toInt64, a.toUInt64.toUInt32.toInt32.toInt64, a.toInt8.toUInt8.toUInt64.toInt64,
   a.toInt32.abs.toInt64, a.toInt8.abs.toInt64, (-a.toInt16).toInt64, (~~~a.toInt8).toInt64]
@[noinline] def as_numbers (a : UInt64) : List Int × List Nat :=
  ([a.toInt64.toInt, a.toUInt32.toInt32.toInt, a.toUInt16.toInt16.toInt, a.toUInt8.toInt8.toInt, a.toUSize.toISize.toInt],
   [a.toNat, a.toUInt32.toNat, a.toUInt16.toNat, a.toUInt8.toNat, a.toUSize.toNat, a.toInt64.toNatClampNeg])
@[noinline] def of_numbers (i : Int) (n : Nat) : List Int64 × List UInt64 :=
  ([Int8.ofInt i |>.toInt64, Int16.ofInt i |>.toInt64, Int32.ofInt i |>.toInt64, Int64.ofInt i, ISize.ofInt i |>.toInt64,
    Int8.ofNat n |>.toInt64, Int16.ofNat n |>.toInt64, Int32.ofNat n |>.toInt64, Int64.ofNat n, ISize.ofNat n |>.toInt64],
   [UInt8.ofNat n |>.toUInt64, UInt16.ofNat n |>.toUInt64, UInt32.ofNat n |>.toUInt64, UInt64.ofNat n, USize.ofNat n |>.toUInt64])

def conversions : IO Unit := do
  for a in u64s do
    IO.println s!"{a}: {there_and_back a.toInt64} {as_numbers a}"
  for n in ([0, 1, 127, 128, 32768, 2 ^ 31 - 1, 2 ^ 31, 2 ^ 32, 2 ^ 62, 2 ^ 63 - 1, 2 ^ 63, 2 ^ 63 + 5, 2 ^ 64 - 1, 2 ^ 64 + 3, 2 ^ 200 + 2 ^ 63 + 9] : List Nat) do
    IO.println s!"{n}: {of_numbers n n} {of_numbers (-n) n}"

/-! `log2` and `mixHash`. -/

@[noinline] def logs (a : UInt64) : List UInt64 :=
  [a.toUInt8.log2.toUInt64, a.toUInt16.log2.toUInt64, a.toUInt32.log2.toUInt64, a.log2, a.toUSize.log2.toUInt64]
def hashes : IO Unit := do
  IO.println s!"{u64s.map logs} {(List.range 64).map fun k => logs ((1 : UInt64) <<< k.toUInt64)} {(List.range 64).map fun k => logs (((1 : UInt64) <<< k.toUInt64) - 1)}"
  for a in u64s do IO.println s!"{u64s.map fun b => mixHash (id' a) (id' b)} {mixHash a 7} {mixHash 7 a}"

/-! In a loop over an array: every element converted, added and compared, as in a search for the largest sum. -/

def bestFrom (a : Array Int32) (i : Nat) (s b : Int64) : Int64 :=
  if h : i < a.size then
    let s := s + a[i].toInt64
    if b < s then bestFrom a (i + 1) s s else bestFrom a (i + 1) s b
  else b
@[noinline] def checksum (a : Array Int16) : Int64 := a.foldl (init := 1) fun h x =>
  let h := h * 31 + x.toInt64
  if h % 7 < 0 then h - (h / 3) else h ^^^ (h >>> 5)
def loops : IO Unit := do
  let a : Array Int32 := (Array.range 500).map fun i => (Int32.ofNat (i * 7919 % 4001) - 2000) * (if i % 3 == 0 then 1000003 else 1)
  IO.println s!"{(List.range 20).map fun i => bestFrom a (i * 25) 0 0} {checksum (a.map Int32.toInt16)} {bestFrom #[-5, -1, Int32.minValue, 3] 0 0 Int64.minValue}"

theorem in_the_kernel_too : (-7 : Int64) / 2 = -3 ∧ (-7 : Int64) % 2 = -1 ∧ Int32.minValue / (-1) = Int32.minValue ∧ Int32.minValue % (-1) = 0 ∧
    (-1 : Int8) >>> 9 = -1 ∧ (1 : Int16) <<< 15 = Int16.minValue ∧ (200 : UInt8).log2 = 7 ∧ (0 : UInt64).log2 = 0 ∧
    (true).toInt64 = 1 ∧ (-1 : Int8).toInt64 = -1 ∧ ¬ (0 : Int64) < Int64.minValue := by native_decide

def main : IO Unit := do literals; comparisons; conversions; hashes; loops

#eval main

import Init.Data.Nat.PowMod
/-! What stock Lean's `Nat` and `Int` functions give, for slean-rt's tests/nat_as_stock.rs. -/

unsafe def boxedUnsafe {α : Type} (a : α) : Bool := ptrAddrUnsafe a % 2 == 1
/-- Whether a number is a word of its own, not an object. -/
@[implemented_by boxedUnsafe] opaque boxed {α : Type} (a : α) : Bool

def ofWords (ws : List Nat) : Nat := ws.foldr (fun w n => n * 2 ^ 64 + w) 0
def values : List Nat := [0, 1, 2, 3, 7, 2 ^ 32, 2 ^ 63 - 2, 2 ^ 63 - 1, 2 ^ 63, 2 ^ 64 - 1, 2 ^ 64, ofWords [3, 0, 1],
  2 ^ 128 - 1, ofWords [0x123456789abcdef0, 0xfedcba9876543210, 42],
  ofWords ((List.range 9).map fun i => (i + 1) * 0x9e3779b97f4a7c15 % 2 ^ 64)]
def ints : List Int := [0, 1, -1, 2, -7, 2 ^ 31 - 1, -(2 ^ 31), 2 ^ 31, -(2 ^ 31) - 1, 2 ^ 63 - 1, -(2 ^ 63), 2 ^ 64, -(2 ^ 64),
  -(2 ^ 128 - 1), ofWords [5, 6, 7], -(ofWords [9, 8, 7, 6, 5])]

/-- A number, with `b` when it is big. -/
def sn (a : Nat) : String := if boxed a then toString a else s!"{a}b"
def words (n : Nat) : List String :=
  (List.range (n.log2 / 64 + 1)).map fun i => String.ofList (Nat.toDigits 16 (n / 2 ^ (64 * i) % 2 ^ 64))
/-- An integer: a big one by its words. -/
def si (a : Int) : String :=
  if boxed a then toString a else s!"{if a < 0 then "-" else ""}[{", ".intercalate (words a.natAbs)}]b"

def main : IO Unit := do
  for a in values do
    let big := !boxed a
    IO.println s!"{sn a}: succ {if big then sn (a + 1) else "-"} log2 {sn a.log2}"
    if big then
      IO.println s!"{sn a}: u8 {a.toUInt8} u16 {a.toUInt16} u32 {a.toUInt32} u64 {a.toUInt64} usize {a.toUSize}"
    for b in values do
      let mut line := s!"{sn a} {sn b}: add {sn (a + b)} mul {sn (a * b)} div {sn (a / b)} land {sn (a &&& b)} lor {sn (a ||| b)} xor {sn (a ^^^ b)} gcd {sn (a.gcd b)}"
      if big || !boxed b then
        line := line ++ s!" sub {sn (a - b)} eq {a == b} le {decide (a ≤ b)} lt {decide (a < b)}"
      if big then
        line := line ++ s!" mod {sn (a % b)}"
        if h : b ∣ a then
          if b != 0 then line := line ++ s!" divExact {sn (a.divExact b h)}"
      IO.println line
    for s in [0, 1, 5, 63, 64, 65, 130] do
      IO.println s!"{sn a} shift {s}: left {sn (a <<< s)} right {sn (a >>> s)}"
    for e in [0, 1, 2, 3, 17] do
      IO.println s!"{sn a} ^ {e}: {sn (a ^ e)} powmod {",".intercalate (values.map fun m => sn (a.powMod e m))}"
  for (x, y) in [(2 ^ 64 - 1, 2), (2 ^ 40, 2 ^ 40), (2 ^ 64 - 1, 2 ^ 64 - 1)] do
    IO.println s!"overflow_mul {x} {y}: {sn (x * y)}"
  for x in [2 ^ 63, 2 ^ 64 - 1] do
    IO.println s!"of_u64 {x}: {sn (UInt64.ofNat x).toNat} of_usize: {sn (USize.ofNat x).toNat}"
  for a in ints do
    unless boxed a do
      IO.println s!"{si a}: neg {si (-a)} nonneg {decide (0 ≤ a)} i8 {a.toInt8} i16 {a.toInt16} i32 {a.toInt32} i64 {a.toInt64} isize {a.toISize} toNat {if a < 0 then "-" else sn a.toNat}"
    for b in ints do
      if boxed a && boxed b then continue
      let mut line := s!"{si a} {si b}: add {si (a + b)} sub {si (a - b)} mul {si (a * b)} div {si (a.tdiv b)} ediv {si (a / b)} mod {si (a.tmod b)} emod {si (a % b)} eq {a == b} le {decide (a ≤ b)} lt {decide (a < b)}"
      if h : b ∣ a then
        if b != 0 then line := line ++ s!" divExact {si (a.divExact b h)}"
      IO.println line
  for x in [2 ^ 31, 2 ^ 63 - 1, -(2 ^ 31) - 1, -(2 ^ 63)] do
    IO.println s!"of_i64 {x}: {si (Int64.ofInt x).toInt}"
  for x in [2 ^ 31, 2 ^ 64 - 1] do
    IO.println s!"of_size_t {x}: {si (USize.ofNat x).toNat}"

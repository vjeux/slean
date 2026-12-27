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

unsafe def belowUnsafe (n : Nat) : Nat := unsafeCast (-(n : Int))
/-- `-n` where a natural number is asked for: only `unsafe` code makes one. -/
@[implemented_by belowUnsafe] opaque below (n : Nat) : Nat
unsafe def signedUnsafe (n : Nat) : String := if boxed n then toString n else s!"{(unsafeCast n : Int)}b"
/-- Such a number with its sign, and `b` for an object, which a sum is here, however small it came out. -/
@[implemented_by signedUnsafe] opaque signed (n : Nat) : String

unsafe def vectorUnsafe (w n : Nat) : BitVec w := unsafeCast n
/-- `n` where a number of `w` bits is asked for: one with more bits, or below zero, only `unsafe` code makes. -/
@[implemented_by vectorUnsafe] opaque vector (w n : Nat) : BitVec w

/-- `n` as an object, however small it is: a sum with one is one. -/
def asObject (n : Nat) : Nat := below (2 ^ 70) + (2 ^ 70 + n)

/-- What the operations make of numbers of which one is below zero, or an object although it's small. -/
def belowZero : IO Unit := do
  let numbers := [5, 7, 2 ^ 63 - 1].map asObject ++ [2 ^ 31 + 5, 2 ^ 63, 2 ^ 63 + 1, 2 ^ 64, 2 ^ 70 + 3, 2 ^ 128 - 1, ofWords [9, 8, 7, 6, 5]].map below
  for a in numbers do
    IO.println s!"{signed a}: succ {signed (a + 1)} log2 {a.log2} sqrt {signed a.sqrt} bits {",".intercalate ([0, 2, 31, 63, 64, 65].map fun i => toString (a.testBit i))} repr {a} digits {String.ofList (Nat.toDigits 10 a)} {String.ofList (Nat.toDigits 16 a)} u8 {a.toUInt8} u64 {a.toUInt64} usize {a.toUSize}"
    for b in numbers ++ values do
      for (x, y) in [(a, b), (b, a)] do
        IO.println s!"{signed x} {signed y}: add {signed (x + y)} mul {signed (x * y)} div {signed (x / y)} mod {signed (x % y)} land {signed (x &&& y)} lor {signed (x ||| y)} xor {signed (x ^^^ y)} gcd {signed (x.gcd y)} eq {x == y} le {decide (x ≤ y)} lt {decide (x < y)} sub {if boxed x then "-" else signed (x - y)}"
    for s in [0, 1, 5, 63, 64, 65, 130] do
      IO.println s!"{signed a} shift {s}: left {signed (a <<< s)} right {signed (a >>> s)}"
    IO.println s!"{signed a} shift far: right {signed (a >>> (2 ^ 32))} {signed (a >>> (2 ^ 63 - 1))} {signed (a >>> (2 ^ 64))}"
    for e in [0, 1, 2, 3, 17] do
      IO.println s!"{signed a} ^ {e}: {signed (a ^ e)}"
  for a in numbers ++ values do
    IO.println s!"{signed a} hash {",".intercalate ([0, 1, 5, 63, 64, 65, 70, 127, 128, 129, 200, 320].map fun w => toString (vector w a).hash)}"

/-- `slean_base::random::Random`'s next 64 bits (SplitMix64), and the generator after them. -/
def random (s : UInt64) : UInt64 × UInt64 :=
  let s := s + 0x9e3779b97f4a7c15
  let z := (s ^^^ (s >>> 30)) * 0xbf58476d1ce4e5b9
  let z := (z ^^^ (z >>> 27)) * 0x94d049bb133111eb
  (z ^^^ (z >>> 31), s)

/-- `n` words at random, with long runs of zeros and ones for each third number of them, and the generator after them. -/
def someWords (s : UInt64) (n : Nat) : Nat × UInt64 := Id.run do
  let mut s := s
  let mut x := 0
  for i in [0:n] do
    let (word, next) := random s
    s := next
    x := x * 2 ^ 64 + if n % 3 == 0 && word % 4 != 0 then (if i % 5 < 2 then 0 else 2 ^ 64 - 1) else word.toNat
  return (x, s)

/-- Powers modulo a number of each kind (odd, even, one with a long power of two in it, a power of two), of the lengths that slean has a way of its own
for and of longer ones, by exponents of up to 700 binary digits. -/
-- (Lean has no `Nat.powMod` before 4.35.0: what it's defined as there, by squares.)
partial def powMod (b e m : Nat) : Nat :=
  if e == 0 then 1 % m else
    let r := powMod (b * b % m) (e / 2) m
    if e % 2 == 1 then b * r % m else r

def powers : IO Unit := do
  let mut s : UInt64 := 0x452821e638d01377
  for n in [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 27, 28, 56, 110, 399, 400] do
    let (a, s₁) := someWords s n
    let (b, s₂) := someWords s₁ (n + n / 2)
    let (e, s₃) := someWords s₂ 11
    s := s₃
    let odd := a / 2 * 2 + 1
    for (kind, m) in [("odd", odd), ("even", odd + 1), ("long", (a / 2 ^ (40 * n) + 1) * 2 ^ (40 * n)), ("two", 2 ^ (64 * n - 7))] do
      for digits in (if n < 14 then [1, 7, 8, 26, 82, 242, 700] else [8, 26]) do
        IO.println s!"{n} {kind} {digits}: {powMod b (e / 2 ^ (704 - digits)) m}"

def main : IO Unit := do
  powers
  belowZero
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
    IO.println s!"{sn a} shift far: right {sn (a >>> (2 ^ 32))} {sn (a >>> (2 ^ 63 - 1))} {sn (a >>> (2 ^ 64))}"
    for e in [0, 1, 2, 3, 17] do
      IO.println s!"{sn a} ^ {e}: {sn (a ^ e)}"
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

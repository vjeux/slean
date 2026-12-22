/-!
Adversarial IR test (spec 006 FR16, spec 015 FR2): `Nat` at the boundaries of its representation. A
`Nat` below 2^63 is a boxed word, one above is a big number, and compiled code has a fast path for
each operation on two words: the sum that overflows 2^63 (and 2^64), the difference that would be
negative, the product that needs 128 bits, a shift past the word, a power, a gcd, a comparison of a
word with a big number. Each operation runs over every ordered pair of the values, through
functions the compiler cannot fold; each row prints a checksum and the two identities it must keep.
The whole table then runs 40 times in one loop, so a just-in-time compiler takes it over, and every
round must give the first round's checksum.
-/

def vals : Array Nat := #[
  0, 1, 2, 3, 10, 255, 256, 65535, 65536, 2^31 - 1, 2^31, 2^32 - 1, 2^32, 2^32 + 1, 2^53, 2^62 - 1,
  2^62, 2^62 + 1, 2^63 - 2, 2^63 - 1, 2^63, 2^63 + 1, 2^64 - 2, 2^64 - 1, 2^64, 2^64 + 1, 2^65,
  2^96 + 7, 2^127 - 1, 2^127, 2^128 - 1, 2^128, 2^128 + 1, 10^18, 10^19, 10^20, 2^300]

/-- Mixes a value of any size into a running checksum, itself kept below 2^61. -/
@[noinline] def mix (h x : Nat) : Nat := (h * 1000003 + x % 2305843009213693951 + x / 2^64 % 1009) % 2305843009213693951

@[noinline] def opAdd (a b : Nat) := a + b
@[noinline] def opSub (a b : Nat) := a - b
@[noinline] def opMul (a b : Nat) := a * b
@[noinline] def opDiv (a b : Nat) := a / b
@[noinline] def opMod (a b : Nat) := a % b
@[noinline] def opGcd (a b : Nat) := Nat.gcd a b
@[noinline] def opAnd (a b : Nat) := a &&& b
@[noinline] def opOr (a b : Nat) := a ||| b
@[noinline] def opXor (a b : Nat) := a ^^^ b
@[noinline] def opShl (a b : Nat) := a <<< (b % 200)
@[noinline] def opShr (a b : Nat) := a >>> (b % 200)
@[noinline] def opPow (a b : Nat) := a ^ (b % 5)
@[noinline] def opLcm (a b : Nat) := Nat.lcm a b
@[noinline] def opLt (a b : Nat) := if a < b then 1 else 0
@[noinline] def opLe (a b : Nat) := if a ≤ b then 1 else 0
@[noinline] def opEq (a b : Nat) := if a = b then 1 else if a == b then 2 else 0
@[noinline] def opMax (a b : Nat) := max a b * 3 + min a b
@[noinline] def opCmp (a b : Nat) := match compare a b with | .lt => 1 | .eq => 2 | .gt => 3
@[noinline] def opLog (a b : Nat) := Nat.log2 a + 1000 * Nat.log2 b
@[noinline] def opBit (a b : Nat) := if a.testBit (b % 130) then 1 else 0
@[noinline] def opDist (a b : Nat) := (a - b) + (b - a)
@[noinline] def opSucc (a b : Nat) := (a + 1) * (b + 1) - a * b - a - b
@[noinline] def opPred (a b : Nat) := a.pred + b.pred
@[noinline] def opSqrt (a b : Nat) := a.sqrt + b.sqrt
@[noinline] def opFold (a b : Nat) := (a.toUInt64 + b.toUInt64).toNat + (a.toUInt8 * b.toUInt8).toNat

def ops : Array (String × (Nat → Nat → Nat)) := #[
  ("add", opAdd), ("sub", opSub), ("mul", opMul), ("div", opDiv), ("mod", opMod), ("gcd", opGcd),
  ("and", opAnd), ("or", opOr), ("xor", opXor), ("shl", opShl), ("shr", opShr), ("pow", opPow),
  ("lcm", opLcm), ("lt", opLt), ("le", opLe), ("eq", opEq), ("max", opMax), ("cmp", opCmp),
  ("log2", opLog), ("testBit", opBit), ("dist", opDist), ("succ", opSucc), ("pred", opPred),
  ("sqrt", opSqrt), ("toUInt", opFold)]

def row (f : Nat → Nat → Nat) (a : Nat) : Nat := vals.foldl (fun h b => mix h (f a b)) 7

def table (f : Nat → Nat → Nat) : Nat := vals.foldl (fun h a => mix h (row f a)) 11

def test1 : IO Unit := do
  for (name, f) in ops do
    IO.println s!"{name}: {table f}"

/-! Per row, for the operations with a word fast path: a wrong cell shows in its row. -/
def test2 : IO Unit := do
  for (name, f) in ops.extract 0 6 do
    IO.println s!"{name}: {(vals.map (row f)).toList.map (· % 100000)}"

/-! Identities that hold whatever the representation. -/
def identities (a b : Nat) : List Bool :=
  [opSub (opAdd a b) b = a, opSub (opAdd a b) a = b, opAdd (opMul (opDiv a b) b) (opMod a b) = a,
   opMod a b < b ∨ b = 0, opAdd (opAnd a b) (opOr a b) = opAdd a b,
   opXor (opXor a b) b = a, opShr (opShl a b) b = a, opSub a (opAdd a b) = 0,
   opMul a b = opMul b a, opGcd a b ∣ a ∧ opGcd a b ∣ b, a.sqrt * a.sqrt ≤ a,
   opSub a b = 0 ∨ opSub b a = 0, (opLt a b = 1) = ¬ (opLe b a = 1), opSucc a b = 1]

def test3 : IO Unit := do
  let mut bad := #[]
  for a in vals do
    for b in vals do
      for (ok, i) in (identities a b).zipIdx do
        unless ok do bad := bad.push (i, a, b)
  IO.println s!"identities broken: {bad.toList}"

/-- The same tables, round after round, in one function. -/
def rounds (n : Nat) : Nat := Id.run do
  let first := ops.map fun (_, f) => table f
  let mut same := 0
  for _ in [0:n] do
    let mut i := 0
    let mut ok := true
    for (_, f) in ops do
      if table f != first[i]! then ok := false
      i := i + 1
    if ok then same := same + 1
  return same

def test4 : IO Unit := IO.println (repr (
  rounds 40))

/-! Direct uses in one loop body: the operands' types and ranges are known to the compiler here. -/

/-- A counter that crosses 2^63 and 2^64 while it is added, subtracted and compared. -/
def crossing (start steps : Nat) : Nat × Nat × Nat := Id.run do
  let mut x := start
  let mut below := 0
  let mut acc := 0
  for i in [0:steps] do
    x := x + 1
    if x < 2^63 then below := below + 1
    if x - 2^63 = i then acc := acc + 1
    acc := acc + (x - 2^64) % 7 + (2^64 - x) % 5
  return (x, below, acc)

def test5 : IO Unit := IO.println (repr (
  crossing (2^63 - 1000) 2000))
def test6 : IO Unit := IO.println (repr (
  crossing (2^64 - 1000) 2000))
def test7 : IO Unit := IO.println (repr (
  crossing 0 2000))

/-- Doubling and halving across every width, in both directions. -/
def doubling (n : Nat) : Nat × Nat := Id.run do
  let mut x := 1
  let mut sum := 0
  for _ in [0:n] do
    x := x * 2
    sum := (sum + x) % 1000000007
  for _ in [0:n] do
    x := x / 2
    sum := (sum * 3 + x) % 1000000007
  return (x, sum)
def test8 : IO Unit := IO.println (repr (
  doubling 200))

/-- Truncated subtraction in a loop that ends exactly at 0. -/
def countdown (n k : Nat) : Nat := Id.run do
  let mut x := n
  let mut steps := 0
  while x > 0 do
    x := x - k
    steps := steps + 1
  return steps
def test9 : IO Unit := IO.println (repr (
  [countdown (2^63 + 5) (2^60), countdown 1000 7, countdown (2^64) (2^62 + 1), countdown 5 9]))

/-! Literals, `succ` patterns and division by a literal. -/

def patterns : Nat → Nat
  | 0 => 100
  | 9223372036854775807 => 1
  | 9223372036854775808 => 2
  | 18446744073709551615 => 3
  | 18446744073709551616 => 4
  | n + 1 => n % 97
def test10 : IO Unit := IO.println (repr (
  vals.toList.map patterns))

def litDiv (n : Nat) : List Nat := [n / 0, n % 0, n / 1, n % 1, n / 2^63, n % 2^63, n / 10, n % 10, n / 2^64, n % 2^64]
def test11 : IO Unit := IO.println (repr (
  vals.toList.map litDiv))

/-! Numbers of 40 to 400 words. Up to 95 words of divisor or quotient a division goes digit by digit, from 96
on by halves: every pair of lengths around that, with the digits that make a first guess of a quotient wrong
(all ones, a one after zeros), and dividends one off a multiple of the divisor. -/

/-- A number of `n` words, whose digits have no pattern. -/
def scattered (n seed : Nat) : Nat := Id.run do
  let mut s := seed
  let mut x := 1
  for _ in [0:n - 1] do
    s := (s * 6364136223846793005 + 1442695040888963407) % 2^64
    x := x * 2^64 + s
  return x

def longs : Array Nat := Id.run do
  let mut out := #[]
  for n in [40, 95, 96, 97, 100, 191, 193, 200, 400] do
    let half := 2^(64 * (n / 2))
    out := out ++ #[scattered n n, 2^(64 * n) - 1, 2^(64 * n - 1) + 1, 2^(64 * n) - half, 2^(64 * n - 1) + half - 1]
  for (m, n) in [(100, 100), (96, 200), (200, 96), (130, 97)] do
    let (a, b) := (scattered m 7, scattered n 9)
    out := out ++ #[b, a * b - 1, a * b, a * b + b - 1]
  return out

def test12 : IO Unit := do
  let mut broken := 0
  for a in longs do
    let mut h := 7
    for b in longs do
      let (q, r) := (opDiv a b, opMod a b)
      unless opAdd (opMul q b) r = a ∧ r < b do broken := broken + 1
      h := mix (mix h q) r
      let (x, y) : Int × Int := (-a, b)
      h := mix (mix h (x.tdiv y).natAbs) (x.tmod y).natAbs
      h := mix (mix h (x / y).natAbs) (x % y).natAbs
      h := mix (mix h (x.fdiv y).natAbs) (y.fmod x).natAbs
    IO.println s!"{a.log2 / 64 + 1} words: {h}"
  IO.println s!"{longs.size * longs.size} long divisions, {broken} wrong"
  IO.println s!"{(longs.extract 0 20).foldl (fun h a => longs.foldl (fun h b => mix (mix h (opMul a b)) (opGcd a b)) h) 7}"

theorem native_big : opAdd (2^63 - 1) 1 = 2^63 ∧ opSub 3 5 = 0 ∧ opMul (2^32) (2^32) = 2^64 := by
  native_decide
theorem native_table : table opGcd = table (fun a b => Nat.gcd b a) := by native_decide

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

#eval main

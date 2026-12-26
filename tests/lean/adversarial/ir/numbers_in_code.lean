/-! spec 015 FR117, FR118: the functions on natural numbers and integers that compiled code does by itself: bits, shifts, quotients and
remainders, by a literal too, integers' arithmetic and comparisons, and what makes one kind of number of the other. Each by itself, with every
pair of numbers around the edges: 0, a word's half, the largest number that isn't an object, a word, and beyond. -/

def hash1 (h : UInt64) (s : String) : UInt64 := mixHash h s.hash

/-! ### Natural numbers -/

@[noinline] def land (a b : Nat) : Nat := a &&& b
@[noinline] def lor (a b : Nat) : Nat := a ||| b
@[noinline] def xor' (a b : Nat) : Nat := a ^^^ b
@[noinline] def shr (a b : Nat) : Nat := a >>> b
@[noinline] def div' (a b : Nat) : Nat := a / b
@[noinline] def mod' (a b : Nat) : Nat := a % b
@[noinline] def pred' (a : Nat) : Nat := a.pred
@[noinline] def toInt' (a : Nat) : Int := a

/-- One variable twice. -/
@[noinline] def itself (a : Nat) : List Nat := [a &&& a, a ||| a, a ^^^ a, a >>> a, a / a, a % a]
/-- A small literal on either side, 0 and the largest one among them, and one that's an object. -/
@[noinline] def bitsBy (a : Nat) : List Nat :=
  [a &&& 5, 6 &&& a, a &&& 0, a &&& 9223372036854775807, a &&& 9223372036854775808, a ||| 5, 6 ||| a, a ||| 9223372036854775807,
   a ||| 18446744073709551616, a ^^^ 5, 6 ^^^ a, a ^^^ 9223372036854775807, a ^^^ 9223372036854775808]
@[noinline] def shiftsBy (a : Nat) : List Nat :=
  [a >>> 0, a >>> 1, a >>> 3, a >>> 31, a >>> 62, a >>> 63, a >>> 64, a >>> 65, a >>> 200, 1000 >>> a, 9223372036854775807 >>> a,
   9223372036854775808 >>> a]
/-- By powers of two, and by numbers of every size that aren't any. -/
@[noinline] def dividedBy (a : Nat) : List Nat :=
  [a / 0, a / 1, a / 2, a / 3, a / 5, a / 7, a / 8, a / 10, a / 641, a / 1000003, a / 4294967295, a / 4294967296, a / 4294967297, a / 4611686018427387903,
   a / 4611686018427387904, a / 4611686018427387905, a / 6148914691236517205, a / 9223372036854775806, a / 9223372036854775807,
   a / 9223372036854775808, a / 18446744073709551617, 1000 / a, 9223372036854775807 / a]
@[noinline] def leftBy (a : Nat) : List Nat :=
  [a % 0, a % 1, a % 2, a % 3, a % 5, a % 7, a % 8, a % 10, a % 641, a % 1000003, a % 4294967295, a % 4294967296, a % 4294967297, a % 4611686018427387903,
   a % 4611686018427387904, a % 4611686018427387905, a % 6148914691236517205, a % 9223372036854775806, a % 9223372036854775807,
   a % 9223372036854775808, a % 18446744073709551617, 1000 % a, 9223372036854775807 % a]

/-- In a loop, where the number is known to be small, and the number that it's shifted by is, too. -/
@[noinline] def inALoop (n m : Nat) : Nat := Id.run do
  let mut c := 0
  for i in [0:n] do
    c := c + ((m >>> (i % 70)) &&& 1) + (i ^^^ (i >>> 1)) % 3 + i / 7 + i.pred + (i ||| 6) / (i &&& 12)
    c := c % 1000000007
  return c
/-- The bits of a number, its lowest one first, and the number of those that are set. -/
@[noinline] def bitsOf (n : Nat) : List Nat × Nat := Id.run do
  let mut m := n
  let mut out := []
  let mut c := 0
  while m != 0 do
    out := (m &&& 1) :: out
    c := c + m % 2
    m := m >>> 1
  return (out, c)
/-- What's asked is kept by somebody else, too. -/
@[noinline] def kept (a : Nat) : List Nat := [a, a &&& 12, a ||| 1, a ^^^ a.pred, a >>> 1, a / 10, a % 10, a, a.pred]

/-! ### Integers -/

@[noinline] def add (a b : Int) : Int := a + b
@[noinline] def sub (a b : Int) : Int := a - b
@[noinline] def mul (a b : Int) : Int := a * b
@[noinline] def neg' (a : Int) : Int := -a
@[noinline] def tdiv' (a b : Int) : Int := a.tdiv b
@[noinline] def tmod' (a b : Int) : Int := a.tmod b
@[noinline] def ediv' (a b : Int) : Int := a / b
@[noinline] def emod' (a b : Int) : Int := a % b
@[noinline] def fdiv' (a b : Int) : Int := a.fdiv b
@[noinline] def fmod' (a b : Int) : Int := a.fmod b
@[noinline] def lt (a b : Int) : Bool := a < b
@[noinline] def le (a b : Int) : Bool := a ≤ b
@[noinline] def eq (a b : Int) : Bool := a = b
@[noinline] def nonneg (a : Int) : Bool := 0 ≤ a
@[noinline] def nonneg' (a : Int) : Bool := @decide a.NonNeg (Int.decNonneg a)
@[noinline] def abs (a : Int) : Nat := a.natAbs
@[noinline] def toNat' (a : Int) : Nat := a.toNat
@[noinline] def ownInt (a : Int) : List Int := [a + a, a - a, a * a, a.tdiv a, a.tmod a, a / a, a % a, a.natAbs, a.toNat, a.sign]
@[noinline] def intBy (a : Int) : List Int :=
  [a + 3, a - 3, 3 - a, a * 3, a * -1, a * 0, a / 3, a / -3, a / 1, a / -1, a / 0, a / 8, a % 3, a % -3, a % 1, a % -1, a % 0, a % 8, a.tdiv 3, a.tdiv (-3),
   a.tdiv (-1), a.tdiv 0, a.tmod 3, a.tmod (-3), a.tmod (-1), a.tmod 0, 100 / a, -100 / a, 100 % a, -100 % a, a / 2147483647, a / -2147483648, a % 2147483647,
   a % -2147483648, a.tdiv 2147483648, a.tmod (-2147483649)]
@[noinline] def intKept (a : Int) : List Int × List Nat × List Int := ([a, a, -a], [a.natAbs, a.natAbs, a.toNat], [a, a.natAbs, a - 1])

@[noinline] def intLoop (n : Nat) (m : Int) : Int := Id.run do
  let mut c : Int := 0
  for i in [0:n] do
    let x : Int := i - 50
    c := c + x % 7 + x / 3 - x.tmod 5 * x.tdiv 4 + x.natAbs + (if 0 ≤ x then m % (x + 1) else -x)
    c := c % 1000003
  return c

/-! ### Small numbers in objects

A small number is in an object where a program puts it there, by `unsafeCast`: the integer 2^40 is one, and as a natural number it's small. -/

unsafe def castNat (i : Int) : Nat := unsafeCast i
@[implemented_by castNat] opaque asNat (i : Int) : Nat

def nats : List Nat :=
  let m := 2 ^ 63 - 1
  [0, 1, 2, 3, 5, 7, 12, 63, 64, 65, 1000, 2 ^ 31 - 1, 2 ^ 31, 2 ^ 32 - 1, 2 ^ 32 + 1, 2 ^ 62 - 1, 2 ^ 62, m - 5, m - 1, m, m + 1, m + 2,
   2 ^ 64 - 1, 2 ^ 64, 2 ^ 64 + 1, 2 ^ 127 + 9, 2 ^ 200 + 7]
def ints : List Int :=
  let m : Int := 2 ^ 31
  let some : List Int := [1, 2, 3, 7, 10, 46341, m - 2, m - 1, m, m + 1, 2 * m - 1, 2 * m, 2 ^ 62, 2 ^ 63 - 1, 2 ^ 63, 2 ^ 63 + 1, 2 ^ 64, 2 ^ 100 + 1]
  0 :: some ++ some.map (- ·)

def pairs (what : String) [ToString γ] (xs : List α) (f : α → α → γ) : IO Unit := do
  let h := xs.foldl (fun h a => xs.foldl (fun h b => hash1 h (toString (f a b))) h) 7
  IO.println s!"{what} {h}"

/-- What eight threads ask of the same object at once: it's counted for each of them. -/
def shared (a : Int) (n : Nat) : IO Unit := do
  let ask := fun k => Task.spawn fun _ => Id.run do
    let mut h : UInt64 := k.toUInt64
    for i in [0:100] do
      h := mixHash h (hash (a.natAbs + i, a.toNat + i, a % (i + 1), (n >>> i) &&& 1023, n / (i + 1), n.pred))
    return h
  let tasks := (List.range 8).map ask
  IO.println s!"{tasks.map (·.get)} {a} {n}"

def main : IO Unit := do
  for (what, f) in [("land", land), ("lor", lor), ("xor", xor'), ("shr", shr), ("div", div'), ("mod", mod')] do pairs what nats f
  for a in nats do
    IO.println s!"{pred' a} {toInt' a} {itself a}\n{bitsBy a}\n{shiftsBy a}\n{dividedBy a}\n{leftBy a}\n{kept a}"
  IO.println s!"{inALoop 1000 (2 ^ 62 + 12345)} {inALoop 200 (2 ^ 69 + 12345)} {bitsOf 0} {bitsOf 1234567} {(bitsOf (2 ^ 63 - 1)).2} {(bitsOf (2 ^ 90 + 5)).2}"
  for (what, f) in [("add", add), ("sub", sub), ("mul", mul), ("tdiv", tdiv'), ("tmod", tmod'), ("ediv", ediv'), ("emod", emod'), ("fdiv", fdiv'),
      ("fmod", fmod')] do
    pairs what ints f
  for (what, f) in [("lt", lt), ("le", le), ("eq", eq)] do pairs what ints f
  for a in ints do
    IO.println s!"{a}: {neg' a} {nonneg a} {nonneg' a} {abs a} {toNat' a} {ownInt a}\n{intBy a}\n{intKept a}"
  IO.println s!"{intLoop 1000 (2 ^ 31 - 1)} {intLoop 200 (-2 ^ 40)}"
  let odd := [2 ^ 31, 2 ^ 40 + 3, 2 ^ 62].map fun i => asNat i
  for a in odd do
    IO.println s!"{land a 12} {lor a 12} {xor' a 12} {shr a 3} {div' a 7} {mod' a 7} {pred' a} {bitsBy a} {dividedBy a} {leftBy a} {shiftsBy a} {kept a}"
  shared (-2 ^ 70) (2 ^ 80 + 1)
  shared (2 ^ 70) (2 ^ 63)

#eval main

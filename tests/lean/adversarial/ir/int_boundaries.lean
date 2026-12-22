/-!
Adversarial IR test (spec 006 FR16, spec 015 FR27): `Int` at the boundaries of its representation. An
`Int` in [-2^31, 2^31) is a boxed 32-bit word, any other a big number, so every operation crosses a
representation boundary at ±2^31, and compiled code computes some of them in 64 bits first. Each
operation runs over every ordered pair of the values through functions the compiler cannot fold;
the three division conventions must agree with their defining identities on every sign.
-/

def vals : Array Int := #[
  0, 1, -1, 2, -2, 3, -3, 7, -7, 10, -10, 127, -128, 255, -256, 32767, -32768, 2^30, -2^30,
  2^31 - 1, -2^31, 2^31, -2^31 - 1, 2^31 + 1, 2^32 - 1, 2^32, -2^32, 2^53, 2^62, -2^62, 2^63 - 1,
  -2^63, 2^63, -2^63 - 1, 2^64 - 1, 2^64, -2^64, -2^64 - 1, 2^127, -2^128, 10^20, -10^20]

@[noinline] def mix (h : Nat) (x : Int) : Nat :=
  let y := if x < 0 then x.natAbs * 2 + 1 else x.natAbs * 2
  (h * 1000003 + y % 2305843009213693951 + y / 2^64 % 1009) % 2305843009213693951

@[noinline] def iAdd (a b : Int) := a + b
@[noinline] def iSub (a b : Int) := a - b
@[noinline] def iMul (a b : Int) := a * b
@[noinline] def iDiv (a b : Int) := a / b
@[noinline] def iMod (a b : Int) := a % b
@[noinline] def iTdiv (a b : Int) := a.tdiv b
@[noinline] def iTmod (a b : Int) := a.tmod b
@[noinline] def iFdiv (a b : Int) := a.fdiv b
@[noinline] def iFmod (a b : Int) := a.fmod b
@[noinline] def iBdiv (a b : Int) := a.bdiv b.natAbs
@[noinline] def iBmod (a b : Int) := a.bmod b.natAbs
@[noinline] def iNeg (a b : Int) := -a + -b
@[noinline] def iAbs (a b : Int) : Int := a.natAbs + 3 * b.natAbs
@[noinline] def iToNat (a b : Int) : Int := a.toNat + 3 * b.toNat
@[noinline] def iSign (a b : Int) := a.sign * 3 + b.sign
@[noinline] def iMax (a b : Int) := max a b * 3 - min a b
@[noinline] def iLt (a b : Int) : Int := if a < b then 1 else 0
@[noinline] def iLe (a b : Int) : Int := if a ≤ b then 1 else 0
@[noinline] def iEq (a b : Int) : Int := if a = b then 1 else if a == b then 2 else 0
@[noinline] def iCmp (a b : Int) : Int := match compare a b with | .lt => 1 | .eq => 2 | .gt => 3
@[noinline] def iGcd (a b : Int) : Int := Int.gcd a b
@[noinline] def iShr (a b : Int) := a >>> (b.natAbs % 70)
@[noinline] def iPow (a b : Int) := a ^ (b.natAbs % 4)
@[noinline] def iNot (a b : Int) := ~~~a - ~~~b
@[noinline] def iSubNat (a b : Int) := Int.subNatNat a.natAbs b.natAbs

def ops : Array (String × (Int → Int → Int)) := #[
  ("add", iAdd), ("sub", iSub), ("mul", iMul), ("ediv", iDiv), ("emod", iMod), ("tdiv", iTdiv),
  ("tmod", iTmod), ("fdiv", iFdiv), ("fmod", iFmod), ("bdiv", iBdiv), ("bmod", iBmod), ("neg", iNeg),
  ("natAbs", iAbs), ("toNat", iToNat), ("sign", iSign), ("max", iMax), ("lt", iLt), ("le", iLe),
  ("eq", iEq), ("cmp", iCmp), ("gcd", iGcd), ("shr", iShr), ("pow", iPow), ("not", iNot),
  ("subNatNat", iSubNat)]

def row (f : Int → Int → Int) (a : Int) : Nat := vals.foldl (fun h b => mix h (f a b)) 7
def table (f : Int → Int → Int) : Nat := vals.foldl (fun h a => mix h (row f a)) 11

def test1 : IO Unit := do
  for (name, f) in ops do
    IO.println s!"{name}: {table f}"

/-! Per row, for the additive, multiplicative and dividing operations. -/
def test2 : IO Unit := do
  for (name, f) in ops.extract 0 9 do
    IO.println s!"{name}: {(vals.map (row f)).toList.map (· % 100000)}"

/-! The divisions of a few pairs of each sign, as numbers. -/
def test3 : IO Unit := IO.println (repr (
  [(7, 2), (-7, 2), (7, -2), (-7, -2), (7, 0), (-7, 0), (-2^31, -1), (-2^63, -1), (2^31, -1),
    (-2^31 - 1, 2), (-8, 3), (8, -3)].map fun ((a, b) : Int × Int) =>
  (iDiv a b, iMod a b, iTdiv a b, iTmod a b, iFdiv a b, iFmod a b, iBdiv a b, iBmod a b)))

def identities (a b : Int) : List Bool :=
  [iSub (iAdd a b) b = a, iAdd (iMul (iDiv a b) b) (iMod a b) = a, iAdd (iMul (iTdiv a b) b) (iTmod a b) = a,
   iAdd (iMul (iFdiv a b) b) (iFmod a b) = a, iAdd (iMul (iBdiv a b) b.natAbs) (iBmod a b) = a,
   b = 0 ∨ (0 ≤ iMod a b ∧ iMod a b < b.natAbs), b = 0 ∨ (iTmod a b).natAbs < b.natAbs,
   -(-a) = a, a.natAbs = (-a).natAbs, iMul a b = iMul b a, iSub a b = -(iSub b a),
   (iLt a b = 1) = (iLe b a = 0), ~~~(~~~a) = a, iShr a 1 = iFdiv a 2, a.toNat - (-a).toNat = a.toNat]

def test4 : IO Unit := do
  let mut bad := #[]
  for a in vals do
    for b in vals do
      for (ok, i) in (identities a b).zipIdx do
        unless ok do bad := bad.push (i, a, b)
  IO.println s!"identities broken: {bad.toList}"

/-- Every table again, 30 times in one loop. -/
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
def test5 : IO Unit := IO.println (repr (
  rounds 30))

/-- A counter crossing -2^31, 0 and 2^31 in both directions, its products crossing them too. -/
def crossing (start : Int) (steps : Nat) (step : Int) : Int × Int × Nat := Id.run do
  let mut x := start
  let mut acc := 0
  let mut small := 0
  for i in [0:steps] do
    x := x + step
    if -2^31 ≤ x ∧ x < 2^31 then small := small + 1
    acc := (acc * 3 + x * (i - 500) - x / 7 + x % 7) % 1000000007
  return (x, acc, small)
def test6 : IO Unit := IO.println (repr (
  crossing (2^31 - 500) 1000 1))
def test7 : IO Unit := IO.println (repr (
  crossing (-2^31 + 500) 1000 (-1)))
def test8 : IO Unit := IO.println (repr (
  crossing 500 1000 (-1)))
def test9 : IO Unit := IO.println (repr (
  crossing (-2^32) 1000 (2^23)))

def patterns : Int → Int
  | 0 => 100
  | 5 => 1
  | -5 => 2
  | 2147483647 => 3
  | -2147483648 => 4
  | -2147483649 => 5
  | .ofNat (n + 1) => n % 97
  | .negSucc n => -(n % 97 : Int)
def test10 : IO Unit := IO.println (repr (
  vals.toList.map patterns))
def test11 : IO Unit := IO.println (repr (
  ([3, -3, 2^31, -2^31, 2^40, -2^40] : List Int).map fun x => (reprStr x, toString x, x.toNat, x.natAbs)))

theorem native_int : iAdd (2^31 - 1) 1 = 2^31 ∧ iSub (-2^31) 1 = -2147483649 ∧ iTdiv (-7) 2 = -3 ∧
    iDiv (-7) 2 = -4 ∧ iFdiv (-7) (-2) = 3 ∧ iMul (-2^31) (-1) = 2^31 := by native_decide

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

#eval main

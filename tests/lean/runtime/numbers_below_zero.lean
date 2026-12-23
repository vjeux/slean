/-! spec 010 FR87: a natural number that `unsafe` code made of an integer below zero goes through every operation with its
sign, as in stock Lean, interpreted and compiled just in time, and is written as there. So does one that is an object
although it's small, as an integer from 2 ^ 31 on is. -/

unsafe def belowImpl (n : Nat) : Nat := unsafeCast (-(n : Int))
/-- `-n` where a natural number is asked for. -/
@[implemented_by belowImpl, noinline] opaque below (n : Nat) : Nat
unsafe def signedImpl (n : Nat) : String := toString (unsafeCast n : Int)
/-- The number with its sign. -/
@[implemented_by signedImpl, noinline] opaque signed (n : Nat) : String

def numbers : List Nat := [2 ^ 63, 2 ^ 63 + 1, 2 ^ 64, 2 ^ 70 + 3, 2 ^ 200 + 7].map below

/-- `x < 2 ^ 65`, so `x / 8` is a small number for every natural one. -/
@[noinline] def eighth (x : Nat) : Nat := if x < 36893488147419103232 then x / 8 + 1 else 7
/-- `x + 10` is small, so `x` is for every natural one. -/
@[noinline] def more (x : Nat) : Nat := if x + 10 < 1099511627776 then x + 3 else 7
/-- The same where the sum comes out small. -/
@[noinline] def past (x : Nat) : Nat := if x + 2147483748 < 1099511627776 then x + 3 else 7
@[noinline] def less (x : Nat) : Nat := if x < 36893488147419103232 then 36893488147419103232 - x else 7
def all (n : Nat) : List String :=
  [signed (eighth (below (2 ^ 70 + n))), signed (more (below (2 ^ 31 + 5 + n))), signed (past (below (2 ^ 31 + 5 + n))),
   signed (less (below (2 ^ 70 + n)))]
def warm : Nat → Nat → Nat
  | 0, a => a
  | n + 1, a => warm n (a + eighth n % 3 + more n % 3 + past n % 3 + less n % 3)
#eval all 0
#eval warm 100000 0
#eval all 0

#eval numbers.map fun a => [signed (a + 5), signed (5 - a), signed (a * 7), signed (a / 7), signed (a % 7), signed (a &&& 12),
  signed (a ||| 12), signed (a ^^^ a.succ), signed (a >>> 60), signed (a <<< 2), signed (a ^ 3)]
#eval numbers.map fun a => (a < 5, 5 < a, a = a.succ, a ≤ a.succ, max a 5 = a, a.log2, a.gcd 6, a.toUInt64, hash a)
#eval numbers.map fun a => (toString a, a.toSuperscriptString, a.toSubscriptString, String.ofList (Nat.toDigits 10 a),
  String.ofList (Nat.toDigits 16 a), toString (BitVec.ofNat 70 a), toString (Lean.Name.mkNum `x a))

unsafe def objectImpl (n : Nat) : Nat := unsafeCast (n : Int)
/-- `n`, an object for every `n` from 2 ^ 31 on. -/
@[implemented_by objectImpl, noinline] opaque object (n : Nat) : Nat
/-- How often `i` can be counted up to `n`: not at all from an object, which isn't below a small number. -/
@[noinline] def steps (i n : Nat) : Nat := go i 0 1000
where go (i k : Nat) : Nat → Nat
  | 0 => k
  | f + 1 => if i + 1 ≤ n then go (i + 1) (k + 1) f else k
def far (n : Nat) : List Nat := [steps (2 ^ 40 + n) (2 ^ 40 + 5), steps (object (2 ^ 40 + n)) (2 ^ 40 + 5)]
#eval far 0
#eval (List.range 100000).foldl (fun a n => a + (far (n % 7)).sum) 0
#eval far 0
#eval let (a, b) := (object (2 ^ 40), object (2 ^ 31 + 5))
  (a + b, a * b, b - a, a - 2 ^ 41 == below (2 ^ 40), a / b, a % b, decide (a.succ ≤ 2 ^ 41), a + 0 == 2 ^ 40, a.log2, (a - a).log2,
    (a + below (2 ^ 40)).log2, a.repr)

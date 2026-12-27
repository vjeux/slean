import Lean
open Lean Meta

/-! spec 040 FR100: random numbers for the places where slean computes in another way than for numbers beside them, in the
kernel, in `Meta` and in compiled code, whose results `cargo xtask oracle kernel-fuzz` compares with stock Lean's (GMP's). A
case is its number: the same in every run. Printed is a digest of the results.

What's here is what faults put into slean on purpose showed to be missing (Dec 27, 2026): a product whose steps by thirds come
to the borders of a limb's thirds and halves, a power that is a multiple of its modulus, a number of more than 32 limbs as text.
And the lengths at which slean takes another way for a product, a quotient or a power (`engines/slean-base/src/mag/`): whoever sets a
limit there, or adds a way, adds its lengths to `limits`, `ratios`, `divisors`, `quotients` or `moduli` here.

`KERNEL_FUZZ_SEED` (the first case), `KERNEL_FUZZ_COUNT` (how many), `KERNEL_FUZZ_SHOW` (the numbers and the results), and
which numbers: `KERNEL_FUZZ_PRODUCTS`, `KERNEL_FUZZ_DIVISIONS`, `KERNEL_FUZZ_GCDS`, `KERNEL_FUZZ_COMPILED`, `KERNEL_FUZZ_META`. -/

namespace Numbers
abbrev M := StateRefT UInt64 BaseIO

/-- A step of the generator (splitmix64). -/
def word : M UInt64 := do
  let s := (← get) + 0x9e3779b97f4a7c15
  set s
  let z := (s ^^^ (s >>> 30)) * 0xbf58476d1ce4e5b9
  let z := (z ^^^ (z >>> 27)) * 0x94d049bb133111eb
  return z ^^^ (z >>> 31)
def below (n : Nat) : M Nat := return (← word).toNat % n
def pick (l : Array Nat) : M Nat := return l[← below l.size]!
def β : Nat := 2 ^ 64

def mix (h x : UInt64) : UInt64 := let z := (h ^^^ x) * 0xff51afd7ed558ccd; z ^^^ (z >>> 32)
/-- A number in a digest: what's left of it by two primes near `2 ^ 64`, and its length. -/
def nat (h : UInt64) (n : Nat) : UInt64 :=
  mix (mix (mix h (n % (β - 59)).toUInt64) (n % (β - 363)).toUInt64) n.log2.toUInt64
def int (h : UInt64) (i : Int) : UInt64 := nat (mix h (if i < 0 then 1 else 2)) i.natAbs
def bool (h : UInt64) (b : Bool) : UInt64 := mix h (if b then 3 else 4)

/-- `n` random bits. -/
def bits (n : Nat) : M Nat := do
  let mut x := 0
  for _ in [0 : (n + 63) / 64] do x := x * β + (← word).toNat
  return x % 2 ^ n
/-- `n`, or one that's a little smaller or larger. -/
def beside (n : Nat) : M Nat := do
  let k ← below 7
  return if k < 3 then n else n + (k - 3) - 2

/-! ## The kernel's answers -/

def lit (n : Nat) : Expr := mkRawNatLit n
def two (op : Name) (a b : Expr) : Expr := mkApp2 (mkConst op) a b
/-- The number, or the `Bool` as one, that the kernel answers with. -/
def answer (env : Environment) (e : Expr) : Nat := match Kernel.whnf env {} e with
  | .ok (.lit (.natVal n)) => n
  | .ok (.const ``Bool.true _) => 1
  | .ok (.const ``Bool.false _) | .ok (.const ``Nat.zero _) => 0
  | .ok _ => 0xdeadbeef00000001
  | .error _ => 0xdeadbeef00000002

/-! ## Long numbers -/

/-- The borders of a limb's thirds and halves. -/
def edge : M Nat := do
  let third := 0x5555555555555555
  pick #[0, 0, 1, 2, β - 1, β - 1, β - 2, third, third, third + 1, third + 1, 2 * third, 2 * third + 1, 2 * third + 1, β / 2,
    β / 2 - 1, 0x3333333333333333, 0x1111111111111111]
/-- `n` limbs `x`. -/
def uniform (x n : Nat) : Nat := x * ((β ^ n - 1) / (β - 1))
/-- A number of about `n` limbs, most of them such borders. -/
def bordered (n : Nat) : M Nat := do
  -- (limb after limb takes the square of the length)
  match (← below (if n > 1500 then 7 else 9)) with
  | 0 | 1 =>
    -- a few, and zeros
    let mut a := (1 + (← edge) % (β - 1)) * β ^ (n - 1)
    for _ in [0 : 1 + (← below 6)] do a := a ||| ((← edge) * β ^ (← below n))
    return a
  | 2 | 3 | 4 =>
    -- each piece of the number of one kind, as many pieces as Toom and Cook's ways have: so the values at points below 0 have
    -- either sign, or are 0
    let p := 2 + (← below 5)
    let k := (n + p - 1) / p
    let mut a := 0
    for _ in [0:p] do
      let piece ← match ← below 6 with
        | 0 => pure 0
        | 1 => pure (β ^ k - 1)
        | 2 => pure 1
        | 3 => bits (64 * k)
        | 4 => pure (β ^ k / 2)
        | _ => pure (uniform (← edge) k)
      a := a * β ^ k + piece
    return a % β ^ n
  | 5 => return β ^ n - 1 - (← below 3)
  | 6 => return uniform (← edge) n + (← edge)
  | 7 => bits (64 * n)
  | _ =>
    -- runs of them
    let mut x ← edge
    let mut a := 0
    let often := 1 + (← below 5)
    for _ in [0:n] do
      if (← below often) == 0 then x ← edge
      a := a * β + x
    return a
/-- `β ^ h - 1` or `β ^ h + 1`, for an `h` at which a transform takes a product of `n` limbs by it: its own length, 32 to 63
times a power of 2, halved some times. -/
def halved (n : Nat) : M (Nat × Nat) := do
  let step := 2 ^ (n / 32).log2
  let h := ((n + step - 1) / step + (← below 5)) * step / 2 ^ (1 + (← below 6))
  return (h, β ^ h + 2 * (← below 3) % 4 - 1)
/-- A number of about `n` limbs that's a small one modulo `f`, a number of `h` limbs, or one with a single limb, often one of its
highest: a carry that a transform loses only shows where all else is 0. -/
def around (n h f : Nat) : M Nat := do
  if h < 4 || h ≥ n then return (← bordered n)
  let left ← match ← below 6 with
    | 0 | 1 => pure ((1 + (← edge)) * β ^ (h - 1 - (← below 3)))
    | 2 => pure ((← edge) * β ^ (← below h))
    | _ => pure (← below 3)
  return ((← bordered (n - h)) + 1) * f + left - (← below 2)

/-! ## Products of 24 limbs and more -/

/-- The shorter number's lengths from which on a product, or a square, is made in another way. -/
def limits : Array Nat := #[24, 40, 44, 50, 74, 80, 110, 124, 126, 130, 148, 200, 300, 540, 550, 625, 740, 860, 1570, 1980]
/-- The longer number's length where the way changes with it, in hundredths of the shorter one's. -/
def ratios : Array Nat := #[100, 100, 100, 100, 120, 125, 125, 133, 150, 166, 200, 200, 222, 250, 270, 300, 300, 450, 810]
/-- A few limbs less than `n`, or more, or as many. -/
def nearly (n : Nat) : M Nat := return n + (← below 7) - 3
def lengths : M (Nat × Nat) := do
  let m ← match ← below 4 with
    | 0 | 1 => nearly (← pick limits)
    | 2 => pure (24 + (← below 460))
    | _ => pure (400 + (← below 1700))
  let n ← nearly (m * (← pick ratios) / 100)
  -- (the transform asks for as many limbs of both together)
  let n ← if m > 620 && (← below 4) == 0 then nearly (3950 - m) else pure n
  -- (and it takes a number that's more than eight times as long in pieces)
  if (← below 200) == 0 then return (9000 + (← below 3000), 625 + (← below 100))
  return (max m (min n 6000), m)
def products (env : Environment) (told : (Unit → String) → BaseIO Unit) : M UInt64 := do
  let mut h := 0
  for _ in [0:6] do
    let (n, m) ← lengths
    let (h', f) ← halved (n + m)
    let one (n : Nat) : M Nat := do if m > 620 && (← below 3) == 0 then around n h' f else bordered n
    let a ← one n
    let b ← if n == m && (← below 2) == 0 then pure a else one m
    let p := two ``Nat.mul (lit a) (lit b)
    let (r, c) := (answer env p, b * a)
    h := nat (nat h r) c
    told fun _ => s!"{a} * {b} = {r}, {c}"
    -- and back
    if b != 0 then
      let q := answer env (two ``Nat.div p (lit b))
      let s := answer env (two ``Nat.mod (two ``Nat.add p (lit (b - 1))) (lit b))
      h := bool (nat (nat h q) s) (q == a && s == b - 1)
  return h

/-! ## Quotients and remainders -/

/-- The lengths of divisors and of quotients at which another way begins. -/
def divisors : Array Nat := #[2, 12, 48, 160, 300, 300, 1800, 2000, 2000, 3000, 3000]
def quotients : Array Nat := #[1, 12, 48, 160, 1000, 3500, 3500, 5000, 5000, 6000]
/-- One limb: of a hundred that are a little less than a third, a quarter … of the largest one, the one whose powers of `β` leave
the most, so that a sum of four or six limbs by what their places leave is nearly too large for its room; the largest ones,
powers of two, small ones, any. -/
def aLimb : M Nat := do
  let twos ← below 64
  match ← below 8 with
  | 0 | 1 =>
    let part ← pick #[3, 4, 5, 5, 6, 7, 7]
    let mut (most, limb) := (0, 1)
    for _ in [0:100] do
      let d := (β - 1) / part - (← word).toNat / 100
      let mut (power, sum) := (1, 0)
      for _ in [0:7] do
        power := power * β % d
        sum := sum + power
      if sum > most then (most, limb) := (sum, d)
    return limb
  | 2 => return (β - 1) / (3 + (← below 6)) + 2 - (← below 5)
  | 3 => return β - 1 - (← below 3)
  | 4 => return 2 ^ twos + (← below 2)
  | 5 => return 1 + (← below 1000)
  | _ => return (← word).toNat / 2 ^ twos + 1
def divisions (env : Environment) (told : (Unit → String) → BaseIO Unit) : M UInt64 := do
  let mut h : UInt64 := 0
  for _ in [0:2] do
    let n ← nearly (max 3 (← pick divisors))
    let k ← match ← below 4 with
      | 0 => nearly (n / 2 + 3)
      | 1 => nearly (n * (1 + (← below 2)) + 3)
      | _ => nearly (max 3 (← pick quotients))
    let any ← bordered (max 1 n)
    -- (by the highest limbs alone the quotient comes out too large most often where all bits below the divisor's highest are ones)
    let b := match ← below 5 with
      | 0 => β ^ n / 2 + β ^ (n - 1) - 1
      | 1 => uniform 0xaaaaaaaaaaaaaaaa n
      | 2 => any ||| (β ^ n / 2)
      | _ => max 1 any
    let q ← match ← below 4 with
      | 0 => pure (β ^ k - 1 - β ^ (← below (k + 1)) / β)
      | 1 => let (h', f) ← halved (k + n); around (k + 1) h' f
      | _ => bordered (k + 1)
    let r := match ← below 4 with
      | 0 => 0
      | 1 => any % b
      | _ => b - 1
    let a := q * b + r
    let (q', r') := (answer env (two ``Nat.div (lit a) (lit b)), answer env (two ``Nat.mod (lit a) (lit b)))
    told fun _ => s!"{a} / {b} = {q'}, {a / b}; {r'}, {a % b}"
    h := bool (nat (nat (nat (nat h q') r') (a / b)) (a % b)) (q' == q && r' == r)
    h := nat (nat h (q * b / b)) ((a : Int) / -(b : Int)).natAbs
  for _ in [0:6] do
    let n := 1 + (← below 90)
    let a ← if (← below 2) == 0 then pure (β ^ n - 1 - (← edge)) else bordered n
    let d ← aLimb
    let (q, r) := (answer env (two ``Nat.div (lit a) (lit d)), answer env (two ``Nat.mod (lit a) (lit d)))
    told fun _ => s!"{a} / {d} = {q}, {a / d}; {r}, {a % d}"
    h := bool (nat (nat (nat (nat h q) r) (a / d)) (a % d)) (q * d + r == a && r < d)
    h := nat (nat h (a.gcd d)) (answer env (two ``Nat.gcd (lit a) (lit d)))
  return h

/-! ## Greatest common divisors: small numbers, small ones beside long ones, and long ones -/

def primes : Array Nat := #[2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 251, 257, 65521, 65537, 2147483647, 4294967291,
  2305843009213693951, 9223372036854775783, 18446744073709551557, 340282366920938463463374607431768211297]
/-- Two neighbours of Fibonacci's: no quotient is larger than 1. -/
def fib (n : Nat) : Nat × Nat := n.fold (init := (0, 1)) fun _ _ (a, b) => (b, a + b)
def aNumber : M Nat := do
  match ← below 12 with
  | 0 => below 7
  | 1 => pick primes
  | 2 | 3 => beside (2 ^ (← below 131))
  | 4 | 5 => bits (1 + (← below 64))
  | 6 => bits (65 + (← below 64))
  | 7 => bits (129 + (← below 64))
  | 8 => (List.range (← below 12)).foldlM (init := 1) fun x _ => return x * (← pick (primes.extract 0 12))
  | 9 => return (fib (← below 190)).1
  | 10 => return (← bits (1 + (← below 60))) * 2 ^ (← below 70)
  | _ => below 5000
def aLongOne : M Nat := do
  let n := 3 + (← below (if (← below 4) == 0 then 40 else 5))
  match ← below 4 with
  | 0 => beside (2 ^ (64 * n - (← below 66)))
  | 1 => return uniform (← bits 64) n
  | 2 => return (fib (185 + 92 * (← below n))).1
  | _ => bits (64 * n - (← below 64))
/-- Two numbers by the quotients of Euclid's steps, some of which are long. -/
def fromQuotients : M (Nat × Nat) := do
  let mut p := (0, 1 + (← below 4))
  let long := 1 + (← below 12)
  for _ in [0 : 1 + (← below 60)] do
    let (few, far) := (← below 4, ← beside (2 ^ (← below 66)))
    p := (p.2, p.1 + (if (← below long) == 0 then max far 1 else 1 + few) * p.2)
    if p.2 ≥ 2 ^ 200 then break
  return p
def aPair : M (Nat × Nat) := do
  let (a, g) := (← aNumber, ← aNumber)
  let p ← match ← below 14 with
    | 0 | 1 => pure (a, g)
    | 2 => pure (a, a)
    | 3 => pure (a, a * g)
    | 4 => pure (g * a, g * (← aNumber))
    | 5 => let (x, y) := fib (← below 186); pure (x * g, y * g)
    | 6 => pure (a, ← beside a)
    | 7 => pure (a * 2 ^ (← below 70), g * 2 ^ (← below 70))
    | 8 => pure (a, ← aLongOne)
    | 9 => let (x, y) ← fromQuotients; pure (x * g, y)
    | 10 => pure (← bits (1 + (← below 63)), ← bits (1 + (← below 63)))
    | 11 =>
      -- a quotient of about 32
      let x ← bits (1 + (← below 58))
      pure (x, x * (30 + (← below 5)) + (← pick #[0, 1, x - 1]))
    | 12 => pure (← below 70, ← below 70)
    | _ => pure (a, a * g + (← below 3))
  return if (← below 2) == 0 then p else (p.2, p.1)
/-- A quotient: 1, as most are, or one at which a step by the two numbers' highest limbs stops. -/
def aQuotient : M Nat := do
  match ← below 10 with
  | 0 => beside (2 ^ (← pick #[31, 32, 33, 62, 63, 64, 65, 128]))
  | 1 => bits (1 + (← below 70))
  | 2 => return 1 + (← below 40)
  | _ => return 1
/-- Two long numbers, most of up to 40 limbs, few of up to 1,024. -/
def longPair : M (Nat × Nat) := do
  let n := 3 + (← below (← pick #[38, 38, 38, 38, 38, 200, 200, 1022]))
  let (any, less) := (← below n, ← below 3)
  let m := if (← below 4) == 0 then 1 + any else n - less
  match ← below 8 with
  | 0 | 1 => return (← bordered n, ← bordered m)
  | 2 | 3 =>
    -- by their quotients, all 1 in one of three, with a factor that both have
    let ones := (← below 3) == 0
    let mut (x, y) := (1 + (← bordered (1 + (← below (m / 3 + 1)))), 0)
    for _ in [0:2500] do
      if x.log2 ≥ 64 * m then break
      let q ← if ones then pure 1 else aQuotient
      (x, y) := (q * x + y, x)
    if n ≤ m + 1 then return (x, y)
    return (x * (← bordered (n - m)) + y, x)
  | 4 =>
    -- a long factor that both have
    let k := 1 + (← below m)
    let g ← bordered k
    return (g * (← bordered (n + 1 - k)), g * (← bordered (m + 1 - k)))
  | 5 =>
    -- a multiple, or beside one
    let b ← bordered m
    return (b * (← bordered (n + 1 - m)) + (← below 3), b)
  | 6 =>
    -- alike in their highest limbs, or but for one bit
    let a ← bordered n
    let d ← if (← below 2) == 0 then bordered (1 + (← below m)) else pure (2 ^ (← below (64 * n)))
    return (a, if (← below 2) == 0 then a + d else a - d)
  | _ =>
    -- with powers of two, or equal
    let (a, b, i, j) := (← bordered n, ← bordered m, ← below 200, ← below 200)
    return (a * 2 ^ i, if (← below 4) == 0 then a else b * 2 ^ j)
partial def euclid (a b : Nat) : Nat := if a == 0 then b else euclid (b % a) a
def signed (n : Nat) (below0 : Bool) : Int := if below0 then -(n : Int) else n
def gcds (env : Environment) (told : (Unit → String) → BaseIO Unit) : M UInt64 := do
  let mut h := 0
  for _ in [0:24] do
    let ((a, b), (x, y)) := (← aPair, ← aPair)
    let (g, signs) := (euclid a b, ← below 8)
    let r := answer env (two ``Nat.gcd (lit a) (lit b))
    told fun _ => s!"{a} {b}: {r}, {a.gcd b}; {g}"
    h := bool (nat (nat (nat h r) (a.gcd b)) (a.lcm b)) (r == g && a.gcd b == g)
    let (i, j) := (signed a (signs % 2 == 1), signed b (signs / 2 % 2 == 1))
    h := nat (nat h (i.gcd j)) (i.lcm j)
    -- a fraction is in its lowest terms
    let (p, q) := (mkRat i b, mkRat (signed x (signs / 4 == 1)) y)
    for f in [p, q, p + q, p - q, p * q, p / q, p⁻¹] do
      h := bool (nat (int h f.num) f.den) (euclid f.num.natAbs f.den == 1)
    h := bool (bool h (p < q)) (p == q)
  for _ in [0:4] do
    let (a, b) ← longPair
    let (r, r', g) := (answer env (two ``Nat.gcd (lit a) (lit b)), answer env (two ``Nat.gcd (lit b) (lit a)), a.gcd b)
    told fun _ => s!"{a} {b}: {r}, {r'}, {g}"
    h := bool (nat (nat h r) g) (r == g && r' == g && (g == 0 || (a % g == 0 && b % g == 0)))
    h := nat h (a.lcm b)
  return h

/-! ## Compiled code -/

/-- A power modulo `m` by squares, a rest at each step. -/
def powModBySquares (a e m : Nat) : Nat := Id.run do
  let mut (r, a, e) := (1 % m, a % m, e)
  while e != 0 do
    if e % 2 == 1 then r := r * a % m
    a := a * a % m
    e := e / 2
  return r
-- (Lean 4.33 has no `Nat.powMod`)
run_cmd
  let f := if (← getEnv).contains `Nat.powMod then `Nat.powMod else `Numbers.powModBySquares
  Elab.Command.elabCommand (← `(def $(mkIdent `powMod) (a e m : Nat) : Nat := $(mkIdent f) a e m))
/-- How many digits a number has: around those where a part of 19 ends, or a half of the number, and any. -/
def digits : M Nat := do
  match ← below 6 with
  | 0 => return 18 + 19 * (← below 70) + (← below 3)
  | 1 => return 19 * 2 ^ (← below 8) + (← below 3) - 1
  | 2 => return 617 + (← below 5)
  | 3 => return 1 + (← below 60)
  | 4 => return 1 + (← below 6000)
  | _ => return 1 + (← below 1500)
/-- A number of about `k` digits, with zeros and nines inside. -/
def ofDigits (k : Nat) : M Nat := do
  let long ← bits (64 * (1 + k / 19))
  match ← below 7 with
  | 0 => return 10 ^ k + (← below 3)
  | 1 => return 10 ^ k - (1 + (← below 3))
  | 2 => return (1 + (← below 9)) * 10 ^ k + 10 ^ (← below k) + (← below 11)
  | 3 => return (← bits 200) * 10 ^ k + (← bits (64 * (← below 4)))
  | 4 => return long / 10 ^ (k / 2) * 10 ^ (k / 2) + (← below 100)
  | 5 => return (10 ^ k - 1) / 9 * (← below 10)
  | _ => return long
def text (told : (Unit → String) → BaseIO Unit) : M UInt64 := do
  let mut h := 0
  for _ in [0:3] do
    let n ← ofDigits (← digits)
    let s := toString n
    told fun _ => s
    h := mix h (hash s)
    -- and back, with zeros before it, with a line in it, as an integer
    let zeros := String.ofList (List.replicate (← below 40) '0') ++ s
    h := bool (bool (bool h (s.toNat? == some n)) (zeros.toNat? == some n)) (("-" ++ zeros).toInt? == some (-(n : Int)))
    let cs := s.toList
    let k ← below cs.length
    let cut := String.ofList (cs.take (k + 1)) ++ (if k + 1 < cs.length then "_" else "") ++ String.ofList (cs.drop (k + 1))
    h := bool (mix h (hash (toString (-(n : Int))))) (cut.toNat? == some n)
    h := mix (mix h (hash (Nat.toDigits (2 + (← below 60)) (n % 2 ^ 700)).length)) (hash (String.ofList (Nat.toDigits 16 n)))
  return h
/-- The lengths of moduli: those with a way of their own, and about that from which on a product is brought back by halves. -/
def moduli : Array Nat := #[1, 2, 3, 4, 5, 6, 6, 7, 7, 8, 9, 10, 11, 12, 13, 16, 20, 30, 45, 95, 96, 97, 100, 129, 2500]
def powers (told : (Unit → String) → BaseIO Unit) : M UInt64 := do
  let mut h := 0
  for _ in [0:4] do
    let k ← pick moduli
    let few := 1 + (← below 5)
    let q := (← bits (64 * (if k > 90 then k / 2 else few))) ||| 1
    let few := 1 + 2 * (← below 4)
    -- one in four: a modulus with a square in it, and a base with its root, so that the power is 0
    let zero := (← below 4) == 0
    -- (a long one just below a power of `β`, where a small number's form is small: a reduction by halves then comes to 0 and to all ones)
    let near := k > 90 && (← below 2) == 0
    let any ← if near then pure (β ^ k - 1 - (← below 4)) else pure ((← bits (64 * k)) ||| (← below 2))
    let m := if zero then q * q * few else max 1 any
    let small ← match ← below 3 with
      | 0 => pure (2 ^ (← below 200))
      | 1 => pure (m - 1 - (← below 5))
      | _ => below 5
    let a ← if zero then pure (q * few * (1 + (← bits 200)))
      else if near && (← below 4) != 0 then pure small
      else beside (← bits (64 * (← below (2 * k + 1))))
    -- (a long modulus: few digits, or the power takes long)
    let e ← if k > 200 then below 8 else bits (1 + (← below 180))
    let r := powMod a e m
    told fun _ => s!"{a} ^ {e} mod {m} = {r}"
    h := bool (nat h r) (r == powModBySquares a e m)
  return h
/-- Integers with each sign, at the borders of a boxed one, of a word and of two. -/
def anInteger : M Int := do
  let n ← match ← below 4 with
    | 0 => beside (2 ^ (← pick #[0, 31, 32, 63, 64, 127, 128, 191, 192]))
    | 1 => below 300
    | _ => bits (1 + (← below 300))
  return signed n ((← below 2) == 0)
def integers (told : (Unit → String) → BaseIO Unit) : M UInt64 := do
  let mut h := 0
  for _ in [0:12] do
    let (i, j) := (← anInteger, ← anInteger)
    let j := match ← below 6 with | 0 => i | 1 => -i | 2 => i + 1 | 3 => -i - 1 | _ => j
    let k ← below 300
    told fun _ => s!"{i} {j} {k}"
    for r in [i + j, i - j, i * j, i / j, i % j, i.tdiv j, i.tmod j, i.fdiv j, i.fmod j, i.bdiv j.natAbs, i.bmod j.natAbs, -i, i >>> k, i <<< k,
        i ^ (k % 5), min i j, max i j, i.toNat, i.natAbs] do h := int h r
    for r in [decide (i < j), decide (i ≤ j), i == j, decide (i ∣ j), compare i j == .lt, i.natAbs.testBit k] do h := bool h r
    h := mix (nat (nat h i.natAbs.log2) i.natAbs.sqrt) (hash (toString i))
    -- as a machine's numbers
    h := mix h (hash ((i.toInt64.toUInt64, i.toInt32.toUInt32), (i.toInt16.toUInt16, i.toInt8.toUInt8), (i.natAbs.toUInt64, i.natAbs.toUInt32)))
  return h
def widths : Array Nat := #[0, 1, 2, 7, 8, 9, 31, 32, 33, 62, 63, 64, 65, 66, 127, 128, 129, 191, 192, 193, 256, 257, 512, 640]
def aWidth : M Nat := do if (← below 4) == 0 then below 700 else pick widths
/-- `w` bits: few, or all but few, a run of them, the sign with what's beside it, or any. -/
def aVector (w : Nat) : M (BitVec w) := do
  let n ← match ← below 7 with
    | 0 => below 4
    | 1 => pure (2 ^ w - 1 - (← below 4))
    | 2 => beside (2 ^ w / 2)
    | 3 => beside (2 ^ (← below (w + 1)))
    | 4 => pure ((2 ^ (← below (w + 1)) - 1) * 2 ^ (← below (w + 1)))
    | 5 => pure (uniform (← word).toNat (w / 64 + 1))
    | _ => bits w
  return BitVec.ofNat w n
/-- How far to shift: whole limbs, about the width, or any. -/
def aShift (w : Nat) : M Nat := do
  match ← below 4 with
  | 0 => return 64 * (← below 12) + (← below 3)
  | 1 => return w + 2 - (← below 5)
  | 2 => return 0
  | _ => below (w + 1)
def vectors (told : (Unit → String) → BaseIO Unit) : M UInt64 := do
  let mut h := 0
  for _ in [0:6] do
    let (w, v) := (← aWidth, ← aWidth)
    let (x, y, z) := (← aVector w, ← aVector w, ← aVector v)
    let y := if (← below 5) == 0 then x else y
    let (n, s, i) := (← aShift w, ← aShift w, ← anInteger)
    told fun _ => s!"{x} {y} {z} {n} {s} {i}"
    for r in [x + y, x - y, x * y, x / y, x % y, -x, ~~~x, x &&& y, x ||| y, x ^^^ y, x.sdiv y, x.srem y, x.smod y, x.smtUDiv y, x.smtSDiv y,
        x <<< n, x >>> n, x.sshiftRight n, x >>> z, x.sshiftRight' z, x.rotateLeft n, x.rotateRight n, x.reverse, x.abs, x.shiftConcat (n % 2 == 0),
        x.clz, BitVec.ofInt w i, BitVec.ofNat w i.natAbs, BitVec.fill w (n % 2 == 0), BitVec.twoPow w n, z.setWidth w, z.signExtend w] do
      h := nat h r.toNat
    for r in [(x.extractLsb' n s).toNat, (x.extractLsb s n).toNat, (x ++ z).toNat, (x.replicate (n % 5)).toNat, (x.cons (s % 2 == 0)).toNat,
        (x.concat (s % 2 == 0)).toNat] do h := nat h r
    h := int (int h x.toInt) y.toInt
    for r in [x.getLsbD n, x.getMsbD n, x.msb, x.ult y, x.ule y, x.slt y, x.sle y, x == y, x.uaddOverflow y, x.saddOverflow y, x.usubOverflow y,
        x.ssubOverflow y, x.umulOverflow y, x.smulOverflow y] do h := bool h r
    h := mix h (hash x)
  return h

/-! ## `Meta` -/

def asked (told : (Unit → String) → BaseIO Unit) : StateRefT UInt64 MetaM UInt64 := do
  let of {α} (x : M α) : StateRefT UInt64 MetaM α := do
    let (a, s) ← x.run (← get)
    set s
    return a
  let ctx ← Simp.mkContext (simpTheorems := #[← getSimpTheorems]) (congrTheorems := ← getSimpCongrTheorems)
  let procs := #[← Simp.getSimprocs]
  let mut h := 0
  for _ in [0:3] do
    let ((a, b), (i, j), w, k) := (← of aPair, (← of anInteger, ← of anInteger), ← of aWidth, ← of (below 11))
    let (x, y, n) := (← of (aVector w), ← of (aVector w), ← of (aShift w))
    let nats := [``Nat.add, ``Nat.sub, ``Nat.mul, ``Nat.div, ``Nat.mod, ``Nat.gcd, ``Nat.land, ``Nat.lor, ``Nat.xor, ``Nat.beq, ``Nat.ble]
    let e := two nats[k]! (lit a) (lit b)
    let r ← whnf e
    let (shown, its) := (← ppExpr e, ← ppExpr r)
    told fun _ => s!"{shown}: {its}"
    h := mix h (hash (toString r))
    if let some v := r.rawNatLit? then h := bool (bool h (← isDefEq e (mkNatLit v))) (← isDefEq e (mkNatLit (v + 1)))
    let binary := [``HAdd.hAdd, ``HSub.hSub, ``HMul.hMul, ``HDiv.hDiv, ``HMod.hMod, ``LT.lt, ``LE.le, ``Eq]
    let vectors := [``BitVec.sdiv, ``BitVec.smod, ``BitVec.srem, ``BitVec.slt, ``BitVec.sle, ``BitVec.ult]
    let shifts := [``HShiftLeft.hShiftLeft, ``HShiftRight.hShiftRight, ``BitVec.sshiftRight, ``BitVec.rotateLeft, ``BitVec.rotateRight, ``BitVec.getLsbD]
    let f := binary[k % 8]!
    for (f, args) in [(f, #[toExpr a, toExpr b]), (f, #[toExpr i, toExpr j]), (f, #[toExpr x, toExpr y]), (vectors[k % 6]!, #[toExpr x, toExpr y]),
        (shifts[k % 6]!, #[toExpr x, mkNatLit n])] do
      let e ← mkAppM f args
      let (r, _) ← simp e ctx procs
      let (shown, its) := (← ppExpr e, ← ppExpr r.expr)
      told fun _ => s!"{shown}: {its}"
      h := mix h (hash (toString r.expr))
  return h

run_meta do
  let env ← getEnv
  let num (n : String) (d : Nat) : IO Nat := return ((← IO.getEnv n).bind (·.toNat?)).getD d
  let is (n : String) : IO Bool := return (← IO.getEnv n).isSome
  let first ← num "KERNEL_FUZZ_SEED" 1
  let count ← num "KERNEL_FUZZ_COUNT" 100
  -- (a long number takes long to write)
  let told : (Unit → String) → BaseIO Unit := if ← is "KERNEL_FUZZ_SHOW" then fun s => discard (IO.println s!"  {s ()}").toBaseIO else fun _ => pure ()
  let (long, back) := (← is "KERNEL_FUZZ_PRODUCTS", ← is "KERNEL_FUZZ_DIVISIONS")
  let (small, code, asks) := (← is "KERNEL_FUZZ_GCDS", ← is "KERNEL_FUZZ_COMPILED", ← is "KERNEL_FUZZ_META")
  for i in [first : first + count] do
    let kernels : M UInt64 := do
      let mut h := 0
      if long then h := mix h (← products env told)
      if back then h := mix h (← divisions env told)
      if small then h := mix h (← gcds env told)
      if code then h := mix (mix (mix (mix h (← text told)) (← powers told)) (← integers told)) (← vectors told)
      return h
    let (h, s) ← kernels.run (i.toUInt64 * 0xd1342543de82ef95 + 1)
    let h ← if asks then mix h <$> (asked told).run' s else pure h
    IO.println s!"{i}: accept {h}"
end Numbers

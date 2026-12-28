import Lean.Meta.Tactic.Grind.Arith.Linear.Util
/-!
How many objects Lean's own compiled functions make of numbers, in `Rat`'s operators and in `grind`'s and `simp`'s polynomials: a number that has no room in a pointer is one, and each
counts as a heartbeat (`numbers_count_as_in_stock_lean`, slean-init). A line for each two of the numbers and polynomials below. Beside a number's objects a function makes those of its
result: a `Rat`, or a cell for each term that it writes anew. Their number is said here by hand and taken off.
-/

/-- `f ()`, made where this stands: a call that may have an effect isn't moved behind the counter's second reading, as the compiler of Lean 4.33.1 and 4.34.1 does with `f ()` itself. -/
@[noinline] def made {α : Type} (f : Unit → α) : IO α := return f ()

/-- What `f` takes in heartbeats, and whoever calls it. (Compiled code can make something for the first call alone, so the least of two.) -/
@[noinline] def counted {α : Type} (f : Unit → α) (use : α → Bool) : IO Nat := do
  let mut least := none
  for _ in [0:2] do
    let before ← IO.getNumHeartbeats
    let r ← made f
    let after ← IO.getNumHeartbeats
    if use r then IO.println "(so that the result is made)"
    least := some (min (after - before) (least.getD (after - before)))
  return least.getD 0

/-- What `f` takes in heartbeats, without the `cells` that aren't numbers. -/
@[noinline] def took {α : Type} (cells : Nat) (f : Unit → α) (use : α → Bool) : IO String := do
  let ofNothing ← counted (fun _ => ()) (fun _ => false)
  return s!"{(← counted f use) - ofNothing - cells}"

def ofRat (q : Rat) : Bool := q.den == 0
def ofInt (n : Int) : Bool := n == 123456789
def ofNat (n : Nat) : Bool := n == 123456789

/-- `a < b`. (An instance that's named in a function is made where the function is, in Lean 4.34.1's compiled code.) -/
@[noinline] def less (a b : Rat) : Bool := decide (a < b)

def numerators : List Int := [0, 1, -1, 7, 2 ^ 31 - 1, 2 ^ 31, -2 ^ 31, -2 ^ 31 - 1, 2 ^ 63 - 1, 2 ^ 63, -2 ^ 63 - 1, 3 ^ 90, -7 ^ 60]
def denominators : List Nat := [1, 6, 2 ^ 31, 2 ^ 63 - 1, 2 ^ 63, 5 * 2 ^ 80]

/-- `a < b`. (An instance that's named in a function is made where the function is, in Lean 4.34.1's compiled code.) -/
@[noinline] def less (a b : Rat) : Bool := decide (a < b)

def rationals : IO Unit := do
  let all := numerators.flatMap fun n => denominators.map (mkRat n)
  for a in all do
    IO.println s!"{a}: {← took 1 (fun _ => -a) ofRat} {← took (if a.num = 0 then 0 else 1) (fun _ => a.inv) ofRat} {← took 0 (fun _ => a.floor) ofInt} \
      {← took 0 (fun _ => a.ceil) ofInt}"
    for b in all do
      IO.println s!"{a}, {b}: {← took 1 (fun _ => a + b) ofRat} {← took 1 (fun _ => a - b) ofRat} {← took 1 (fun _ => a * b) ofRat} {← took 1 (fun _ => a / b) ofRat} \
        {← took 0 (fun _ => less a b) (fun _ => false)}"

abbrev Terms := List (Int × Nat)

/-- The cells of `combine`, which stops at the end of either side; and what's left of both then. -/
def merged : Terms → Terms → Nat × Nat
  | (k, x) :: p, (l, y) :: q =>
    if x = y then let (n, m) := merged p q; (n + if k + l = 0 then 0 else 1, m)
    else if y < x then let (n, m) := merged p ((l, y) :: q); (n + 1, m)
    else let (n, m) := merged ((k, x) :: p) q; (n + 1, m)
  | p, q => (0, p.length + q.length)
termination_by p q => p.length + q.length

/-- The cells of `insert k v`. -/
def inserted (k : Int) (v : Nat) : Terms → Nat
  | [] => 1
  | (l, w) :: p => if w < v then 1 else if w = v then if k + l = 0 then 0 else 1 else inserted k v p + 1

def coefficients : Array Int := #[1, -1, 2, -3, 2 ^ 31 - 1, 2 ^ 31, -2 ^ 31, -2 ^ 31 - 1, 2 ^ 63 - 1, -2 ^ 63, 2 ^ 63, 3 ^ 50, -5 ^ 40, 2 ^ 100, -2 ^ 100]

/-- The next number at random, as `slean_base::random` has it (SplitMix64). -/
def next (s : UInt64) : UInt64 × Nat :=
  let s := s + 0x9e3779b97f4a7c15
  let z := (s ^^^ (s >>> 30)) * 0xbf58476d1ce4e5b9
  let z := (z ^^^ (z >>> 27)) * 0x94d049bb133111eb
  (s, (z ^^^ (z >>> 31)).toNat)

def coefficient (s : UInt64) : UInt64 × Int := let (s, n) := next s; (s, coefficients[n % coefficients.size]!)

def terms (s : UInt64) : UInt64 × Terms := Id.run do
  let (s, n) := next s
  let mut (s, x, all) := (s, 12, [])
  for _ in [0:n % 6] do
    let (s1, k) := coefficient s
    let (s2, d) := next s1
    x := x - 1 - d % 2
    (s, all) := (s2, (k, x) :: all)
  return (s, all.reverse)

def polynomials : IO Unit := do
  let mut s : UInt64 := 4711
  for _ in [0:1000] do
    let (s1, a) := terms s
    let (s2, b) := terms s1
    let (s3, k) := coefficient s2
    let (s4, l) := coefficient s3
    let (s5, c) := coefficient s4
    let (s6, d) := coefficient s5
    s := s6
    IO.println s!"{a} {b} {k} {l} {c} {d}"
    let (n, m, (both, left)) := (a.length, b.length, merged a b)
    let of (a : Terms) := a.foldr (fun (k, x) p => Lean.Grind.Linarith.Poly.add k x p) .nil
    let (p, q) := (of a, of b)
    let use (p : Lean.Grind.Linarith.Poly) := p.coeff 5 == 123456789
    IO.println s!"{← took (n + m) (fun _ => (p.mul k).combine (q.mul l)) use} {← took n (fun _ => p.mul k) use} {← took both (fun _ => p.combine q) use} \
      {← took (inserted k 5 a) (fun _ => p.insert k 5) use} {← took n (fun _ => p.div l) use} {← took 0 (fun _ => p.gcdCoeffs) ofNat}"
    let of (a : Terms) (c : Int) := a.foldr (fun (k, x) p => Int.Internal.Linear.Poly.add k x p) (.num c)
    let (p, q) := (of a c, of b d)
    let use (p : Int.Internal.Linear.Poly) := p.coeff 5 == 123456789
    IO.println s!"{← took (n + m + 2) (fun _ => (p.mul k).combine (q.mul l)) use} {← took (n + 1) (fun _ => p.mul k) use} {← took (both + left + 1) (fun _ => p.combine q) use} \
      {← took (inserted k 5 a) (fun _ => p.insert k 5) use} {← took (n + 1) (fun _ => p.div l) use} {← took 0 (fun _ => p.gcdCoeffs l) ofInt} \
      {← took (n + 1) (fun _ => p.addConst k) use} {← took 0 (fun _ => p.isUnsatDvd l) (fun _ => false)} {← took 0 (fun _ => Int.Internal.Linear.cdiv k l) ofInt}"

def main : IO Unit := do
  rationals
  polynomials

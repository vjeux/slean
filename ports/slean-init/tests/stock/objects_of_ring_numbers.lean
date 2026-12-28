import Lean.Meta.Sym.Arith.Poly
import Init.Grind.Ring.FieldSolver
/-!
How many objects Lean's own compiled functions make of the coefficients in `grind`'s polynomials of a ring (`numbers_of_a_ring_count_as_in_stock_lean`, slean-init): one that has no room
in a pointer counts as a heartbeat each time that it's made. Each operation runs twice, on small coefficients and on the same ones scaled. It takes the same steps on both and makes the
same cells, so what the second run takes more is its numbers. (That's why no factor is 1, every scale is above 0 and none a multiple of 5, by which some operations here divide, and a
characteristic is scaled with the coefficients.) Of some operations the first run's whole count is compared, too: the cells that they make of polynomials that somebody else holds.
-/
open Lean.Grind.CommRing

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

/-- What `f` takes in heartbeats. -/
@[noinline] def took {α : Type} (f : Unit → α) (use : α → Bool) : IO Nat := do
  let ofNothing ← counted (fun _ => ()) (fun _ => false)
  return (← counted f use) - ofNothing

/-- The next number at random, as `slean_base::random` has it (SplitMix64). -/
def next (s : UInt64) : UInt64 × Nat :=
  let s := s + 0x9e3779b97f4a7c15
  let z := (s ^^^ (s >>> 30)) * 0xbf58476d1ce4e5b9
  let z := (z ^^^ (z >>> 27)) * 0x94d049bb133111eb
  (s, (z ^^^ (z >>> 31)).toNat)

abbrev Gen := StateM UInt64
def pick {α : Type} [Inhabited α] (all : Array α) : Gen α := modifyGet fun s => let (s, n) := next s; (all[n % all.size]!, s)

def power (x k : Nat) (m : Mon) : Mon := .mult { x, k } m
def mons : Array Mon := #[power 0 2 (power 1 1 .unit), power 0 1 (power 1 1 (power 2 1 .unit)), power 1 3 .unit, power 0 1 (power 2 1 .unit), power 1 2 .unit, power 0 1 .unit,
  power 1 1 .unit, power 2 1 .unit].qsort fun a b => a.grevlex b == .gt

/-- Terms in their order, and a constant. -/
structure Small where
  terms : List (Int × Mon)
  constant : Int
deriving Inhabited

def small : Gen Small := do
  let mut terms := []
  for m in mons do
    if (← pick #[true, false]) then terms := (← pick #[1, -1, 2, -2, 3, 4, 5, -5, 6, -7, 9], m) :: terms
  return { terms := terms.reverse, constant := ← pick #[0, 2, -2, 3, -3, 5, -6, 9] }

def Small.by (p : Small) (b : Int) : Poly := p.terms.foldr (fun (k, m) p => .add (b * k) m p) (.num (b * p.constant))

def scales : Array Int := #[1, 2 ^ 27, 2 ^ 29, 2 ^ 31 - 1, 2 ^ 31, 2 ^ 62, 2 ^ 63 - 1, 2 ^ 63, 2 ^ 64, 3 ^ 50, 2 ^ 100]

def ofPoly (p : Poly) : Bool := p.length == 123456789

/-- The operations on `p` and `q` by `b`, and on `k` by `d`. -/
def all (p q : Small) (k : Int) (m : Mon) (c : Nat) (b d : Int) : IO (Array Nat) := do
  let (pb, qb, pd, qd, bk, dk, c) := (p.by b, q.by b, p.by d, q.by d, b * k, d * k, c * b.toNat)
  let positive := { p with terms := p.terms.map fun (k, m) => (k.natAbs, m), constant := p.constant.natAbs : Small }.by 1
  let e := p.terms.foldl (fun e (k, m) => if k = 1 then e else .sub e (.mul (.num (b * k)) (match m with | .mult p _ => .pow (.var p.x) p.k | .unit => .num 0))) (.num (b * p.constant))
  let mut r := #[]
  for f in [fun _ => pb.combine qb, fun _ => pb.combineC qb c, fun _ => pb.addConst bk, fun _ => pb.addConstC bk c, fun _ => pb.insert bk m, fun _ => pb.insertC bk m c,
      fun _ => pb.mulConst dk, fun _ => pb.mulConstC k c, fun _ => pb.mulMon dk m, fun _ => pb.mulMonC k m c, fun _ => pb.mulMon_nc dk m, fun _ => pb.mulMonC_nc k m c,
      fun _ => pb.mul qd, fun _ => positive.mulC qb c, fun _ => pb.mul_nc qd, fun _ => pb.pow 3, fun _ => pd.divConst bk, fun _ => pb.normEq0 c, fun _ => (pb.spol qb).spol,
      fun _ => (pb.spol qb (some c)).spol, fun _ => pb.cancelVar 5 1, fun _ => e.toPoly, fun _ => e.toPoly_nc, fun _ => (Expr.pow e 2).toPoly, fun _ => (pb.toPolyQ [(1, 5)] []).num] do
    r := r.push (← took f ofPoly)
  return r.push (← took (fun _ => pb.gcdCoeffs) (· == 123456789))

/-- The operations whose whole counts are compared, too. -/
def whole : List Nat := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 16, 17]

def main : IO Unit := do
  let mut s : UInt64 := 815
  for _ in [0:2000] do
    let ((p, q, k, m, c, b, d), s') := (do
      let (p, q) := (← small, ← small)
      return (p, q, ← pick #[2, -1, -2, 3, 5, -6, 9], ← pick mons, ← pick #[11, 12, 13, 25, 30], ← pick scales, ← pick scales) : Gen _).run s
    s := s'
    let (few, more) := (← all p q k m c 1 1, ← all p q k m c b d)
    IO.println s!"{p.terms.map (·.1)} {p.constant} {q.terms.map (·.1)} {q.constant} {k} {c} {b} {d}: {(more.zip few).toList.map fun (a, b) => (a : Int) - b} {whole.map (few[·]!)}"

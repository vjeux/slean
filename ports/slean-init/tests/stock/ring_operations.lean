import Init.Grind.Ring.CommSemiringAdapter
import Init.Grind.Ring.FieldSolver
import Lean.Meta.Sym.Arith.Poly
/-!
What Lean's own functions on `grind`'s monomials and polynomials of a ring give (`operations_of_a_ring_as_in_stock_lean`, slean-init), on 1,000 pairs at random: in order or not, with a
variable twice, an exponent or a coefficient that's 0, and with variables, exponents and coefficients past a word; without a characteristic and with one; and those that stop after a
number of steps, with few of them.
-/
open Lean.Grind.CommRing

/-- The next number at random, as `slean_base::random` has it (SplitMix64). -/
def next (s : UInt64) : UInt64 × Nat :=
  let s := s + 0x9e3779b97f4a7c15
  let z := (s ^^^ (s >>> 30)) * 0xbf58476d1ce4e5b9
  let z := (z ^^^ (z >>> 27)) * 0x94d049bb133111eb
  (s, (z ^^^ (z >>> 31)).toNat)

abbrev Gen := StateM UInt64
def below (n : Nat) : Gen Nat := modifyGet fun s => let (s, k) := next s; (k % n, s)
def pick {α : Type} [Inhabited α] (all : Array α) : Gen α := return all[← below all.size]!

def variable_ : Gen Nat := do
  if (← below 40) == 0 then return 2 ^ 32 - 1 + (← below 3)
  if (← below 60) == 0 then return 2 ^ 64 + (← below 3)
  below 5
def exponent : Gen Nat := do
  if (← below 40) == 0 then return 2 ^ 32 - 2 + (← below 4)
  if (← below 60) == 0 then return 2 ^ 64 + (← below 2)
  below 4
def coefficient : Gen Int := do
  if (← below 25) == 0 then pick #[2 ^ 64, -2 ^ 64, 2 ^ 63, -2 ^ 63, 2 ^ 31, -2 ^ 31, 3 * 2 ^ 70, 2 ^ 62 + 1]
  else return Int.ofNat (← below 13) - 6

/-- Up to four powers, by their variables or as they come. -/
def monomial : Gen Mon := do
  let sorted := (← below 5) != 0
  let mut powers : Array Power := #[]
  for _ in [0:← below 5] do
    let x ← variable_
    powers := powers.push ⟨x, ← exponent⟩
  if sorted then
    powers := powers.qsort fun p q => p.x < q.x || p.x == q.x && p.k < q.k
    powers := powers.foldl (init := #[]) fun all p => if all.back?.any (·.x == p.x) || p.k == 0 then all else all.push p
  return powers.foldr (init := .unit) .mult

/-- Up to six terms, the larger ones first or as they come. -/
def polynomial : Gen Poly := do
  let sorted := (← below 5) != 0
  let last ← if (← below 3) == 0 then pure 0 else coefficient
  let mut terms : Array (Int × Mon) := #[]
  for _ in [0:← below 7] do
    let k ← coefficient
    terms := terms.push (k, ← monomial)
  if sorted then return terms.foldl (init := .num last) fun p (k, m) => p.insert k m
  return terms.foldr (init := .num last) fun (k, m) p => .add k m p

partial def expression (depth : Nat) : Gen Expr := do
  let stops := (← below 5) == 0
  if depth == 0 || stops then
    match ← below 4 with
    | 0 => return .num (← coefficient)
    | 1 => return .natCast (← below 9)
    | 2 => return .intCast (← coefficient)
    | _ => return .var (← variable_)
  let a ← expression (depth - 1)
  match ← below 6 with
  | 0 => return .neg a
  | 1 => return .sub a (← expression (depth - 1))
  | 2 | 3 => return .add a (← expression (depth - 1))
  | 4 => return .mul a (← expression (depth - 1))
  | _ => return .pow a (← below 4)

def mon : Mon → String
  | .unit => "1"
  | .mult p m => s!"{p.x}^{p.k}.{mon m}"
def poly : Poly → String
  | .num k => toString k
  | .add k m p => s!"{k}*{mon m} + {poly p}"
def order : Ordering → String | .lt => "<" | .eq => "=" | .gt => ">"
def spol (r : SPolResult) : String := s!"{poly r.spol} by {r.k₁}*{mon r.m₁}, {r.k₂}*{mon r.m₂}"
def quotient (q : PolyQ) : String := s!"{poly q.num} / {q.den}"

def answers (m n : Mon) (p q : Poly) (e : Expr) (x y fuel c : Nat) (k : Int) : List (String × String) :=
  -- (a number to the power of a degree)
  let low := p.maxDegreeOf x < 40
  [("m", mon m), ("n", mon n), ("p", poly p), ("q", poly q), ("mul", mon (m.mul n)), ("mul.go", mon (Mon.mul.go fuel m n)), ("mulPow", mon (m.mulPow ⟨x, fuel⟩)),
   ("mul_nc", mon (m.mul_nc n)), ("degree", toString m.degree), ("revlex", order (m.revlex n)), ("grevlex", order (m.grevlex n)), ("sharesVar", toString (m.sharesVar n)),
   ("lcm", mon (m.lcm n)), ("divides", toString (m.divides n)), ("div", mon (m.div n)), ("div of a product", mon ((m.mul n).div n)), ("size", toString m.size),
   ("degreeOf", toString (m.degreeOf x)), ("cancelVar of a monomial", mon (m.cancelVar x)), ("ofMon", poly (.ofMon m)), ("isSorted", toString p.isSorted),
   ("addConst", poly (p.addConst k)), ("addConstC", poly (p.addConstC k c)), ("insert", poly (p.insert k m)), ("insertC", poly (p.insertC k m c)),
   ("mulConst", poly (p.mulConst k)), ("mulConstC", poly (p.mulConstC k c)), ("mulMon", poly (p.mulMon k m)), ("mulMonC", poly (p.mulMonC k m c)),
   ("mulMon_nc", poly (p.mulMon_nc k m)), ("mulMonC_nc", poly (p.mulMonC_nc k m c)), ("combine", poly (p.combine q)), ("combineC", poly (p.combineC q c)),
   ("combine.go", poly (Poly.combine.go fuel p q)), ("mul.go of polynomials", poly (Poly.mul.go p q p)), ("mulC", poly (p.mulC q c)),
   ("mul_nc.go", poly (Poly.mul_nc.go p q p)), ("mulC_nc", poly (p.mulC_nc q c)), ("pow", poly (p.pow (fuel % 4))), ("powC", poly (p.powC (fuel % 4) c)),
   ("pow_nc", poly (p.pow_nc (fuel % 4))), ("powC_nc", poly (p.powC_nc (fuel % 4) c)), ("toPoly", poly e.toPoly), ("toPolyC", poly (e.toPolyC c)),
   ("toPoly_nc", poly e.toPoly_nc), ("toPolyC_nc", poly (e.toPolyC_nc c)), ("toPolyS", poly e.toPolyS), ("toPolyS_nc", poly e.toPolyS_nc), ("cancelVar", if low then poly (p.cancelVar k x) else ""),
   ("gcdCoeffs", toString p.gcdCoeffs), ("divConst", poly (p.divConst k)), ("maxDegreeOf", toString (p.maxDegreeOf x)), ("normEq0", poly (p.normEq0 c)), ("spol", spol (p.spol q)),
   ("spol with a characteristic", spol (p.spol q (some c))), ("degree of a polynomial", toString p.degree), ("length", toString p.length), ("p.divides m", toString (p.divides m)),
   ("lc", toString p.lc), ("lm", mon p.lm), ("isZero", toString p.isZero), ("getConst", toString p.getConst), ("checkCoeffs", toString p.checkCoeffs),
   ("checkNoUnitMon", toString p.checkNoUnitMon), ("cancelInvs", poly (p.cancelInvs [(x, y), (y, fuel)])),
   ("toPolyQ", if low then quotient (p.toPolyQ [(x, fuel)] [(y, x)]) else ""), ("==", toString (p == q || m == n))]

def main : IO Unit := do
  let mut s : UInt64 := 20261228
  for i in [0:1000] do
    let make : Gen (List (String × String)) := do
      let p ← polynomial
      let q ← polynomial
      let m ← monomial
      let n ← monomial
      let e ← expression 3
      -- (often two that have much in common)
      let (less, more) := (← below 4, ← below 4)
      let q := if less == 0 then p.mulConst (-1) |>.combine q else q
      let n := if more == 0 then m.mul n else n
      let x ← variable_
      let y ← variable_
      let fuel ← below 9
      let c ← pick #[1, 2, 3, 4, 6, 12, 2 ^ 32, 2 ^ 64 + 13]
      return answers m n p q e x y fuel c (← coefficient)
    let (all, s') := make.run s
    s := s'
    for (what, a) in all do IO.println s!"{i} {what}: {a}"

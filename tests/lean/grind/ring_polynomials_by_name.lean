import Lean
/-!
spec 027 FR82: every function of Lean's on `grind`'s monomials and polynomials of a ring, called by name on 3,000 pairs of random ones: in
order or not, with a variable twice, an exponent or a coefficient that's 0, and with variables, exponents and coefficients past a word;
without a characteristic and with one; and those that stop after a number of steps, with few of them. Of each function the results'
hashes are printed, 200 pairs to a line, and the results themselves for the first pairs.
-/
open Lean Grind CommRing

/-- Numbers from a seed, the same on each run. -/
abbrev Dice := StateM UInt64
def below (n : Nat) : Dice Nat := modifyGet fun (s : UInt64) =>
  let next : UInt64 := s * 6364136223846793005 + 1442695040888963407
  ((next >>> 33).toNat % n, next)
def oneOf {α : Type} [Inhabited α] (all : Array α) : Dice α := return all[← below all.size]!

def variable_ : Dice Nat := do
  if (← below 40) == 0 then return 2 ^ 32 - 1 + (← below 3)
  if (← below 60) == 0 then return 2 ^ 64 + (← below 3)
  below 5
def exponent : Dice Nat := do
  if (← below 40) == 0 then return 2 ^ 32 - 2 + (← below 4)
  if (← below 60) == 0 then return 2 ^ 64 + (← below 2)
  below 4
def coefficient : Dice Int := do
  if (← below 25) == 0 then return (← oneOf #[2 ^ 64, -2 ^ 64, 2 ^ 63, -2 ^ 63, 2 ^ 31, -2 ^ 31, 3 * 2 ^ 70, 2 ^ 62 + 1])
  return Int.ofNat (← below 13) - 6

/-- Up to four powers, in the order of their variables or as they come. -/
def monomial : Dice Mon := do
  let sorted := (← below 5) != 0
  let mut powers : Array Power := #[]
  for _ in [0:← below 5] do powers := powers.push ⟨← variable_, ← exponent⟩
  if sorted then
    powers := powers.qsort fun p q => p.x < q.x
    powers := powers.foldl (init := #[]) fun all p => if all.back?.any (·.x == p.x) || p.k == 0 then all else all.push p
  return powers.foldr (init := .unit) .mult

/-- Up to six terms, the larger ones first or as they come. -/
def polynomial : Dice Poly := do
  let sorted := (← below 5) != 0
  let end_ ← if (← below 3) == 0 then pure 0 else coefficient
  let mut terms : Array (Int × Mon) := #[]
  for _ in [0:← below 7] do terms := terms.push (← coefficient, ← monomial)
  if sorted then return terms.foldl (init := .num end_) fun p (k, m) => p.insert k m
  return terms.foldr (init := .num end_) fun (k, m) p => .add k m p

partial def expression (depth : Nat) : Dice CommRing.Expr := do
  if depth == 0 || (← below 5) == 0 then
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

section
def mon : Mon → String
  | .unit => "1"
  | .mult p m => s!"{p.x}^{p.k}.{mon m}"
def poly : Poly → String
  | .num k => toString k
  | .add k m p => s!"{k}*{mon m} + {poly p}"
def order : Ordering → String | .lt => "<" | .eq => "=" | .gt => ">"
def spol (r : SPolResult) : String := s!"{poly r.spol} by {r.k₁}*{mon r.m₁}, {r.k₂}*{mon r.m₂}"

/-- What two monomials, two polynomials, an expression and some numbers give, by each function's name. -/
def answers (m n : Mon) (p q : Poly) (e f : CommRing.Expr) (x fuel c : Nat) (k : Int) : List (String × String) :=
  let pw : Power := ⟨x, fuel⟩
  let small (p : Poly) : Bool := p.degree < 40
  [("varLt", toString (pw.varLt ⟨fuel, x⟩)), ("Power.revlex", order (pw.revlex ⟨x, c⟩)), ("Mon.ofVar", mon (.ofVar x)),
   ("Mon.concat", mon (m.concat n)), ("mulPow", mon (m.mulPow pw)), ("mulPow_nc", mon (m.mulPow_nc pw)), ("Mon.length", toString m.length),
   ("Mon.mul", mon (m.mul n)), ("Mon.mul.go", mon (Mon.mul.go fuel m n)), ("Mon.mul_nc", mon (m.mul_nc n)), ("Mon.degree", toString m.degree),
   ("revlexWF", order (m.revlexWF n)), ("revlexFuel", order (m.revlexFuel fuel n)), ("revlex", order (m.revlex n)),
   ("grevlex", order (m.grevlex n)), ("sharesVar", toString (m.sharesVar n)), ("lcm", mon (m.lcm n)), ("divides", toString (m.divides n)),
   ("div", mon (m.div n)), ("div of a product", mon ((m.mul n).div n)), ("coprime", toString (m.coprime n)), ("Mon.size", toString m.size),
   ("degreeOf", toString (m.degreeOf x)), ("Mon.cancelVar", mon (m.cancelVar x)),
   ("ofMon", poly (.ofMon m)), ("ofVar", poly (.ofVar x)), ("isSorted", toString p.isSorted), ("addConst", poly (p.addConst k)),
   ("addConst.go", poly (Poly.addConst.go k p)), ("insert", poly (p.insert k m)), ("insert.go", poly (Poly.insert.go k m p)),
   ("Poly.concat", poly (p.concat q)), ("mulConst", poly (p.mulConst k)), ("mulConst.go", poly (Poly.mulConst.go k p)),
   ("mulMon", poly (p.mulMon k m)), ("mulMon.go", poly (Poly.mulMon.go k m p)), ("mulMon_nc", poly (p.mulMon_nc k m)),
   ("mulMon_nc.go", poly (Poly.mulMon_nc.go k m p q)), ("combine", poly (p.combine q)), ("combine.go", poly (Poly.combine.go fuel p q)),
   ("mul", poly (p.mul q)), ("mul.go", poly (Poly.mul.go p q p)), ("mul_nc", poly (p.mul_nc q)), ("mul_nc.go", poly (Poly.mul_nc.go p q p)),
   ("pow", poly (p.pow (fuel % 4))), ("pow_nc", poly (p.pow_nc (fuel % 4))), ("toPoly", poly e.toPoly), ("toPoly_nc", poly e.toPoly_nc),
   ("cancelVar'", if p.maxDegreeOf x < 40 then poly (Poly.cancelVar' k x p q) else ""),
   ("cancelVar", if p.maxDegreeOf x < 40 then poly (p.cancelVar k x) else ""), ("gcdCoeffs", toString p.gcdCoeffs),
   ("gcdCoeffs.go", toString (Poly.gcdCoeffs.go p c)), ("divConst", poly (p.divConst k)), ("maxDegreeOf", toString (p.maxDegreeOf x)),
   ("maxDegreeOf.go", toString (Poly.maxDegreeOf.go x p fuel)), ("normEq0", poly (p.normEq0 c)),
   ("addConstC", poly (p.addConstC k c)), ("insertC", poly (p.insertC k m c)), ("insertC.go", poly (Poly.insertC.go m c k p)),
   ("mulConstC", poly (p.mulConstC k c)), ("mulConstC.go", poly (Poly.mulConstC.go k c p)), ("mulMonC", poly (p.mulMonC k m c)),
   ("mulMonC.go", poly (Poly.mulMonC.go k m c p)), ("mulMonC_nc", poly (p.mulMonC_nc k m c)),
   ("mulMonC_nc.go", poly (Poly.mulMonC_nc.go k m c p q)), ("combineC", poly (p.combineC q c)), ("mulC", poly (p.mulC q c)),
   ("mulC.go", poly (Poly.mulC.go p c q p)), ("mulC_nc", poly (p.mulC_nc q c)), ("mulC_nc.go", poly (Poly.mulC_nc.go p c q p)),
   ("powC", poly (p.powC (fuel % 4) c)), ("powC_nc", poly (p.powC_nc (fuel % 4) c)), ("toPolyC", poly (e.toPolyC c)),
   ("toPolyC_nc", poly (e.toPolyC_nc c)), ("mulConst'", poly (p.mulConst' k (some c))), ("mulMon'", poly (p.mulMon' k m (some c))),
   ("combine'", poly (p.combine' q none)), ("spol", spol (p.spol q)), ("spol with a characteristic", spol (p.spol q (some c))),
   ("Poly.degree", toString p.degree), ("numTerms", toString p.numTerms),
   ("Poly.divides", toString (p.divides m)), ("lc", toString p.lc), ("lm", mon p.lm), ("isZero", toString p.isZero),
   ("getConst", toString p.getConst), ("checkCoeffs", toString p.checkCoeffs), ("checkNoUnitMon", toString p.checkNoUnitMon),
   ("Poly.size", toString p.size), ("Poly.length", toString p.length), ("toExpr", if small p then poly p.toExpr.toPoly else ""),
   ("sum of expressions", poly (CommRing.Expr.toPoly (.add e (.neg f)))), ("==", toString (p == q || m == n)), ("hash", toString (hash p + hash m))]

#eval show IO Unit from do
  let mut seed : UInt64 := 20261227
  let mut names : Array String := #[]
  let mut hashes : Array (Array UInt64) := #[]
  for i in [0:3000] do
    let make : Dice (List (String × String)) := do
      let (p, q) := (← polynomial, ← polynomial)
      let (m, n) := (← monomial, ← monomial)
      let (e, f) := (← expression 3, ← expression 2)
      -- (often two that have much in common)
      let q := if (← below 4) == 0 then p.mulConst (-1) |>.combine q else q
      let n := if (← below 4) == 0 then m.mul n else n
      return answers m n p q e f (← variable_) (← below 9) (← oneOf #[0, 1, 2, 3, 4, 6, 12, 2 ^ 32, 2 ^ 64 + 13]) (← coefficient)
    let (all, next) := make.run seed
    seed := next
    if i == 0 then
      names := all.toArray.map (·.1)
      hashes := names.map fun _ => #[]
    if i % 200 == 0 then hashes := hashes.map (·.push 7)
    hashes := hashes.zipWith (bs := all.toArray) fun hs (_, a) => hs.modify (hs.size - 1) (mixHash · (hash a))
    if i < 4 then for (what, a) in all do IO.println s!"{i} {what}: {a}"
  for (what, hs) in names.zip hashes do IO.println s!"{what}: {hs}"

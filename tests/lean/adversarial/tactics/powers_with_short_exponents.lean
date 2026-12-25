import Lean
/-!
`(-1) ^ n`, `0 ^ n` and `1 ^ n` for exponents of up to 32 bits, for which every version of official Lean has a value at once.
powers_with_any_exponent.lean has longer ones, which it has a value for from 4.35.0 on. (specs/002-port-structure/spec.md, FR36)
-/
open Lean Meta Grind CommRing
def exponents : List Nat := [0, 1, 2, 2 ^ 16 + 1, 2 ^ 24, 2 ^ 24 + 1, 2 ^ 31 - 1, 2 ^ 31, 2 ^ 32 - 2, 2 ^ 32 - 1]
def bases : List Int := [-1, 0, 1]
#eval IO.println (bases.map fun a => exponents.map fun n => a ^ n)
-- the polynomials of `ring` and `grind`
#eval show IO Unit from do
  for a in bases do for n in exponents do
    IO.println s!"{a}^{n}: {reprStr (Expr.pow (.num a) n).toPoly} {reprStr (Expr.pow (.intCast a) n).toPoly} {reprStr ((Expr.pow (.num a) n).toPolyC 7)} {
      reprStr (Expr.pow (.num a) n).toPoly_nc} {reprStr ((Expr.pow (.num a) n).toPolyC_nc 7)}"
-- `cutsat`: a power whose base and exponent are known
example (a : Int) (b : Nat) (h₁ : a = 0) (h₂ : b = 4294967295) : a ^ b = 0 := by grind (exp := 4294967296)
example (a : Int) (b : Nat) (h₁ : a = 1) (h₂ : b = 4294967295) : a ^ b = 1 := by grind (exp := 4294967296)
example (a : Int) (b : Nat) (h₁ : a = -1) (h₂ : b = 4294967294) : a ^ b = 1 := by grind (exp := 4294967296)
example (a : Int) (b : Nat) (h₁ : a = -1) (h₂ : b = 4294967295) : a ^ b = -1 := by grind (exp := 4294967296)
-- the numerals of `grind`'s and `ring`'s terms
example (x : Int) : x * (-1) ^ 4294967295 = -x := by grind (exp := 4294967296)
example (x : Int) : x * 0 ^ 4294967295 = 0 := by grind (exp := 4294967296)
-- `omega`: a ground power
example (x : Int) (h : x = (-1) ^ 4294967295) : x < 0 := by omega
example (x : Int) (h : x = (-1) ^ 4294967294) : 0 < x := by omega
example (x : Int) (h : x = 0 ^ 4294967295) : x = 0 := by omega
example (x : Nat) (h : x = 1 ^ 4294967295) : x = 1 := by omega
-- `simp`'s evaluation of ground terms
example : ((-1 : Int)) ^ 4294967295 = -1 := by simp
example : ((-1 : Int)) ^ 4294967295 = -1 := by decide

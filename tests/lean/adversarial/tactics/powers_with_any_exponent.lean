-- min-lean: 4.35.0 (before it an exponent of more than 32 bits ends official Lean's process, whatever the base)
import Lean
/-!
`(-1) ^ n`, `0 ^ n` and `1 ^ n` have a value for every exponent, and official Lean gives it at once, however many digits `n` has. Every other base ends the
process there: "Nat.pow exponent is too big". (specs/002-port-structure/spec.md, FR36)
-/
open Lean Meta Grind CommRing
/-- The first exponents past a machine word, even and odd, and ones past 2^63 and 2^32. -/
def exponents : List Nat := [0, 1, 2 ^ 32, 2 ^ 32 + 1, 2 ^ 63 + 1, 2 ^ 64 - 1, 2 ^ 64, 2 ^ 64 + 1, 2 ^ 70]
def bases : List Int := [-1, 0, 1]
#eval IO.println (bases.map fun a => exponents.map fun n => a ^ n)
-- the polynomials of `ring` and `grind`, reduced by the kernel's own definition, too
#eval show IO Unit from do
  for a in bases do for n in exponents do
    IO.println s!"{a}^{n}: {reprStr (Expr.pow (.num a) n).toPoly} {reprStr (Expr.pow (.intCast a) n).toPoly} {reprStr ((Expr.pow (.num a) n).toPolyC 7)} {
      reprStr (Expr.pow (.num a) n).toPoly_nc} {reprStr ((Expr.pow (.num a) n).toPolyC_nc 7)}"
example : (Expr.pow (.num (-1)) 18446744073709551617).toPoly = .num (-1) := rfl
-- `cutsat`: a power whose base and exponent are known
example (a : Int) (b : Nat) (h₁ : a = 0) (h₂ : b = 9223372036854775809) : a ^ b = 0 := by grind (exp := 36893488147419103232)
example (a : Int) (b : Nat) (h₁ : a = 1) (h₂ : b = 4294967297) : a ^ b = 1 := by grind (exp := 36893488147419103232)
example (a : Int) (b : Nat) (h₁ : a = 1) (h₂ : b = 18446744073709551616) : a ^ b = 1 := by grind (exp := 36893488147419103232)
example (a : Int) (b : Nat) (h₁ : a = -1) (h₂ : b = 18446744073709551616) : a ^ b = 1 := by grind (exp := 36893488147419103232)
example (a : Int) (b : Nat) (h₁ : a = -1) (h₂ : b = 18446744073709551617) : a ^ b = -1 := by grind (exp := 36893488147419103232)
-- the numerals of `grind`'s and `ring`'s terms
example (x : Int) : x * (-1) ^ 18446744073709551617 = -x := by grind (exp := 36893488147419103232)
example (x : Int) : x * 0 ^ 18446744073709551617 = 0 := by grind (exp := 36893488147419103232)
-- `omega`: a ground power
example (x : Int) (h : x = (-1) ^ 18446744073709551617) : x < 0 := by omega
example (x : Int) (h : x = (-1) ^ 18446744073709551616) : 0 < x := by omega
example (x : Int) (h : x = 0 ^ 9223372036854775809) : x = 0 := by omega
example (x : Nat) (h : x = 1 ^ 18446744073709551616) : x = 1 := by omega
-- `simp`'s and `Sym`'s evaluation of ground terms
example : ((-1 : Int)) ^ 18446744073709551617 = -1 := by simp
example : ((-1 : Int)) ^ 18446744073709551617 = -1 := by decide

/-!
`grind` finds an instance anew to have one term for equal ones. Where a class has a universe of its own, what it finds has a level
that's only known by comparison, an assigned metavariable. Lean's `let_expr … ← e` leaves such a term as it is: it instantiates
one whose head is a metavariable, no other. The solver for integers has to find the term that `grind` knows, so it takes `e` apart
as it is.
-/

class LO.{u} (α : Type) where
  dummy : PUnit.{u+1}
class SL (α : Type) where
  sup : α → α → α
instance LO.toSL.{u} {α : Type} [LO.{u} α] : SL α where
  sup a _ := a
instance iLO.{u} : LO.{u} Int where
  dummy := .unit
instance nLO.{u} : LO.{u} Nat where
  dummy := .unit

def abs {α : Type} [SL α] (a : α) : α := a
def size {α : Type} [SL α] (_ : α) : Nat := 3

macro "I " x:term:max : term => `(@abs Int (@LO.toSL.{0} Int iLO.{0}) $x)
macro "S " x:term:max : term => `(@size Int (@LO.toSL.{0} Int iLO.{0}) $x)
macro "N " x:term:max : term => `(@abs Nat (@LO.toSL.{0} Nat nLO.{0}) $x)

section
variable (a b : Int) (n : Nat)
-- `a ≤ b`, `a < b` and what isn't so
example (h : I a ≤ 0) : I a ≤ 1 := by grind
example (h : ¬ I a ≤ 0) : 1 ≤ I a := by grind
example (h : I a < I b) : ¬ I b ≤ I a := by grind
-- sums and multiples
example (h : 2 * I a + 3 * I b ≤ 5) (g : I b ≥ 1) : I a ≤ 1 := by grind
example (h : I a + I b = 5) (g : I b = 1) : I a = 4 := by grind
example (h : I a ≠ I b) (g : I a ≤ I b) : I a < I b := by grind
-- quotients, remainders and what divides
example (h : I a % 2 = 1) (g : I a / 2 = 3) : I a = 7 := by grind
example (h : 2 ∣ I a) (g : I a > 0) : I a ≥ 2 := by grind
example : I a / 3 * 3 ≤ I a := by grind
-- natural numbers, as they are and as integers
example (h : S a ≤ n) (g : n < S a) : False := by grind
example : (S a : Int) ≥ 0 := by grind
example (h : (S a : Int) * 2 = 3) : False := by grind
example (h : (S a : Int) / 2 < 0) : False := by grind
example (h : (S a + S b : Int) % 4 < 0) : False := by grind
-- the cases of a `match`
example (f : Int → Nat) (h : (match I a, f (I a) with | 0, 0 => 1 | _, n + 1 => n + 2 | _, _ => 3) = 0) : False := by grind +verbose
example (h : (match I a with | 0 => 1 | 1 => 2 | _ => 3) = 2) : I a = 1 := by grind +verbose
-- a goal that isn't so: what `grind` says that it knows
example (h : I a ≤ 0) : False := by grind +verbose
end

section
variable (x y : Nat)
example (h : N x ≤ 0) : N x = 0 := by grind
example (h : N x + N y ≤ 5) (g : N y ≥ 1) : N x ≤ 4 := by grind
example (h : N x % 2 = 1) (g : N x / 2 = 3) : N x = 7 := by grind
example (h : N x - N y = 0) (g : N y ≤ N x) : N x = N y := by grind
example (h : N x ≤ N y) : False := by grind +verbose
end

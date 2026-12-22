import Std.Tactic.BVDecide

/-! spec 028 FR3: `bv_decide`'s proof check on numbers around those that fit a machine word, or half of one.
slean's checkers are its own, over flat buffers: they give stock Lean's answers here too, `false` only where stock
Lean says so (`native_decide` proves things of a `false`). A table: each number, then the answers. -/

open Std.Tactic.BVDecide Std.Sat

def edges : List Nat :=
  [24, 28, 31, 32, 62, 63, 64, 100, 200].flatMap fun k => [2 ^ k - 2, 2 ^ k - 1, 2 ^ k, 2 ^ k + 1]

def clause (l : List (Nat × Bool)) : CNF.Clause Nat := CNF.Clause.ofLiterals l

/-- `a` and `¬b`: refuted by the two clauses when `a = b`. -/
def two (a b : Nat) : CNF Nat := { clauses := #[clause [(a, true)], clause [(b, false)]] }

/-- `b` follows by a step that adds the literal `a + 1`, from two clauses with another variable. -/
def step (b : Nat) : CNF Nat :=
  { clauses := #[clause [(b, true), (7, true)], clause [(b, true), (7, false)], clause [(b, false)]] }

/-- `a` as the pivot of a RAT step without hints: right when no clause holds its negation. -/
def pivot (b : Nat) : CNF Nat :=
  { clauses := #[clause [(b, false), (7, true)], clause [(9, true)], clause [(9, false)]] }

def bit (b : Bool) : String := if b then "1" else "0"

def lits (a : Nat) : String := s!"{a + 1}"

#eval show IO Unit from do
  for a in edges do
    let row := [a, a + 1, 0].flatMap fun b => [
      LRAT.check #[.addEmpty 3 #[1, 2]] (two a b),
      LRAT.check #[.addRup 4 #[Int.ofNat (a + 1)] #[1, 2], .addEmpty 5 #[3, 4]] (step b),
      LRAT.check #[.addRup 4 #[-Int.ofNat (a + 1), 1] #[1, 2], .addEmpty 5 #[3, 4]] (step b),
      LRAT.check #[.addRat 4 #[Int.ofNat (a + 1), 3] (a + 1, true) #[] #[], .addEmpty 5 #[2, 3]] (pivot b),
      -- hints that name no clause
      LRAT.check #[.addEmpty 3 #[1, 2, a]] (two a b),
      LRAT.check #[.addEmpty 3 #[a, 1, 2]] (two a b),
      LRAT.check #[.del #[a], .addEmpty 3 #[1, 2]] (two a b),
      Reflect.verifyCert (two a b) "3 0 1 2 0\n",
      Reflect.verifyCert (step b) s!"4 {lits a} 0 1 2 0\n5 0 3 4 0\n",
      Reflect.verifyCert (step b) s!"4 000{lits a} 0 1 2 0\n5 0 3 4 0\n",
      Reflect.verifyCert (step b) s!"4 -{lits a} 0 1 2 0\n5 0 3 4 0\n",
      Reflect.verifyCert (pivot b) s!"4 {lits a} 3 0 0\n5 0 2 3 0\n"]
    IO.println s!"{a}: {String.join (row.map bit)}"

/-- `x ∧ ¬y` for two variables of one bit: its clauses are refuted when `x` and `y` are one. -/
def bv (i j : Nat) (w : Nat := 1) : BVLogicalExpr :=
  .gate .and (.literal (.getLsbD (.var (w := w) i) 0)) (.not (.literal (.getLsbD (.var (w := w) j) 0)))

/-- The clauses of `bv i j` name nodes: 1 is `x`; 2 `y`, or the conjunction when they are one. -/
def certs : List String := ["5 0 1 0\n", "5 0 1 2 0\n", "6 0 1 2 3 0\n", "7 0 1 2 3 4 0\n", "7 0 4 1 2 3 0\n", "3 0 2 1 0\n"]

#eval show IO Unit from do
  for i in edges do
    let same := certs.map fun c => bit (Reflect.verifyBVExpr (bv i i) c)
    let other := certs.map fun c => bit (Reflect.verifyBVExpr (bv i (i + 1)) c)
    IO.println s!"{i}: {String.join same} {String.join other}"

/-- A shift or a start past every bit, and no bits taken any number of times. -/
def zero (e : BVExpr 8) : BVLogicalExpr := .not (.literal (.bin e .eq (.const 0#8)))

#eval show IO Unit from do
  for n in edges do
    let shown := certs.map fun c => bit (Reflect.verifyBVExpr (zero (.extract n 8 (.var (w := 8) 0))) c)
    let turned := certs.map fun c =>
      bit (Reflect.verifyBVExpr (zero (.un (.rotateLeft n) (.un (.rotateRight n) (.const 0#8)))) c)
    let bitOf := certs.map fun c => bit (Reflect.verifyBVExpr (.literal (.getLsbD (.var (w := 8) 0) n)) c)
    IO.println s!"{n}: {String.join shown} {String.join turned} {String.join bitOf}"

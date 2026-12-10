/-!
spec 001 FR1/FR3, spec 004 FR9: `simp +arith`'s linear normalization (Lean.Meta.Tactic.Simp.Arith,
ported in crates/slean-simp/src/arith.rs) gives the reference's results and proof terms: `Nat`
constraints (equalities, `≤`, `<`, `≥`, `>`, their negations, unsatisfiable and valid ones) and
terms, and `Int` equalities (the variable/variable and variable/constant forms, common
coefficients, no integer solution), inequalities (tight and not), divisibility and terms.
-/

-- Nat constraints.
theorem n1 (x y : Nat) : x + 2 + y ≤ y + 3 + x ↔ True := by simp +arith
theorem n2 (x y : Nat) (h : x + y + 1 ≤ y) : False := by simp +arith at h
theorem n3 (x y z : Nat) : (2 * x + y + 1 = y + x + z + 1) ↔ (x = z) := by simp +arith
theorem n4 (x y : Nat) : ¬ (x + 1 ≤ y) ↔ y ≤ x := by simp +arith
theorem n5 (x y : Nat) : ¬ (x < y + 2) ↔ y + 2 ≤ x := by simp +arith
theorem n6 (x y : Nat) : (x + 3 > y + 1) ↔ y ≤ x + 1 := by simp +arith
theorem n7 (x : Nat) : (x + 1 ≥ 1) ↔ True := by simp +arith
#print n1
#print n3
#print n4
#print n6

-- Nat terms.
example (x y : Nat) (f : Nat → Nat) : f (x + y + x + 1 + 2 * y) = f (2 * x + 3 * y + 1) := by
  simp +arith
theorem n8 (x y : Nat) (f : Nat → Nat) : f (y + x + 1 + x) = f (1 + 2 * x + y) := by simp +arith
#print n8

-- Int equalities.
theorem i1 (a b : Int) : (a + 2 = b + 2) ↔ (a = b) := by simp +arith
theorem i2 (a : Int) : (a + 5 = 3) ↔ (a = -2) := by simp +arith
theorem i3 (a b : Int) : (2 * a + 4 * b = 6) ↔ (a + 2 * b - 3 = 0) := by simp +arith
theorem i4 (a b : Int) : (2 * a + 4 * b = 7) ↔ False := by simp +arith
theorem i5 (a : Int) : (a + 1 = a + 1) ↔ True := by simp +arith
#print i1
#print i2
#print i3
#print i4

-- Int inequalities.
theorem i6 (a b : Int) : (2 * a + 4 * b ≤ 7) ↔ (a + 2 * b - 3 ≤ 0) := by simp +arith
theorem i7 (a b : Int) : (3 * a ≤ 6 * b) ↔ (a - 2 * b ≤ 0) := by simp +arith
theorem i8 (a b : Int) : ¬ (a < b) ↔ (b - a ≤ 0) := by simp +arith
theorem i9 (a : Int) : (a + 1 ≤ a) ↔ False := by simp +arith
#print i6
#print i7
#print i8

-- Int divisibility.
theorem d1 (a b : Int) : (6 ∣ 4 * a + 2 * b + 8) ↔ (3 ∣ 2 * a + b + 4) := by simp +arith
theorem d2 (a : Int) : (2 ∣ 4 * a + 1) ↔ False := by simp +arith
#print d1
#print d2

-- Int terms.
theorem t1 (a b : Int) (f : Int → Int) : f (a - b + 2 * b - a) = f b := by simp +arith
#print t1

import Lean
/-!
spec 027 FR18: `trace.omega`, what `omega` says of each step: the facts it takes, its atoms and what's known of them, each problem
before and after an elimination, the variable it picks, the case splits and the justification of the contradiction.
-/
set_option trace.omega true
set_option linter.unusedVariables false
example (x y : Int) (h : x < y) (k : y < x + 1) : False := by omega
example (x y : Nat) (h : x + 2 * y = 7) (k : y = x + 5) : False := by omega
example (a b c : Nat) (h : a ≤ b) (k : b ≤ c) (l : c ≤ a) : a = c := by omega
example (x : Nat) (h : x / 3 = 2) : x < 9 := by omega
example (x : Int) : x % 7 < 7 ∧ 0 ≤ x % 7 := by omega
example (x y : Int) (h : 7 * x + 12 * y = 1) (k : 0 ≤ x) (l : x ≤ 4) : x = -5 + 12 * ((x + 5) / 12) := by omega
example (x y : Int) (h : 6 * x + 9 * y = 5) : False := by omega
example (a b c d : Int) (h1 : a + b ≤ 3) (h2 : a - b ≤ 1) (h3 : c - 2 * a ≤ -4)
    (h4 : d ≤ c + b) (h5 : 2 * d ≥ 7 * a) (h6 : a ≥ 1) : c ≤ 0 := by omega
example (x y z : Nat) (h : x = 1 ∨ y = 2 ∨ z = 3) (k : x + y + z = 0) : False := by omega
example (x y z : Int) (h : ¬ (x < y ∧ y < z)) (k : x < y) (l : z - 1 = y ∨ z > y + 2) : False := by omega
example (x y : Nat) : min x y ≤ max x y := by omega
example (a b : Nat) (h : a - b = 0) (k : b < a) : False := by omega
example (i : Fin 5) (h : (i : Nat) > 4) : False := by omega
example (x : BitVec 8) (h : x.toNat ≥ 256) : False := by omega
example (f : Nat → Int) (h : f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 + f 9 + f 10 + f 11 = 1)
    (k : f 11 < f 10) (l : f 10 < f 11) : False := by omega
example (x y : Nat) (h : x ≤ y) : x < y := by omega
example (x y : Int) (h : x * y = 3) (k : y / x ≥ 2) : x < 3 := by omega
example (p : Prop) (h : p → p) (x : Nat) (g : ∀ y : Nat, y < x) : x < 3 := by omega
example (x : Nat) (h : ∃ y, x = 2 * y ∧ y > 3) : x > 6 := by omega
example (x y : Nat) (h : (x, y) = (3, 4)) (k : (x, y).1 = 5) : False := by omega
example (x y a : Nat) (h : x < y) (k : y < a) (a : Int) (l : a > 2) : a < 7 := by omega

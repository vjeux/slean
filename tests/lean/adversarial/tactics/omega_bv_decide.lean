import Std.Tactic.BVDecide
/-!
Adversarial tactic test (spec 040 FR92, spec 023 FR1): `omega`, `bv_decide`, `bv_omega` and `decide`. For
`omega`: division and remainder by literals of either sign, truncated subtraction, `Int` casts,
divisibility, `Fin` and `BitVec` through their values, problems with no rational witness, big numbers,
what it cannot see, and its counterexamples. For `bv_decide`: every operation at widths 0, 1, 2, 7, 8,
31, 32, 33, 63, 64, 65 and 128, shifts past the width, extracts at the edges, signed against
unsigned, division by zero, structures, enums, `if` and `match`, and the counterexample it prints.
-/

section
variable (a b c d n m : Nat) (x y z : Int)

/-! `omega`. -/

example (h : a < b) (h' : b < c) : a + 1 < c := by omega
example (h : a - b = 0) (h' : a > b) : False := by omega
example : a - b - c = a - (b + c) := by omega
example (h : a - b = 3) : a = b + 3 := by omega
example : a - (a - b) ≤ b := by omega
example : (a + b) / 2 ≤ max a b := by omega
example : a / 3 * 3 + a % 3 = a := by omega
example : a % 10 / 2 < 5 := by omega
example (h : a % 2 = 0) (h' : a % 3 = 0) : a % 6 = 0 := by omega
example (h : 3 * a = 2 * b + 1) (h' : a < 5) (h2 : b < 7) : a = 1 ∨ a = 3 := by omega
example (h : 6 * x + 9 * y = 5) : False := by omega
example (h : 2 * x + 1 = 2 * y) : False := by omega
example (h : 5 * x + 3 * y = 1) (h1 : 0 < x) (h2 : x < 3) : x = 2 := by omega
example (h : 3 ≤ 2 * x) (h' : 2 * x ≤ 3) : False := by omega
example (h : 7 < 3 * x) (h' : 3 * x < 9) : False := by omega
example (h : 27 ≤ 11 * x + 13 * y) (h1 : 11 * x + 13 * y ≤ 45) (h2 : -10 ≤ 7 * x - 9 * y) (h3 : 7 * x - 9 * y ≤ 4) : False := by omega
example : x / 2 ≤ x ∨ x < 0 := by omega
example : (-7 : Int) / 2 = -4 ∧ (-7 : Int) % 2 = 1 := by omega
example : (-7 : Int) / -2 = 4 := by omega
example : x % -3 = x % 3 := by omega
example (h : x / 0 = y) : y = 0 := by omega
example (h : a % 0 = b) : a = b := by omega
example : x.toNat ≤ x.natAbs := by omega
example (h : (a : Int) < b) : a < b := by omega
example (h : (a : Int) - b = -3) : b = a + 3 := by omega
example : ((a - b : Nat) : Int) = if a ≥ b then (a : Int) - b else 0 := by omega
example (h : 4 ∣ x) : 2 ∣ x := by omega
example (h : ¬ 2 ∣ a) (h' : ¬ 2 ∣ b) : 2 ∣ a + b := by omega
example (h : 2 ∣ a) : ¬ 2 ∣ a + 1 := by omega
example (i j : Fin 5) (h : i < j) : i.val < 4 := by omega
example (i : Fin (n + 1)) (h : i.val ≠ n) : i.val < n := by omega
example (h : a = 0 ∨ a = 1) (h' : a ≠ 0) : a = 1 := by omega
example (h : a < 5 → b < 3) (h' : a = 2) : b ≤ 2 := by omega
example (h : a < 5 ↔ b < 3) (h' : b = 7) : 5 ≤ a := by omega
example (h : ¬ (a < 5 ∧ b < 5)) (h' : a = 0) : 5 ≤ b := by omega
example (h : ∃ k, a = 2 * k) : a % 2 = 0 := by omega
example : ∃ k, k > a := by omega
example (h : a * b = 6) : b * a = 6 := by omega
example (h : a * b = 6) : a * b < 7 := by omega
example : a * 3 + 4 * a = 7 * a := by omega
example : (a + 1) * (a + 1) = a * a + 2 * a + 1 := by omega
example (h : a < 2 ^ 10) : a / 2 ^ 5 < 32 := by omega
example (h : a < 18446744073709551616) : a + 1 ≤ 18446744073709551616 := by omega
example (h : a = 340282366920938463463374607431768211456) : a % 7 = 4 := by omega
example : a <<< 3 = a * 8 := by omega
example : a >>> 2 = a / 4 := by omega
example (h : a &&& 1 = 1) : a % 2 = 1 := by omega
example (h : (if a < b then a else b) = c) : c ≤ a := by omega
example (h : min a b = c) (h' : max a b = d) : a + b = c + d := by omega
example (h : a = b) : a ≠ b → False := by omega
example (f : Nat → Nat) (h : f a = 3) (h' : f a < b) : 3 < b := by omega
example (f : Nat → Nat) (h : a = b) (h' : f a = 3) : f b = 3 := by omega
example (h : a < b) : b < a := by omega
example (h : 2 * a + 3 * b = 7) : a = 2 := by omega
example : a = a + 0 * b := by omega
example (h : False) : a = b := by omega
example : a = b := by omega
example (s : String) (h : s.length < 3) : s.length ≤ 2 := by omega

/-! `bv_decide`, by width. -/

example (u v : BitVec 0) : u = v := by bv_decide
example (u v : BitVec 1) : u + v = u ^^^ v := by bv_decide
example (u v : BitVec 1) (h : u ≠ v) : u = ~~~ v := by bv_decide
example (u : BitVec 2) : u * u ≤ 1 := by bv_decide
example (u v : BitVec 7) : u + v - v = u := by bv_decide
example (u v : BitVec 8) : u &&& v ≤ u := by bv_decide
example (u v : BitVec 8) : (u ||| v) + (u &&& v) = u + v := by bv_decide
example (u v : BitVec 31) : u - v = u + ~~~ v + 1 := by bv_decide
example (u v : BitVec 32) : u ^^^ v = (u ||| v) - (u &&& v) := by bv_decide
example (u v : BitVec 33) (h : u < v) : ¬ v ≤ u := by bv_decide
example (u v : BitVec 63) : -(u - v) = v - u := by bv_decide
example (u v : BitVec 64) : u + v = v + u := by bv_decide
example (u v : BitVec 65) : (u &&& v) ||| (u &&& ~~~ v) = u := by bv_decide
example (u v : BitVec 128) : u ^^^ v ^^^ v = u := by bv_decide
example (u : BitVec 8) : u <<< 8 = 0 := by bv_decide
example (u : BitVec 8) : u >>> 9 = 0 := by bv_decide
example (u : BitVec 8) : u.sshiftRight 7 = 0 ∨ u.sshiftRight 7 = -1 := by bv_decide
example (u v : BitVec 8) (h : 8 ≤ v) : u <<< v = 0 := by bv_decide
example (u : BitVec 8) : u.rotateLeft 3 = u.rotateRight 5 := by bv_decide
example (u : BitVec 8) : u.extractLsb 7 0 = u := by bv_decide
example (u : BitVec 8) : u.extractLsb 7 4 ++ u.extractLsb 3 0 = u := by bv_decide
example (u : BitVec 8) : (u.zeroExtend 16).extractLsb 15 8 = 0 := by bv_decide
example (u : BitVec 8) : (u.signExtend 16).truncate 8 = u := by bv_decide
example (u : BitVec 8) (h : u.msb) : 128 ≤ u := by bv_decide
example (u v : BitVec 8) (h : u.slt v) (h' : ¬ u.msb) : u < v := by bv_decide
example (u : BitVec 8) : u / 0 = 0 := by bv_decide
example (u : BitVec 8) : u % 0 = u := by bv_decide
example (u v : BitVec 8) (h : v ≠ 0) : u % v < v := by bv_decide
example (u v : BitVec 6) (h : v ≠ 0) : u / v * v + u % v = u := by bv_decide
example (u : BitVec 8) : u.sdiv (-1) = -u := by bv_decide
example (u : BitVec 8) : u * 2 = u <<< 1 := by bv_decide
example (u : BitVec 8) : u.getLsbD 0 = (u &&& 1 == 1) := by bv_decide
example (p q : Bool) : (p && q) = !(!p || !q) := by bv_decide
example (p q : Bool) (h : p = !q) : p ≠ q := by bv_decide
example (p : Bool) (u v : BitVec 8) : (if p then u else v) &&& (if p then v else u) = u &&& v := by bv_decide
example (u v : UInt8) (h : u < v) : u ≠ 255 := by bv_decide
example (u : UInt64) : u ^^^ u = 0 := by bv_decide
example (u : Int8) : u + 0 = u := by bv_decide
example (u v : BitVec 8) (h : u = 3) (h' : v = 5) : u + v = 8 := by bv_decide
example (u v : BitVec 8) (h : u.uaddOverflow v = false) : u ≤ u + v := by bv_decide
structure Pair where (u : BitVec 8) (v : BitVec 8)
example (s : Pair) (h : s.u = s.v) : s.u ^^^ s.v = 0 := by bv_decide
inductive Col | red | green | blue deriving DecidableEq
example (k : Col) (h : k ≠ .red) (h' : k ≠ .green) : k = .blue := by bv_decide
example (k : Col) (u : BitVec 2) (h : u = match k with | .red => 0 | .green => 1 | .blue => 2) : u ≠ 3 := by bv_decide
example (u : BitVec 8) : u = 5 := by bv_decide
example (u v : BitVec 4) (h : u < v) : u + 1 ≠ 3 := by bv_decide
example (u : BitVec 0) : u ≠ u := by bv_decide
example (p q : Bool) : p = q := by bv_decide
example (u : BitVec 8) (n : Nat) : u <<< n = u := by bv_decide
example (w : Nat) (u : BitVec w) : u ^^^ u = 0 := by bv_decide
theorem bvTerm (u v : BitVec 4) : u + v = v + u := by bv_decide
#print axioms bvTerm
theorem bvNorm (u : BitVec 4) : u &&& 0 = 0 := by bv_normalize
#print axioms bvNorm
example (u v : BitVec 8) (h : u.toNat + v.toNat < 256) : (u + v).toNat = u.toNat + v.toNat := by bv_omega
example (u v : BitVec 8) (h : u < v) : u.toNat < v.toNat := by bv_omega
example (u v : BitVec 32) (h : u.toNat = v.toNat) : u = v := by bv_omega

/-! `decide`. -/

example : ∀ i : Fin 10, i.val < 10 := by decide
example : ∃ i : Fin 10, i.val * i.val = 49 := by decide
example : ¬ ∃ i : Fin 10, i.val * i.val = 50 := by decide
example : (List.range 20).all (· < 20) := by decide
example : 10 < 5 := by decide
example (h : a < 5) : a < 6 := by decide
example : ∀ a b : Bool, a && b = b && a := by decide
example : 2 ^ 100 % 7 = 2 := by decide
example : Nat.gcd 1000000007 998244353 = 1 := by decide
example : (List.range 300).length = 300 := by decide
example : (List.range 300).length = 300 := by decide +kernel
example : (List.range 300).foldl (· + ·) 0 = 44850 := by decide +kernel
example : ∀ x < 5, ∃ y < 5, x + y = 4 := by decide
theorem byNative : (List.range 1000).foldl (· + ·) 0 = 499500 := by native_decide
example : (List.range 1000).foldl (· + ·) 0 = 499501 := by native_decide
example : ∀ i : Fin 300, i.val < 300 := by decide +revert
example (i : Fin 5) : i.val < 5 := by decide +revert
end

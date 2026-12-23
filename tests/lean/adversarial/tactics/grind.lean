/-!
Adversarial tactic test (spec 040 FR92, spec 023 FR1): `grind`. Congruence closure with equalities between
terms, propositions, functions and constructors; E-matching with patterns of every annotation, more
than one trigger, instances that make new terms, and generation limits; case splits on disjunctions,
`if`, `match` and inductive predicates; linear arithmetic over `Nat`, `Int` and ordered fields, integer
problems no rational argument settles, rings and commutative operators; `ext`, `funext`, and what is
printed when it fails: the goal, the equivalence classes, the model and the diagnostics.
-/

section
variable (a b c d : Nat) (x y z : Int) (p q r : Prop) (f g : Nat → Nat) (h2 : Nat → Nat → Nat) (xs ys : List Nat)

/-! Congruence closure. -/

example (h : a = b) (h' : b = c) : f a = f c := by grind
example (h : f (f (f a)) = a) (h' : f (f (f (f (f a)))) = a) : f a = a := by grind
example (h : h2 a b = a) : h2 (h2 a b) b = a := by grind
example (h : f = g) : f a = g a := by grind
example (h : a = b) (h' : f a ≠ f b) : False := by grind
example (h : p ↔ q) (hp : p) : q := by grind
example (h : p = q) (hq : ¬ q) : ¬ p := by grind
example (h : p ∧ q) : q ∧ p := by grind
example (h : p ∨ q) (hp : ¬ p) : q := by grind
example (h : p → q) (h' : q → r) : p → r := by grind
example (h : ¬ (p ∧ q)) (hp : p) : ¬ q := by grind
example : (p ↔ q) ∨ (p ↔ r) ∨ (q ↔ r) := by grind
example (h : (a, b) = (c, d)) : a = c ∧ b = d := by grind
example (h : some a = some b) : f a = f b := by grind
example (h : a :: xs = b :: ys) : xs = ys ∧ a = b := by grind
example (h : some a = none) : p := by grind
example (h : a + 1 = 0) : p := by grind
example (h : (a, b) = (c, d)) : (b, a).1 = d := by grind
example : ¬ (p ↔ ¬ p) := by grind
example (h : a ≠ b) (h' : f a = f b) : a = b := by grind +verbose
example (h : HEq a b) : a = b := by grind
example (x y : Fin 3) (h : x.val = y.val) : x = y := by grind
example (h : (if p then a else b) = c) [Decidable p] (hp : p) : a = c := by grind +verbose
example (e : a = b) (v : Fin a) : (e ▸ v : Fin b).val = v.val := by grind

/-! E-matching. -/

opaque P : Nat → Prop
opaque Q : Nat → Nat → Prop
axiom PQ (n m : Nat) : P n → Q n m → P m
axiom Pf (n : Nat) : P n → P (n + 1)
axiom Q_symm (n m : Nat) : Q n m → Q m n
axiom Q_trans (n m k : Nat) : Q n m → Q m k → Q n k
opaque inv : Nat → Nat
@[grind] axiom inv_inv (n : Nat) : inv (inv n) = n
@[grind =] axiom inv_zero : inv 0 = 0
@[grind →] axiom inv_inj (n m : Nat) : inv n = inv m → n = m
example (h : P a) (h' : Q a b) : P b := by grind [PQ]
example (h : P a) (h1 : Q a b) (h2 : Q b c) (h3 : Q c d) : P d := by grind +verbose [PQ]
example (h : P a) (h1 : Q b a) : P b := by grind [PQ, Q_symm]
example (h : P a) (h1 : Q b a) : P b := by grind +verbose [PQ]
example (h : P 0) : P 3 := by grind [Pf]
example (h : P 0) : P 30 := by grind +verbose [Pf]
example (h : P 0) : P 4 := by grind +verbose (gen := 2) [Pf]
example (h1 : Q a b) (h2 : Q b c) (h3 : Q c d) : Q a d := by grind [Q_trans]
example (h1 : Q a b) (h2 : Q c b) (h3 : Q c d) : Q a d := by grind [Q_trans, Q_symm]
example (h : inv a = b) : inv b = a := by grind
example (h : inv a = inv b) : a = b := by grind
example (h : inv a = 0) : a = 0 := by grind +verbose
example (h : ∀ n, f n = g n) : f a = g a := by grind
example (h : ∀ n m, h2 n m = h2 m n) : h2 a (h2 b c) = h2 (h2 c b) a := by grind
example (h : ∀ n, P n → f n = 0) (hp : P a) (h' : a = b) : f b = 0 := by grind
example (h : ∀ n, n < 5 → f n = 0) : f 3 = 0 := by grind
example (h : ∀ x ∈ xs, f x = 0) (h' : a ∈ xs) : f a = 0 := by grind
example (h : ∃ n, P n ∧ f n = 1) (h' : ∀ n, P n → f n = 2) : False := by grind
example : ∀ n, inv (inv (inv n)) = inv n := by grind
example (h : xs ++ ys = []) : xs = [] := by grind +verbose
example : (xs ++ ys).length = ys.length + xs.length := by grind
example : (a :: xs).length = xs.length + 1 := by grind
theorem usesPattern (n m : Nat) (h : Q n m) : Q m n := Q_symm n m h
grind_pattern usesPattern => Q n m
example (h : Q a b) : Q b a := by grind
grind_pattern usesPattern => Q n
example (h : P a) : P b := by grind +verbose only [PQ]
example (h : f a = b) : f a = b := by grind only

/-! Cases. -/

inductive Even : Nat → Prop | zero : Even 0 | step (h : Even n) : Even (n + 2)
example (h : Even 1) : False := by grind [Even]
example (h : Even 3) : False := by grind [cases Even]
example (h : Even (a + 2)) : Even a := by grind [cases Even]
example : Even 4 := by grind [Even]
example (h : a = 0 ∨ a = 1 ∨ a = 2) (h' : f 0 = 5 ∧ f 1 = 5 ∧ f 2 = 5) : f a = 5 := by grind
example [Decidable p] : (if p then a else b) = a ∨ (if p then a else b) = b := by grind
example (o : Option Nat) (h : (match o with | some n => n | none => 0) = 5) : o = some 5 := by grind
example (o : Option Nat) : o = none ∨ ∃ n, o = some n := by grind +verbose
example (b' : Bool) : b' = true ∨ b' = false := by grind
example (h : p ∨ q) (h1 : p → r) (h2 : q → r) : r := by grind
example (h : p ∨ q ∨ r) (h1 : ¬ p) (h2 : ¬ q) : r := by grind (splits := 0)
example (h : p ∨ q) (h1 : p → r) (h2 : q → r) : r := by grind (splits := 0)
example (m : Nat) (h : (match a, b with | 0, 0 => 1 | _, _ => 0) = 1) : a = 0 ∧ b = 0 := by grind
def step (n : Nat) : Nat := if n < 10 then n + 1 else n
example (h : a < 10) : step a = a + 1 := by grind [step]
example : step a ≤ a + 1 := by grind [step]
example (h : step a = a) : 10 ≤ a := by grind [step]

/-! Arithmetic. -/

example (h : a < b) (h' : b < c) : a + 1 < c := by grind
example (h : 2 * x + 3 * y = 7) (h' : x - y = 1) : x = 2 := by grind
example (h : 2 * x = 2 * y + 1) : False := by grind
example (h : 3 ∣ x) (h' : x % 2 = 1) (h1 : 0 < x) (h2 : x < 9) : x = 3 := by grind
example (h : x % 4 = 3) : x % 2 = 1 := by grind
example (h : 5 * x + 7 * y = 1) (h1 : 0 ≤ x) (h2 : x < 7) : x = 3 := by grind
example (h : a - b = 0) (h' : b ≤ a) : a = b := by grind
example (h : a - b = 5) : a = b + 5 := by grind
example (h : a - b = c) (h' : c ≠ 0) : b < a := by grind
example : a / 2 + a / 2 ≤ a := by grind
example : a % 7 < 7 := by grind
example (h : a * b = 0) : a = 0 ∨ b = 0 := by grind +verbose
example : (a + b) * c = c * a + b * c := by grind
example : (x + y) ^ 2 = x ^ 2 + 2 * x * y + y ^ 2 := by grind
example (h : x * y = 1) (h' : y * z = 1) : x = z := by grind
example (h : x ^ 2 = 2) (h' : x ^ 3 = 5) : 2 * x = 5 := by grind
example (h : f (a + b) = 1) : f (b + a) = 1 := by grind
example (h : f (a + b + 1) = 1) (h' : c = b + 1) : f (c + a) = 1 := by grind
example (h : a ≤ b) (h' : b ≤ a) (h1 : f a = 1) : f b = 1 := by grind
example (h : max a b = a) : b ≤ a := by grind
example (h : min a b < a) : b < a := by grind
example (h : a < 3) (h' : f 0 = 1 ∧ f 1 = 1 ∧ f 2 = 1) : f a = 1 := by grind
example (i : Fin 5) : i.val < 5 := by grind
example (u v : UInt8) (h : u + v = v) : u = 0 := by grind
example (h : x ≤ y) : -y ≤ -x := by grind
example (h : 4 * x + 6 * y = 9) : False := by grind
example (h : 2 ≤ x) (h1 : x ≤ 3) (h2 : 2 ≤ y) (h3 : y ≤ 3) (h4 : x * y = 5) : False := by grind +verbose
example (α : Type) [Lean.Grind.CommRing α] (a b : α) : (a + b) * (a - b) = a ^ 2 - b ^ 2 := by grind
example (α : Type) [Lean.Grind.Field α] (a : α) (h : a ≠ 0) : a * a⁻¹ = 1 := by grind
example (op : Nat → Nat → Nat) [Std.Associative op] [Std.Commutative op] : op a (op b c) = op (op c a) b := by grind

/-! Extensionality and functions. -/

@[ext] structure Pt where (x y : Nat)
example (s t : Pt) (h : s.x = t.x) (h' : s.y = t.y) : s = t := by grind [Pt]
example (s t : Pt) (h : s.x = t.x) (h' : s.y = t.y) : s = t := by grind [Pt.ext]
example (h : ∀ n, f n = g n) : f = g := by grind
example (h : ∀ n, f n = g n) : f = g := by ext n; grind
example (h : ∀ n, f n = g n) : (fun n => f n + 1) = (fun n => g n + 1) := by grind
example : xs.map f = xs.map (fun x => f x) := by grind

/-! Failures. -/

example (h : a < b) : b < a := by grind +verbose
example (h : p ∨ q) : p := by grind +verbose
example (h : f a = b) (h' : f c = d) : b = d := by grind +verbose
example (h : 2 * x + y = 5) (h' : 0 ≤ y) : x = 1 := by grind +verbose
example (h : P a) : P b := by grind +verbose [PQ]
example (h : xs ≠ []) : xs = [a] := by grind +verbose
set_option diagnostics true in
example (h : P a) (h1 : Q a b) (h2 : Q b c) : P c := by grind +verbose [PQ]
example (h : p) : p := by grind [undefinedLemma]
example (h : p) : q := by grind +verbose (splits := 1) (ematch := 0)
example : a = a := by grind [= PQ]
theorem termOfGrind (h : a = b) (h' : b = c) : f a = f c := by grind
#print axioms termOfGrind
theorem termOfArith (h : a < b) : a + 1 ≤ b := by grind
#print axioms termOfArith
example (h : a < b) (h' : b < c) : a + 1 < c := by grind?
example (h : P a) (h' : Q a b) : P b := by grind? [PQ]
end

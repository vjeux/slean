/-!
Adversarial tactic test (spec 040 FR92, spec 023 FR1): `simp`. What it rewrites, in which order, and what it
leaves, seen through `trace_state`, `simp?` and the proof term: `simp only` with and without lemmas,
priorities, `←`, lemmas that loop or commute, conditional and contextual ones, hypotheses as rewrite
rules, congruence and binders, `dsimp` and proofs by `rfl`, simprocs and literals, `decide`, arith,
unfolding by equations, `simp at` over several places, `simp_all`, `simpa`, discharge depth, and
every configuration field a user may set.
-/

section
variable (a b c d n m : Nat) (p q r : Prop) (f g : Nat → Nat) (xs ys : List Nat)

/-! Lemmas: order, priority, direction, arguments. -/

def F (n : Nat) : Nat := n
theorem F1 (n : Nat) : F n = n + 0 := rfl
theorem F2 (n : Nat) : F n = 0 + n := (Nat.zero_add n).symm
example : F a = 5 := by simp only [F1]; trace_state; sorry
example : F a = 5 := by simp only [F1, F2]; trace_state; sorry
example : F a = 5 := by simp only [F2, F1]; trace_state; sorry
attribute [local simp 10] F1
attribute [local simp 2000] F2
example : F a = 5 := by simp -arith only [F]; trace_state; sorry
example : F a = 5 := by simp; trace_state; sorry
example (h : a = b) : f a = f b := by simp only [h]
example (h : a = b) : f a = f b := by simp only [← h]
example (h : ∀ x, f x = g x) : f (f a) = g (g a) := by simp only [h]
example (h : ∀ x, f x = g x) : g (f a) = f (f a) := by simp only [← h]
example (h : ∀ x y, x + y = y + x) : a + b = c := by simp only [h]; trace_state; sorry
example (h : ∀ x, f x = f (x + 1)) : f a = 0 := by simp only [h]
example (h : ∀ x, f x = f (x + 0)) : f a = 0 := by simp [h]; sorry
example (h : f a = a) : f (f (f a)) = a := by simp only [h]
example (h : a = f a) : a = b := by simp only [h]
example : a + b + c = c + (b + a) := by simp only [Nat.add_comm, Nat.add_left_comm]
example : a + b + c = c + (b + a) := by simp only [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc]
example : a + b + c = c + (b + a) := by ac_rfl
example (h : 0 < a → f a = 1) (h' : 0 < a) : f a = 1 := by simp only [h, h']
example (h : 0 < a → f a = 1) : 0 < a → f a = 1 := by simp only [h]; trace_state; exact h
example (h : 0 < a → f a = 1) : 0 < a → f a = 1 := by simp +contextual only [h, implies_true]
example (h : ∀ x, x < 10 → f x = x) : f 5 = 5 := by simp [h]
example (h : ∀ x, x < 10 → f x = x) : f 15 = 15 := by simp [h]
example (h : ∀ x, x < a → f x = x) (hb : b < a) : f b + f c = b + f c := by simp [h, hb]
example : (∀ x : Nat, x = a → f x = f a) := by simp +contextual
example (h : p → q) (hp : p) : q := by simp [h, hp]
example (h : ¬ p) : (p ∧ q) = False := by simp [h]
example (h : p ↔ q) (hq : q) : p := by simp only [h, hq]
example (h : p) : (p ∨ q) ∧ (q ∨ p) := by simp only [h, true_or, or_true, and_true]
example (h : a ≠ b) : (a = b) = False := by simp only [h]
example (h : a = b ∧ c = d) : a + c = b + d := by simp only [h]
example (h : ∃ x, f x = 1) : True := by simp only [h]
example : f a = f a := by simp only
example : a = b := by simp only
example : a = b := by simp only [F]

/-! Binders, congruence, conditionals. -/

example : (fun x => x + 0) = id := by simp; rfl
example : (∀ x : Nat, x + 0 = x) := by simp only [Nat.add_zero]; trace_state; intro; trivial
example : (∀ x : Nat, 0 < x → x ≠ 0) := by simp only [ne_eq]; trace_state; omega
example : (∃ x : Nat, x = 3 ∧ x + 1 = 4) := by simp
example : (∃ x : Nat, x = a ∧ f x = b) ↔ f a = b := by simp
example : (if 1 + 1 = 2 then a else b) = a := by simp
example (h : p) [Decidable p] : (if p then a else b) = a := by simp [h]
example [Decidable p] : (if p then a else a) = a := by simp
example [Decidable p] : (if p then (if p then a else b) else c) = if p then a else c := by simp
example [Decidable p] (h : ¬ p → b = c) : (if p then a else b) = if p then a else c := by simp +contextual [h]
example : (if h : a < 5 then (⟨a, h⟩ : Fin 5).val else 0) = if a < 5 then a else 0 := by simp
example (x : Option Nat) : (match x with | some y => y + 0 | none => 0) = x.getD 0 := by cases x <;> simp
example (h : xs = []) : xs.map (· + 1) = [] := by simp [h]
example : (xs ++ [] ++ ys).length = ys.length + xs.length := by simp [Nat.add_comm]
example : (xs.map f).map g = xs.map (g ∘ f) := by simp
example (h : ∀ x ∈ xs, f x = g x) : xs.map f = xs.map g := by simp [h]
example (h : ∀ x ∈ xs, f x = g x) : xs.map f = xs.map g := by simp only [List.map_congr_left h]
example (h : a = b) (P : (n : Nat) → Fin (n + 1) → Prop) (H : P b 0) : P a 0 := by simp only [h]; exact H
example (h : a = b) (v : Fin a) : (h ▸ v : Fin b).val = v.val := by simp; subst h; rfl

/-! Literals, simprocs, `decide`, arithmetic. -/

example : 12345 * 6789 + 1 = 83810206 := by simp
example : 2 ^ 64 % 1000 = 616 := by simp
example : (10 : Int) - 20 = -10 := by simp
example : (7 : Fin 5) = 2 := by simp
example : (300 : UInt8) = 44 := by simp
example : 'a'.toNat = 97 := by simp
example : "ab" ++ "c" = "abc" := by simp
example : (3 : Nat) ∣ 9 := by simp
example : a + 3 = 5 ↔ a = 2 := by simp
example : a + 3 = b + 5 ↔ a = b + 2 := by simp
example : a + 5 ≤ 3 ↔ False := by simp
example : 3 ≤ a + 5 := by simp
example : 3 ≤ a + 5 := by simp -simprocs
example : 1 + 1 = 2 := by simp only
example : 1 + 1 = 2 := by simp only [Nat.reduceAdd]
example : 10 < 5 → False := by simp only [Nat.reduceLTLE]; trace_state; exact id
example : (decide (3 < 5) && true) = true := by simp
example : Nat.gcd 12 18 = 6 := by simp
example : a + 1 + 1 = a + 2 := by simp only [Nat.reduceAdd, Nat.add_assoc]
example : a + b < b + a + 1 := by simp +arith
example : 2 * a + 1 ≤ 2 * a + 3 := by simp +arith
example (h : a < b) : ¬ b ≤ a := by simp +arith [h]; trace_state; omega
example : 17 % 5 = 2 ∧ 17 / 5 = 3 := by simp
example : Nat.Prime' 7 := by simp
example : 97 ≠ 98 := by simp +decide
example : (List.range 5).length = 5 := by simp +decide

/-! Unfolding. -/

def fact : Nat → Nat | 0 => 1 | n + 1 => (n + 1) * fact n
def cond' (b : Bool) (n : Nat) : Nat := match b, n with | true, 0 => 1 | true, n + 1 => n | false, _ => 7
def viaIf (n : Nat) : Nat := if n = 0 then 1 else n * 2
@[irreducible] def irr (n : Nat) := n + 1
abbrev abb (n : Nat) := n + 1
example : fact 3 = 6 := by simp [fact]
example : fact (n + 2) = 5 := by simp [fact]; trace_state; sorry
example : fact (n + 2) = 5 := by simp only [fact]; trace_state; sorry
example : fact n = 5 := by simp [fact]
example : cond' true 0 = 1 ∧ cond' false n = 7 := by simp [cond']
example : cond' true n = 7 := by simp only [cond']; trace_state; sorry
example : viaIf n = 3 := by simp only [viaIf]; trace_state; sorry
example (h : n ≠ 0) : viaIf n = n * 2 := by simp only [viaIf, h, if_false]
example : irr n = n + 1 := by simp [irr]
example : abb n = n + 1 := by simp
example : fact n = fact n := by unfold fact; simp
example (h : fact n = 1) : fact n = 1 := by simp [fact] at h ⊢; exact h

/-! Places, `simp_all`, `simpa`. -/

example (h : a + 0 = b) (h' : b + 0 = c) : a = c := by simp at h h'; trace_state; rw [h, h']
example (h : a + 0 = b) (h' : b + 0 = c) : a + 0 = c := by simp at *; trace_state; rw [h, h']
example (h : a = a) : True := by simp at h
example (h : a + 1 = 0) : p := by simp at h
example (h : p ∧ True) : p := by simp at h; exact h
example (h : p) : p := by simp at h
example (h : a = b) (h' : b = c) (h'' : f c = d) : f a = d := by simp_all
example (h : p → q) (h' : p) : q ∧ p := by simp_all
example (h : a = b) (h' : a ≠ b) : r := by simp_all
example (h : a + 0 = b) : a = b := by simpa using h
example (h : a + 0 = b) : a = b := by simpa
example (h : p ∧ True) : p := by simpa using h
example (h : p) : p := by simpa using h
example (h : a = b) : b = a := by simpa using h
example (h : a = b) : b = a := by simpa [eq_comm] using h
example (h : f a = b) (h' : a = c) : f c = b := by simpa [h'] using h
example : a = a ∧ True := by simpa
example (h : p ∧ q) : q ∧ p := by simpa [and_comm] using h

/-! `dsimp`, configuration, `simp?`, terms. -/

example : a + 0 = a := by dsimp only
example : a + 0 = b := by dsimp; trace_state; sorry
example : (a, b).1 = a := by dsimp only
example : (fun x => x + 1) a = b := by dsimp only; trace_state; sorry
example (h : a = b) : a = b := by dsimp [h]
example : F a = a := by dsimp [F]
example : 0 + a = a := by dsimp
example : (let x := a; x + 0) = a := by simp
example : (let x := a; x + 0) = a := by simp -zeta; trace_state; rfl
example : (let x := a; x + 0) = a := by simp -zetaDelta only; trace_state; rfl
example : (have x := a; x + 0) = a := by simp -zeta only; trace_state; rfl
example : (fun x => f x) = f := by simp -eta
example : (fun x => f x) = f := by simp only
example : a + 0 + 0 + 0 = b := by simp -failIfUnchanged; trace_state; sorry
example : a = b := by simp -failIfUnchanged; trace_state; sorry
example : a + (b + 0) = c := by simp (maxSteps := 3)
example : a * (b + 0) = c := by simp only [Nat.add_zero, Nat.mul_comm, ↓Nat.mul_comm]; trace_state; sorry
example : F (F a) = a := by simp only [↓F1, Nat.add_zero]
example (h : ∀ x, 0 < x → f x = 1) : f 3 = 1 := by simp (disch := decide) only [h]
example (h : ∀ x, 0 < x → f x = 1) (h' : 0 < a) : f a = 1 := by simp (disch := assumption) only [h]
example (h : ∀ x, 0 < x → f x = 1) : f a = 1 := by simp (disch := skip) only [h]
example : a + 0 = a ∧ (b + 0 = c + 0) := by simp?; trace_state; sorry
example (h : xs ++ [] = ys) : xs = ys := by simp? at h; exact h
example (h : a = b) : b + 0 = a := by simp? [h]
theorem termOf (h : a = b) : f (a + 0) = f b := by simp [h]
#print termOf
theorem termOf2 : (p ∧ True) = p := by simp
#print termOf2
theorem termOf3 (h : ∀ x, f x = g x) : (fun x => f x) = g := by simp only [h]
#print termOf3
theorem termOf4 : a + 0 = a := by simp
#print termOf4
#print axioms termOf4
end

/-!
spec 027 FR21: `rw`'s core (`MVarId.rewrite`) runs as one native question, with the rule's
elaboration when Stage 4c's elaborator covers it: rewrites forward and backward, by an equation
applied to arguments, by an iff, with instance arguments (one resolved after unification, one
stuck at elaboration and resolved by the rewrite), by universe-polymorphic rules alone and applied
to an argument (their proofs printed with universes), at chosen occurrences, at a hypothesis and
with a side goal, and rewrites that fail (no instance of the pattern, a motive that is not type
correct, a metavariable pattern), each with the reference's goals, terms and messages.
-/

theorem fwd (a b : Nat) (h : a = b) : a + 0 = b := by
  rw [Nat.add_zero]
  exact h

theorem bwd (a b : Nat) (h : b = a) : a = b := by
  rw [← h]

theorem args (a b c : Nat) : a + b + c = a + (b + c) := by
  rw [Nat.add_assoc a b c]

theorem inst (a b : Int) : a * b = b * a := by
  rw [Int.mul_comm]

theorem by_iff (p q : Prop) (h : p ↔ q) (hq : q) : p := by
  rw [h]
  exact hq

theorem occs (a b : Nat) (h : a = b) : a + a = b + a := by
  rw (occs := .pos [1]) [h]

theorem at_hyp (a b : Nat) (h : a + 0 = b) : a = b := by
  rw [Nat.add_zero] at h
  exact h

theorem side (n m : Nat) (h : n ≤ m) : m - n + n = m := by
  rw [Nat.sub_add_cancel]
  exact h

theorem seq (xs ys : List Nat) : (xs ++ ys).length = ys.length + xs.length := by
  rw [List.length_append, Nat.add_comm]

class IsGood (n : Nat) : Prop where
  ok : True

instance : IsGood 3 := ⟨trivial⟩

theorem good_add (n : Nat) [IsGood n] (m : Nat) : m + n = n + m := Nat.add_comm m n

theorem resolved (m : Nat) : m + 3 = 3 + m := by
  rw [good_add]

theorem stuck (n : Nat) (h : n = 3) : decide (n = 3) = true := by
  rw [decide_eq_true_eq]
  exact h

universe u v in
theorem poly {α : Type u} {β : Type v} (l : List (α × β)) :
    (l.map Prod.fst).length = l.length := by
  rw [List.length_map]

universe u v in
theorem poly_arg {α : Type u} {β : Type v} (l : List (α × β)) :
    (l.map Prod.fst).length + 0 = l.length := by
  rw [List.length_map Prod.fst, Nat.add_zero]

example (a b : Nat) : a = b := by
  rw [Nat.add_zero]

example (a : Nat) (h : a = 1) (v : Fin a) : v = v := by
  rw [h]

example (a : Nat) (h : ∀ x : Nat, x = x) : a = a := by
  rw [h]

set_option pp.proofs true in
#print side

set_option pp.proofs true in
#print resolved

set_option pp.proofs true in
set_option pp.universes true in
#print poly

set_option pp.proofs true in
set_option pp.universes true in
#print poly_arg

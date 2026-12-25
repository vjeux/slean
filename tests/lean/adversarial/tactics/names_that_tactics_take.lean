import Lean
/-!
How many fresh names a tactic takes from the generator, for the ones after it to go on from: as many as Lean's, since the names of what comes after it, and messages with them,
follow from that.
-/
open Lean Elab Tactic Meta
elab "names " t:tactic : tactic => do
  let a ← getNGen
  evalTactic t
  let b ← getNGen
  logInfo m!"{t.raw.getKind}: {b.idx - a.idx} {a.namePrefix == b.namePrefix}"
variable (p q : Nat → Prop) (f : Nat → Nat)
example (a b : Nat) (h : a = b) : f a = f b := by names rw [h]
example (a b : Nat) (h : a = b) (g : ∀ x, x = a → f x = f a) : f b = f a := by names rw [← h]
example (a b : Nat) (h : ∀ x, f x = x) : f (f a) = b → a = b := by names (rw [h, h]); exact id
example (a b : Nat) (h : a = b) : (∀ x, x = a → p x) → p b := by names (rw [h]); intro g; exact g b rfl
example (a b : Nat) (h : a = b) (k : p a) : p b := by names (rw [h] at k); exact k
example (a b : Nat) (h : a = b) : let x := a; x = b := by names (rewrite [h]); rfl
example (a b : Nat) (h : a = b) : (fun x : Nat => fun y : Nat => x + y + a) = fun x y => x + y + b := by names (rw [h])
example (a b : Nat) (h : a = b) : f a = f b := by names simp [h]
example (a b : Nat) (h : a = b) : (∀ x, x = a → p x) → p b := by names (simp [h])
example (a b : Nat) (h : a = b) : f a = f b := by names (subst h); rfl
example (a : Nat) : a = 0 ∨ a > 0 := by names (cases a); · simp
                                        · simp
example (a : Nat) : a = 0 ∨ a > 0 := by names (induction a); · simp
                                        · simp
example (a b : Nat) (h : a = b) : ∃ x, x = b := by names (refine ⟨a, ?_⟩); exact h
example (a b : Nat) (h : p a ∧ q b) : q b := by names (obtain ⟨x, y⟩ := h); exact y
example (a b : Nat) (h : a ≤ b) : a < b + 1 := by names omega
example (a b : Nat) (h : a = b) : (∀ x, x = a → p x) → p b := by names (conv => lhs; rw [h]); intro g; exact g b rfl
example (a b : Nat) (h : a = b) : f a = f b := by names grind
example (a b c : Nat) : a + b + c = c + b + a := by names (ac_rfl)

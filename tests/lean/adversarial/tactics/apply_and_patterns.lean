import Lean
/-!
Adversarial tactic test (spec 040 FR92, spec 023 FR1): what `apply`, `exact`, `refine` and their kin leave to prove, and
in which order (`apply` puts what others depend on last or leaves it out, by its configuration), with implicit, instance, optional, automatic and dependent arguments, too many and
too few; and the patterns of `rcases`, `obtain`, `rintro`, `intro`, `injection`, `subst`, `generalize`,
`specialize`, `rename_i` and `replace` over every kind of type, taken apart to where they fail.
-/
open Lean Elab Tactic
elab "goals" : tactic => do
  let gs ← getGoals
  let shown ← gs.mapM fun g => do return m!"[{← g.getTag}] {g}"
  logInfo (if shown.isEmpty then m!"no goals" else .joinSep shown "\n--\n")

/-- `apply` under each of its ways to name the new goals. -/
elab "apply_all_ways " e:term : tactic => withMainContext do
  let e ← elabTerm e none true
  for (name, cfg) in [("nonDependentFirst", { newGoals := .nonDependentFirst }), ("nonDependentOnly", { newGoals := .nonDependentOnly }), ("all", { newGoals := .all }),
      ("without instances", { synthAssignedInstances := false }), ("allowing them open", { allowSynthFailures := true }), ("approximately", ({ approx := true } : Meta.ApplyConfig))] do
    let s ← saveState
    try
      let gs ← (← getMainGoal).apply e cfg
      logInfo m!"{name}: {MessageData.joinSep (← gs.mapM fun g => return m!"[{← g.getTag}] {← g.getType}") ", "}"
    catch e => logInfo m!"{name} refused: {e.toMessageData}"
    s.restore

axiom R : Nat → Nat → Prop
axiom R.trans {a b c : Nat} : R a b → R b c → R a c
axiom R.dep (n : Nat) (h : n > 0) (m : Nat) (k : m = n) : R n m
axiom R.opt (n : Nat := 3) (h : n = n := by rfl) : R n n
axiom R.inst (n : Nat) [NeZero n] : R n 0
axiom R.fn (f : Nat → Nat) (h : ∀ x, f x = x) (a : Nat) : R (f a) a
axiom R.iff (a b : Nat) : R a b ↔ R b a ∧ a = a
theorem ex' {q : Prop} (p : Nat → Prop) (h : ∃ x, p x) (f : ∀ x, p x → q) : q := h.elim f

example (a b c : Nat) (h : R a b) (h' : R b c) : R a c := by apply R.trans; goals; exact h; goals; exact h'
example (a b c : Nat) (h : R a b) (h' : R b c) : R a c := by apply R.trans h; goals; exact h'
example (a b c : Nat) (h : R a b) (h' : R b c) : R a c := by apply_all_ways R.trans; exact R.trans h h'
example (a b c : Nat) (h : R a b) (h' : R b c) : R a c := by apply_all_ways R.trans h; exact R.trans h h'
example (a b c : Nat) (h : R a b) (h' : R b c) : R a c := by refine R.trans ?_ ?second; goals; exact b; exact h; exact h'
example (a b c : Nat) (h : R a b) (h' : R b c) : R a c := by refine R.trans _ h'; exact h
example (a b c : Nat) (h : R a b) (h' : R b c) : R a c := by refine' R.trans _ h'; goals; exact h
example (a b c : Nat) (h : R a b) (h' : R b c) : R a c := by exact R.trans (by goals; assumption) h'
example (a b c : Nat) (h : R a b) (h' : R b c) : R a c := by exact R.trans ?_ h'
example (n : Nat) (h : n > 0) : R n n := by apply R.dep; goals; exact h; rfl
example (n m : Nat) (h : n > 0) : R n m := by apply R.dep; goals; exact h; sorry
example : R 5 5 := by apply R.dep 5 <;> goals; decide; rfl
example : R 3 3 := by apply R.opt
example : R 4 4 := by apply R.opt
example : R 4 0 := by apply R.inst
example (n : Nat) : R n 0 := by apply R.inst
example (n : Nat) : R n 0 := by apply_all_ways R.inst; apply_all_ways @R.inst; sorry
example : R 4 0 := by apply_all_ways R.inst; apply_all_ways R.dep; apply_all_ways (R.iff _ _).2; sorry
example (a : Nat) : R (a * 2) a := by apply_all_ways R.fn; apply_all_ways R.fn (· * 2); sorry
example (n : Nat) : R n 0 := by apply @R.inst n ?_; goals; sorry
example (a : Nat) : R (id a) a := by apply R.fn; goals; intro x; rfl
example (a : Nat) : R (a + 0) a := by apply R.fn (· + 0); intro x; rfl
example (a : Nat) : R (a + 1) a := by apply R.fn; goals; sorry
example (a b : Nat) (h : R b a) : R a b := by apply (R.iff a b).mpr; goals; exact ⟨h, rfl⟩
example (a b : Nat) (h : R b a) : R a b := by apply (R.iff a b).2; constructor; exact h; rfl
example (a b : Nat) (h : R a b) : R b a := by apply (R.iff a b).1 h
example (a b : Nat) (h : R a b) : R b a := by exact (R.iff a b).1 h |>.1
example (p : Nat → Prop) (h : ∃ x, p x) : True := by apply ex' p h; goals; intros; trivial
example (p : Nat → Prop) (h : ∃ x, p x) : True := by apply ex'; goals; exact h; intros; trivial
example (f : Nat → Nat → Nat) : Nat := by apply f; goals; exact 1; exact 2
example (f : Nat → Nat → Nat) : Nat → Nat := by apply f; goals; exact 1
example (h : ∀ p : Prop, p) : 1 = 2 := by apply h
example (h : p → False) : ¬ p := by apply h
example (h : ¬ p) (hp : p) : False := by apply h; goals; exact hp
example (h : ¬ p) (hp : p) : 1 = 2 := by apply h
example (h : ¬ p) (hp : p) : 1 = 2 := by apply absurd hp; goals; exact h
example (h : a = b) : b = a := by apply h
example (h : a = b) : b = a := by apply Eq.symm; goals; exact h
example (x : Nat) (h : ∀ y, y > x → R x y) : R x (x + 1) := by apply h; goals; exact Nat.lt_succ_self x
example (x : Nat) (h : ∀ y, y > x → R x y) : R x (x + 1) := by apply_all_ways h; exact h _ (Nat.lt_succ_self x)
example (h : ∀ y, R 0 y → R 1 y) (k : R 0 7) : ∃ y, R 1 y := by constructor; apply h; exact k
example (h : ∀ y, R 0 y → R 1 y) (k : R 0 7) : ∃ y, R 1 y := by apply Exists.intro; goals; apply h; exact k
example : ∃ x : Nat, x * x = 9 := by exact ⟨3, rfl⟩
example : ∃ x : Nat, x * x = 9 := by exact ⟨4, rfl⟩
example : ∃ x : Nat, x * x = 9 := by apply Exists.intro 3; goals; rfl
example (h : p ↔ q) (hp : p) : q := by rwa [← h]
example (h : p ∧ q) : p := by apply And.left; goals; exact h
example : Nat := by exact "a"
example : Nat := by exact (_ : Nat)
example (f : {n : Nat} → n > 0 → Nat) : Nat := by apply f; goals; exact Nat.one_pos
example (f : (n : Nat) → (h : n > 0 := by decide) → Nat) : Nat := by apply f 0
example (f : (n : Nat) → (h : n > 0 := by decide) → Nat) : Nat := by apply f 1

/-! Patterns. -/

inductive T | a (n : Nat) (h : n = n) | b (x y : Nat) | c
structure St where (x : Nat) (y : Nat) (h : x = y)
example (h : p ∧ q ∧ r) : r := by rcases h with ⟨_, _, h⟩; goals; exact h
example (h : p ∧ q ∧ r) : r := by rcases h with ⟨-, -, h⟩; goals; exact h
example (h : p ∧ q ∧ r) : r := by rcases h with ⟨hp, hq⟩; goals; exact hq.2
example (h : p ∧ q ∧ r) : r := by rcases h with ⟨hp, hq, hr, more⟩; goals; exact hr
example (h : p ∨ q ∨ r) : r ∨ True := by rcases h with h | h | h <;> goals <;> simp
example (h : p ∨ q ∨ r) : r ∨ True := by rcases h with (h | h) | h <;> goals <;> simp
example (h : (p ∨ q) ∧ r) : r := by rcases h with ⟨_ | _, h⟩ <;> goals <;> exact h
example (h : p ∨ q) : True := by rcases h with h | h | h; goals; trivial; goals; trivial
example (h : ∃ x, x > 5 ∧ x < 7) : ∃ x, x = 6 := by obtain ⟨x, h₁, h₂⟩ := h; goals; exact ⟨x, by omega⟩
example (h : ∃ x, x = 5) : True := by obtain ⟨x, rfl⟩ := h; goals; trivial
example (n : Nat) (h : ∃ x, x = n + 1) : True := by obtain ⟨x, rfl⟩ := h; goals; trivial
example (h : ∃ x : Nat, x = x + 1) : False := by obtain ⟨x, rfl⟩ := h
example (h : 1 = 2) : False := by obtain ⟨⟩ := h
example (h : p) : True := by obtain ⟨⟩ := h; goals; trivial
example (n : Nat) : True := by obtain _ | n := n; goals; trivial; goals; trivial
example (n : Nat) : True := by obtain _ | _ | n := n <;> goals <;> trivial
example (t : T) : True := by rcases t with ⟨n, h⟩ | ⟨x, y⟩ | _ <;> goals <;> trivial
example (t : T) : True := by rcases t with ⟨n, h⟩ | ⟨x⟩ <;> goals <;> trivial
example (s : St) : s.x = s.y := by rcases s with ⟨x, y, h⟩; goals; exact h
example (s : St) : s.x = s.y := by obtain ⟨x, y, rfl⟩ := s; goals; rfl
example (s : St) : s.x = s.y := by rcases h' : s with ⟨x, y, h⟩; goals; exact h
example (h : p ∧ q) : q ∧ p := by obtain ⟨hp, hq⟩ : p ∧ q; goals; exact h; exact ⟨hq, hp⟩
example (h : p ∧ q) : q ∧ p := by obtain ⟨hp : p, hq : q⟩ := h; exact ⟨hq, hp⟩
example (h : p ∧ q) : q ∧ p := by obtain ⟨hp : q, hq⟩ := h; exact ⟨hp, hq⟩
example : (p ∧ q) ∨ r → r ∨ p := by rintro (⟨hp, -⟩ | hr); goals; exact .inr hp; exact .inl hr
example : (∃ x, x = 3) → True := by rintro ⟨x, rfl⟩; goals; trivial
example : ∀ x y : Nat, x = y → y = x := by rintro x _ rfl; goals; rfl
example : ∀ n : Nat, n = n := by rintro (_ | n) <;> goals <;> rfl
example : ∀ x : Nat, x = 3 → x = 3 := by rintro x (h : x = 3); goals; exact h
example (a b : Nat) (h : a + 1 = b + 1) : a = b := by injection h with h; goals; exact h
example (a b : Nat) (h : a + 1 = b + 1) : a = b := by injection h
example (h : T.b 1 2 = T.b x y) : x = 1 := by injection h with h₁ h₂; goals; exact h₁.symm
example (h : T.b 1 2 = T.c) : False := by injection h
example (h : T.a 1 rfl = T.a x h') : x = 1 := by injection h with h; goals; exact h.symm
example (h : [a, b] = [c, d]) : b = d := by injections; goals; assumption
example (h : some (a, b) = some (c, d)) : b = d := by cases h; goals; rfl
example (a b : Nat) (h : a = b) (h' : R a 1) : R b 1 := by subst h; goals; exact h'
example (a b : Nat) (h : b = a) (h' : R a 1) : R b 1 := by subst h; goals; exact h'
example (a : Nat) (h : a = 5) (h' : R a 1) : R 5 1 := by subst h; goals; exact h'
example (a b : Nat) (h : a + 1 = b) (h' : R b 1) : R (a + 1) 1 := by subst h; goals; exact h'
example (a b : Nat) (h : a + 1 = b + 1) : a = b := by subst h; rfl
example (a b : Nat) (h : a = b) (h' : R a 1) : R b 1 := by subst a; goals; exact h'
example (a b : Nat) (h : a = b) (h' : R a 1) : R b 1 := by subst_vars; goals; exact h'
example (a b c : Nat) (h : a = b) (h' : b = c) (k : R a 1) : R c 1 := by subst_eqs; goals; exact k
example (x y : Nat) (h : x + y = 5) : x + y + 1 = 6 := by generalize x + y = z at *; goals; omega
example (x y : Nat) : x + y + 1 = 1 + (x + y) := by generalize h : x + y = z; goals; omega
example (x y : Nat) : x + y + 1 = 1 + (x + y) := by generalize x * y = z; goals; omega
example (x y : Nat) : x + y + 1 = 1 + (x + y) := by generalize x + y = z, x = w; goals; omega
example (v : Fin (n + 1)) : v.val < n + 1 := by generalize h : n + 1 = m at v; goals; omega
example (h : ∀ x, x > 0 → R x x) : R 1 1 := by specialize h 1; goals; exact h Nat.one_pos
example (h : ∀ x, x > 0 → R x x) : R 1 1 := by specialize h _ Nat.one_pos; goals; exact h
example (h : ∀ x, x > 0 → R x x) : R 1 1 := by specialize h 1 (by decide) 3; exact h
example (h : p ∧ q) : p := by specialize h.1; exact h.1
example : Nat → p → Nat → p := by intro _ _ _; rename_i a h b; goals; exact h
example : Nat → p → Nat → p := by intro _ _ _; rename_i h _; goals; exact h
example : Nat → p → Nat → p := by intro _ _ _; rename_i a b c d; assumption
example (n : Nat) (h : n = 1) : n = 1 := by rename Nat => m; goals; rename _ = _ => k; goals; exact k
example (n m : Nat) (h : n = m) : n = m := by replace h : n = m + 0 := h; goals; exact h
example (n m : Nat) (h : n = m) : n = m := by replace h := h.symm; goals; exact h.symm
example (n m : Nat) (h : n = m) (k : h = h) : n = m := by replace h : m = n := h.symm; goals; exact h.symm
example (n m : Nat) (h : n = m) : n = m := by revert n; goals; intro k hk; goals; exact hk
example (n m : Nat) (h : n = m) : n = m := by clear n; exact h
example (n m : Nat) (h : n = m) (k : n > 0) : True := by clear h; goals; clear k n; goals; trivial
example (n : Nat) : ∃ m, m = n := by let k := n; refine ⟨k, ?_⟩; goals; clear_value k; goals; sorry
example (n : Nat) (h : n = 1 ∨ n = 2) : n < 3 := by obtain rfl | rfl := h; goals; decide; decide

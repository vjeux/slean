/-!
Adversarial tactic test (spec 040 FR92, spec 023 FR1): `rw`, `rewrite`, `conv`, `calc`, `subst`, `change`,
`show` and `congr`. Which occurrence is rewritten and which instance the first match fixes, new goals and
their names and order, rewriting below binders with `conv`, each way of moving in a `conv` goal,
equations between propositions and functions, motives that are not type correct, metavariables left
by a lemma, `rfl` tried at the end, and the messages while a tactic block is still being typed.
-/

section
variable (a b c d : Nat) (p q r : Prop) (f g : Nat → Nat) (h2 : Nat → Nat → Nat) (xs ys : List Nat)

/-! `rw`. -/

example (h : a = b) : f a + f a = f b + f b := by rw [h]
example (h : ∀ x, f x = x) : f a + f b = a + b := by rw [h]; trace_state; rw [h]
example (h : ∀ x, f x = x) : f a + f b = a + b := by rw [h, h]
example (h : ∀ x, f x = x) : f a + f b + f a = a + b + a := by rw [h b]; trace_state; rw [h]
example (h : ∀ x y, h2 x y = h2 y x) : h2 a b = h2 b a := by rw [h]
example (h : ∀ x y, h2 x y = h2 y x) : h2 (h2 a b) c = c := by rw [h, h a]; trace_state; sorry
example (h : ∀ x y, h2 x y = h2 y x) : h2 (h2 a b) c = c := by rw [h a b, h _ c]; trace_state; sorry
example (h : ∀ x, 0 < x → f x = 1) (ha : 0 < a) : f a = 1 := by rw [h]; trace_state; exact ha
example (h : ∀ x, 0 < x → f x = 1) (ha : 0 < a) : f a = 1 := by rw [h _ ha]
example (h : ∀ x y, 0 < x → 0 < y → h2 x y = 1) : h2 a b = 1 := by rw [h]; trace_state; all_goals sorry
example (h : ∀ x y, x < y → f x = 1) : f a = 1 := by rw [h]; trace_state; case y => exact a + 1; omega
example (h : ∀ x y, x < y → f x = 1) : f a = 1 := by rw [h a (a + 1)]; omega
example (h : a = b) (h' : b = c) (h'' : f c = d) : f a = d := by rw [h, h', h'']
example (h : p ↔ q) (hq : q) : p := by rw [h]; exact hq
example (h : p ↔ q) (hp : p) : q := by rw [h] at hp; exact hp
example (h : p ↔ q) (hq : q ∧ r) : p ∧ r := by rwa [h]
example (h : a = b) (h1 : f a = 1) (h2 : f a = 2) : f b = 1 ∧ f b = 2 := by rw [h] at h1 h2; exact ⟨h1, h2⟩
example (h : a = b) (h1 : f a = 1) : f a = 1 := by rw [h] at h1 ⊢; exact h1
example (h : a = b) (h1 : f c = 1) : True := by rw [h] at h1
example (h : a = b) : a = b := by rw [h] at h
example (h : a = b) : a = c := by rw [h] at nothing
example (h : a = b) (n : Fin a) (H : n.val = 0) : True := by rw [h] at n; trace_state; trivial
example (h : ∀ x : Nat, x + 0 = x) : (fun x => x + 0) = fun x => x := by rw [h]
example (h : ∀ x : Nat, x + 0 = x) : (fun x => x + 0) = fun x => x := by funext x; rw [h]
example (h : f = g) : f a = g a := by rw [h]
example : a + b = b + a := by rw [Nat.add_comm]
example : a + b + c = a + (b + c) := by rw [Nat.add_assoc]
example : a + b = c := by rw [Nat.mul_comm]
example : a + b = c := by rw [← Nat.add_zero b]; trace_state; sorry
example : a = c := by rw [← Nat.add_zero a]; trace_state; sorry
example (h : a = a) : True := by rw [← h]; trivial
example : f (2 + 3) = f 5 := by rw [show 2 + 3 = 5 from rfl]
example : f (2 + 3) = f 5 := by rw [show 5 = 2 + 3 by rfl]
example (h : f 5 = 1) : f (2 + 3) = 1 := by rw [h]
example (h : f 5 = 1) : f (2 + 3) = 1 := by rw (transparency := .reducible) [h]
def dbl (n : Nat) := n + n
example : dbl a = a + a := by rw [dbl]
example : dbl a = c := by rw [dbl]; trace_state; sorry
def len : List Nat → Nat | [] => 0 | _ :: xs => len xs + 1
example : len (a :: xs) = len xs + 1 := by rw [len]
example : len xs = len xs + 0 := by rw [len]
example : len [a, b] = 2 := by rw [len, len, len]
example (h : xs = ys) (H : ys ≠ []) : xs.head (h ▸ H) = ys.head H := by rw [h]
example (h : xs = ys) (H : xs ≠ []) : xs.head H = xs.head H := by rw [h]
example (h : a = b) (v : Vector Nat a) : v.size = a := by rw [h]
example (h : a = b) : ∀ v : Fin a, v.val < b := by rw [h]; intro v; exact v.2
example (h : a = b) : ∃ v : Fin (a + 1), v.val = 0 := by rw [h]; exact ⟨0, rfl⟩
example (h : a = b) : (⟨a, rfl⟩ : { n // n = a }).val = b := by rw [h]
example (h : a = b) : (⟨a, rfl⟩ : { n // n = a }).val = b := by simp only [h]
example (x : Nat) (h : x = a) : x = a := by rw [h]
example (h : ¬ p) : p = False := by rw [eq_false h]
example (h : p) : p = True := by rw [eq_true h]
example : (a = b) = (b = a) := by rw [eq_comm]
example : (a = b) = (b = a) := by rw [@eq_comm _ a b]
example (h : ∃ x, f x = 1) : ∃ x, f x = 1 := by obtain ⟨x, hx⟩ := h; refine ⟨x, ?_⟩; rw [hx]

/-! `conv`. -/

example (h : a = b) : a + a = b + a := by conv => lhs; arg 1; rw [h]
example (h : a = b) : a + a = a + b := by conv => lhs; rhs; rw [h]
example (h : a = b) : a + a = a + b := by conv => enter [1, 2]; rw [h]
example (h : a = b) : a + a = a + b := by conv => enter [1, 2]; trace_state; exact h
example (h : a = b) : (fun x => x + a) = fun x => x + b := by conv => lhs; ext x; rw [h]
example (h : a = b) : (fun x => x + a) = fun x => x + b := by conv => enter [1, x, 2]; rw [h]
example : (fun x : Nat => 0 + x) = fun x => x := by conv => lhs; intro x; rw [Nat.zero_add]
example (h : a = b) : f a = f b := by conv => pattern a; rw [h]
example (h : a = b) : a + a + a = a + b + a := by conv => pattern (occs := 2) a; rw [h]
example (h : a = b) : a + a + a = b + a + b := by conv in (occs := 1 3) a => all_goals rw [h]
example : a + 0 + (b + 0) = a + b := by conv in _ + 0 => rw [Nat.add_zero]
example : a * (b + c) = a * (c + b) := by conv in b + c => rw [Nat.add_comm]
example (H : f (a + 0) = b) : f a = b := by conv at H => lhs; arg 1; rw [Nat.add_zero]; exact H
example (H : f (a + 0) = b) : f a = b := by conv at H in a + 0 => rw [Nat.add_zero]; exact H
example : a + b + c = c + (b + a) := by conv => lhs; rw [Nat.add_comm]; arg 2; rw [Nat.add_comm]
example : a + 0 = a := by conv => lhs; simp
example : a + 0 = a := by conv => simp
example : a + 0 = a := by conv => lhs; change a
example : a + 0 = a := by conv => lhs; whnf; trace_state
example : (fun x => x + 1) a = a + 1 := by conv => lhs; beta_reduce
example : (fun x => x + 1) a = b := by conv => lhs; reduce; trace_state; tactic => sorry
example : (a, b).1 = a := by conv => lhs; dsimp only
example : dbl a = a + a := by conv => lhs; unfold dbl
example : dbl a = a + a := by conv => lhs; delta dbl; beta_reduce
example (h : p ↔ q) : (r ∧ p) = (r ∧ q) := by conv => lhs; arg 2; rw [h]
example : (if a = a then b else c) = b := by conv => lhs; arg 1; rw [eq_self]; trace_state; tactic => simp
example : f a = f a := by conv => congr <;> skip
example : a + b = b + a := by conv => lhs; args; trace_state; all_goals skip; tactic => exact Nat.add_comm a b
example : a = b := by conv => lhs; skip; trace_state; sorry
example (h : a = b) : a = b := by conv => lhs; tactic => exact h
example (h : a = b) : a = b := by conv => lhs; tactic' => exact h
example (h : a = b) : a = b := by conv => { lhs; rw [h] }
example (h : a = b) : a = b := by conv => (first | rw [Nat.mul_comm] | rw [h])
example : a + b = c := by conv => arg 5
example : a + b = c := by conv => lhs; ext x
example : a + b = c := by conv => pattern _ * _
example : a + b = c := by conv => enter [1, 7]
example : h2 a b = c := by conv => lhs; arg 1; trace_state; sorry
example : h2 a b = c := by conv => lhs; fun; trace_state; sorry
example : h2 a b = c := by conv => lhs; arg @1; trace_state; sorry
example (P : Nat → Prop) (H : ∀ x, P (x + 0)) : ∀ x, P x := by conv at H => ext x; rw [Nat.add_zero]; exact H
example : (∀ x : Nat, x + 0 = x) ↔ True := by conv => lhs; ext x; rw [Nat.add_zero]; trace_state; tactic => simp
example : (let x := a; x + 0) = a := by conv => lhs; zeta; trace_state; tactic => rfl
example : (a + 0) = a := by conv => lhs; norm_num

/-! `calc`, `subst`, `change`, `congr` and others. -/

example (h : a = b) (h' : b = c) (h'' : c = d) : a = d := calc
  a = b := h
  _ = c := h'
  _ = d := by rw [h'']
example (h : a ≤ b) (h' : b < c) (h'' : c = d) : a < d := calc
  a ≤ b := h
  _ < c := h'
  _ = d := h''
example (h : a ≤ b) (h' : b < c) : a < c := by
  calc a
    _ ≤ b := h
    _ < c := h'
example (h : a = b) (h' : b = c) : a = c := by calc
  a = b := h
  _ = d := by sorry
example (h : a = b) : a = c := by calc a = b := h; _ = b := rfl
example (h : a = b) (h' : c = d) : a = b := by calc c = d := h'
example (h : a = b) : f a = f b := by subst h; rfl
example (h : a = b) : f a = f b := by subst b; rfl
example (h : a = b) : f a = f b := by subst a; trace_state; rfl
example (h : a = f a) : True := by subst h; trivial
example (h : a + 1 = b) : b = a + 1 := by subst h; rfl
example (h : a = 5) : a = 5 := by subst h; rfl
example (h : a + 0 = b) : a = b := by change a = b at h; exact h
example (h : a + 0 = b) : a = b := by change a = c at h; exact h
example : a + 0 = a := by change a = a; rfl
example : a + 0 = a := by change a = b; rfl
example : a + 0 = a := by show a = _; rfl
example : a = b ∨ a + 0 = a := by right; show a = a; rfl
example (h : a = b) (h' : c = d) : h2 a c = h2 b d := by congr
example (h : a = b) : h2 a c = h2 b c := by congr 1
example (h : a = b) : f (f a) = f (f b) := by congr 1; trace_state; congr
example (h : a = b) : f (f a) = f (f b) := by congr 2
example : f (a + b) = f (b + a) := by congr 1; exact Nat.add_comm a b
example : f (a + b) = f (b + a) := by congr; trace_state; all_goals sorry
example : (fun x => f x) = g := by funext x; trace_state; sorry
example (h : ∀ x, f x = g x) : f = g := by funext; apply h
example (h : a = b) : b = a := by symm; exact h
example (h : a = b) : b = a := by symm at h; exact h
example (h : a = b) (h' : b = c) : a = c := by trans b; exact h; exact h'
example (h : a = b) : b = a := by exact h ▸ rfl
example (h : a = b) (H : f a = 1) : f b = 1 := h ▸ H
example (h : a = b) (H : f b = 1) : f a = 1 := h ▸ H
example : a = b := by exact rfl
example (h : a = b) : HEq a b := by rw [h]
example (h : a = b) : HEq a b := by exact heq_of_eq h
example (h : p = q) (hp : p) : q := by cases h; exact hp
example (h : p = q) (hp : p) : q := h.mp hp
example (h : p = q) (hp : p) : q := cast h hp

/-! While it is being typed. -/

example (h : a = b) : a = b := by rw [
example (h : a = b) : a = b := by rw [h,
example (h : a = b) : a = b := by rw [h] at
example (h : a = b) : a = b := by rw [h, undefinedLemma]
example (h : a = b) (h' : c = d) : f a = f b := by rw [h, h']
example (h : a = b) : a = b := by rw []; exact h
example (h : a = b) : a = b := by conv =>
example (h : a = b) : a = b := by conv => lhs; rw [
example (h : a = b) : a = b := by conv => lhs; undefinedConv
example (h : a = b) : a = b := by calc
example (h : a = b) : a = b := by calc a = b := 
example (h : a = b) : a = b := by change
example (h : a = b) : a = b := by exact h
end

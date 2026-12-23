/-!
Adversarial tactic test (spec 040 FR92, spec 023 FR1): `cases`, `induction`, `rcases`, `rintro`, `obtain`,
`injection`, `contradiction`, `split` and `generalize`. Indices that are not variables, dependent motives,
hypotheses that depend on the major premise, custom eliminators, nested and mutual inductions,
names and their accessibility, `with` alternatives missing, extra, repeated or misnamed, `using`,
`generalizing`, patterns of every shape, and terms (not variables) taken apart.
-/

inductive Vec (α : Type) : Nat → Type | nil : Vec α 0 | cons (a : α) (v : Vec α n) : Vec α (n + 1)
inductive Le' : Nat → Nat → Prop | refl (n) : Le' n n | step : Le' n m → Le' n (m + 1)
inductive Tree | leaf | node (l : Tree) (x : Nat) (r : Tree)
inductive Rose | node (kids : List Rose)
mutual
inductive Ev : Nat → Prop | z : Ev 0 | s : Od n → Ev (n + 1)
inductive Od : Nat → Prop | s : Ev n → Od (n + 1)
end
structure Two where (a b : Nat) (h : a = b)

section
variable (a b c n m : Nat) (p q r : Prop) (f : Nat → Nat) (xs ys : List Nat)

/-! `cases`. -/

example (h : p ∨ q) : q ∨ p := by cases h with | inl hp => exact .inr hp | inr hq => exact .inl hq
example (h : p ∨ q) : q ∨ p := by cases h; trace_state; exact .inr ‹p›; exact .inl ‹q›
example (h : p ∨ q) : q ∨ p := by cases h <;> simp [*]
example (h : p ∧ q) : q := by cases h with | intro hp hq => exact hq
example (n : Nat) : n = 0 ∨ n > 0 := by cases n with | zero => left; rfl | succ k => right; exact Nat.succ_pos k
example (n : Nat) (h : n > 0) : ∃ k, n = k + 1 := by cases n with | zero => trace_state; contradiction | succ k => trace_state; exact ⟨k, rfl⟩
example (h : a = b) (h' : b = a + 1) : False := by cases h; omega
example (h : a = f a) : True := by cases h; trivial
example (h : a + 1 = b + 1) : a = b := by cases h; rfl
example (h : 0 = 1) : p := by cases h
example (h : a = a + 1) : p := by cases h
example (h : a :: xs = b :: ys) : a = b := by cases h; rfl
example (h : HEq a b) : a = b := by cases h; rfl
example (v : Vec Nat 0) : v = .nil := by cases v; rfl
example (v : Vec Nat (n + 1)) : ∃ a w, v = .cons a w := by cases v with | cons a w => exact ⟨a, w, rfl⟩
example (v : Vec Nat (n + m)) : True := by cases v
example (v : Vec Nat (f n)) : True := by cases v <;> trivial
example (v : Vec Nat n) (h : n = 0) : HEq v (Vec.nil : Vec Nat 0) := by subst h; cases v; rfl
example (v : Vec Nat n) (h : n = 0) : HEq v (Vec.nil : Vec Nat 0) := by cases v with | nil => rfl | cons a w => simp at h
example (h : Le' (n + 1) n) (k : ∀ n m, Le' n m → n ≤ m) : False := by have := k _ _ h; omega
example (h : Le' n 0) : n = 0 := by cases h; rfl
example (h : Le' 3 2) : False := by cases h with | step h => cases h with | step h => cases h with | step h => cases h
example (h : Od 0) : False := by cases h
example (h : Ev 1) : False := by cases h with | s h => cases h
example (t : Two) : t.a = t.b := by cases t with | mk a b h => exact h
example (t : Two) : t.b = t.a := by cases t; simp_all
example (n : Nat) : n = n := by cases h : n with | zero => trace_state; rfl | succ k => rfl
example (n : Nat) : f n = f n := by cases h : f n with | zero => trace_state; rfl | succ k => trace_state; rfl
example (n : Nat) (h : f n = 0) : f n ≤ 1 := by cases f n; trace_state; simp; simp at h
example (n : Nat) : n < 5 ∨ 5 ≤ n := by cases Nat.lt_or_ge n 5 with | inl h => exact .inl h | inr h => exact .inr h
example (b : Bool) : b = true ∨ b = false := by cases b; right; rfl; left; rfl
example [Decidable p] : p ∨ ¬ p := by cases (inferInstance : Decidable p) with | isTrue h => exact .inl h | isFalse h => exact .inr h
example (n : Nat) : n = 0 ∨ n > 0 := by cases n with | zero => simp
example (n : Nat) : n = 0 ∨ n > 0 := by cases n with | zero => simp | succ => simp | extra => simp
example (n : Nat) : n = 0 ∨ n > 0 := by cases n with | zero => simp | zero => simp | succ n => simp
example (n : Nat) : n = 0 ∨ n > 0 := by cases n with | zero | succ n => simp
example (n : Nat) : n = 0 ∨ n > 0 := by cases n with | _ => simp
example (n : Nat) : n = 0 ∨ n > 0 := by cases n with | zero => simp | _ n => simp
example (n : Nat) : n = 0 ∨ n > 0 := by cases n with simp | zero => skip
example (n : Nat) : n = 0 ∨ n > 0 := by cases n with | succ a b => simp | zero => simp
example (n : Nat) : n = 0 ∨ n > 0 := by cases undefinedVar
example (n : Nat) : n = 0 ∨ n > 0 := by cases f
example (n m : Nat) : n = m ∨ n ≠ m := by cases n, m with | zero, zero => simp
example (x : Nat × Nat) (h : x = (a, b)) : x.1 = a := by cases x; cases h; rfl
example (h : ∃ x, x = a ∧ f x = b) : f a = b := by cases h with | intro x h => cases h with | intro h1 h2 => rw [← h1, h2]
example (h : ∃ x, x = a ∧ f x = b) : f a = b := by let ⟨x, h1, h2⟩ := h; rw [← h1, h2]

/-! `induction`. -/

def sum : List Nat → Nat | [] => 0 | x :: xs => x + sum xs
def dbl : Nat → Nat | 0 => 0 | n + 1 => dbl n + 2
theorem dbl_eq (n : Nat) : dbl n = 2 * n := by induction n with | zero => rfl | succ n ih => simp only [dbl, ih]; omega
theorem sum_append : sum (xs ++ ys) = sum xs + sum ys := by induction xs with
  | nil => simp [sum]
  | cons x xs ih => simp [sum, ih, Nat.add_assoc]
def rev : List Nat → List Nat → List Nat | [], acc => acc | x :: xs, acc => rev xs (x :: acc)
example (acc : List Nat) : (rev xs acc).length = xs.length + acc.length := by
  induction xs with
  | nil => simp [rev]
  | cons x xs ih => trace_state; simp [rev, ih]
example (acc : List Nat) : (rev xs acc).length = xs.length + acc.length := by
  induction xs generalizing acc with
  | nil => simp [rev]
  | cons x xs ih => trace_state; simp [rev, ih]; omega
example (h : Le' n m) : n ≤ m := by induction h with | refl => exact Nat.le_refl _ | step _ ih => exact Nat.le_succ_of_le ih
example (h : Le' n m) (h' : Le' m c) : Le' n c := by induction h' with | refl => exact h | step _ ih => trace_state; exact .step ih
example (h : Le' (n + 1) m) : Le' n m := by induction h with | refl => trace_state; exact .step (.refl _) | step _ ih => exact .step ih
example (h : Le' n 5) : n ≤ 5 := by induction h with | refl => omega | step _ ih => omega
example (h : Le' n (m + 0)) : n ≤ m := by generalize hk : m + 0 = k at h; induction h with | refl => omega | step _ ih => trace_state; omega
example (n : Nat) (h : 0 < n) : ∃ k, n = k + 1 := by induction n with | zero => trace_state; contradiction | succ n ih => trace_state; exact ⟨n, rfl⟩
example (n : Nat) : 0 ≤ n := by induction n; trace_state; simp; simp
example (n : Nat) : 0 ≤ n := by induction n <;> simp
example (n : Nat) : 0 ≤ n := by induction n with | succ n ih => simp | zero => simp
example (n : Nat) : 0 ≤ n := by induction n with | zero => simp
example (n : Nat) : 0 ≤ f n := by induction f n with | zero => trace_state; simp | succ => simp
example (n : Nat) : 0 ≤ f n := by induction h : f n with | zero => trace_state; simp | succ k ih => trace_state; simp
example (n : Nat) : n < 5 → n ≤ 5 := by induction n using Nat.strongRecOn with | ind n ih => trace_state; omega
example (n : Nat) : n = n := by induction n using Nat.rec with | zero => rfl | succ n ih => rfl
example (n m : Nat) : n + m = m + n := by induction n, m using Nat.diffInduction with | _ => omega
theorem two_step {P : Nat → Prop} (n : Nat) (zero : P 0) (one : P 1) (more : ∀ n, P n → P (n + 1) → P (n + 2)) : P n := by
  have : P n ∧ P (n + 1) := by induction n with | zero => exact ⟨zero, one⟩ | succ n ih => exact ⟨ih.2, more _ ih.1 ih.2⟩
  exact this.1
example (n : Nat) : n % 2 < 2 := by induction n using two_step with | zero => simp | one => simp | more n h1 h2 => trace_state; omega
example (n : Nat) : n % 2 < 2 := by induction n using undefinedElim with | zero => simp
@[elab_as_elim, induction_eliminator] def myElim {P : Nat → Prop} (base : P 0) (next : ∀ k, P k → P (k + 1)) (n : Nat) : P n := by induction n using Nat.rec with | zero => exact base | succ k ih => exact next k ih
example (n : Nat) : 0 ≤ n := by induction n with | base => simp | next k ih => trace_state; simp
example (n : Nat) : 0 ≤ n := by induction n with | zero => simp | succ k ih => simp
example (t : Tree) : t = t := by induction t with | leaf => rfl | node l x r ihl ihr => trace_state; rfl
example (t : Rose) : t = t := by induction t with | node kids ih => rfl
example (t : Rose) : t = t := by cases t with | node kids => rfl
example (h : Ev n) : n = n := by induction h with | z => rfl | s h ih => rfl
example (h : Ev n) : ∃ k, n = 2 * k ∨ n = 2 * k + 1 := by cases h with | z => exact ⟨0, .inl rfl⟩ | s h => cases h; exact ⟨n / 2, by omega⟩
theorem byStructural : ∀ (t : Tree), t = t | .leaf => rfl | .node l x r => by have := byStructural l; rfl
example (n : Nat) (ih : n = 5) : n = 5 := by induction n; trace_state; all_goals sorry
example (h : n = 0) : n = 0 := by induction h with | refl => rfl

/-! `rcases`, `rintro` and `obtain`. -/

example (h : p ∧ q ∧ r) : r := by rcases h with ⟨-, -, hr⟩; trace_state; exact hr
example (h : p ∧ q ∧ r) : r := by rcases h with ⟨hp, hqr⟩; exact hqr.2
example (h : p ∧ q ∧ r) : r := by obtain ⟨_, _, _⟩ := h; assumption
example (h : (p ∨ q) ∧ r) : (p ∧ r) ∨ (q ∧ r) := by rcases h with ⟨hp | hq, hr⟩; exacts [.inl ⟨hp, hr⟩, .inr ⟨hq, hr⟩]
example (h : p ∨ q ∨ r) : r ∨ q ∨ p := by rcases h with h | h | h <;> simp [h]
example (h : p ∨ q ∨ r) : r ∨ q ∨ p := by rcases h with (h | h) | h <;> simp [h]
example (h : p ∨ q ∨ r) : r ∨ q ∨ p := by rcases h with h | h; trace_state; all_goals simp [h]
example (h : ∃ x, x = a ∧ f x = b) : f a = b := by obtain ⟨x, rfl, h⟩ := h; exact h
example (h : ∃ x, x = a ∧ f x = b) : f a = b := by obtain ⟨x, rfl, rfl⟩ := h; rfl
example (h : ∃ x, a = x ∧ f x = b) : f a = b := by obtain ⟨_, rfl, h⟩ := h; exact h
example (h : ∃ x y : Nat, x + y = a) : True := by obtain ⟨x, y, h : x + y = a⟩ := h; trivial
example (h : ∃ x : Nat, x > 5) : ∃ y : Nat, y > 4 := by obtain ⟨x, hx⟩ : ∃ x : Nat, x > 5 := h; exact ⟨x, by omega⟩
example : ∃ x : Nat, x > 5 := by obtain ⟨x, hx⟩ : ∃ x : Nat, x > 7; trace_state; exact ⟨8, by omega⟩; exact ⟨x, by omega⟩
example (x : Nat × Nat × Nat) (h : x.2.1 = 5) : x.2.1 = 5 := by obtain ⟨x, y, z⟩ := x; trace_state; exact h
example (x : Nat) : x = 0 ∨ ∃ y, x = y + 1 := by rcases x with _ | y; left; rfl; right; exact ⟨y, rfl⟩
example (x : Nat) : x = 0 ∨ ∃ y, x = y + 1 := by rcases h : x with _ | y; trace_state; left; rfl; right; exact ⟨y, rfl⟩
example (xs : List Nat) : xs = [] ∨ xs.length > 0 := by rcases xs with _ | ⟨x, _ | ⟨y, zs⟩⟩ <;> simp
example (h : a = b) : b = a := by rcases h with rfl; rfl
example (h : a = b) : b = a := by rcases h with ⟨⟩; rfl
example (h : False) : p := by rcases h with ⟨⟩
example (h : False) : p := by rcases h
example (h : a + 1 = b + 1 ∧ p) : p := by rcases h with ⟨⟨⟩, h⟩; exact h
example (h : p ∧ q) : p := by rcases h with ⟨a, b, c⟩; exact a
example (h : p ∧ q) : p := by rcases h with ⟨a⟩; exact a
example (h : p ∧ q) : p := by rcases h with a | b; exact a.1
example : p ∧ q → q := by rintro ⟨-, hq⟩; exact hq
example : p ∨ q → q ∨ p := by rintro (hp | hq); exacts [.inr hp, .inl hq]
example : (∃ x, x = a) → True := by rintro ⟨x, rfl⟩; trivial
example : ∀ x : Nat, x = a → f x = f a := by rintro x rfl; rfl
example : ∀ x y : Nat, x = y → y = x := by rintro x _ rfl; rfl
example : ∀ (h : p ∧ q) (n : Nat), p := by rintro ⟨hp, -⟩ (n : Nat); exact hp
example : p ∧ q → p := by intro ⟨hp, hq⟩; exact hp
example : p ∨ q → q ∨ p := by intro | .inl h => exact .inr h | .inr h => exact .inl h
example : ∀ n : Nat, n = 0 ∨ n > 0 := by intro | 0 => simp | n + 1 => simp
example (h : p) : p := by rcases h with (h : q); exact h
example (h : ∃ x, P x) : True := by rcases h with ⟨x, hx⟩ | y; trivial

/-! `injection`, `contradiction`, `split`, `generalize`, `exists`, `constructor`, `exfalso`. -/

example (h : a + 1 = b + 1) : a = b := by injection h
example (h : a :: xs = b :: ys) : a = b ∧ xs = ys := by injection h with h1 h2; exact ⟨h1, h2⟩
example (h : a :: xs = b :: ys) : a = b ∧ xs = ys := by injections; trace_state; constructor <;> assumption
example (h : f a = f b) : a = b := by injection h
example (h : [] = a :: xs) : p := by injection h
example (h : ¬ p) (hp : p) : q := by contradiction
example (h : a ≠ a) : q := by contradiction
example (h : 5 < 3) : q := by contradiction
example (h : p) : q := by contradiction
example (h : a = 0) (h' : 0 = a + 1) : q := by contradiction
example (h : none = some a) : q := by contradiction
example : (if a = b then 1 else 2) > 0 := by split; trace_state; all_goals simp
example (h : (if a = b then 1 else 2) = 1) : a = b := by split at h; assumption; contradiction
example : (match n with | 0 => 1 | k + 1 => k + 1) > 0 := by split; all_goals simp
example (h : (match n, m with | 0, 0 => true | _, _ => false) = true) : n = 0 := by split at h; rfl; trace_state; contradiction
example : (if a = b then (if b = c then 1 else 2) else 3) > 0 := by split; split; all_goals simp
example : f a > 0 := by split
example : (if h : a < 5 then (⟨a, h⟩ : Fin 5).val else 0) < 5 := by split <;> simp_all
example (h : f (a + b) = c) : f (a + b) = c := by generalize a + b = k at *; trace_state; exact h
example (h : f (a + b) = c) : f (a + b) = c := by generalize a + b = k; trace_state; sorry
example (h : f (a + b) = c) : f (a + b) = c := by generalize hk : a + b = k at h ⊢; trace_state; exact h
example : f (a + b) = f (a + b) := by generalize hk : f (a + b) = k, hj : a + b = j; trace_state; rfl
example : f a = f a := by generalize a * b = k; rfl
example (v : Fin (a + 0)) (h : v.val = 0) : v.val = 0 := by generalize a + 0 = k at v; exact h
example : ∃ x : Nat, x = 5 := by exists 5
example : ∃ x y : Nat, x + y = 5 := by exists 2, 3
example : ∃ x y : Nat, x + y = 5 := by exists 2, 4
example : ∃ x : Nat, x > a := by refine ⟨?x, ?h⟩; case x => exact a + 1; case h => omega
example : ∃ x : Nat, x > a := by constructor; trace_state; exact Nat.lt_succ_self a
example : ∃ x : Nat, x > a := ⟨_, Nat.lt_succ_self a⟩
example (hp : p) (hq : q) : p ∧ q := by constructor; case left => exact hp; case right => exact hq
example (hp : p) (hq : q) : p ∧ q := by constructor; case right => exact hq; exact hp
example (hp : p) (hq : q) : p ∧ q := by and_intros; exact hp; exact hq
example (h : p) (h' : ¬ p) : a = b := by exfalso; exact h' h
example (hp : p) : p ∨ q := by left; exact hp
example (hp : p) : p ∧ q := by left; exact hp
example : p ∨ q := by right; trace_state; sorry
example (h : ∀ x, x = a → p) : p := by apply h; trace_state; rfl
example (h : p → q → r) (hp : p) (hq : q) : r := by apply h <;> assumption
example (h : p → q → r) (hp : p) : r := by apply h hp; trace_state; sorry
example (h : p → q → r) : r := by refine h ?_ ?_; trace_state; all_goals sorry
example (h : p → q → r) : r := by refine h _ _
example (h : p → q) (h' : q → r) : p → r := by intro hp; specialize h hp; trace_state; exact h' h
example (h : ∀ x y : Nat, x = y) : a = b := by specialize h a; trace_state; exact h b
example (h : p ↔ q) : q ↔ p := by constructor; trace_state; exact h.mpr; exact h.mp
example (h : ¬ (p ∨ q)) : ¬ p ∧ ¬ q := by constructor <;> intro x <;> apply h <;> simp [x]
example : p → p := by intro; assumption
example : p → q → p := by intros; assumption
example : p → q → p := by intros h; exact h
example : ∀ x : Nat, x = x := by intro x y; rfl
example (h : p) : p := by revert h; trace_state; exact id
example (n : Nat) (h : n = 0) (h' : h = h) : True := by revert n; trace_state; intros; trivial
example (n : Nat) (h : n = 0) : n = 0 := by clear h; trace_state; sorry
example (n : Nat) (h : n = 0) : n = 0 := by clear n
example (n : Nat) (h : n = 0) : n = 0 := by rename_i x; exact h
example : ∀ n : Nat, n = 0 → True := by intro _ _; rename_i n h; trace_state; trivial
example (h : p) : p := by rename p => hp; exact hp
end

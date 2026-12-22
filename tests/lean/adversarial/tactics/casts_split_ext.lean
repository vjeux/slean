import Std
/-!
Adversarial tactic test (spec 040 FR92, spec 023 FR1): the tactics that look at a goal's shape. `split` on every kind
of `match` and `if`, nested, overlapping, in hypotheses, with names; `norm_cast`, `push_cast`,
`exact_mod_cast` and `simp`'s casts over every numeric type; `ext` and `funext` to several depths and with
patterns; `congr`, `ac_rfl`, `rfl` under each transparency, `decide` with each option, `simp_arith`-like
goals, `injection`, `nofun`, `nomatch`, `contradiction`, `infer_instance`, `simpa`, `dsimp`, `unfold` and `delta`.
-/

/-! ## split -/
example (n : Nat) : (if n = 0 then 1 else 2) > 0 := by split; (trace_state; decide); (trace_state; decide)
example (n : Nat) (h : (if n = 0 then 1 else 2) = 2) : n ≠ 0 := by split at h; (trace_state; contradiction); (assumption)
example (n : Nat) : (match n with | 0 => 1 | n + 1 => n + 1) > 0 := by split <;> trace_state <;> omega
example (n : Nat) : (match n with | 0 => 1 | 1 => 2 | n + 2 => n + 1) > 0 := by split <;> trace_state <;> omega
example (n m : Nat) : (match n, m with | 0, _ => 1 | _, 0 => 2 | n + 1, m + 1 => n + m + 1) > 0 := by split <;> trace_state <;> omega
example (n m : Nat) : (match n, m with | 0, 0 => 1 | _, _ => 2) > 0 := by split; trace_state; decide; rename_i h; trace_state; decide
example (n : Nat) (h : n > 0) : (match n, h with | n + 1, _ => n + 1) > 0 := by split; trace_state; omega
example (o : Option Nat) (h : o ≠ none) : (match o with | some x => x + 1 | none => 0) > 0 := by split; (omega); (contradiction)
example (o : Option Nat) (h : (match o with | some x => x | none => 0) = 5) : o = some 5 := by split at h; (trace_state; simp [h]); (contradiction)
example (xs : List Nat) : (match xs with | [] => 0 | [a] => a | a :: b :: _ => a + b) ≥ 0 := by split <;> trace_state <;> omega
example (s : String) : (match s with | "a" => 1 | "b" => 2 | _ => 3) > 0 := by split <;> trace_state <;> decide
example (c : Char) : (match c with | 'a' => 1 | _ => 3) > 0 := by split <;> trace_state <;> decide
example (n : Nat) : (match n with | 5 => 1 | 100 => 2 | _ => 3) > 0 := by split <;> trace_state <;> decide
example (n : Nat) : (if n = 0 then if n = 1 then 1 else 2 else 3) > 0 := by split; trace_state; split <;> trace_state <;> decide; decide
example (n : Nat) : (if n = 0 then if n = 1 then 1 else 2 else 3) > 0 := by repeat' split; all_goals trace_state; all_goals decide
example (n : Nat) : (if h : n = 0 then 1 else n) > 0 := by split; (decide); (trace_state; omega)
example (n : Nat) (p : Nat → Prop) (h : p (if n = 0 then 1 else 2)) : p 1 ∨ p 2 := by split at h <;> simp_all
example (n : Nat) (p : Nat → Prop) (h : p 1 ∧ p 2) : p (if n = 0 then 1 else 2) := by split <;> simp [h]
example (n : Nat) (p : Nat → Prop) (h : p 1 ∧ p 2) : p (if n = 0 then 1 else 2) := by split; exact h.1; exact h.2
example (n : Nat) : n = n := by split; rfl
example (b : Bool) : (if b then 1 else 2) > 0 := by split <;> trace_state <;> decide
example (b : Bool) : (match b with | true => 1 | false => 2) > 0 := by split <;> trace_state <;> decide
example (b : Bool) : (bif b then 1 else 2) > 0 := by split; decide
example (f : Nat → Nat) (n : Nat) : (match f n with | 0 => 1 | k + 1 => k + 1) > 0 := by split; (trace_state; decide); (trace_state; omega)
example (f : Nat → Nat) (n : Nat) (h : f n = 0) : (match f n with | 0 => 1 | k + 1 => k) = 1 := by split; (rfl); (simp_all)
example (x : Nat × Nat) : (match x with | (a, b) => a + b) = x.1 + x.2 := by split; trace_state; rfl
example (n : Nat) (v : Fin n) : (match n, v with | _ + 1, v => v.val) < n := by split; trace_state; omega
example (n : Nat) (h : (if n < 5 then some n else none) = some m) : m < 5 := by split at h; (cases h; assumption); (contradiction)
example (a b : Nat) (h : (if a = b then 1 else 0) = (if b = a then 1 else 0)) : True := by split at h <;> trace_state <;> trivial
example (a b : Nat) (h : if a = b then a = 1 else b = 2) : a = 1 ∨ b = 2 := by split at h; (exact .inl h); (exact .inr h)
example (n : Nat) : (match h : n with | 0 => 1 | k + 1 => k + 1 + 0) > 0 := by split; (decide); (trace_state; omega)
example (n : Nat) (h : n = 1 → False) : (match n with | 1 => 0 | _ => 5) = 5 := by split; (exact (h rfl).elim); (rfl)

/-! ## Casts -/
example (a b : Nat) (h : (a : Int) = b) : a = b := by exact_mod_cast h
example (a b : Nat) (h : a = b) : (a : Int) = b := by exact_mod_cast h
example (a b : Nat) (h : (a : Int) + b < 5) : a + b < 5 := by exact_mod_cast h
example (a b : Nat) (h : (a : Int) + b < 5) : a + b < 5 := by norm_cast at h
example (a b : Nat) (h : (a : Int) * b ≤ 5 * a) : a * b ≤ 5 * a := by norm_cast at h
example (a b : Nat) : ((a + b : Nat) : Int) = a + b := by push_cast; trace_state; rfl
example (a b : Nat) (h : b ≤ a) : ((a - b : Nat) : Int) = a - b := by push_cast [h]; trace_state; omega
example (a b : Nat) : ((a - b : Nat) : Int) = max 0 ((a : Int) - b) := by push_cast; trace_state; omega
example (a : Nat) : ((a : Int) : Int) = a := by norm_cast
example (a : Nat) (h : (a : Int) ∣ 6) : a ∣ 6 := by exact_mod_cast h
example (a b : Nat) (h : (a : Int) = b + 1) : a = b + 1 := by norm_cast at h; trace_state; exact h
example (a b : Nat) (h : ¬ (a : Int) = b) : a ≠ b := by norm_cast at h
example (a b : Nat) (h : (a : Int) = 3) : a = 3 := by norm_cast at h
example (a : Fin 5) (h : (a : Nat) = 3) : a = 3 := by omega
example (a b : Fin 5) (h : (a : Nat) = b) : a = b := by ext; exact h
example (p : Prop) [Decidable p] (h : (decide p : Prop)) : p := by simpa using h
example (a : UInt8) : a.toNat < 256 := by exact a.toNat_lt
example (n : Nat) (h : n < 256) : (UInt8.ofNat n).toNat = n := by simp; omega
example (x : Int) (h : 0 ≤ x) : (x.toNat : Int) = x := by simp [h]
example (x : Int) (h : 0 ≤ x) : (x.toNat : Int) = x := by norm_cast
example (a b : Nat) (h : (a : Int) = b) : a = b := by assumption_mod_cast
example (a b : Nat) (h : (a : Int) < b) : a < b := by apply_mod_cast h
example (a b c : Nat) (h : (a : Int) = b) (h' : a = c) : (b : Int) = c := by rw_mod_cast [← h']; exact_mod_cast h.symm

/-! ## ext, congr, rfl -/
example (f g : Nat → Nat) (h : ∀ x, f x = g x) : f = g := by ext x; trace_state; exact h x
example (f g : Nat → Nat → Nat) (h : ∀ x y, f x y = g x y) : f = g := by ext x y; exact h x y
example (f g : Nat → Nat → Nat) (h : ∀ x y, f x y = g x y) : f = g := by ext x : 1; trace_state; ext y; exact h x y
example (f g : Nat → Nat × Nat) (h : ∀ x, f x = g x) : f = g := by ext x <;> trace_state <;> rw [h]
example (f g : Nat → Nat × Nat) (h : ∀ x, f x = g x) : f = g := by ext x : 1; exact h x
example (a b : Nat × Nat) (h : a.1 = b.1) (h' : a.2 = b.2) : a = b := by ext; (exact h); (exact h')
example (a b : Nat × Nat) (h : a.1 = b.1) (h' : a.2 = b.2) : a = b := by apply Prod.ext <;> assumption
example (p q : Prop) (h : p → q) (h' : q → p) : p = q := by ext; trace_state; exact ⟨h, h'⟩
example (a b : Array Nat) (h : a.size = b.size) (h' : ∀ i h₁ h₂, a[i]'h₁ = b[i]'h₂) : a = b := by ext i h₁ h₂; (exact h); (exact h' i h₁ h₂)
example (a b : Unit) : a = b := by ext
example (a b : Nat) (h : a = b) : a = b := by ext; exact h
example (f g : Nat → Nat) (h : f = g) : f = g := by funext x; rw [h]
example (f g : (x : Nat) → x = x → Nat) (h : f = g) : f = g := by funext x hx; trace_state; rw [h]
example (f g : Nat × Nat → Nat) (h : f = g) : f = g := by funext ⟨a, b⟩; trace_state; rw [h]
example (f : Nat → Nat) (a b : Nat) (h : a = b) : f a + 1 = f b + 1 := by congr
example (f : Nat → Nat) (a b : Nat) (h : a = b) : f a + 1 = f b + 1 := by congr 1; trace_state; rw [h]
example (f g : Nat → Nat) (a b : Nat) (h : a = b) (h' : f = g) : f a + 1 = g b + 1 := by congr
example (f : Nat → Nat) (a b c d : Nat) : f a + c = f b + d := by congr 1 <;> trace_state <;> sorry
example (f : Nat → Nat) (a b c d : Nat) : f a + c = f b + d := by congr <;> trace_state <;> sorry
example (p q r : Prop) (h : p ↔ q) : (p ∧ r) ↔ (q ∧ r) := by rw [h]
example (p q r : Prop) (h : p ↔ q) : (p ∧ r) = (q ∧ r) := by congr; trace_state; exact propext h
example (a b c : Nat) : a + b + c = c + b + a := by ac_rfl
example (a b c d : Nat) : a * b * (c * d) = d * (b * c) * a := by ac_rfl
example (a b c : Nat) : a - b - c = c - b - a := by ac_rfl
example (a b c : Nat) : max a (max b c) = max (max c a) b := by ac_rfl
example (a b c : Nat) (h : a + b + c = 5) : c + b + a = 5 := by ac_nf at h ⊢; trace_state; exact h
example (p q r : Prop) : (p ∧ q ∧ r) = ((r ∧ q) ∧ p) := by ac_rfl
def semi (n : Nat) := n + 1
@[irreducible] def irr (n : Nat) := n + 1
example : semi 1 = 2 := by rfl
example : semi 1 = 2 := by with_reducible rfl
example : irr 1 = 2 := by rfl
example : irr 1 = 2 := by with_unfolding_all rfl
example : irr 1 = 2 := by unfold irr; rfl
example : irr 1 = 2 := by delta irr; rfl
example : 2 ^ 100 % 7 = 2 := by rfl
example : 1 = 2 := by rfl
example : (1, 2) = (1, 1 + 1) := by rfl
example (a : Nat) : a = a + 0 := by rfl
example (a : Nat) : a = 0 + a := by rfl
example : 1 ≤ 1 := by rfl
example (a : Nat) : a ≤ a := by rfl
example (p : Prop) : p ↔ p := by rfl
example (a : Nat) : HEq a a := by rfl
example (f : Nat → Nat) (h : ∀ x, f x = 0) : f = fun _ => 0 := by rfl
example : (fun x : Nat => x + 0) = id := by rfl
example (x y : Unit) : x = y := by rfl
example (p : Prop) (h k : p) : h = k := by rfl
example (x : Nat × Nat) : x = (x.1, x.2) := by rfl

/-! ## decide -/
example : ∀ x : Fin 5, x.val < 5 := by decide
example : ∃ x : Fin 5, x.val = 3 := by decide
example : ∃ x : Fin 5, x.val = 7 := by decide
example : ∀ x < 10, x * x < 100 := by decide
example (n : Nat) : n = n := by decide
example (n : Nat) (h : n = 3) : n = 3 := by decide
example (n : Nat) : n = n := by decide +revert
example : 1000 * 1000 = 1000000 := by decide
example : 10000 * 10000 = 100000000 := by decide +kernel
example : 1 = 2 := by decide +kernel
example : Nat.gcd 100 75 = 25 := by decide
example : ¬ 10 ∣ 101 := by decide
example : "abc" < "abd" := by decide
example : 'a' ≠ 'b' := by decide
example : (5 : Int) - 7 = -2 := by decide
example : [1, 2, 3].Pairwise (· < ·) := by decide
example (p : Prop) : p ∨ ¬ p := by decide
example (p : Prop) [Decidable p] : p ∨ ¬ p := by decide
example : (∀ p q : Bool, (p && q) = (q && p)) := by decide
example : (0.5 : Float) < 1 := by decide
example : (0.5 : Float) < 1 := by native_decide
example : 2 ^ 1000 > 2 ^ 999 := by decide
open Classical in
example : ∃ x : Nat, x = 3 := by decide
open Classical in
example (p : Prop) : p ∨ ¬ p := by decide

/-! ## The rest -/
example (h : 1 = 2) : False := by nomatch h
example : ¬ (1 = 2) := by nofun
example : ¬ (some 1 = none) := nofun
example (n : Nat) (h : n < 0) : False := by nomatch h
example (x : Fin 0) : False := by nomatch x
example (h : 1 = 1) : False := by nomatch h
example : Inhabited (Nat × Bool) := by infer_instance
example : Inhabited (Fin 0) := by infer_instance
example (a b : Nat) (h : a + 0 = b) : a = b := by simpa using h
example (a b : Nat) (h : a = b) : a + 0 = b := by simpa
example (a b : Nat) (h : a = b + 1) : a = b := by simpa using h
example (a b : Nat) (h : a = b) : a = b := by simpa
example (a b : Nat) (h : a = b) : b = a := by simpa only [eq_comm] using h
example : semi 3 = 4 := by dsimp only [semi]
example (n : Nat) : semi n > 0 := by dsimp only [semi]; trace_state; omega
example (n : Nat) : semi n > 0 := by unfold semi; trace_state; omega
example (n : Nat) (h : semi n = 5) : n = 4 := by unfold semi at h; trace_state; omega
example (n : Nat) (h : semi n = 5) : semi n > 4 := by unfold semi at *; omega
example (n : Nat) : n + 1 > 0 := by unfold semi; omega
example (n : Nat) : n + 1 > 0 := by delta semi; omega
example (n : Nat) : (fun x => x + 1) n = n + 1 := by dsimp only
example (n : Nat) : n = n + 0 := by dsimp only [Nat.add_zero]
example (n : Nat) (h : (n, 1).1 = 5) : n = 5 := by dsimp only at h; trace_state; exact h
example (n : Nat) : let x := n; x = n := by dsimp only
example (n : Nat) : let x := n; x = n := by intro x; trace_state; dsimp only [x]
example (n : Nat) (h : n ≠ 0) : ∃ m, n = m + 1 := by exists n - 1; omega
example (p q : Prop) (h : p ∧ q) : q ∧ p := by simp_all
example (p q : Prop) (h : p) (h' : p → q) : q := by simp_all
example (a b : Nat) (h : a = b) (h' : b = 3) : a + b = 6 := by simp_all
example (f : Nat → Nat) (h : ∀ x, f x = x) (h' : f 1 = 2) : False := by simp_all
example (a b : Nat) (h : a ≠ a) : b = 1 := by simp_all
example (a : Nat) (h : a = a) : a = 1 := by simp_all

/-!
# The terms that the kernel's values stand for

spec 014 FR87, spec 006 FR19. `engines/slean-kernel/src/nbe/same.rs` gives every value of one term one key, and what the kernel
finds is kept by it. This file says what a value's term is: the tables of a session (values, environments, the store's terms) and the
term that each value reads back as (`Tables.term`), up to Lean's `==`, which leaves out binder names.
-/

namespace KernelKey

/-- A value, a term of the store, an environment, a universe substitution: each by its number. -/
abbrev V := Nat
abbrev ExprId := Nat
abbrev EnvId := Nat
abbrev SubId := Nat

/-- What has no parts, by the numbers of what it's made of: levels, names, texts and big numbers are interned, so one number is one
thing. -/
inductive Leaf
  | sort (l : Nat)
  | const (c ls : Nat)
  | nat (n : Nat)
  | natBig (i : Nat)
  | str (s : Nat)
  | bytes (s : Nat)
  deriving DecidableEq, Repr, Inhabited

/-- `LAM` or `PI`. -/
inductive Kind
  | lam
  | pi
  deriving DecidableEq, Repr, Inhabited

/-- Lean's terms, as `==` tells them apart. A free variable goes by its value; a `hole` is what stands where a variable is that no
term reads (`Tag::Unread`). -/
inductive Tm
  | bvar (i : Nat)
  | fvar (x : V)
  | hole
  | leaf (l : Leaf)
  | app (f a : Tm)
  | binder (k : Kind) (t b : Tm)
  | letE (dep : Bool) (t v b : Tm)
  | proj (s i : Nat) (x : Tm)
  | data (m : Nat) (x : Tm)
  deriving DecidableEq, Repr, Inhabited

namespace Tm

/-- `f a₁ … aₙ`. -/
def apps (f : Tm) (args : List Tm) : Tm := args.foldl .app f

/-- The term with the free variables that `ρ` gives a place bound: `ρ x` binders are outside of `x`'s own, `d` are around the term. -/
def close (ρ : V → Option Nat) (d : Nat) : Tm → Tm
  | .bvar i => .bvar i
  | .fvar x => match ρ x with
    | some o => .bvar (d - 1 - o)
    | none => .fvar x
  | .hole => .hole
  | .leaf l => .leaf l
  | .app f a => .app (f.close ρ d) (a.close ρ d)
  | .binder k t b => .binder k (t.close ρ d) (b.close ρ (d + 1))
  | .letE dep t v b => .letE dep (t.close ρ d) (v.close ρ d) (b.close ρ (d + 1))
  | .proj s i x => .proj s i (x.close ρ d)
  | .data m x => .data m (x.close ρ d)

/-- The term with its loose variables from `d` on replaced by the closed terms `σ`. -/
def inst (σ : Nat → Tm) (d : Nat) : Tm → Tm
  | .bvar i => if i < d then .bvar i else σ (i - d)
  | .fvar x => .fvar x
  | .hole => .hole
  | .leaf l => .leaf l
  | .app f a => .app (f.inst σ d) (a.inst σ d)
  | .binder k t b => .binder k (t.inst σ d) (b.inst σ (d + 1))
  | .letE dep t v b => .letE dep (t.inst σ d) (v.inst σ d) (b.inst σ (d + 1))
  | .proj s i x => .proj s i (x.inst σ d)
  | .data m x => .data m (x.inst σ d)

/-- Whether the term names the free variable `x`. -/
def Names (x : V) : Tm → Prop
  | .bvar _ | .hole | .leaf _ => False
  | .fvar y => x = y
  | .app f a => f.Names x ∨ a.Names x
  | .binder _ t b => t.Names x ∨ b.Names x
  | .letE _ t v b => t.Names x ∨ v.Names x ∨ b.Names x
  | .proj _ _ y => y.Names x
  | .data _ y => y.Names x

/-- Whether every loose variable of the term is below `d`. -/
def Below (d : Nat) : Tm → Prop
  | .bvar i => i < d
  | .fvar _ | .hole | .leaf _ => True
  | .app f a => f.Below d ∧ a.Below d
  | .binder _ t b => t.Below d ∧ b.Below (d + 1)
  | .letE _ t v b => t.Below d ∧ v.Below d ∧ b.Below (d + 1)
  | .proj _ _ y => y.Below d
  | .data _ y => y.Below d

/-- How high the term is, as its hash counts it (`mix`): one more than its higher part, a `let`'s type and value being one part. -/
def height : Tm → Nat
  | .bvar _ | .fvar _ | .hole | .leaf _ => 0
  | .app f a => max f.height a.height + 1
  | .binder _ t b => max t.height b.height + 1
  | .letE _ t v b => max (max t.height v.height + 1) b.height + 1
  | .proj _ _ x => x.height + 1
  | .data _ x => x.height + 1

/-- `x` bound by the one binder around the term. -/
def only (x : V) : V → Option Nat := fun y => if y = x then some 0 else none

theorem close_congr {ρ ρ' : V → Option Nat} : ∀ (t : Tm) (d : Nat), (∀ x, t.Names x → ρ x = ρ' x) → t.close ρ d = t.close ρ' d
  | .bvar _, _, _ | .hole, _, _ | .leaf _, _, _ => rfl
  | .fvar x, _, h => by simp only [close, h x rfl]
  | .app f a, d, h => by
    simp only [close, close_congr f d fun x hx => h x (.inl hx), close_congr a d fun x hx => h x (.inr hx)]
  | .binder _ t b, d, h => by
    simp only [close, close_congr t d fun x hx => h x (.inl hx), close_congr b (d + 1) fun x hx => h x (.inr hx)]
  | .letE _ t v b, d, h => by
    simp only [close, close_congr t d fun x hx => h x (.inl hx), close_congr v d fun x hx => h x (.inr (.inl hx)),
      close_congr b (d + 1) fun x hx => h x (.inr (.inr hx))]
  | .proj _ _ y, d, h => by simp only [close, close_congr y d h]
  | .data _ y, d, h => by simp only [close, close_congr y d h]

/-- Nothing bound, nothing changed. -/
theorem close_none : ∀ (t : Tm) (d : Nat), t.close (fun _ => none) d = t
  | .bvar _, _ | .fvar _, _ | .hole, _ | .leaf _, _ => rfl
  | .app f a, d => by simp only [close, close_none f d, close_none a d]
  | .binder _ t b, d => by simp only [close, close_none t d, close_none b (d + 1)]
  | .letE _ t v b, d => by simp only [close, close_none t d, close_none v d, close_none b (d + 1)]
  | .proj _ _ y, d => by simp only [close, close_none y d]
  | .data _ y, d => by simp only [close, close_none y d]

/-- A term that names none of the variables that `ρ` binds is itself. -/
theorem close_eq_self {ρ : V → Option Nat} (t : Tm) (d : Nat) (h : ∀ x, t.Names x → ρ x = none) : t.close ρ d = t :=
  (close_congr t d h).trans (close_none t d)

/-- Binding a variable by the binder around a term, then the others, is binding them all at once. -/
theorem close_only (ρ : V → Option Nat) (x : V) (D : Nat) : ∀ (t : Tm) (j : Nat),
    (t.close (only x) (1 + j)).close ρ (D + 1 + j) = t.close (fun y => if y = x then some D else ρ y) (D + 1 + j)
  | .bvar _, _ | .hole, _ | .leaf _, _ => rfl
  | .fvar y, j => by
    by_cases h : y = x
    · simp only [close, only, h, ite_true]
      congr 1; omega
    · simp only [close, only, h, ite_false]
  | .app f a, j => by simp only [close, close_only ρ x D f j, close_only ρ x D a j]
  | .binder _ t b, j => by
    have hb := close_only ρ x D b (j + 1)
    simp only [close, close_only ρ x D t j]
    rw [show 1 + j + 1 = 1 + (j + 1) by omega, show D + 1 + j + 1 = D + 1 + (j + 1) by omega, hb]
  | .letE _ t v b, j => by
    have hb := close_only ρ x D b (j + 1)
    simp only [close, close_only ρ x D t j, close_only ρ x D v j]
    rw [show 1 + j + 1 = 1 + (j + 1) by omega, show D + 1 + j + 1 = D + 1 + (j + 1) by omega, hb]
  | .proj _ _ y, j => by simp only [close, close_only ρ x D y j]
  | .data _ y, j => by simp only [close, close_only ρ x D y j]

/-- Whether two terms are one after binding doesn't depend on how many binders are around them, as long as those of the variables are. -/
theorem close_shift {ρ ρ' : V → Option Nat} {D D' : Nat} (hρ : ∀ x o, ρ x = some o → o < D ∧ o < D')
    (hρ' : ∀ x o, ρ' x = some o → o < D ∧ o < D') : ∀ (t u : Tm) (j : Nat), t.Below j → u.Below j →
    t.close ρ (D + j) = u.close ρ' (D + j) → t.close ρ (D' + j) = u.close ρ' (D' + j) := by
  intro t
  induction t with
  | bvar i =>
    intro u j ht hu h
    cases u with
    | fvar x =>
      simp only [close] at h ⊢
      cases hx : ρ' x with
      | none => simp [hx] at h
      | some o =>
        have := hρ' x o hx
        simp only [hx, bvar.injEq, Below] at h ht
        omega
    | bvar i' => simpa only [close] using h
    | _ => simp [close] at h
  | fvar x =>
    intro u j ht hu h
    cases u with
    | bvar i =>
      simp only [close] at h ⊢
      cases hx : ρ x with
      | none => simp [hx] at h
      | some o =>
        have := hρ x o hx
        simp only [hx, bvar.injEq, Below] at h hu
        omega
    | fvar y =>
      simp only [close] at h ⊢
      cases hx : ρ x with
      | none =>
        cases hy : ρ' y with
        | none => simpa only [hx, hy] using h
        | some o => simp [hx, hy] at h
      | some o =>
        cases hy : ρ' y with
        | none => simp [hx, hy] at h
        | some p =>
          have := hρ x o hx
          have := hρ' y p hy
          simp only [hx, hy, bvar.injEq] at h ⊢
          omega
    | _ =>
      simp only [close] at h
      cases hx : ρ x <;> simp [hx] at h
  | hole =>
    intro u j ht hu h
    cases u with
    | fvar y => simp only [close] at h; cases hy : ρ' y <;> simp [hy] at h
    | hole => rfl
    | _ => simp [close] at h
  | leaf l =>
    intro u j ht hu h
    cases u with
    | fvar y => simp only [close] at h; cases hy : ρ' y <;> simp [hy] at h
    | leaf m => simpa only [close] using h
    | _ => simp [close] at h
  | app f a ihf iha =>
    intro u j ht hu h
    cases u with
    | fvar y => simp only [close] at h; cases hy : ρ' y <;> simp [hy] at h
    | app g b =>
      simp only [close, app.injEq] at h ⊢
      exact ⟨ihf g j ht.1 hu.1 h.1, iha b j ht.2 hu.2 h.2⟩
    | _ => simp [close] at h
  | binder k t b iht ihb =>
    intro u j ht hu h
    cases u with
    | fvar y => simp only [close] at h; cases hy : ρ' y <;> simp [hy] at h
    | binder k' t' b' =>
      simp only [close, binder.injEq] at h ⊢
      exact ⟨h.1, iht t' j ht.1 hu.1 h.2.1, ihb b' (j + 1) ht.2 hu.2 h.2.2⟩
    | _ => simp [close] at h
  | letE dep t v b iht ihv ihb =>
    intro u j ht hu h
    cases u with
    | fvar y => simp only [close] at h; cases hy : ρ' y <;> simp [hy] at h
    | letE dep' t' v' b' =>
      simp only [close, letE.injEq] at h ⊢
      exact ⟨h.1, iht t' j ht.1 hu.1 h.2.1, ihv v' j ht.2.1 hu.2.1 h.2.2.1, ihb b' (j + 1) ht.2.2 hu.2.2 h.2.2.2⟩
    | _ => simp [close] at h
  | proj s i x ih =>
    intro u j ht hu h
    cases u with
    | fvar y => simp only [close] at h; cases hy : ρ' y <;> simp [hy] at h
    | proj s' i' x' =>
      simp only [close, proj.injEq] at h ⊢
      exact ⟨h.1, h.2.1, ih x' j ht hu h.2.2⟩
    | _ => simp [close] at h
  | data m x ih =>
    intro u j ht hu h
    cases u with
    | fvar y => simp only [close] at h; cases hy : ρ' y <;> simp [hy] at h
    | data m' x' =>
      simp only [close, data.injEq] at h ⊢
      exact ⟨h.1, ih x' j ht hu h.2⟩
    | _ => simp [close] at h

/-- A term without loose variables from `d` on has nothing to replace. -/
theorem inst_below (σ : Nat → Tm) : ∀ (t : Tm) (d : Nat), t.Below d → t.inst σ d = t
  | .bvar _, _, h => by simp only [inst, ite_eq_left (show _ < _ from h)]
  | .fvar _, _, _ | .hole, _, _ | .leaf _, _, _ => rfl
  | .app f a, d, h => by simp only [inst, inst_below σ f d h.1, inst_below σ a d h.2]
  | .binder _ t b, d, h => by simp only [inst, inst_below σ t d h.1, inst_below σ b (d + 1) h.2]
  | .letE _ t v b, d, h => by
    simp only [inst, inst_below σ t d h.1, inst_below σ v d h.2.1, inst_below σ b (d + 1) h.2.2]
  | .proj _ _ y, d, h => by simp only [inst, inst_below σ y d h]
  | .data _ y, d, h => by simp only [inst, inst_below σ y d h]

theorem Below.mono : ∀ {t : Tm} {d d' : Nat}, d ≤ d' → t.Below d → t.Below d'
  | .bvar _, _, _, h, ht => Nat.lt_of_lt_of_le ht h
  | .fvar _, _, _, _, _ | .hole, _, _, _, _ | .leaf _, _, _, _, _ => trivial
  | .app _ _, _, _, h, ht => ⟨ht.1.mono h, ht.2.mono h⟩
  | .binder _ _ _, _, _, h, ht => ⟨ht.1.mono h, ht.2.mono (by omega)⟩
  | .letE _ _ _ _, _, _, h, ht => ⟨ht.1.mono h, ht.2.1.mono h, ht.2.2.mono (by omega)⟩
  | .proj _ _ x, _, _, h, ht => Below.mono (t := x) h ht
  | .data _ x, _, _, h, ht => Below.mono (t := x) h ht

/-- With closed terms in place of its loose variables from `d` on, a term has none from there on. -/
theorem below_inst {σ : Nat → Tm} (hσ : ∀ i, (σ i).Below 0) : ∀ (t : Tm) (d : Nat), (t.inst σ d).Below d
  | .bvar i, d => by
    simp only [inst]
    split
    · assumption
    · exact (hσ _).mono (Nat.zero_le d)
  | .fvar _, _ | .hole, _ | .leaf _, _ => trivial
  | .app f a, d => ⟨below_inst hσ f d, below_inst hσ a d⟩
  | .binder _ t b, d => ⟨below_inst hσ t d, below_inst hσ b (d + 1)⟩
  | .letE _ t v b, d => ⟨below_inst hσ t d, below_inst hσ v d, below_inst hσ b (d + 1)⟩
  | .proj _ _ y, d => below_inst hσ y d
  | .data _ y, d => below_inst hσ y d

/-- Binding a variable by the one binder around a closed term leaves only that binder's variable loose. -/
theorem below_only (x : V) : ∀ (t : Tm) (j : Nat), t.Below j → (t.close (only x) (1 + j)).Below (1 + j)
  | .bvar i, j, h => by simp only [close, Below] at h ⊢; omega
  | .fvar y, j, _ => by
    simp only [close, only]
    split
    · next h => split at h <;> simp_all [Below]; omega
    · trivial
  | .hole, _, _ | .leaf _, _, _ => trivial
  | .app f a, j, h => ⟨below_only x f j h.1, below_only x a j h.2⟩
  | .binder _ t b, j, h => ⟨below_only x t j h.1, by
      have := below_only x b (j + 1) h.2
      rwa [show 1 + (j + 1) = 1 + j + 1 by omega] at this⟩
  | .letE _ t v b, j, h => ⟨below_only x t j h.1, below_only x v j h.2.1, by
      have := below_only x b (j + 1) h.2.2
      rwa [show 1 + (j + 1) = 1 + j + 1 by omega] at this⟩
  | .proj _ _ y, j, h => below_only x y j h
  | .data _ y, j, h => below_only x y j h

theorem names_close {ρ : V → Option Nat} {x : V} : ∀ (t : Tm) (d : Nat), (t.close ρ d).Names x → t.Names x ∧ ρ x = none
  | .bvar _, _, h | .hole, _, h | .leaf _, _, h => h.elim
  | .fvar y, d, h => by
    simp only [close] at h
    cases hy : ρ y with
    | none => simp only [hy, Names] at h ⊢; exact ⟨h, h ▸ hy⟩
    | some o => simp only [hy, Names] at h
  | .app f a, d, h => h.elim (fun h => (names_close f d h).imp .inl id) (fun h => (names_close a d h).imp .inr id)
  | .binder _ t b, d, h => h.elim (fun h => (names_close t d h).imp .inl id) (fun h => (names_close b (d + 1) h).imp .inr id)
  | .letE _ t v b, d, h => by
    rcases h with h | h | h
    · exact (names_close t d h).imp .inl id
    · exact (names_close v d h).imp (fun h => .inr (.inl h)) id
    · exact (names_close b (d + 1) h).imp (fun h => .inr (.inr h)) id
  | .proj _ _ y, d, h => names_close y d h
  | .data _ y, d, h => names_close y d h

/-- What a term names after its loose variables were replaced, it named before, or one of the terms that replace those it has does. -/
theorem names_inst {σ : Nat → Tm} {x : V} : ∀ (t : Tm) (d : Nat), (t.inst σ d).Names x →
    t.Names x ∨ ∃ i, (σ i).Names x ∧ ¬ t.Below (d + i)
  | .bvar i, d, h => by
    simp only [inst] at h
    split at h
    · exact h.elim
    · exact .inr ⟨i - d, h, by simp only [Below]; omega⟩
  | .fvar _, _, h => .inl h
  | .hole, _, h | .leaf _, _, h => h.elim
  | .app f a, d, h => by
    rcases h with h | h
    · rcases names_inst f d h with h | ⟨i, h, hi⟩
      · exact .inl (.inl h)
      · exact .inr ⟨i, h, fun hb => hi hb.1⟩
    · rcases names_inst a d h with h | ⟨i, h, hi⟩
      · exact .inl (.inr h)
      · exact .inr ⟨i, h, fun hb => hi hb.2⟩
  | .binder _ t b, d, h => by
    rcases h with h | h
    · rcases names_inst t d h with h | ⟨i, h, hi⟩
      · exact .inl (.inl h)
      · exact .inr ⟨i, h, fun hb => hi hb.1⟩
    · rcases names_inst b (d + 1) h with h | ⟨i, h, hi⟩
      · exact .inl (.inr h)
      · exact .inr ⟨i, h, fun hb => hi (by rw [show d + 1 + i = d + i + 1 by omega]; exact hb.2)⟩
  | .letE _ t v b, d, h => by
    rcases h with h | h | h
    · rcases names_inst t d h with h | ⟨i, h, hi⟩
      · exact .inl (.inl h)
      · exact .inr ⟨i, h, fun hb => hi hb.1⟩
    · rcases names_inst v d h with h | ⟨i, h, hi⟩
      · exact .inl (.inr (.inl h))
      · exact .inr ⟨i, h, fun hb => hi hb.2.1⟩
    · rcases names_inst b (d + 1) h with h | ⟨i, h, hi⟩
      · exact .inl (.inr (.inr h))
      · exact .inr ⟨i, h, fun hb => hi (by rw [show d + 1 + i = d + i + 1 by omega]; exact hb.2.2)⟩
  | .proj _ _ y, d, h => names_inst y d h
  | .data _ y, d, h => names_inst y d h

theorem names_apps {x : V} : ∀ (args : List Tm) (f : Tm), (apps f args).Names x ↔ f.Names x ∨ ∃ a ∈ args, a.Names x
  | [], f => by simp [apps]
  | a :: as, f => by
    have h := names_apps (x := x) as (.app f a)
    simp only [apps, List.foldl_cons] at h ⊢
    rw [h]
    simp only [Names, List.mem_cons, exists_eq_or_imp, or_assoc]

theorem below_apps {d : Nat} : ∀ (args : List Tm) (f : Tm), f.Below d → (∀ a ∈ args, a.Below d) → (apps f args).Below d
  | [], _, hf, _ => hf
  | a :: as, f, hf, h => below_apps as (.app f a) ⟨hf, h a (by simp)⟩ fun b hb => h b (by simp [hb])

end Tm
end KernelKey

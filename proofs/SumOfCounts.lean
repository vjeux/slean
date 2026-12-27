import Std.Data.TreeMap.Lemmas
import Std.Data.DTreeMap.Internal.Model
import Std.Data.DTreeMap.Internal.WF.Lemmas
import Lean.Data.NameMap.Basic

/-!
# The sum of all modules' counts, in one go

Lean 4.33 and 4.34 write into each module's file how often its theorems' statements name each constant, and what of these is rare in all that's imported.
For that `symbolFrequencyMap` adds up the imported modules' maps: every count of every module goes into one tree, which is walked down twice for each
(`x'.insert n (x'.getD n 0 + c)`). With Mathlib these are 352,000 counts of 43,000 names.

A count of a name that's in the tree moves nothing there (`insert_over`, `insert_same`: the tree is the same but for that name's number), and a tree's form
doesn't go by the numbers in it (`map_insert`). So the code adds up beside the tree, by a table of the names' places, and puts each name in once, with all of
its count, in the order in which the names first came. `sumOnce_right`: that's Lean's tree, node for node, for all maps whatever.

What isn't proved: that the runtime's trees are Lean's (`TreeMaps.lean`), and that its table of names finds what was put in (`slean_base::hash::table`).

| here | in the code | as read |
|---|---|---|
| `step`, `sumOnce` | `ports/slean-lean/src/server/library_suggestions/symbol_frequency.rs` `symbol_frequency_map` | `2effaff5` |
-/

namespace SumOfCounts

open Lean Std Std.DTreeMap.Internal Std.DTreeMap.Internal.Impl

universe u v w
variable {α : Type u} {β : α → Type v} {γ : α → Type w}

/-! ## A tree's form doesn't go by its values -/

theorem size_map [Ord α] (f : (a : α) → β a → γ a) (t : Impl α β) : (t.map f).size = t.size := by cases t <;> rfl

theorem map_balanceL [Ord α] (f : (a : α) → β a → γ a) (k : α) (v : β k) (l r : Impl α β) :
    (balanceL! k v l r).map f = balanceL! k (f k v) (l.map f) (r.map f) := by
  fun_cases balanceL! k v l r <;> simp_all only [Impl.map, balanceL!, size_map, Nat.not_lt, ite_true] <;> (try rfl) <;> grind

theorem map_balanceR [Ord α] (f : (a : α) → β a → γ a) (k : α) (v : β k) (l r : Impl α β) :
    (balanceR! k v l r).map f = balanceR! k (f k v) (l.map f) (r.map f) := by
  fun_cases balanceR! k v l r <;> simp_all only [Impl.map, balanceR!, size_map, Nat.not_lt, ite_true] <;> (try rfl) <;> grind

theorem map_insert [Ord α] (f : (a : α) → β a → γ a) (k : α) (v : β k) (t : Impl α β) :
    (insert! k v t).map f = insert! k (f k v) (t.map f) := by
  induction t with
  | leaf => rfl
  | inner sz k' v' l r ihl ihr =>
    simp only [insert!, Impl.map]
    split
    · rw [map_balanceL, ihl]
    · rw [map_balanceR, ihr]
    · rfl

/-- A node of a balanced tree, made again of what it has, is that node. -/
theorem stays_left {sz : Nat} {k : α} {v : β k} {l r : Impl α β} [Ord α] (h : (inner sz k v l r).Balanced) : balanceL! k v l r = inner sz k v l r := by
  have b := balanced_inner_iff.mp h
  rw [balanceL!_eq_balance! b.1 b.2.1 (.inr (.inr b.2.2.1)), ← balance_eq_balance! (hlb := h.left) (hrb := h.right) (hlr := .inl (.inr (.inr b.2.2.1))), balance_eq_inner h]

theorem stays_right {sz : Nat} {k : α} {v : β k} {l r : Impl α β} [Ord α] (h : (inner sz k v l r).Balanced) : balanceR! k v l r = inner sz k v l r := by
  have b := balanced_inner_iff.mp h
  have turned : BalancedAtRoot r.size l.size := by have := b.2.2.1; simp only [BalancedAtRoot] at *; omega
  rw [balanceR!_eq_balance! b.1 b.2.1 (.inr (.inr turned)), ← balance_eq_balance! (hlb := h.left) (hrb := h.right) (hlr := .inr (.inr (.inr turned))), balance_eq_inner h]

/-- What's there with that very value is put in: nothing changes. -/
theorem insert_same {δ : Type v} [Ord α] (eq : ∀ {a b : α}, compare a b = .eq → a = b) {k : α} {v : δ} {t : Impl α fun _ => δ} (h : t.Balanced)
    (there : Const.get? t k = some v) : insert! k v t = t := by
  induction t with
  | leaf => simp [Const.get?] at there
  | inner sz k' v' l r ihl ihr =>
    have b := balanced_inner_iff.mp h
    simp only [Const.get?] at there
    simp only [insert!]
    split at there
    · rename_i c
      rw [c, ihl b.1 there]
      exact stays_left h
    · rename_i c
      rw [c, ihr b.2.1 there]
      exact stays_right h
    · rename_i c
      rw [c, eq c]
      simpa using there.symm

/-- Two ways to fill a tree that agree for each key that's in it. -/
theorem map_congr [Ord α] {f g : (a : α) → β a → γ a} {t : Impl α β} (h : ∀ p ∈ t.toListModel, f p.1 p.2 = g p.1 p.2) : t.map f = t.map g := by
  induction t with
  | leaf => rfl
  | inner sz k v l r ihl ihr =>
    simp only [toListModel_inner, List.mem_append, List.mem_cons] at h
    simp only [Impl.map]
    rw [h ⟨k, v⟩ (.inr (.inl rfl)), ihl fun p m => h p (.inl m), ihr fun p m => h p (.inr (.inr m))]

/-- What the tree has at `n` is of no matter where something is put in there. -/
theorem insert_over [Ord α] [TransOrd α] (eq : ∀ {a b : α}, compare a b = .eq → a = b) {f g : (a : α) → β a → γ a} {n : α} {v : γ n} {t : Impl α β}
    (ho : t.Ordered) (h : ∀ k x, k ≠ n → f k x = g k x) : insert! n v (t.map f) = insert! n v (t.map g) := by
  induction t with
  | leaf => rfl
  | inner sz k x l r ihl ihr =>
    have right {p : (a : α) × β a} (m : p ∈ r.toListModel) : compare k p.1 = .lt := ho.compare_right m
    have left {p : (a : α) × β a} (m : p ∈ l.toListModel) : compare p.1 k = .lt := ho.compare_left m
    have self (a : α) : compare a a = .eq := compare_self
    simp only [Impl.map, insert!]
    split
    · rename_i c
      have ne : k ≠ n := fun e => by rw [e, self] at c; cases c
      rw [h k x ne, ihl ho.left, map_congr (t := r) (f := f) (g := g)]
      intro p m
      refine h _ _ fun e => ?_
      have := TransCmp.lt_trans c (right m)
      rw [e, self] at this; cases this
    · rename_i c
      have c' : compare k n = .lt := OrientedCmp.lt_of_gt c
      have ne : k ≠ n := fun e => by rw [e, self] at c; cases c
      rw [h k x ne, ihr ho.right, map_congr (t := l) (f := f) (g := g)]
      intro p m
      refine h _ _ fun e => ?_
      have := TransCmp.lt_trans (left m) c'
      rw [e, self] at this; cases this
    · rename_i c
      cases eq c
      rw [map_congr (t := l) (f := f) (g := g), map_congr (t := r) (f := f) (g := g)]
      · intro p m
        refine h _ _ fun e => ?_
        have := right m
        rw [e, self] at this; cases this
      · intro p m
        refine h _ _ fun e => ?_
        have := left m
        rw [e, self] at this; cases this

/-! ## Names in the order of `Name.quickCmp` -/

theorem anti_aux : ∀ a b : Name, b.quickCmpAux a = (a.quickCmpAux b).swap
  | .anonymous, .anonymous => rfl
  | .anonymous, .num .. => rfl
  | .anonymous, .str .. => rfl
  | .num .., .anonymous => rfl
  | .num .., .str .. => rfl
  | .str .., .anonymous => rfl
  | .str .., .num .. => rfl
  | .num p v, .num q w => by
    simp only [Name.quickCmpAux]
    rw [← Nat.compare_swap v w]
    cases compare v w <;> simp [anti_aux p q]
  | .str p s, .str q t => by
    simp only [Name.quickCmpAux]
    rw [Std.OrientedCmp.eq_swap (cmp := compare) (a := t) (b := s)]
    cases compare s t <;> simp [anti_aux p q]

theorem anti (a b : Name) : b.quickCmp a = (a.quickCmp b).swap := by
  simp only [Name.quickCmp]
  rw [Std.OrientedCmp.eq_swap (cmp := compare) (a := b.hash) (b := a.hash)]
  cases compare a.hash b.hash <;> simp [anti_aux a b]

theorem eq_aux : ∀ {a b : Name}, a.quickCmpAux b = .eq → a = b
  | .anonymous, .anonymous, _ => rfl
  | .num p v, .num q w, h => by
    simp only [Name.quickCmpAux] at h
    split at h
    · rename_i e; rw [Nat.compare_eq_eq.1 e, eq_aux h]
    · rename_i o hne; exact absurd h (by simpa using hne)
  | .str p s, .str q t, h => by
    simp only [Name.quickCmpAux] at h
    split at h
    · rename_i e; rw [Std.LawfulEqCmp.eq_of_compare e, eq_aux h]
    · rename_i o hne; exact absurd h (by simpa using hne)

/-- `≤`, of one part after the other: transitive, as each part's order is. -/
theorem trans_aux : ∀ {a b c : Name}, (a.quickCmpAux b).isLE → (b.quickCmpAux c).isLE → (a.quickCmpAux c).isLE
  | .anonymous, _, .anonymous, _, _ => rfl
  | .anonymous, _, .num .., _, _ => rfl
  | .anonymous, _, .str .., _, _ => rfl
  | .num .., .anonymous, _, h, _ => by simp [Name.quickCmpAux] at h
  | .str .., .anonymous, _, h, _ => by simp [Name.quickCmpAux] at h
  | .str .., .num .., _, h, _ => by simp [Name.quickCmpAux] at h
  | .num .., .num .., .anonymous, _, h => by simp [Name.quickCmpAux] at h
  | .num .., .str .., .anonymous, _, h => by simp [Name.quickCmpAux] at h
  | .str .., .str .., .anonymous, _, h => by simp [Name.quickCmpAux] at h
  | .num .., .str .., .num .., _, h => by simp [Name.quickCmpAux] at h
  | .str .., .str .., .num .., _, h => by simp [Name.quickCmpAux] at h
  | .num .., .num .., .str .., _, _ => rfl
  | .num .., .str .., .str .., _, _ => rfl
  | .num p u, .num q v, .num r w, h, k => by
    simp only [Name.quickCmpAux] at *
    have t := @trans_aux p q r
    rcases Nat.lt_trichotomy u v with l | rfl | g
    · rcases Nat.lt_trichotomy v w with l' | rfl | g'
      · rw [Nat.compare_eq_lt.2 (Nat.lt_trans l l')]; rfl
      · rw [Nat.compare_eq_lt.2 l]; rfl
      · rw [Nat.compare_eq_gt.2 g'] at k; simp at k
    · rcases Nat.lt_trichotomy u w with l' | rfl | g'
      · rw [Nat.compare_eq_lt.2 l']; rfl
      · simp only [Nat.compare_eq_eq.2 rfl] at *; exact t h k
      · rw [Nat.compare_eq_gt.2 g'] at k; simp at k
    · rw [Nat.compare_eq_gt.2 g] at h; simp at h
  | .str p u, .str q v, .str r w, h, k => by
    simp only [Name.quickCmpAux] at *
    have t := @trans_aux p q r
    have tr : (compare u v).isLE → (compare v w).isLE → (compare u w).isLE := Std.TransCmp.isLE_trans
    cases h1 : compare u v <;> rw [h1] at h
    · cases h2 : compare v w <;> rw [h2] at k
      · rw [Std.TransCmp.lt_trans h1 h2]; rfl
      · rw [Std.LawfulEqCmp.eq_of_compare h2] at h1; rw [h1]; rfl
      · simp at k
    · rw [Std.LawfulEqCmp.eq_of_compare h1]
      cases h2 : compare v w <;> rw [h2] at k
      · rfl
      · exact t h k
      · simp at k
    · simp at h

theorem isLE_trans {a b c : Name} (h : (a.quickCmp b).isLE) (k : (b.quickCmp c).isLE) : (a.quickCmp c).isLE := by
  simp only [Name.quickCmp] at *
  have tr {x y z : UInt64} : (compare x y).isLE → (compare y z).isLE → (compare x z).isLE := Std.TransCmp.isLE_trans
  cases h1 : compare a.hash b.hash <;> rw [h1] at h
  · cases h2 : compare b.hash c.hash <;> rw [h2] at k
    · rw [Std.TransCmp.lt_trans h1 h2]; rfl
    · rw [Std.LawfulEqCmp.eq_of_compare h2] at h1; rw [h1]; rfl
    · simp at k
  · rw [Std.LawfulEqCmp.eq_of_compare h1]
    cases h2 : compare b.hash c.hash <;> rw [h2] at k
    · rfl
    · exact trans_aux h k
    · simp at k
  · simp at h

instance : TransCmp Name.quickCmp where
  eq_swap := anti _ _
  isLE_trans := isLE_trans

theorem eq_of_quickCmp {a b : Name} (h : a.quickCmp b = .eq) : a = b := by
  simp only [Name.quickCmp] at h
  split at h
  · exact eq_aux h
  · rename_i o hne; exact absurd h (by simpa using hne)


/-! ## The sum -/

instance : Ord Name := ⟨Name.quickCmp⟩
instance : TransOrd Name := inferInstanceAs (TransCmp Name.quickCmp)

theorem same_name {a b : Name} (h : compare a b = .eq) : a = b := eq_of_quickCmp h
theorem same_name_iff {a b : Name} : compare a b = .eq ↔ a = b := ⟨same_name, fun h => h ▸ compare_self⟩

/-- A tree of names, each with a value: what a `NameMap` is. -/
abbrev Tree (δ : Type) := Impl Name fun _ => δ

/-- Each pair put in, one after the other. -/
def fill {δ : Type} (t : Tree δ) (l : List (Name × δ)) : Tree δ := l.foldl (fun t p => insert! p.1 p.2 t) t

theorem fill_wf {δ : Type} {t : Tree δ} (h : t.WF) (l : List (Name × δ)) : (fill t l).WF := by
  induction l generalizing t with
  | nil => exact h
  | cons p l ih => exact ih (h.insert!)

/-- The tree of names that have a value each is the tree of these names, filled. -/
theorem fill_map {δ : Type} (F : Name → δ) (t : Tree Unit) (l : List (Name × δ)) (h : ∀ p ∈ l, F p.1 = p.2) :
    fill (t.map fun k _ => F k) l = (fill t (l.map fun p => (p.1, ()))).map fun k _ => F k := by
  induction l generalizing t with
  | nil => rfl
  | cons p l ih =>
    have e := map_insert (fun k (_ : Unit) => F k) p.1 () t
    simp only [fill, List.foldl_cons, List.map_cons]
    rw [← h p (by simp), ← e]
    exact ih _ fun q m => h q (by simp [m])

/-- What's found in it, where no name comes twice. -/
theorem get_fill {δ : Type} {t : Tree δ} (h : t.WF) {l : List (Name × δ)} (once : l.Pairwise fun a b => a.1 ≠ b.1) {n : Name} :
    Const.get? (fill t l) n = ((l.find? fun p => p.1 = n).map (·.2)).or (Const.get? t n) := by
  induction l generalizing t with
  | nil => rfl
  | cons p l ih =>
    obtain ⟨a, once⟩ := List.pairwise_cons.1 once
    have := ih (h.insert! (k := p.1) (v := p.2)) once
    simp only [fill, List.foldl_cons] at this ⊢
    rw [this, Const.get?_insert! h, List.find?_cons]
    by_cases e : p.1 = n
    · have none : (l.find? fun q => q.1 = n) = none := by
        rw [List.find?_eq_none]
        intro q m c
        exact a q m (by rw [e]; exact (by simpa using c : q.1 = n).symm)
      simp [none, e]
    · simp [e, same_name_iff]

/-- `x'.insert n (x'.getD n 0 + c)`: one name's count more, as Lean's loop has it. -/
def more (t : Tree Nat) (p : Name × Nat) : Tree Nat := insert! p.1 ((Const.get? t p.1).getD 0 + p.2) t

/-- What the code keeps: where each name is, and the names with their sums, in the order in which they first came. -/
abbrev Kept := (Name → Option Nat) × List (Name × Nat)

/-- One name with its count: added to its sum, or put behind all others. -/
def step (s : Kept) (p : Name × Nat) : Kept :=
  match s.1 p.1 with
  | some at' => (s.1, s.2.modify at' fun q => (q.1, q.2 + p.2))
  | none => (fun k => if k = p.1 then some s.2.length else s.1 k, s.2 ++ [p])

/-- Each name's place is its place. -/
def Right (s : Kept) : Prop := (∀ k i, s.1 k = some i ↔ ∃ v, s.2[i]? = some (k, v)) ∧ s.2.Pairwise fun a b => a.1 ≠ b.1

theorem find_at {l : List (Name × Nat)} (once : l.Pairwise fun a b => a.1 ≠ b.1) {i : Nat} {k : Name} {v : Nat} (h : l[i]? = some (k, v)) :
    l.find? (fun p => p.1 = k) = some (k, v) := by
  induction l generalizing i with
  | nil => simp at h
  | cons p l ih =>
    obtain ⟨a, once⟩ := List.pairwise_cons.1 once
    match i with
    | 0 => simp only [List.getElem?_cons_zero, Option.some.injEq] at h; subst h; simp
    | i + 1 =>
      have h : l[i]? = some (k, v) := by simpa using h
      have ne := a _ (List.mem_of_getElem? h)
      rw [List.find?_cons_of_neg (by simpa using ne)]
      exact ih once h

/-- **One step of the code's keeps the tree that Lean's loop has by then.** -/
theorem step_right {s : Kept} (h : Right s) (p : Name × Nat) : Right (step s p) ∧ fill .leaf (step s p).2 = more (fill .leaf s.2) p := by
  obtain ⟨places, once⟩ := h
  have nothing : (.leaf : Tree Nat).WF := .empty
  rw [more, get_fill nothing once]
  have none : Const.get? (.leaf : Tree Nat) p.1 = none := rfl
  rw [none, Option.or_none]
  cases e : s.1 p.1 with
  | none =>
    -- a new name
    have new : ∀ q ∈ s.2, q.1 ≠ p.1 := by
      intro q m c
      obtain ⟨i, hi⟩ := List.getElem?_of_mem m
      have := (places p.1 i).2 ⟨q.2, by rw [hi, ← c]⟩
      rw [e] at this; cases this
    have nowhere : (s.2.find? fun q => q.1 = p.1) = Option.none := by
      rw [List.find?_eq_none]; intro q m; simpa using new q m
    simp only [step, e]
    refine ⟨⟨fun k i => ?_, ?_⟩, ?_⟩
    · by_cases c : k = p.1
      · subst c
        simp only [ite_true, Option.some.injEq]
        constructor
        · rintro rfl; exact ⟨p.2, by simp⟩
        · rintro ⟨v, hv⟩
          rcases Nat.lt_trichotomy i s.2.length with l | l | l
          · rw [List.getElem?_append_left l] at hv
            exact absurd rfl (new (p.1, v) (List.mem_of_getElem? hv))
          · exact l.symm
          · rw [List.getElem?_eq_none (by simp; omega)] at hv; cases hv
      · simp only [c, ite_false, places]
        constructor
        · rintro ⟨v, hv⟩
          have l : i < s.2.length := (List.getElem?_eq_some_iff.1 hv).1
          exact ⟨v, by rw [List.getElem?_append_left l, hv]⟩
        · rintro ⟨v, hv⟩
          rcases Nat.lt_trichotomy i s.2.length with l | l | l
          · exact ⟨v, by rwa [List.getElem?_append_left l] at hv⟩
          · subst l; simp only [List.getElem?_concat_length, Option.some.injEq] at hv; rw [hv] at c; exact absurd rfl c
          · rw [List.getElem?_eq_none (by simp; omega)] at hv; cases hv
    · refine List.pairwise_append.2 ⟨once, by simp, ?_⟩
      intro a m b mb
      simp only [List.mem_singleton] at mb
      subst mb
      exact new a m
    · rw [nowhere]
      simp [fill]
  | some i =>
    -- one that's there, whose place stays its place
    obtain ⟨x, hx⟩ := (places p.1 i).1 e
    have at_i (j : Nat) : (s.2.modify i fun q => (q.1, q.2 + p.2))[j]? = if i = j then some (p.1, x + p.2) else s.2[j]? := by
      rw [List.getElem?_modify]
      by_cases c : i = j
      · subst c; simp [hx]
      · simp [c]
    have once' : (s.2.modify i fun q => (q.1, q.2 + p.2)).Pairwise fun a b => a.1 ≠ b.1 := by
      have names : (s.2.modify i fun q => (q.1, q.2 + p.2)).map (·.1) = s.2.map (·.1) := by
        apply List.ext_getElem?
        intro j
        rw [List.getElem?_map, List.getElem?_map, at_i]
        split
        · rename_i c; subst c; simp [hx]
        · rfl
      have := List.pairwise_map.2 once
      rw [← names] at this
      exact List.pairwise_map.1 this
    simp only [step, e]
    refine ⟨⟨fun k j => ?_, once'⟩, ?_⟩
    · rw [places, at_i]
      by_cases c : i = j
      · subst c; simp only [ite_true, hx, Option.some.injEq, Prod.mk.injEq]
        exact ⟨fun ⟨v, a, _⟩ => ⟨_, a, rfl⟩, fun ⟨v, a, _⟩ => ⟨_, a, rfl⟩⟩
      · simp [c]
    · -- the tree of the names, filled with the old sums and with the new ones
      have found := find_at once hx
      have found' : (s.2.modify i fun q => (q.1, q.2 + p.2)).find? (fun q => q.1 = p.1) = some (p.1, x + p.2) := find_at once' (i := i) (by rw [at_i]; simp)
      let old (k : Name) : Nat := ((s.2.find? fun q => q.1 = k).map (·.2)).getD 0
      let new (k : Name) : Nat := (((s.2.modify i fun q => (q.1, q.2 + p.2)).find? fun q => q.1 = k).map (·.2)).getD 0
      have value {l : List (Name × Nat)} (o : l.Pairwise fun a b => a.1 ≠ b.1) (q) (m : q ∈ l) : ((l.find? fun r => r.1 = q.1).map (·.2)).getD 0 = q.2 := by
        obtain ⟨j, hj⟩ := List.getElem?_of_mem m
        rw [find_at o (i := j) (k := q.1) (v := q.2) hj]; rfl
      have names : (s.2.modify i fun q => (q.1, q.2 + p.2)).map (fun q => (q.1, ())) = s.2.map fun q => (q.1, ()) := by
        apply List.ext_getElem?
        intro j
        rw [List.getElem?_map, List.getElem?_map, at_i]
        split
        · rename_i c; subst c; simp [hx]
        · rfl
      have t : fill .leaf s.2 = (fill .leaf (s.2.map fun q => (q.1, ()))).map fun k _ => old k := fill_map old .leaf s.2 (value once)
      have t' : fill .leaf (s.2.modify i fun q => (q.1, q.2 + p.2)) = (fill .leaf (s.2.map fun q => (q.1, ()))).map fun k _ => new k := by
        rw [← names]; exact fill_map new .leaf _ (value once')
      have wfU : (fill .leaf (s.2.map fun q => (q.1, ())) : Tree Unit).WF := fill_wf .empty _
      have apart (k : Name) (ne : k ≠ p.1) : old k = new k := by
        have go : ∀ (l : List (Name × Nat)) (i : Nat), l[i]? = some (p.1, x) →
            (l.modify i fun q => (q.1, q.2 + p.2)).find? (fun q => q.1 = k) = l.find? fun q => q.1 = k := by
          intro l
          induction l with
          | nil => intro i h; simp at h
          | cons q l ih =>
            intro i h
            match i with
            | 0 =>
              simp only [List.getElem?_cons_zero, Option.some.injEq] at h
              subst h
              simp [List.modify_zero_cons, Ne.symm ne]
            | i + 1 =>
              rw [List.modify_succ_cons, List.find?_cons, List.find?_cons, ih i (by simpa using h)]
        simp only [old, new, go s.2 i hx]
      have there : Const.get? (fill .leaf (s.2.modify i fun q => (q.1, q.2 + p.2)) : Tree Nat) p.1 = some (x + p.2) := by
        rw [get_fill nothing once', found']; rfl
      rw [found]
      simp only [Option.map_some, Option.getD_some]
      rw [t, insert_over (g := fun k _ => new k) same_name wfU.ordered fun k _ ne => apart k ne, ← t']
      exact (insert_same same_name (fill_wf .empty _).balanced there).symm

theorem steps_right (l : List (Name × Nat)) {s : Kept} (h : Right s) : fill .leaf (l.foldl step s).2 = l.foldl more (fill .leaf s.2) := by
  induction l generalizing s with
  | nil => rfl
  | cons p l ih =>
    obtain ⟨r, e⟩ := step_right h p
    rw [List.foldl_cons, List.foldl_cons, ih r, e]

/-- The pairs that a map has, in its order (`foldl`'s). -/
def pairs (t : Tree Nat) : List (Name × Nat) := t.toListModel.map fun p => (p.1, p.2)

/-- `symbol_frequency_map`: the names of all maps with their sums, each where it first came, and then one tree of them. -/
def sumOnce (mapss : Array (Array (Tree Nat))) : Tree Nat :=
  fill .leaf (mapss.foldl (init := ((fun _ => none, []) : Kept)) fun s maps => maps.foldl (init := s) fun s t => (pairs t).foldl step s).2

/-- `x + y`, by the instance that `SymbolFrequency.lean` has for itself. -/
def added (x y : NameMap Nat) : NameMap Nat := y.foldl (init := x) fun x' n c => x'.insert n (x'.getD n 0 + c)

/-- `Lean.LibrarySuggestions.symbolFrequencyMap`, of the extension's state. -/
def symbolFrequencyMap (mapss : Array (Array (NameMap Nat))) : NameMap Nat :=
  mapss.foldl (init := ∅) fun acc maps => maps.foldl (init := acc) fun acc map => added acc map

/-- What's inside a `NameMap`. -/
abbrev inside (m : NameMap Nat) : Tree Nat := m.inner.inner

theorem inside_insert (x : NameMap Nat) (n : Name) (c : Nat) : inside (x.insert n (x.getD n 0 + c)) = more (inside x) (n, c) := by
  have e : x.getD n 0 = (Const.get? (inside x) n).getD 0 := Const.getD_eq_getD_get? x.inner.wf
  rw [e]
  exact insert_eq_insert!

theorem inside_fold (l : List ((_ : Name) × Nat)) (x : NameMap Nat) :
    inside (l.foldl (init := x) fun x' p => x'.insert p.1 (x'.getD p.1 0 + p.2)) = l.foldl (init := inside x) fun t p => more t (p.1, p.2) := by
  induction l generalizing x with
  | nil => rfl
  | cons p l ih => exact (ih _).trans (congrArg (l.foldl fun t p => more t (p.1, p.2)) (inside_insert x p.1 p.2))

theorem inside_added (x y : NameMap Nat) : inside (added x y) = (pairs (inside y)).foldl more (inside x) := by
  have e : added x y = (inside y).toListModel.foldl (init := x) fun x' p => x'.insert p.1 (x'.getD p.1 0 + p.2) := foldl_eq_foldl
  rw [pairs, List.foldl_map]
  exact (congrArg inside e).trans (inside_fold _ x)

/-- **The code's tree is Lean's,** node for node, whatever maps there are. -/
theorem sumOnce_right (mapss : Array (Array (NameMap Nat))) : sumOnce (mapss.map (·.map inside)) = inside (symbolFrequencyMap mapss) := by
  -- both, over all pairs of all maps, one after the other
  let all : List (Name × Nat) := mapss.toList.flatMap fun maps => maps.toList.flatMap fun m => pairs (inside m)
  have left (s : Kept) : (mapss.map (·.map inside)).foldl (init := s) (fun s maps => maps.foldl (init := s) fun s t => (pairs t).foldl step s)
      = all.foldl step s := by
    simp only [all, ← Array.foldl_toList, Array.toList_map, List.foldl_map]
    induction mapss.toList generalizing s with
    | nil => rfl
    | cons maps ms ih =>
      rw [List.foldl_cons, ih, List.flatMap_cons, List.foldl_append]
      congr 1
      induction maps.toList generalizing s with
      | nil => rfl
      | cons m l ih => rw [List.foldl_cons, ih, List.flatMap_cons, List.foldl_append]
  have right (x : NameMap Nat) : inside (mapss.foldl (init := x) fun acc maps => maps.foldl (init := acc) fun acc map => added acc map)
      = all.foldl more (inside x) := by
    simp only [all, ← Array.foldl_toList]
    induction mapss.toList generalizing x with
    | nil => rfl
    | cons maps ms ih =>
      rw [List.foldl_cons, ih, List.flatMap_cons, List.foldl_append]
      congr 1
      induction maps.toList generalizing x with
      | nil => rfl
      | cons m l ih => rw [List.foldl_cons, ih, List.flatMap_cons, List.foldl_append, inside_added]
  rw [sumOnce, left, steps_right all ⟨by simp, .nil⟩, symbolFrequencyMap, right]
  rfl

end SumOfCounts

#print axioms SumOfCounts.step_right
#print axioms SumOfCounts.sumOnce_right

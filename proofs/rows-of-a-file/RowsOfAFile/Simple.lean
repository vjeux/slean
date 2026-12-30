import RowsOfAFile.Going

/-!
# Objects of a simple kind: texts, numbers, lists, flags

What `Walk::{ctor, text, nat, small, list}` and `flag` say is right: the object is that one, of the very form in which it's made again.
-/

namespace RowsOfAFile

open Out

section
variable {K : Beside} {I : Type} {g : Graph I}

/-- (Of an object that's in whole words already.) -/
theorem wholeWords_of {b : Bytes} (h : b.length % 8 = 0) : wholeWords b = b := by unfold wholeWords; rw [h]; simp
theorem wholeWords_nil : wholeWords [] = [] := rfl

theorem ctor_is {c : Child I} {n tag : Nat} {fields : List (Child I)} {scalars : Bytes} (e : ctor g c n = ok (some (tag, fields, scalars))) :
    ∃ i, c = .obj i ∧ g.node i = ok (.ctor tag fields scalars) ∧ fields.length = n := by
  unfold ctor at e
  split at e
  · cases e
  · obtain ⟨x, e1, e⟩ := then_ok.mp e
    split at e
    · simp only [Out.ok.injEq] at e
      split at e
      · next len => cases e; exact ⟨_, rfl, e1, len⟩
      · cases e
    · cases e
theorem ctor_none {c : Child I} {n : Nat} {x : Option (Nat × List (Child I) × Bytes)} (e : ctor g c n = ok x) (none_ : x = none) : (∃ k, c = .scalar k) ∨ ∃ i node, c = .obj i ∧ g.node i = ok node ∧ ∀ tag fields scalars, node = .ctor tag fields scalars → fields.length ≠ n := by
  subst none_
  unfold ctor at e
  split at e
  · exact .inl ⟨_, rfl⟩
  · obtain ⟨x, e1, e⟩ := then_ok.mp e
    split at e
    · simp only [Out.ok.injEq] at e
      split at e
      · cases e
      · next len => exact .inr ⟨_, _, rfl, e1, fun _ _ _ h => by cases h; exact len⟩
    · next h => exact .inr ⟨_, _, rfl, e1, fun t f s h' => absurd h' (h t f s)⟩

/-- The object of a constructor with these fields. -/
theorem of_ctor {c : Child I} {n tag : Nat} {fields : List (Child I)} {scalars : Bytes} (e : ctor g c n = ok (some (tag, fields, scalars))) {l : List Obj} (each : Each (Is g) fields l) : Is g c (.ctor tag l (wholeWords scalars)) := by
  obtain ⟨i, rfl, node, -⟩ := ctor_is e
  exact .ctor node each.1 each.2

theorem text_is {c : Child I} {b : Bytes} (e : text g K c = ok (some b)) : Is g c (.str b) ∧ K.isText b = true := by
  unfold text at e
  split at e
  · cases e
  · obtain ⟨x, e1, e⟩ := then_ok.mp e
    split at e
    · simp only [Out.ok.injEq] at e
      split at e
      · next t => cases e; exact ⟨.str e1, t⟩
      · cases e
    · cases e

theorem isNatural_top {limbs : List Nat} (h : isNatural limbs = true) : limbs.getLast? ≠ some 0 ∧ limbs ≠ [] ∧ ∀ x, limbs = [x] → 2 ^ 63 ≤ x := by
  unfold isNatural at h
  split at h
  · cases h
  · simp only [decide_eq_true_eq] at h
    exact ⟨by simp; omega, by simp, fun x e => by cases e; exact h⟩
  · next h1 h2 =>
    simp only [ne_eq, decide_eq_true_eq] at h
    exact ⟨h, h1, fun x e => absurd e (h2 x)⟩

theorem numberOf_large {x y : Nat} {l : List Nat} (small : ∀ z ∈ x :: y :: l, z < 2 ^ 64) (top : (x :: y :: l).getLast? ≠ some 0) : 2 ^ 64 ≤ numberOf (x :: y :: l) := by
  have e := limbsOf_numberOf small top
  rcases Nat.lt_or_ge (numberOf (x :: y :: l)) (2 ^ 64) with c | c
  · have len := congrArg List.length e
    rw [limbsOf] at len
    split at len
    · simp at len
    · rw [show numberOf (x :: y :: l) / 2 ^ 64 = 0 by omega, limbsOf] at len
      simp at len
  · exact c

/-- **A natural number is the very object that's made of it.** -/
theorem nat_is (typed : g.Typed) {c : Child I} (tc : c.Typed) {n : Nat} (e : nat g c = ok (some n)) : Is g c (natObj n) := by
  unfold nat at e
  split at e
  · cases e
    have : n < 2 ^ 63 := tc
    unfold natObj; rw [ite_eq_left this]; exact .scalar n
  · obtain ⟨x, e1, e⟩ := then_ok.mp e
    split at e
    · next limbs =>
      simp only [Out.ok.injEq] at e
      split at e
      · next k =>
        cases e
        obtain ⟨top, some_, one⟩ := isNatural_top k
        have small := (typed _ _ e1).1
        have large : ¬ numberOf limbs < 2 ^ 63 := by
          cases limbs with
          | nil => exact absurd rfl some_
          | cons x l => cases l with
            | nil => have := one x rfl; simp only [numberOf]; omega
            | cons y l => have := numberOf_large small top; omega
        unfold natObj
        rw [ite_eq_right large, limbsOf_numberOf small top, ← numObj_is some_ top]
        exact .num e1
      · cases e
    · cases e
theorem smallNat_is (typed : g.Typed) {c : Child I} (tc : c.Typed) {n : Nat} (e : smallNat g c = ok (some n)) : Is g c (natObj n) ∧ n < 2 ^ 64 := by
  unfold smallNat at e
  obtain ⟨x, e1, e⟩ := then_ok.mp e
  simp only [Out.ok.injEq, Option.filter_eq_some_iff, decide_eq_true_eq] at e
  obtain ⟨rfl, lt⟩ := e
  exact ⟨nat_is typed tc e1, lt⟩

/-- **So is an integer.** -/
theorem int_is (typed : g.Typed) {c : Child I} {neg : Bool} {n : Nat} (e : int g c = ok (some (neg, n))) : Is g c (intObj neg n) := by
  unfold int at e
  split at e
  · next k =>
    simp only [Out.ok.injEq] at e
    split at e
    · next lt => cases e; unfold intObj; simp only [Bool.false_eq_true, ↓reduceIte, lt]; exact .scalar _
    · split at e
      · next h1 h2 =>
        cases e
        unfold intObj
        rw [ite_eq_left rfl, ite_eq_left (by omega), show (2 ^ 32 - (2 ^ 32 - k)) % 2 ^ 32 = k by omega]
        exact .scalar _
      · cases e
  · obtain ⟨x, e1, e⟩ := then_ok.mp e
    split at e
    · next neg' limbs =>
      simp only [Out.ok.injEq] at e
      split at e
      · cases e
      · next h1 =>
        by_cases h2 : limbs.length = 1 ∧ limbs.headD 0 ≤ 2 ^ 31 - 1 + (if neg' then 1 else 0)
        · rw [ite_eq_left h2] at e; cases e
        · rw [ite_eq_right h2] at e
          simp only [Option.some.injEq, Prod.mk.injEq] at e
          obtain ⟨rfl, rfl⟩ := e
          have small := (typed _ _ e1).1
          have top : limbs.getLast? ≠ some 0 := fun h => h1 (.inr h)
          have many : ¬ numberOf limbs ≤ 2 ^ 31 - 1 + (if neg' then 1 else 0) := by
            cases limbs with
            | nil => exact absurd (Or.inl rfl) h1
            | cons x l => cases l with
              | nil => simpa [numberOf] using h2
              | cons y l => have := numberOf_large small top; split <;> omega
          unfold intObj
          cases neg' with
          | true => simp only [↓reduceIte] at many ⊢; rw [ite_eq_right (by omega), limbsOf_numberOf small top, ← numObj_is (fun h => h1 (.inl h)) top]; exact .num e1
          | false => simp only [Bool.false_eq_true, ↓reduceIte] at many ⊢; rw [ite_eq_right (by omega), limbsOf_numberOf small top, ← numObj_is (fun h => h1 (.inl h)) top]; exact .num e1
    · cases e

/-- A flag's bytes are those that are made of it. -/
theorem flag_is {b : Bytes} {x : Bool} (e : flag b = some x) : wholeWords b = flagBytes x := by
  unfold flag at e
  split at e
  · cases e
  · next y rest =>
    split at e
    · next h =>
      obtain ⟨le_, len, zeros⟩ := h
      cases e
      have zero : ∀ z ∈ rest, z = 0 := fun z hz => by simpa using List.all_eq_true.mp zeros z hz
      have rest_ : rest = List.replicate rest.length 0 := List.eq_replicate_iff.mpr ⟨rfl, zero⟩
      have y_ : y = if (y == 1) = true then 1 else 0 := by
        have : y.toNat = 0 ∨ y.toNat = 1 := by omega
        rcases this with h | h
        · have : y = 0 := UInt8.toNat_inj.mp h
          subst this; rfl
        · have : y = 1 := UInt8.toNat_inj.mp h
          subst this; rfl
      unfold flagBytes
      rw [← y_]
      unfold wholeWords
      rcases len with l | l
      · rw [List.length_eq_zero_iff.mp l]
      · rw [rest_, l]; simp
    · cases e

/-- One after the other: what's so of each step and stays so is so of all. -/
theorem each_goes {α β : Type} {f : α → W K I (Option β)} {R : Reader → α → β → Prop} (mono : ∀ {p q : Reader}, p.Le q → ∀ {a b}, R p a b → R q a b) {l : List α}
    (one : ∀ a ∈ l, ∀ (s s' : Room K I) (b : Option β), s.Good g → f a s = some (ok (b, s')) → s.Goes g s' ∧ ∀ b', b = some b' → R s'.reader a b') {s s' : Room K I} (h : s.Good g) {bs : Option (List β)} (e : W.each f l s = some (ok (bs, s'))) :
    s.Goes g s' ∧ ∀ bs', bs = some bs' → Each (R s'.reader) l bs' := by
  induction l generalizing s s' bs with
  | nil => obtain ⟨rfl, rfl⟩ := W.pure_ok.mp e; exact ⟨.refl h, fun _ e => by cases e; exact .nil⟩
  | cons a l ih =>
    unfold W.each at e
    obtain ⟨b, s1, e1, e'⟩ := W.bind_ok.mp e
    obtain ⟨g1, k1⟩ := one a (by simp) s s1 b h e1
    split at e'
    · obtain ⟨rfl, rfl⟩ := W.pure_ok.mp e'; exact ⟨g1, nofun⟩
    · next b =>
      obtain ⟨bs1, s2, e2, e''⟩ := W.bind_ok.mp e'
      obtain ⟨g2, k2⟩ := ih (fun a ha => one a (List.mem_cons_of_mem _ ha)) g1.good e2
      split at e''
      · obtain ⟨rfl, rfl⟩ := W.pure_ok.mp e''; exact ⟨g1.trans g2, nofun⟩
      · next bs1 =>
        obtain ⟨rfl, rfl⟩ := W.pure_ok.mp e''
        exact ⟨g1.trans g2, fun _ e => by cases e; exact Each.cons.mpr ⟨mono g2.reader (k1 b rfl), k2 _ rfl⟩⟩

/-- Objects, each with a row: these and those. -/
theorem Each.split {α β γ : Type} {R : α → γ → Prop} {Q : β → γ → Prop} {l : List α} {l' : List β} (h : Each (fun a b => ∃ o, R a o ∧ Q b o) l l') : ∃ os, Each R l os ∧ Each Q l' os := by
  induction l generalizing l' with
  | nil => have : l' = [] := List.length_eq_zero_iff.mp h.1; subst this; exact ⟨[], .nil, .nil⟩
  | cons a l ih => cases l' with
    | nil => cases h.1
    | cons b l' =>
      obtain ⟨⟨o, h1, h2⟩, h⟩ := Each.cons.mp h
      obtain ⟨os, h3, h4⟩ := ih h
      exact ⟨o :: os, Each.cons.mpr ⟨h1, h3⟩, Each.cons.mpr ⟨h2, h4⟩⟩

variable [DecidableEq I]

/-- Going through a list changes nothing, whatever comes of it. -/
theorem list_same {rounds : Nat} {c : Child I} {s s' : Room K I} {all : List (Child I)} {l : Option (List (Child I))} (e : list g rounds c all s = some (ok (l, s'))) : s' = s := by
  induction rounds generalizing c all s with
  | zero => exact absurd e W.stuck_ok
  | succ rounds ih =>
    unfold list at e
    split at e
    · split at e
      · exact (W.pure_ok.mp e).2
      · cases (W.lift_ok.mp e).1
    · obtain ⟨x, s1, e1, e'⟩ := W.bind_ok.mp e
      obtain ⟨-, rfl⟩ := W.lift_ok.mp e1
      split at e'
      · exact ih e'
      · exact (W.pure_ok.mp e').2

/-- **A list is what's made of its elements' objects.** The walk through it changes nothing. -/
theorem list_is {rounds : Nat} {c : Child I} {s s' : Room K I} {all l : List (Child I)} (e : list g rounds c all s = some (ok (some l, s'))) :
    s' = s ∧ l.length < 2 ^ 64 ∧ ∃ more, l = all ++ more ∧ (∀ x ∈ more, g.Typed → x.Typed) ∧ ∀ os, Each (Is g) more os → Is g c (listObj os) := by
  induction rounds generalizing c all s with
  | zero => exact absurd e W.stuck_ok
  | succ rounds ih =>
    unfold list at e
    split at e
    · next h =>
      split at e
      · next few =>
        obtain ⟨h1, rfl⟩ := W.pure_ok.mp e
        cases h1; subst h
        refine ⟨rfl, few, [], by simp, by simp, fun os h => ?_⟩
        have : os = [] := List.length_eq_zero_iff.mp h.1
        subst this; exact .scalar 0
      · cases (W.lift_ok.mp e).1
    · obtain ⟨x, s1, e1, e'⟩ := W.bind_ok.mp e
      obtain ⟨k1, rfl⟩ := W.lift_ok.mp e1
      split at e'
      · next x more =>
        obtain ⟨rfl, few, rest, rfl, ty, is⟩ := ih e'
        obtain ⟨i, rfl, node, -⟩ := ctor_is k1
        refine ⟨rfl, few, x :: rest, by simp, fun y hy gt => ?_, fun os h => ?_⟩
        · rcases List.mem_cons.mp hy with rfl | hy
          · exact (gt _ _ node).2 _ (by simp [Node.children])
          · exact ty y hy gt
        · cases os with
          | nil => cases h.1
          | cons o os =>
            obtain ⟨h1, h2⟩ := Each.cons.mp h
            exact of_ctor k1 (Each.cons.mpr ⟨h1, Each.cons.mpr ⟨is os h2, .nil⟩⟩)
      · obtain ⟨h, -⟩ := W.pure_ok.mp e'; cases h

end

end RowsOfAFile

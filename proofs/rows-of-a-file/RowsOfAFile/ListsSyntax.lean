import RowsOfAFile.NamesLevels

/-!
# Lists of levels, metadata and syntax

What `Walk::levels`, `Walk::mdata`, `Walk::syntax` and what they ask give is right.
-/

namespace RowsOfAFile

open Out

section
variable {K : Beside} {I : Type} [DecidableEq I] {g : Graph I}

/-! ## What's remembered -/

/-- Something that's asked once for each object: where it's known already it's right, and what comes of it is noted. -/
theorem noted_goes {α : Type} {known : Room K I → I → Option (Option α)} {note : Room K I → (I → Option (Option α)) → Room K I} {R : Reader → Child I → α → Prop} {c : Child I} {x : W K I (Option α)} {s s' : Room K I} {made : Option α} (h : s.Good g)
    (is : ∀ (s : Room K I), s.Good g → ∀ i a, known s i = some (some a) → R s.reader (.obj i) a) (put_ : ∀ (s : Room K I), s.Good g → ∀ i (m : Option α), (∀ a, m = some a → R s.reader (.obj i) a) → s.Goes g (note s (put (known s) i (some m)))) (mono : ∀ {p q : Reader}, p.Le q → ∀ {a}, R p c a → R q c a)
    (one : ∀ s' made, x s = some (ok (made, s')) → s.Goes g s' ∧ ∀ a, made = some a → R s'.reader c a) (e : noted known note c x s = some (ok (made, s'))) : s.Goes g s' ∧ ∀ a, made = some a → R s'.reader c a := by
  unfold noted at e
  cases c with
  | scalar n => exact one _ _ e
  | obj i =>
    dsimp only at e
    step t s1 e1 at e
    obtain ⟨rfl, rfl⟩ := W.get_ok.mp e1
    cases k : known s1 i with
    | some m => simp only [k] at e; obtain ⟨rfl, rfl⟩ := W.pure_ok.mp e; exact ⟨.refl h, fun a e => is _ h i a (by rw [k, e])⟩
    | none =>
      simp only [k] at e
      step m s2 e2 at e
      obtain ⟨g1, k1⟩ := one _ _ e2
      step u s3 e3 at e
      have := W.change_ok.mp e3
      subst this
      obtain ⟨rfl, rfl⟩ := W.pure_ok.mp e
      have g2 := put_ _ g1.good i _ k1
      exact ⟨g1.trans g2, fun a e => mono g2.reader (k1 a e)⟩

theorem note_list {s : Room K I} {i : I} {made : Option (Nat × K.Levels)} (h : s.Good g) (is : ∀ r, made = some r → LevelsOk g s.reader K (.obj i) r) : s.Goes g { s with lists := put s.lists i (some made) } := by
  refine ⟨⟨h.store, h.sound, h.first, h.noted, h.data, h.names, h.levels, fun j r e => ?_, h.mdatas, h.syntaxes, h.exprs, h.others⟩, .refl s⟩
  unfold put at e
  simp only at e
  split at e
  · next c => cases e; subst c; exact is r rfl
  · exact h.lists j r e
theorem note_mdata {s : Room K I} {i : I} {made : Option Nat} (h : s.Good g) (is : ∀ r, made = some r → MDataOk g s.reader K (.obj i) r) : s.Goes g { s with mdatas := put s.mdatas i (some made) } := by
  refine ⟨⟨h.store, h.sound, h.first, h.noted, h.data, h.names, h.levels, h.lists, fun j r e => ?_, h.syntaxes, h.exprs, h.others⟩, .refl s⟩
  unfold put at e
  simp only at e
  split at e
  · next c => cases e; subst c; exact is r rfl
  · exact h.mdatas j r e
theorem note_syntax {s : Room K I} {i : I} {made : Nat} (h : s.Good g) (is : SynOk g s.reader K (.obj i) made) : s.Goes g { s with syntaxes := put s.syntaxes i (some made) } := by
  refine ⟨⟨h.store, h.sound, h.first, h.noted, h.data, h.names, h.levels, h.lists, h.mdatas, fun j r e => ?_, h.exprs, h.others⟩, .refl s⟩
  unfold put at e
  simp only at e
  split at e
  · next c => cases e; subst c; exact is
  · exact h.syntaxes j r e

/-! ## Lists of levels -/

omit [DecidableEq I] in
/-- What the levels bring into a constant's word is worked out of their words, in their order. -/
theorem broughtBy_is {s s' : Room K I} {v : K.Levels} {ls : List Nat} (h : s.Good g) : ∀ {all : K.Levels} {l : List (Obj × Nat)}, Each (fun a x => LevelIs K s.reader a x.1 x.2) ls l → broughtBy all ls s = some (ok (v, s')) → s' = s ∧ v = (l.map Prod.snd).foldl K.and all := by
  induction ls with
  | nil =>
    intro all l each e
    have : l = [] := List.length_eq_zero_iff.mp each.1
    subst this
    obtain ⟨rfl, rfl⟩ := W.pure_ok.mp e; exact ⟨rfl, rfl⟩
  | cons a ls ih =>
    intro all l each e
    cases l with
    | nil => cases each.1
    | cons x l =>
      obtain ⟨h1, h2⟩ := Each.cons.mp each
      unfold broughtBy at e
      step w s1 e1 at e
      obtain ⟨rfl, rfl⟩ := besides_level h e1 h1
      have := ih h2 e
      exact this

omit [DecidableEq I] in
/-- Of each of them an object and its word. -/
theorem levels_split {p : Reader} {cs : List (Child I)} {ls : List Nat} (h : Each (fun c r => LevelOk g p K c r) cs ls) : ∃ l : List (Obj × Nat), Each (Is g) cs (l.map Prod.fst) ∧ Each (fun a x => LevelIs K p a x.1 x.2) ls l := by
  induction cs generalizing ls with
  | nil => have : ls = [] := List.length_eq_zero_iff.mp h.1; subst this; exact ⟨[], .nil, .nil⟩
  | cons c cs ih => cases ls with
    | nil => cases h.1
    | cons r ls =>
      obtain ⟨⟨o, v, h1, h2⟩, h⟩ := Each.cons.mp h
      obtain ⟨l, h3, h4⟩ := ih h
      exact ⟨(o, v) :: l, Each.cons.mpr ⟨h1, h3⟩, Each.cons.mpr ⟨h2, h4⟩⟩

/-- **`Walk::levels`: the row is that of the very list that was asked for, and the word what its levels bring.** -/
theorem levels_goes (typed : g.Typed) {rounds : Nat} {s s' : Room K I} {c : Child I} {made : Option (Nat × K.Levels)} (h : s.Good g) (e : levels g rounds c s = some (ok (made, s'))) : s.Goes g s' ∧ ∀ r, made = some r → LevelsOk g s'.reader K c r := by
  refine noted_goes (R := fun p c r => LevelsOk g p K c r) h (fun s h => h.lists) (fun s h i m is => note_list h is) (fun le _ i => i.mono le) (fun s' made e' => ?_) e
  clear e
  step l s1 e1 at e'
  cases l with
  | none => obtain ⟨rfl, rfl⟩ := W.pure_ok.mp e'; have := list_same e1; subst this; exact ⟨.refl h, nofun⟩
  | some its =>
    obtain ⟨rfl, -, more, hm, -, is⟩ := list_is e1
    rw [List.nil_append] at hm; subst hm
    step rs s2 e2 at e'
    obtain ⟨g1, k1⟩ := each_goes (R := fun p c r => LevelOk g p K c r) (fun le _ _ i => i.mono le) (fun a _ s s' b h e => level_goes typed h e) h e2
    cases rs with
    | none => obtain ⟨rfl, rfl⟩ := W.pure_ok.mp e'; exact ⟨g1, nofun⟩
    | some ls =>
      dsimp only at e'
      obtain ⟨l, h1, h2⟩ := levels_split (k1 _ rfl)
      step v s3 e3 at e'
      obtain ⟨rfl, rfl⟩ := broughtBy_is g1.good h2 e3
      step r s4 e4 at e'
      obtain ⟨rfl, rfl⟩ := W.pure_ok.mp e'
      obtain ⟨g2, k2⟩ := row_goes (t := 3) g1.good (by decide) (fresh_row (t := 3) (x := .levels ls) rfl trivial (by decide) (fun q hq => by
        obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hq
        obtain ⟨k, hk⟩ := List.getElem?_of_mem ha
        have lt : k < l.length := by rw [h2.1]; exact (List.getElem?_eq_some_iff.mp hk).1
        exact (h2.2 k _ _ hk (List.getElem?_eq_getElem lt)).has)) e4
      exact ⟨g1.trans g2, fun _ e => by cases e; exact ⟨_, is _ h1, .mk k2 (h2.mono fun _ _ h => h.mono g2.reader)⟩⟩

/-! ## Numbers and texts in rows -/

omit [DecidableEq I] in
/-- `Walk::nat_value`: a number's row, where it has one. -/
theorem natValue_goes {s s' : Room K I} {n : Nat} {v : NatOf} (h : s.Good g) (e : natValue n s = some (ok (v, s'))) : s.Goes g s' ∧ NatIs s'.reader v n ∧ v.Small ∧ ∀ q ∈ v.refers, q.2 < (s'.table q.1).length := by
  unfold natValue at e
  split at e
  · next lt => obtain ⟨rfl, rfl⟩ := W.pure_ok.mp e; exact ⟨.refl h, .small lt, lt, by simp [NatOf.refers]⟩
  · next lt =>
    step r s1 e1 at e
    obtain ⟨rfl, rfl⟩ := W.pure_ok.mp e
    obtain ⟨g1, k1⟩ := row_goes (x := .nat (natBytes n)) (t := 5) h (by decide) ⟨rfl, ⟨trivial, nofun, fun b e => by cases e; exact ⟨n, by omega, rfl⟩⟩, by simp [RawRow.refers]⟩ e1
    exact ⟨g1, .big k1 (by omega), trivial, by simp only [NatOf.refers, List.mem_cons, List.not_mem_nil, or_false, forall_eq]; exact Room.has k1⟩

omit [DecidableEq I] in
/-- `Walk::substring`. -/
theorem substring_goes (typed : g.Typed) {s s' : Room K I} {c : Child I} {made : Option Sub} (h : s.Good g) (e : substring g c s = some (ok (made, s'))) :
    s.Goes g s' ∧ ∀ x, made = some x → (∃ o, Is g c o ∧ SubIs s'.reader x o) ∧ x.Small := by
  unfold substring at e
  step x s1 e1 at e
  obtain ⟨k1, rfl⟩ := W.lift_ok.mp e1
  split at e
  · next a b d =>
    obtain ⟨i, rfl, node, -⟩ := ctor_is k1
    have ty := (typed _ _ node).2
    step t s2 e2 at e
    obtain ⟨k2, rfl⟩ := W.lift_ok.mp e2
    step u s3 e3 at e
    obtain ⟨k3, rfl⟩ := W.lift_ok.mp e3
    step v s4 e4 at e
    obtain ⟨k4, rfl⟩ := W.lift_ok.mp e4
    split at e
    · next b' start stop =>
      obtain ⟨it, tb⟩ := text_is k2
      obtain ⟨ia, la⟩ := smallNat_is typed (ty _ (by simp [Node.children])) k3
      obtain ⟨ib, lb⟩ := smallNat_is typed (ty _ (by simp [Node.children])) k4
      step r s5 e5 at e
      obtain ⟨rfl, rfl⟩ := W.pure_ok.mp e
      obtain ⟨g1, k5⟩ := text_goes h tb e5
      refine ⟨g1, fun x e => ?_⟩
      cases e
      have := of_ctor k1 (Each.cons.mpr ⟨it, Each.cons.mpr ⟨ia, Each.cons.mpr ⟨ib, .nil⟩⟩⟩)
      exact ⟨⟨_, this, .mk k5⟩, la, lb⟩
    · obtain ⟨rfl, rfl⟩ := W.pure_ok.mp e; exact ⟨.refl h, nofun⟩
  · obtain ⟨rfl, rfl⟩ := W.pure_ok.mp e; exact ⟨.refl h, nofun⟩

/-- `Walk::source_info`. -/
theorem sourceInfo_goes (typed : g.Typed) {s s' : Room K I} {c : Child I} {made : Option Info} (h : s.Good g) (e : sourceInfo g c s = some (ok (made, s'))) :
    s.Goes g s' ∧ ∀ x, made = some x → (∃ o, Is g c o ∧ InfoIs s'.reader x o) ∧ x.Small := by
  unfold sourceInfo at e
  split at e
  · next hc => obtain ⟨rfl, rfl⟩ := W.pure_ok.mp e; subst hc; exact ⟨.refl h, fun x e => by cases e; exact ⟨⟨_, .scalar 2, .none⟩, trivial⟩⟩
  · step x s1 e1 at e
    obtain ⟨k1, rfl⟩ := W.lift_ok.mp e1
    split at e
    · next a b d f =>
      obtain ⟨i, rfl, node, -⟩ := ctor_is k1
      have ty := (typed _ _ node).2
      step t s2 e2 at e
      obtain ⟨g2, k2⟩ := substring_goes typed h e2
      step u s3 e3 at e
      obtain ⟨k3, rfl⟩ := W.lift_ok.mp e3
      step v s4 e4 at e
      obtain ⟨g4, k4⟩ := substring_goes typed g2.good e4
      step w s5 e5 at e
      obtain ⟨k5, rfl⟩ := W.lift_ok.mp e5
      split at e
      · next l p t' q =>
        obtain ⟨rfl, rfl⟩ := W.pure_ok.mp e
        obtain ⟨⟨o1, i1, r1⟩, s1⟩ := k2 _ rfl
        obtain ⟨⟨o2, i2, r2⟩, s2⟩ := k4 _ rfl
        obtain ⟨ia, la⟩ := smallNat_is typed (ty _ (by simp [Node.children])) k3
        obtain ⟨ib, lb⟩ := smallNat_is typed (ty _ (by simp [Node.children])) k5
        refine ⟨g2.trans g4, fun x e => ?_⟩
        cases e
        have := of_ctor k1 (Each.cons.mpr ⟨i1, Each.cons.mpr ⟨ia, Each.cons.mpr ⟨i2, Each.cons.mpr ⟨ib, .nil⟩⟩⟩⟩)
        exact ⟨⟨_, this, .original (r1.mono g4.reader) r2⟩, s1, la, s2, lb⟩
      · obtain ⟨rfl, rfl⟩ := W.pure_ok.mp e; exact ⟨g2.trans g4, nofun⟩
    · step y s2 e2 at e
      obtain ⟨k2, rfl⟩ := W.lift_ok.mp e2
      split at e
      · next a b canonical =>
        obtain ⟨i, rfl, node, -⟩ := ctor_is k2
        have ty := (typed _ _ node).2
        step u s3 e3 at e
        obtain ⟨k3, rfl⟩ := W.lift_ok.mp e3
        step w s5 e5 at e
        obtain ⟨k5, rfl⟩ := W.lift_ok.mp e5
        have none_ : (pure none : W K I (Option Info)) s5 = some (ok (made, s')) → s5.Goes g s' ∧ ∀ x, made = some x → (∃ o, Is g (.obj i) o ∧ InfoIs s'.reader x o) ∧ x.Small := fun e => by
          obtain ⟨rfl, rfl⟩ := W.pure_ok.mp e; exact ⟨.refl h, nofun⟩
        cases u with
        | none => exact none_ e
        | some p => cases w with
          | none => exact none_ e
          | some q => cases k : flag canonical with
            | none => simp only [k] at e; exact none_ e
            | some f =>
              simp only [k] at e
              obtain ⟨rfl, rfl⟩ := W.pure_ok.mp e
              obtain ⟨ia, la⟩ := smallNat_is typed (ty _ (by simp [Node.children])) k3
              obtain ⟨ib, lb⟩ := smallNat_is typed (ty _ (by simp [Node.children])) k5
              refine ⟨.refl h, fun x e => ?_⟩
              cases e
              have := of_ctor k2 (Each.cons.mpr ⟨ia, Each.cons.mpr ⟨ib, .nil⟩⟩)
              rw [flag_is k] at this
              exact ⟨⟨_, this, .synthetic⟩, la, lb⟩
      · obtain ⟨rfl, rfl⟩ := W.pure_ok.mp e; exact ⟨.refl h, nofun⟩

omit [DecidableEq I] in
/-- `self.text(f)?.map(|f| self.terms.intern_str(f))`. -/
theorem rowOfText_goes {s s' : Room K I} {c : Child I} {made : Option Nat} (h : s.Good g) (e : rowOfText g c s = some (ok (made, s'))) : s.Goes g s' ∧ ∀ r, made = some r → ∃ b, Is g c (.str b) ∧ s'.reader 1 r = some (.str b) := by
  unfold rowOfText at e
  step x s1 e1 at e
  obtain ⟨k1, rfl⟩ := W.lift_ok.mp e1
  split at e
  · next b =>
    obtain ⟨r, e2, rfl⟩ := W.map_ok.mp e
    obtain ⟨it, tb⟩ := text_is k1
    obtain ⟨g1, k2⟩ := text_goes h tb e2
    exact ⟨g1, fun r e => by cases e; exact ⟨b, it, k2⟩⟩
  · obtain ⟨rfl, rfl⟩ := W.pure_ok.mp e; exact ⟨.refl h, nofun⟩

/-- `Walk::preresolved`. -/
theorem preresolved_goes (typed : g.Typed) {rounds : Nat} {s s' : Room K I} {c : Child I} {made : Option Pre} (h : s.Good g) (e : preresolved g rounds c s = some (ok (made, s'))) :
    s.Goes g s' ∧ ∀ x, made = some x → (∃ o, Is g c o ∧ PreIs K s'.reader x o) ∧ x.Small := by
  unfold preresolved at e
  step x s1 e1 at e
  obtain ⟨k1, rfl⟩ := W.lift_ok.mp e1
  split at e
  · next n =>
    step m s2 e2 at e
    obtain ⟨rfl, rfl⟩ := W.pure_ok.mp e
    obtain ⟨g1, k2⟩ := name_goes typed h e2
    refine ⟨g1, fun x e => ?_⟩
    obtain ⟨r, rfl, rfl⟩ := Option.map_eq_some_iff.mp e
    obtain ⟨o, v, io, no_⟩ := k2 _ rfl
    exact ⟨⟨_, of_ctor k1 (Each.cons.mpr ⟨io, .nil⟩), .space no_⟩, trivial⟩
  · step y s2 e2 at e
    obtain ⟨k2, rfl⟩ := W.lift_ok.mp e2
    split at e
    · next n l =>
      step m s3 e3 at e
      obtain ⟨g1, k3⟩ := name_goes typed h e3
      step its s4 e4 at e
      have := list_same e4; subst this
      split at e
      · next n' l' =>
        obtain ⟨-, few, more, hm, -, is⟩ := list_is e4
        rw [List.nil_append] at hm; subst hm
        step rs s5 e5 at e
        obtain ⟨rfl, rfl⟩ := W.pure_ok.mp e
        obtain ⟨g2, k5⟩ := each_goes (R := fun p c r => ∃ b, Is g c (.str b) ∧ p 1 r = some (.str b)) (fun le _ _ ⟨b, i, k⟩ => ⟨b, i, le _ _ _ k⟩) (fun a _ s s' b h e => rowOfText_goes h e) g1.good e5
        refine ⟨g1.trans g2, fun x e => ?_⟩
        obtain ⟨rs, rfl, rfl⟩ := Option.map_eq_some_iff.mp e
        obtain ⟨o, v, io, no_⟩ := k3 _ rfl
        obtain ⟨bs, h1, h2⟩ := (k5 _ rfl).split
        have texts : Each (Is g) l' (bs.map .str) := ⟨by rw [List.length_map]; exact h1.1, fun k a b ha hb => by
          rw [List.getElem?_map] at hb
          obtain ⟨b', hb', rfl⟩ := Option.map_eq_some_iff.mp hb
          exact h1.2 k a b' ha hb'⟩
        refine ⟨⟨_, of_ctor k2 (Each.cons.mpr ⟨io, Each.cons.mpr ⟨is _ texts, .nil⟩⟩), .decl (no_.mono g2.reader) h2⟩, ?_⟩
        show rs.length < 2 ^ 64
        rw [(k5 _ rfl).1]; exact few
      · obtain ⟨rfl, rfl⟩ := W.pure_ok.mp e; exact ⟨g1, nofun⟩
    · obtain ⟨rfl, rfl⟩ := W.pure_ok.mp e; exact ⟨.refl h, nofun⟩

/-! ## Syntax -/

omit [DecidableEq I] in
theorem SubIs.has {s : Room K I} {x : Sub} {o : Obj} (i : SubIs s.reader x o) : x.str < (s.table 1).length := by cases i with | mk t => exact Room.has t
omit [DecidableEq I] in
theorem InfoIs.has {s : Room K I} {x : Info} {o : Obj} (i : InfoIs s.reader x o) : ∀ q ∈ x.refers, q.2 < (s.table q.1).length := by
  cases i with
  | original a b => simp only [Info.refers, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨a.has, b.has⟩
  | _ => simp [Info.refers]
omit [DecidableEq I] in
theorem PreIs.has {s : Room K I} {x : Pre} {o : Obj} (i : PreIs K s.reader x o) : ∀ q ∈ x.refers, q.2 < (s.table q.1).length := by
  cases i with
  | space n => simp only [Pre.refers, List.mem_cons, List.not_mem_nil, or_false, forall_eq]; exact n.has
  | decl n each =>
    simp only [Pre.refers, List.mem_cons, List.mem_map]
    rintro q (rfl | ⟨a, ha, rfl⟩)
    · exact n.has
    · obtain ⟨k, hk⟩ := List.getElem?_of_mem ha
      have lt := (List.getElem?_eq_some_iff.mp hk).1
      rw [← each.1] at lt
      exact Room.has (each.2 k _ _ hk (List.getElem?_eq_getElem lt))
omit [DecidableEq I] in
theorem SynIs.has {s : Room K I} {r : Nat} {o : Obj} (i : SynIs K s.reader r o) : r < (s.table 7).length := by cases i <;> exact Room.has (by assumption)

/-- All of the elements of one list have what each has that's beside one of the other. -/
theorem Each.all {α β : Type} {R : α → β → Prop} {P : α → Prop} {l : List α} {l' : List β} (h : Each R l l') (k : ∀ a b, R a b → P a) : ∀ a ∈ l, P a := fun a ha => by
  obtain ⟨j, hj⟩ := List.getElem?_of_mem ha
  have lt := (List.getElem?_eq_some_iff.mp hj).1
  rw [← h.1] at lt
  exact k _ _ (h.2 j _ _ hj (List.getElem?_eq_getElem lt))

/-- `Walk::syntax_leaf`, and the row of it. -/
theorem syntaxLeaf_goes (typed : g.Typed) {rounds : Nat} {s s' : Room K I} {c : Child I} {made : Option Syn} (h : s.Good g) (e : syntaxLeaf g rounds c s = some (ok (made, s'))) :
    s.Goes g s' ∧ ∀ x, made = some x → x.Small ∧ (∀ q ∈ x.refers, q.2 < (s'.table q.1).length) ∧ ∀ (p : Reader) (r : Nat), s'.reader.Le p → p 7 r = some (.syn x) → SynOk g p K c r := by
  have none_ : ∀ {t : Room K I}, s.Goes g t → (pure none : W K I (Option Syn)) t = some (ok (made, s')) → s.Goes g s' ∧ ∀ x, made = some x → x.Small ∧ (∀ q ∈ x.refers, q.2 < (s'.table q.1).length) ∧ ∀ (p : Reader) (r : Nat), s'.reader.Le p → p 7 r = some (.syn x) → SynOk g p K c r := fun {t} gt e => by
    obtain ⟨rfl, rfl⟩ := W.pure_ok.mp e; exact ⟨gt, nofun⟩
  unfold syntaxLeaf at e
  split at e
  · next hc => obtain ⟨rfl, rfl⟩ := W.pure_ok.mp e; subst hc; exact ⟨.refl h, fun x e => by cases e; exact ⟨trivial, by simp [Syn.refers], fun p r _ k => ⟨_, .scalar 0, .missing k⟩⟩⟩
  · step x s1 e1 at e
    obtain ⟨k1, rfl⟩ := W.lift_ok.mp e1
    split at e
    · next i v =>
      step info s2 e2 at e
      obtain ⟨g2, k2⟩ := sourceInfo_goes typed h e2
      step t s3 e3 at e
      obtain ⟨k3, rfl⟩ := W.lift_ok.mp e3
      split at e
      · next info t =>
        step r s4 e4 at e
        obtain ⟨rfl, rfl⟩ := W.pure_ok.mp e
        obtain ⟨it, tb⟩ := text_is k3
        obtain ⟨g4, k4⟩ := text_goes g2.good tb e4
        obtain ⟨⟨o, io, ino⟩, small⟩ := k2 _ rfl
        refine ⟨g2.trans g4, fun x e => ?_⟩
        cases e
        refine ⟨small, ?_, fun p r' le k => ⟨_, of_ctor k1 (Each.cons.mpr ⟨io, Each.cons.mpr ⟨it, .nil⟩⟩), .atom k ((ino.mono g4.reader).mono le) (le _ _ _ k4)⟩⟩
        simp only [Syn.refers, List.mem_append, List.mem_cons, List.not_mem_nil, or_false]
        rintro q (hq | rfl)
        · exact (ino.mono g4.reader).has q hq
        · exact Room.has k4
      · exact none_ g2 e
    · step y s2 e2 at e
      obtain ⟨k2, rfl⟩ := W.lift_ok.mp e2
      split at e
      · next i r v l =>
        step info s3 e3 at e
        obtain ⟨g3, k3⟩ := sourceInfo_goes typed h e3
        step raw s4 e4 at e
        obtain ⟨g4, k4⟩ := substring_goes typed g3.good e4
        step val s5 e5 at e
        obtain ⟨g5, k5⟩ := name_goes typed g4.good e5
        step its s6 e6 at e
        have := list_same e6; subst this
        split at e
        · exact none_ ((g3.trans g4).trans g5) e
        · next all =>
          obtain ⟨-, few, more, hm, -, is⟩ := list_is e6
          rw [List.nil_append] at hm; subst hm
          step pres s7 e7 at e
          obtain ⟨g7, k7⟩ := each_goes (R := fun p c x => (∃ o, Is g c o ∧ PreIs K p x o) ∧ x.Small) (fun le _ _ ⟨⟨o, i, k⟩, sm⟩ => ⟨⟨o, i, k.mono le⟩, sm⟩) (fun a _ s s' b h e => preresolved_goes typed h e) g5.good e7
          have g_ := ((g3.trans g4).trans g5).trans g7
          split at e
          · next info raw val pre =>
            obtain ⟨rfl, rfl⟩ := W.pure_ok.mp e
            obtain ⟨⟨o1, i1, r1⟩, m1⟩ := k3 _ rfl
            obtain ⟨⟨o2, i2, r2⟩, m2⟩ := k4 _ rfl
            obtain ⟨o3, v3, i3, r3⟩ := k5 _ rfl
            have k7 := k7 _ rfl
            obtain ⟨os, h1, h2⟩ := (k7.mono fun _ _ x => x.1).split
            have r1 := r1.mono ((g4.trans g5).trans g7).reader
            have r2 := r2.mono (g5.trans g7).reader
            have r3 := r3.mono g7.reader
            refine ⟨g_, fun x e => ?_⟩
            cases e
            refine ⟨⟨m1, m2, by rw [k7.1]; exact few, ?_⟩, ?_, fun p r' le k => ⟨_, of_ctor k2 (Each.cons.mpr ⟨i1, Each.cons.mpr ⟨i2, Each.cons.mpr ⟨i3, Each.cons.mpr ⟨is _ h1, .nil⟩⟩⟩⟩), .ident k (r1.mono le) (r2.mono le) (r3.mono le) (h2.mono fun _ _ x => x.mono le)⟩⟩
            · intro x hx
              obtain ⟨j, hj⟩ := List.getElem?_of_mem hx
              have lt := (List.getElem?_eq_some_iff.mp hj).1
              rw [k7.1] at lt
              exact (k7.2 j _ _ (List.getElem?_eq_getElem lt) hj).2
            · have pres := h2.all (P := fun x => ∀ q ∈ x.refers, q.2 < (s'.table q.1).length) fun _ _ x => x.has
              simp only [Syn.refers, List.mem_append, List.mem_cons, List.mem_flatten, List.mem_map]
              rintro q (hq | rfl | rfl | ⟨_, ⟨x, hx, rfl⟩, hq⟩)
              · exact r1.has q hq
              · exact r2.has
              · exact r3.has
              · exact pres x hx q hq
          · exact none_ g_ e
      · exact none_ (.refl h) e

/-- The first so many of a list, each with what belongs to it. -/
theorem Each.up {α β : Type} {R : α → β → Prop} {l : List α} {l' : List β} {a : α} {b : β} (h : Each R (l.take l'.length) l') (at_ : l[l'.length]? = some a) (r : R a b) : Each R (l.take (l' ++ [b]).length) (l' ++ [b]) := by
  have lt := (List.getElem?_eq_some_iff.mp at_).1
  have : l.take (l' ++ [b]).length = l.take l'.length ++ [a] := by
    rw [List.length_append, List.length_singleton, List.take_add_one, at_]; rfl
  rw [this]; exact h.snoc r

/-- An open node of a syntax: its object, and its parts that are done. -/
structure OpenSyn.Ok (g : Graph I) (K : Beside) (p : Reader) (a : OpenSyn I) (args : List Nat) : Prop where
  is : ∃ i i1 i2 i3 o1 o2 h, a.id = .obj i ∧ g.node i = ok (.ctor 1 [i1, i2, .obj i3] []) ∧ g.node i3 = ok (.array a.parts) ∧ Is g i1 o1 ∧ InfoIs p a.info o1 ∧ Is g i2 o2 ∧ NameIs K p a.kind o2 h
  small : a.info.Small
  done : Each (fun c r => SynOk g p K c r) (a.parts.take args.length) args

omit [DecidableEq I] in
theorem OpenSyn.Ok.mono {p q : Reader} (le : p.Le q) {a : OpenSyn I} {args : List Nat} (h : a.Ok g K p args) : a.Ok g K q args := by
  obtain ⟨i, i1, i2, i3, o1, o2, v, h1, h2, h3, h4, h5, h6, h7⟩ := h.is
  exact ⟨⟨i, i1, i2, i3, o1, o2, v, h1, h2, h3, h4, h5.mono le, h6, h7.mono le⟩, h.small, h.done.mono fun _ _ x => x.mono le⟩

/-- What's asked for next is the part of the one that's open last; `top` is the syntax that was asked for. -/
def SynStack (g : Graph I) (K : Beside) (p : Reader) (top : Child I) : Child I → List (OpenSyn I) → Prop
  | c, [] => c = top
  | c, a :: rest => a.Ok g K p a.args ∧ a.parts[a.args.length]? = some c ∧ SynStack g K p top a.id rest

omit [DecidableEq I] in
theorem SynStack.mono {p q : Reader} (le : p.Le q) {top c : Child I} {l : List (OpenSyn I)} (h : SynStack g K p top c l) : SynStack g K q top c l := by
  induction l generalizing c with
  | nil => exact h
  | cons a l ih => exact ⟨h.1.mono le, h.2.1, ih h.2.2⟩

/-- Where the loop in `Walk::syntax` is. -/
def SynAt (g : Graph I) (K : Beside) (p : Reader) (top : Child I) : AtSyn I → List (OpenSyn I) → Prop
  | .look c, l => SynStack g K p top c l
  | .up (some r), l => ∃ c, SynOk g p K c r ∧ SynStack g K p top c l
  | .up none, a :: rest => a.Ok g K p a.args ∧ a.args = [] ∧ SynStack g K p top a.id rest
  | .up none, [] => False

theorem syntaxOpen_goes (typed : g.Typed) {most : Nat} {s s' : Room K I} {top c : Child I} {open_ : List (OpenSyn I)} {its : Option (Fields I)} {made : Option (AtSyn I × List (OpenSyn I))} (h : s.Good g) (st : SynStack g K s.reader top c open_) (k2 : ctor g c 3 = ok its)
    (e : syntaxOpen g most c open_ its s = some (ok (made, s'))) : s.Goes g s' ∧ ∀ x, made = some x → SynAt g K s'.reader top x.1 x.2 := by
  unfold syntaxOpen at e
  split at e
  · next i k l =>
    step info s3 e3 at e
    obtain ⟨g3, k3⟩ := sourceInfo_goes typed h e3
    step kind s4 e4 at e
    obtain ⟨g4, k4⟩ := name_goes typed g3.good e4
    cases l with
    | scalar _ => obtain ⟨rfl, rfl⟩ := W.pure_ok.mp e; exact ⟨g3.trans g4, nofun⟩
    | obj j =>
      step n s5 e5 at e
      obtain ⟨k5, rfl⟩ := W.lift_ok.mp e5
      split at e
      · next info kind parts =>
        obtain ⟨rfl, rfl⟩ := W.pure_ok.mp e
        obtain ⟨⟨o1, i1, r1⟩, m1⟩ := k3 _ rfl
        obtain ⟨o2, v2, i2, r2⟩ := k4 _ rfl
        obtain ⟨x, hx, node, -⟩ := ctor_is k2
        exact ⟨g3.trans g4, fun _ e => by cases e; exact ⟨⟨⟨x, i, k, j, o1, o2, v2, hx, node, k5, i1, r1.mono g4.reader, i2, r2⟩, m1, .nil⟩, rfl, st.mono (g3.trans g4).reader⟩⟩
      · obtain ⟨rfl, rfl⟩ := W.pure_ok.mp e; exact ⟨g3.trans g4, nofun⟩
  · step x s3 e3 at e
    obtain ⟨g3, k3⟩ := syntaxLeaf_goes typed h e3
    cases x with
    | none => obtain ⟨rfl, rfl⟩ := W.pure_ok.mp e; exact ⟨g3, nofun⟩
    | some x =>
      dsimp only at e
      step r s4 e4 at e
      obtain ⟨rfl, rfl⟩ := W.pure_ok.mp e
      obtain ⟨small, there, is⟩ := k3 _ rfl
      obtain ⟨g4, k4⟩ := row_goes (t := 7) g3.good (by decide) (fresh_row (t := 7) (x := .syn x) rfl small (by decide) there) e4
      exact ⟨g3.trans g4, fun _ e => by cases e; exact ⟨c, is _ _ g4.reader k4, st.mono (g3.trans g4).reader⟩⟩

theorem syntaxLoop_goes (typed : g.Typed) {most rounds : Nat} {s s' : Room K I} {top : Child I} {now : AtSyn I} {open_ : List (OpenSyn I)} {made : Option Nat} (h : s.Good g) (at_ : SynAt g K s.reader top now open_) (e : syntaxLoop g most rounds now open_ s = some (ok (made, s'))) :
    s.Goes g s' ∧ ∀ r, made = some r → SynOk g s'.reader K top r := by
  induction rounds generalizing s now open_ with
  | zero => exact absurd e W.stuck_ok
  | succ rounds ih =>
    cases now with
    | look c =>
      unfold syntaxLoop at e
      step known s1 e1 at e
      have k : s1 = s ∧ ∀ r, known = some r → SynOk g s.reader K c r := by
        cases c with
        | scalar n => obtain ⟨rfl, rfl⟩ := W.pure_ok.mp e1; exact ⟨rfl, nofun⟩
        | obj i =>
          dsimp only at e1
          step t s2 e2 at e1
          obtain ⟨rfl, rfl⟩ := W.get_ok.mp e2
          obtain ⟨rfl, rfl⟩ := W.pure_ok.mp e1
          exact ⟨rfl, fun r e => h.syntaxes i r e⟩
      obtain ⟨rfl, known_⟩ := k
      have st : SynStack g K s1.reader top c open_ := at_
      cases known with
      | some r => exact ih h (now := .up (some r)) (open_ := open_) ⟨c, known_ _ rfl, st⟩ e
      | none =>
        dsimp only at e
        step its s2 e2 at e
        obtain ⟨k2, rfl⟩ := W.lift_ok.mp e2
        step x s3 e3 at e
        obtain ⟨g3, k3⟩ := syntaxOpen_goes typed h st k2 e3
        cases x with
        | none => obtain ⟨rfl, rfl⟩ := W.pure_ok.mp e; exact ⟨g3, nofun⟩
        | some x =>
          obtain ⟨now, open_'⟩ := x
          obtain ⟨g4, k4⟩ := ih g3.good (now := now) (open_ := open_') (k3 _ rfl) e
          exact ⟨g3.trans g4, k4⟩
    | up made' =>
      cases open_ with
      | nil =>
        unfold syntaxLoop at e
        obtain ⟨h1, rfl⟩ := W.pure_ok.mp e
        subst h1
        cases made with
        | none => exact at_.elim
        | some r =>
          obtain ⟨c, h1, h2⟩ := at_
          cases h2
          exact ⟨.refl h, fun _ e => by cases e; exact h1⟩
      | cons a rest =>
        unfold syntaxLoop at e
        dsimp only at e
        -- the parts that are done by now
        have k : a.Ok g K s.reader (a.args ++ made'.toList) ∧ SynStack g K s.reader top a.id rest := by
          cases made' with
          | none =>
            obtain ⟨h1, h2, h3⟩ := at_
            simpa using ⟨h1, h3⟩
          | some r =>
            obtain ⟨c, h1, h2, h3, h4⟩ := at_
            exact ⟨⟨h2.is, h2.small, h2.done.up h3 h1⟩, h4⟩
        obtain ⟨own, st⟩ := k
        cases hc : a.parts[(a.args ++ made'.toList).length]? with
        | some c =>
          simp only [hc] at e
          exact ih h (now := .look c) (open_ := { a with args := a.args ++ made'.toList } :: rest) ⟨⟨own.is, own.small, own.done⟩, hc, st⟩ e
        | none =>
          simp only [hc] at e
          -- all of them are
          have whole : a.parts.take (a.args ++ made'.toList).length = a.parts := List.take_of_length_le (List.getElem?_eq_none_iff.mp hc)
          obtain ⟨i, i1, i2, i3, o1, o2, v, h1, h2, h3, h4, h5, h6, h7⟩ := own.is
          have parts := own.done
          rw [whole] at parts
          step r s1 e1 at e
          have few : (a.args ++ made'.toList).length < 2 ^ 64 := by rw [parts.1]; exact (typed _ _ h3).1
          obtain ⟨os, p1, p2⟩ := parts.split
          have refs := p2.all (P := fun x => x < (s.table 7).length) fun _ _ x => x.has
          obtain ⟨g1, k1⟩ := row_goes (t := 7) h (by decide) (fresh_row (t := 7) (x := .syn (.node a.info a.kind (a.args ++ made'.toList))) rfl ⟨own.small, few⟩ (by decide) (by
            simp only [RawRow.refers, Syn.refers, List.mem_append, List.mem_cons, List.mem_map]
            rintro q (hq | rfl | ⟨x, hx, rfl⟩)
            · exact h5.has q hq
            · exact h7.has
            · exact refs x (List.mem_append.mpr hx))) e1
          have is : SynOk g s1.reader K a.id r := by
            rw [h1]
            have p2 := p2.mono fun _ _ x => x.mono g1.reader
            exact ⟨_, .ctor (l := [o1, o2, .array os]) h2 rfl (Each.cons.mpr ⟨h4, Each.cons.mpr ⟨h6, Each.cons.mpr ⟨.array h3 p1.1 p1.2, .nil⟩⟩⟩).2, .node k1 (h5.mono g1.reader) (h7.mono g1.reader) p2.1 p2.2⟩
          step u s2 e2 at e
          have g2 : s1.Goes g s2 := by
            rw [h1] at e2 is
            dsimp only at e2
            split at e2
            · obtain ⟨-, rfl⟩ := W.pure_ok.mp e2; exact .refl g1.good
            · have := W.change_ok.mp e2
              subst this
              exact note_syntax g1.good is
          obtain ⟨g3, k3⟩ := ih g2.good (now := .up (some r)) (open_ := rest) ⟨a.id, is.mono g2.reader, st.mono (g1.trans g2).reader⟩ e
          exact ⟨(g1.trans g2).trans g3, k3⟩

/-- **`Walk::syntax`: the object of the row that it says is the one that was asked for.** -/
theorem syntax_goes (typed : g.Typed) {rounds : Nat} {s s' : Room K I} {c : Child I} {made : Option Nat} (h : s.Good g) (e : syntax_ g rounds c s = some (ok (made, s'))) : s.Goes g s' ∧ ∀ r, made = some r → SynOk g s'.reader K c r :=
  syntaxLoop_goes typed h (now := .look c) (open_ := []) rfl e

/-! ## Metadata -/

omit [DecidableEq I] in
theorem DataIs.has {s : Room K I} {x : Data} {o : Obj} (i : DataIs K s.reader x o) : ∀ q ∈ x.refers, q.2 < (s.table q.1).length := by
  have num : ∀ {v : NatOf} {n : Nat}, NatIs s.reader v n → ∀ q ∈ v.refers, q.2 < (s.table q.1).length := fun i => by
    cases i with
    | small => simp [NatOf.refers]
    | big row => simp only [NatOf.refers, List.mem_cons, List.not_mem_nil, or_false, forall_eq]; exact Room.has row
  cases i with
  | bool => simp [Data.refers]
  | nat its => exact num its
  | int its => exact num its
  | str text => simp only [Data.refers, List.mem_cons, List.not_mem_nil, or_false, forall_eq]; exact Room.has text
  | name n => simp only [Data.refers, List.mem_cons, List.not_mem_nil, or_false, forall_eq]; exact n.has
  | syn i => simp only [Data.refers, List.mem_cons, List.not_mem_nil, or_false, forall_eq]; exact i.has

/-- `Walk::data_value`. -/
theorem dataValue_goes (typed : g.Typed) {rounds : Nat} {s s' : Room K I} {c : Child I} {made : Option Data} (h : s.Good g) (e : dataValue g rounds c s = some (ok (made, s'))) :
    s.Goes g s' ∧ ∀ x, made = some x → (∃ o, Is g c o ∧ DataIs K s'.reader x o) ∧ x.Small := by
  have none_ : ∀ {t : Room K I}, s.Goes g t → (pure none : W K I (Option Data)) t = some (ok (made, s')) → s.Goes g s' ∧ ∀ x, made = some x → (∃ o, Is g c o ∧ DataIs K s'.reader x o) ∧ x.Small := fun {t} gt e => by
    obtain ⟨rfl, rfl⟩ := W.pure_ok.mp e; exact ⟨gt, nofun⟩
  unfold dataValue at e
  step x s1 e1 at e
  obtain ⟨k1, rfl⟩ := W.lift_ok.mp e1
  split at e
  · next fields scalars =>
    obtain ⟨rfl, rfl⟩ := W.pure_ok.mp e
    refine ⟨.refl h, fun x e => ?_⟩
    obtain ⟨b, hb, rfl⟩ := Option.map_eq_some_iff.mp e
    obtain ⟨i, rfl, node, len⟩ := ctor_is k1
    have := List.length_eq_zero_iff.mp len
    subst this
    have := of_ctor k1 (l := []) .nil
    rw [flag_is hb] at this
    exact ⟨⟨_, this, .bool⟩, trivial⟩
  · step y s2 e2 at e
    obtain ⟨k2, rfl⟩ := W.lift_ok.mp e2
    split at e
    · next tag v =>
      obtain ⟨i, rfl, node, -⟩ := ctor_is k2
      have tv := (typed _ _ node).2 v (by simp [Node.children])
      have is {o : Obj} (io : Is g v o) : Is g (.obj i) (.ctor tag [o] []) := of_ctor k2 (Each.cons.mpr ⟨io, .nil⟩)
      split at e
      · step r s3 e3 at e
        obtain ⟨rfl, rfl⟩ := W.pure_ok.mp e
        obtain ⟨g3, k3⟩ := rowOfText_goes h e3
        refine ⟨g3, fun x e => ?_⟩
        obtain ⟨r, rfl, rfl⟩ := Option.map_eq_some_iff.mp e
        obtain ⟨b, it, row⟩ := k3 _ rfl
        exact ⟨⟨_, is it, .str row⟩, trivial⟩
      · step r s3 e3 at e
        obtain ⟨rfl, rfl⟩ := W.pure_ok.mp e
        obtain ⟨g3, k3⟩ := name_goes typed h e3
        refine ⟨g3, fun x e => ?_⟩
        obtain ⟨r, rfl, rfl⟩ := Option.map_eq_some_iff.mp e
        obtain ⟨o, w, it, no_⟩ := k3 _ rfl
        exact ⟨⟨_, is it, .name no_⟩, trivial⟩
      · step n s3 e3 at e
        obtain ⟨k3, rfl⟩ := W.lift_ok.mp e3
        split at e
        · next n =>
          step r s4 e4 at e
          obtain ⟨rfl, rfl⟩ := W.pure_ok.mp e
          obtain ⟨g4, k4, small, -⟩ := natValue_goes h e4
          exact ⟨g4, fun x e => by cases e; exact ⟨⟨_, is (nat_is typed tv k3), .nat k4⟩, small⟩⟩
        · exact none_ (.refl h) e
      · step n s3 e3 at e
        obtain ⟨k3, rfl⟩ := W.lift_ok.mp e3
        split at e
        · next neg n =>
          step r s4 e4 at e
          obtain ⟨rfl, rfl⟩ := W.pure_ok.mp e
          obtain ⟨g4, k4, small, -⟩ := natValue_goes h e4
          exact ⟨g4, fun x e => by cases e; exact ⟨⟨_, is (int_is typed k3), .int k4⟩, small⟩⟩
        · exact none_ (.refl h) e
      · step r s3 e3 at e
        obtain ⟨rfl, rfl⟩ := W.pure_ok.mp e
        obtain ⟨g3, k3⟩ := syntax_goes typed h e3
        refine ⟨g3, fun x e => ?_⟩
        obtain ⟨r, rfl, rfl⟩ := Option.map_eq_some_iff.mp e
        obtain ⟨o, it, so⟩ := k3 _ rfl
        exact ⟨⟨_, is it, .syn so⟩, trivial⟩
      · exact none_ (.refl h) e
    · exact none_ (.refl h) e

/-- `Walk::entry`. -/
theorem entry_goes (typed : g.Typed) {rounds : Nat} {s s' : Room K I} {c : Child I} {made : Option (Nat × Data)} (h : s.Good g) (e : entry g rounds c s = some (ok (made, s'))) :
    s.Goes g s' ∧ ∀ x, made = some x → (∃ o, Is g c o ∧ EntryIs K s'.reader x o) ∧ x.2.Small := by
  unfold entry at e
  step x s1 e1 at e
  obtain ⟨k1, rfl⟩ := W.lift_ok.mp e1
  split at e
  · next k v =>
    step n s2 e2 at e
    obtain ⟨g2, k2⟩ := name_goes typed h e2
    cases n with
    | none => obtain ⟨rfl, rfl⟩ := W.pure_ok.mp e; exact ⟨g2, nofun⟩
    | some n =>
      dsimp only at e
      step d s3 e3 at e
      obtain ⟨rfl, rfl⟩ := W.pure_ok.mp e
      obtain ⟨g3, k3⟩ := dataValue_goes typed g2.good e3
      refine ⟨g2.trans g3, fun x e => ?_⟩
      obtain ⟨d, rfl, rfl⟩ := Option.map_eq_some_iff.mp e
      obtain ⟨o, w, io, no_⟩ := k2 _ rfl
      obtain ⟨⟨o', io', do_⟩, small⟩ := k3 _ rfl
      exact ⟨⟨_, of_ctor k1 (Each.cons.mpr ⟨io, Each.cons.mpr ⟨io', .nil⟩⟩), .mk (no_.mono g3.reader) do_⟩, small⟩
  · obtain ⟨rfl, rfl⟩ := W.pure_ok.mp e; exact ⟨.refl h, nofun⟩

/-- **`Walk::mdata`: the object of the row that it says is the one that was asked for.** -/
theorem mdata_goes (typed : g.Typed) {rounds : Nat} {s s' : Room K I} {c : Child I} {made : Option Nat} (h : s.Good g) (e : mdata g rounds c s = some (ok (made, s'))) : s.Goes g s' ∧ ∀ r, made = some r → MDataOk g s'.reader K c r := by
  refine noted_goes (R := fun p c r => MDataOk g p K c r) h (fun s h => h.mdatas) (fun s h i m is => note_mdata h is) (fun le _ i => i.mono le) (fun s' made e' => ?_) e
  clear e
  step l s1 e1 at e'
  cases l with
  | none => obtain ⟨rfl, rfl⟩ := W.pure_ok.mp e'; have := list_same e1; subst this; exact ⟨.refl h, nofun⟩
  | some its =>
    obtain ⟨rfl, few, more, hm, -, is⟩ := list_is e1
    rw [List.nil_append] at hm; subst hm
    dsimp only at e'
    step rs s2 e2 at e'
    obtain ⟨g1, k1⟩ := each_goes (R := fun p c x => (∃ o, Is g c o ∧ EntryIs K p x o) ∧ x.2.Small) (fun le _ _ ⟨⟨o, i, k⟩, sm⟩ => ⟨⟨o, i, k.mono le⟩, sm⟩) (fun a _ s s' b h e => entry_goes typed h e) h e2
    cases rs with
    | none => obtain ⟨rfl, rfl⟩ := W.pure_ok.mp e'; exact ⟨g1, nofun⟩
    | some entries =>
      dsimp only at e'
      obtain ⟨r, e3, rfl⟩ := W.map_ok.mp e'
      have k1 := k1 _ rfl
      obtain ⟨os, h1, h2⟩ := (k1.mono fun _ _ x => x.1).split
      have small : ∀ x ∈ entries, x.2.Small := fun x hx => by
        obtain ⟨j, hj⟩ := List.getElem?_of_mem hx
        have lt := (List.getElem?_eq_some_iff.mp hj).1
        rw [k1.1] at lt
        exact (k1.2 j _ _ (List.getElem?_eq_getElem lt) hj).2
      have refs := h2.all (P := fun x => x.1 < (s2.table 0).length ∧ ∀ q ∈ x.2.refers, q.2 < (s2.table q.1).length) fun _ _ i => by cases i with | mk key value => exact ⟨key.has, value.has⟩
      obtain ⟨g2, k2⟩ := row_goes (t := 6) g1.good (by decide) (fresh_row (t := 6) (x := .mdata entries) rfl ⟨small, by rw [k1.1]; exact few⟩ (by decide) (by
        simp only [RawRow.refers, List.mem_flatten, List.mem_map]
        rintro q ⟨_, ⟨x, hx, rfl⟩, hq⟩
        rcases List.mem_cons.mp hq with rfl | hq
        · exact (refs x hx).1
        · exact (refs x hx).2 q hq)) e3
      exact ⟨g1.trans g2, fun _ e => by cases e; exact ⟨_, is _ h1, .mk k2 (h2.mono fun _ _ x => x.mono g2.reader)⟩⟩

end

end RowsOfAFile

import RowsOfAFile.Simple

/-!
# Names and levels

What `Walk::name`, `Walk::level` and `Walk::levels` give is right: the object of the row that they say is the one that was asked for.
-/

namespace RowsOfAFile

open Out

theorem bytes_le {n : Nat} {b : Bytes} (h : b.length = n) : bytes n (le b) = b := by
  induction b generalizing n with
  | nil => subst h; rfl
  | cons x b ih =>
    subst h
    have := x.toNat_lt
    simp only [List.length_cons, bytes, le]
    rw [show (x.toNat + 256 * le b) / 256 = le b by omega, ih rfl]
    congr 1
    apply UInt8.toNat_inj.mp
    rw [ofNat_is]; omega

theorem dataOf_is {b : Bytes} {w : Nat} (h : b.length = 8) (e : dataOf b = some w) : bytes 8 w = b := by
  unfold dataOf at e
  rw [ite_eq_left (by omega)] at e
  cases e
  rw [List.take_of_length_le (by omega)]; exact bytes_le h

/-- What a step gave, and where it went on. -/
macro "step" x:ident s:ident h:ident "at" e:ident : tactic =>
  `(tactic| (refine Exists.elim (W.bind_ok.mp $e) ?_; clear $e; intro $x hh; refine Exists.elim hh ?_; clear hh; intro $s hh; refine And.elim ?_ hh; clear hh; intro $h $e))

section
variable {K : Beside} {I : Type}

theorem sound_text {b : Bytes} (h : K.isText b = true) : (RawRow.str b).Sound K := ⟨trivial, fun _ e => by cases e; exact h, nofun⟩
theorem fresh_text {s : Room K I} {b : Bytes} (h : K.isText b = true) : Fresh s 1 (.str b) := ⟨rfl, sound_text h, by simp [RawRow.refers]⟩

/-- A row of a table whose rows are no texts and no large numbers. -/
theorem fresh_row {s : Room K I} {t : Nat} {x : RawRow} (its : x.table = t) (typed : x.Typed) (not : t ≠ 1 ∧ t ≠ 5) (there : ∀ q ∈ x.refers, q.2 < (s.table q.1).length) : Fresh s t x :=
  ⟨its, ⟨typed, fun b e => by subst e; exact absurd its.symm not.1, fun b e => by subst e; exact absurd its.symm not.2⟩, there⟩
theorem NameIs.has {s : Room K I} {r h : Nat} {o : Obj} (i : NameIs K s.reader r o h) : r < (s.table 0).length := by cases i <;> exact Room.has (by assumption)
theorem LevelIs.has {s : Room K I} {r w : Nat} {o : Obj} (i : LevelIs K s.reader r o w) : r < (s.table 2).length := by cases i <;> exact Room.has (by assumption)
theorem ExprIs.has {s : Room K I} {r w : Nat} {o : Obj} (i : ExprIs K s.reader r o w) : r < (s.table 4).length := by cases i <;> exact Room.has (by assumption)

end

section
variable {K : Beside} {I : Type} [DecidableEq I] {g : Graph I}

omit [DecidableEq I] in
/-- A text's row. -/
theorem text_goes {s s' : Room K I} {r : Nat} {b : Bytes} (h : s.Good g) (t : K.isText b = true) (e : row 1 (.str b) s = some (ok (r, s'))) : s.Goes g s' ∧ s'.reader 1 r = some (.str b) :=
  row_goes h (by decide) (fresh_text t) e

omit [DecidableEq I] in
/-- What a part of a name makes of the prefix. -/
theorem nameOf_goes (typed : g.Typed) {s s' : Room K I} {i : I} {above last : Child I} {r tag : Nat} {hash : Bytes} {made : Option Nat} (h : s.Good g) (node : g.node i = ok (.ctor tag [above, last] hash)) (is : tag = 1 ∨ tag = 2) (len : hash.length = 8)
    (ok_ : NameOk g s.reader K above r) (e : nameOf_ g r tag last hash s = some (ok (made, s'))) : s.Goes g s' ∧ ∀ r', made = some r' → NameOk g s'.reader K (.obj i) r' := by
  obtain ⟨o, v, io, no_⟩ := ok_
  have whole : wholeWords hash = hash := wholeWords_of (by omega)
  have tl : last.Typed := (typed _ _ node).2 _ (by simp [Node.children])
  have the {tag' : Nat} (t : tag = tag') {x : Obj} (ix : Is g last x) : Is g (.obj i) (.ctor tag' [o, x] hash) := by
    subst t
    have := Is.ctor (l := [o, x]) node rfl (Each.cons.mpr ⟨io, Each.cons.mpr ⟨ix, .nil⟩⟩).2
    rwa [whole] at this
  unfold nameOf_ at e
  obtain ⟨w, s1, e1, e2⟩ := W.bind_ok.mp e
  obtain ⟨rfl, rfl⟩ := besides_name h e1 no_
  split at e2
  · next t =>
    obtain ⟨x, s2, e3, e4⟩ := W.bind_ok.mp e2
    obtain ⟨k3, rfl⟩ := W.lift_ok.mp e3
    cases k : x.filter fun b => decide (bytes 8 (K.mix w (K.text b)) = hash) with
    | none => simp only [k] at e4; obtain ⟨rfl, rfl⟩ := W.pure_ok.mp e4; exact ⟨.refl h, nofun⟩
    | some b =>
      simp only [k] at e4
      obtain ⟨rfl, k'⟩ := Option.filter_eq_some_iff.mp k
      clear k
      have k := of_decide_eq_true k'
      obtain ⟨ib, tb⟩ := text_is k3
      obtain ⟨n, s3, e5, e6⟩ := W.bind_ok.mp e4
      obtain ⟨g1, k5⟩ := text_goes h tb e5
      obtain ⟨r', e7, rfl⟩ := W.map_ok.mp e6
      have no1 := no_.mono g1.reader
      have of : ∀ (q : Reader) (r' : Nat), s3.reader.Le q → q 0 r' = some (.name (.str r n)) → NameIs K q r' (.ctor 1 [o, .str b] hash) (K.mix w (K.text b)) := fun q r' l row => by
        rw [← k]; exact .str row (no1.mono l) (l _ _ _ k5)
      obtain ⟨g2, k7⟩ := rowWith_goes g1.good (.inl rfl) (fresh_row (x := .name (.str r n)) rfl trivial (by decide) (by
        simp only [RawRow.refers, Name.refers, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
        exact ⟨no1.has, Room.has k5⟩)) (fun q r' l row => .name (of q r' l row)) e7
      exact ⟨g1.trans g2, fun _ e => by cases e; exact ⟨_, _, the t ib, of _ _ g2.reader k7⟩⟩
  · next t =>
    have t : tag = 2 := by omega
    obtain ⟨x, s2, e3, e4⟩ := W.bind_ok.mp e2
    obtain ⟨k3, rfl⟩ := W.lift_ok.mp e3
    cases k : x.filter fun n => decide (bytes 8 (K.mix w (if n < 2 ^ 64 then n else K.big)) = hash) with
    | none => simp only [k] at e4; obtain ⟨rfl, rfl⟩ := W.pure_ok.mp e4; exact ⟨.refl h, nofun⟩
    | some n =>
      simp only [k] at e4
      obtain ⟨rfl, k'⟩ := Option.filter_eq_some_iff.mp k
      clear k
      have k := of_decide_eq_true k'
      have ib := nat_is typed tl k3
      split at e4
      · next lt =>
        rw [ite_eq_left lt] at k
        obtain ⟨r', e7, rfl⟩ := W.map_ok.mp e4
        have of : ∀ (q : Reader) (r' : Nat), s2.reader.Le q → q 0 r' = some (.name (.num r n)) → NameIs K q r' (.ctor 2 [o, natObj n] hash) (K.mix w n) := fun q r' l row => by
          rw [← k]; exact .num row (no_.mono l)
        obtain ⟨g2, k7⟩ := rowWith_goes h (.inl rfl) (fresh_row (x := .name (.num r n)) rfl lt (by decide) (by
          simp only [RawRow.refers, Name.refers, List.mem_cons, List.not_mem_nil, or_false, forall_eq]
          exact no_.has)) (fun q r' l row => .name (of q r' l row)) e7
        exact ⟨g2, fun _ e => by cases e; exact ⟨_, _, the t ib, of _ _ g2.reader k7⟩⟩
      · next lt =>
        rw [ite_eq_right lt] at k
        obtain ⟨m, s3, e5, e6⟩ := W.bind_ok.mp e4
        obtain ⟨g1, k5⟩ := text_goes h (K.digits_text n) e5
        obtain ⟨r', e7, rfl⟩ := W.map_ok.mp e6
        have no1 := no_.mono g1.reader
        have of : ∀ (q : Reader) (r' : Nat), s3.reader.Le q → q 0 r' = some (.name (.bigNum r m)) → NameIs K q r' (.ctor 2 [o, natObj n] hash) (K.mix w K.big) := fun q r' l row => by
          rw [← k]; exact .big row (no1.mono l) (l _ _ _ k5) (by omega)
        obtain ⟨g2, k7⟩ := rowWith_goes g1.good (.inl rfl) (fresh_row (x := .name (.bigNum r m)) rfl trivial (by decide) (by
          simp only [RawRow.refers, Name.refers, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
          exact ⟨no1.has, Room.has k5⟩)) (fun q r' l row => .name (of q r' l row)) e7
        exact ⟨g1.trans g2, fun _ e => by cases e; exact ⟨_, _, the t ib, of _ _ g2.reader k7⟩⟩

/-- What's noted of a name is right, or that it's none. -/
theorem note_name {s : Room K I} {i : I} {made : Option Nat} (h : s.Good g) (is : ∀ r, made = some r → NameOk g s.reader K (.obj i) r) : s.Goes g { s with names := put s.names i (some made) } := by
  refine ⟨⟨h.store, h.sound, h.first, h.noted, h.data, fun j r e => ?_, h.levels, h.lists, h.mdatas, h.syntaxes, h.exprs, h.others⟩, .refl s⟩
  unfold put at e
  simp only at e
  split at e
  · next c => cases e; subst c; exact is r rfl
  · exact h.names j r e

/-- The parts of a name that are still to be made, the first one's prefix being `from_`, and the last one the object `to_`. -/
def Leads (g : Graph I) : Child I → List (Part_ I) → Child I → Prop
  | from_, [], to_ => from_ = to_
  | from_, (i, tag, last, hash) :: parts, to_ => g.node i = ok (.ctor tag [from_, last] hash) ∧ (tag = 1 ∨ tag = 2) ∧ hash.length = 8 ∧ Leads g (.obj i) parts to_

theorem nameUp_goes {rounds : Nat} {s s' : Room K I} {c top : Child I} {parts : List (Part_ I)} {its : Option Nat × List (Part_ I)} (h : s.Good g) (up : Leads g c parts top) (e : nameUp g rounds c parts s = some (ok (its, s'))) :
    s.Goes g s' ∧ ∃ from_, Leads g from_ its.2 top ∧ ∀ r, its.1 = some r → NameOk g s'.reader K from_ r := by
  induction rounds generalizing c parts s with
  | zero => exact absurd e W.stuck_ok
  | succ rounds ih =>
    unfold nameUp at e
    split at e
    · next n =>
      obtain ⟨rfl, rfl⟩ := W.pure_ok.mp e
      refine ⟨.refl h, _, up, fun r e => ?_⟩
      simp only at e
      split at e
      · next z => cases e; subst z; exact ⟨_, _, .scalar 0, .anonymous h.first.1⟩
      · cases e
    · next i =>
      obtain ⟨x, s1, e1, e'⟩ := W.bind_ok.mp e
      obtain ⟨rfl, rfl⟩ := W.get_ok.mp e1
      cases k : s1.names i with
      | some known => simp only [k] at e'; obtain ⟨rfl, rfl⟩ := W.pure_ok.mp e'; exact ⟨.refl h, _, up, fun r e => h.names _ _ (by rw [k]; exact congrArg some e)⟩
      | none =>
        simp only [k] at e'
        obtain ⟨y, s2, e2, e''⟩ := W.bind_ok.mp e'
        obtain ⟨k2, rfl⟩ := W.lift_ok.mp e2
        -- (it's no part of a name)
        have none_ : ∀ {t : Room K I}, (W.change (fun s => { s with names := put s.names i (some none) }) >>= fun _ => (pure (none, parts) : W K I (Option Nat × List (Part_ I)))) s2 = some (ok (its, t)) →
            s2.Goes g t ∧ ∃ from_, Leads g from_ its.2 top ∧ ∀ r, its.1 = some r → NameOk g t.reader K from_ r := fun {t} e => by
          obtain ⟨u, s3, e3, e4⟩ := W.bind_ok.mp e
          obtain ⟨rfl, rfl⟩ := W.pure_ok.mp e4
          have := W.change_ok.mp e3
          subst this
          have g1 := note_name (i := i) (made := none) h nofun
          exact ⟨g1, _, up, nofun⟩
        cases k : y.filter fun x => decide ((x.1 = 1 ∨ x.1 = 2) ∧ x.2.2.length = 8) with
        | none => simp only [k] at e''; exact none_ e''
        | some x =>
          obtain ⟨tag, fields, hash⟩ := x
          simp only [k] at e''
          obtain ⟨rfl, k'⟩ := Option.filter_eq_some_iff.mp k
          have k := of_decide_eq_true k'
          obtain ⟨j, hj, node, len⟩ := ctor_is k2
          cases hj
          match fields, len with
          | [above, last], _ => exact ih h (by unfold Leads; exact ⟨node, k.1, k.2, up⟩) e''

theorem nameDown_goes (typed : g.Typed) {s s' : Room K I} {from_ top : Child I} {parts : List (Part_ I)} {soFar made : Option Nat} (h : s.Good g) (up : Leads g from_ parts top) (is : ∀ r, soFar = some r → NameOk g s.reader K from_ r)
    (e : nameDown g parts soFar s = some (ok (made, s'))) : s.Goes g s' ∧ ∀ r, made = some r → NameOk g s'.reader K top r := by
  induction parts generalizing s from_ soFar with
  | nil => obtain ⟨rfl, rfl⟩ := W.pure_ok.mp e; cases up; exact ⟨.refl h, is⟩
  | cons x parts ih =>
    obtain ⟨i, tag, last, hash⟩ := x
    obtain ⟨node, t, len, up⟩ := up
    unfold nameDown at e
    obtain ⟨made', s1, e1, e'⟩ := W.bind_ok.mp e
    have k : s.Goes g s1 ∧ ∀ r, made' = some r → NameOk g s1.reader K (.obj i) r := by
      split at e1
      · obtain ⟨rfl, rfl⟩ := W.pure_ok.mp e1; exact ⟨.refl h, nofun⟩
      · next above => exact nameOf_goes typed h node t len (is above rfl) e1
    obtain ⟨u, s2, e2, e''⟩ := W.bind_ok.mp e'
    have := W.change_ok.mp e2
    subst this
    have g1 := note_name (i := i) k.1.good k.2
    obtain ⟨g2, k2⟩ := ih g1.good up (fun r hr => (k.2 r hr).mono g1.reader) e''
    exact ⟨k.1.trans (g1.trans g2), k2⟩

/-- **`Walk::name`: the object of the row that it says is the one that was asked for.** -/
theorem name_goes (typed : g.Typed) {rounds : Nat} {s s' : Room K I} {c : Child I} {made : Option Nat} (h : s.Good g) (e : name g rounds c s = some (ok (made, s'))) : s.Goes g s' ∧ ∀ r, made = some r → NameOk g s'.reader K c r := by
  unfold name at e
  obtain ⟨⟨soFar, parts⟩, s1, e1, e'⟩ := W.bind_ok.mp e
  obtain ⟨g1, from_, up, is⟩ := nameUp_goes h (top := c) (by unfold Leads; rfl) e1
  obtain ⟨g2, k⟩ := nameDown_goes typed g1.good up is e'
  exact ⟨g1.trans g2, k⟩

/-! ## Levels -/

omit [DecidableEq I] in
theorem two_of {α : Type} {l : List α} (h : l.length = 2) : ∃ a b, l = [a, b] := match l, h with
  | [a, b], _ => ⟨a, b, rfl⟩

/-- What's noted of a level is right, or that it's none. -/
theorem note_level {s : Room K I} {i : I} {made : Option Nat} (h : s.Good g) (is : ∀ r, made = some r → LevelOk g s.reader K (.obj i) r) : s.Goes g { s with levels := put s.levels i (some made) } := by
  refine ⟨⟨h.store, h.sound, h.first, h.noted, h.data, h.names, fun j r e => ?_, h.lists, h.mdatas, h.syntaxes, h.exprs, h.others⟩, .refl s⟩
  unfold put at e
  simp only at e
  split at e
  · next c => cases e; subst c; exact is r rfl
  · exact h.levels j r e

omit [DecidableEq I] in
theorem levelPart_is {s s' : Room K I} {c : Child I} {made : Option Nat} (h : s.Good g) (e : levelPart c s = some (ok (made, s'))) : s' = s ∧ ∀ r, made = some r → LevelOk g s.reader K c r := by
  unfold levelPart at e
  split at e
  · next n =>
    obtain ⟨rfl, rfl⟩ := W.pure_ok.mp e
    refine ⟨rfl, fun r e => ?_⟩
    split at e
    · next z => cases e; subst z; exact ⟨_, _, .scalar 0, .zero h.first.2.2.1⟩
    · cases e
  · next i =>
    step x s1 e1 at e
    obtain ⟨rfl, rfl⟩ := W.get_ok.mp e1
    obtain ⟨rfl, rfl⟩ := W.pure_ok.mp e
    refine ⟨rfl, fun r e => ?_⟩
    cases k : s'.levels i with
    | none => rw [k] at e; cases e
    | some m => rw [k] at e; exact h.levels i r (by rw [k]; exact congrArg some e)

omit [DecidableEq I] in
/-- The last lines of `Walk::level_of`: the row of a level whose parts are there. -/
theorem levelRow_goes {s s' : Room K I} {i : I} {tag : Nat} {fields : List (Child I)} {scalars : Bytes} {view : Level} {word made : Option Nat} {os : List Obj} (h : s.Good g) (node : g.node i = ok (.ctor tag fields scalars)) (len : scalars.length = 8) (each : Each (Is g) fields os)
    (there : ∀ q ∈ (RawRow.level view).refers, q.2 < (s.table q.1).length) (of : ∀ w, word = some w → ∀ (q : Reader) (r : Nat), s.reader.Le q → q 2 r = some (.level view) → LevelIs K q r (.ctor tag os (bytes 8 w)) w)
    (e : levelRow scalars view word s = some (ok (made, s'))) : s.Goes g s' ∧ ∀ r, made = some r → LevelOk g s'.reader K (.obj i) r := by
  unfold levelRow at e
  split at e
  · obtain ⟨rfl, rfl⟩ := W.pure_ok.mp e; exact ⟨.refl h, nofun⟩
  · next w =>
    split at e
    · next d =>
      obtain ⟨r', e7, rfl⟩ := W.map_ok.mp e
      obtain ⟨g2, k7⟩ := rowWith_goes h (.inr (.inl rfl)) (fresh_row (x := .level view) rfl trivial (by decide) there) (fun q r l row => .level (of w rfl q r l row)) e7
      have is := Is.ctor (l := os) node each.1 each.2
      rw [wholeWords_of (by omega), ← dataOf_is len d] at is
      exact ⟨g2, fun _ e => by cases e; exact ⟨_, _, is, of w rfl _ _ g2.reader k7⟩⟩
    · obtain ⟨rfl, rfl⟩ := W.pure_ok.mp e; exact ⟨.refl h, nofun⟩

/-- **`Walk::level_of`: a level's row, where its parts have theirs.** -/
theorem levelOf_goes (typed : g.Typed) {rounds : Nat} {s s' : Room K I} {i : I} {tag : Nat} {fields : List (Child I)} {scalars : Bytes} {made : Option Nat} (h : s.Good g) (node : g.node i = ok (.ctor tag fields scalars)) (len : scalars.length = 8) (count : levelFields tag = some fields.length)
    (e : levelOf_ g rounds (tag, fields, scalars) s = some (ok (made, s'))) : s.Goes g s' ∧ ∀ r, made = some r → LevelOk g s'.reader K (.obj i) r := by
  -- those with two levels in them
  have two : ∀ {a b : Child I} {t : Nat} {view : Nat → Nat → Level} {word : Nat → Nat → Option Nat}, g.node i = ok (.ctor t [a, b] scalars) → (∀ a b q, q ∈ (view a b).refers → q = (2, a) ∨ q = (2, b)) →
      (∀ {q : Reader} {r a b v v' w : Nat} {o o' : Obj}, q 2 r = some (.level (view a b)) → LevelIs K q a o v → LevelIs K q b o' v' → word v v' = some w → LevelIs K q r (.ctor t [o, o'] (bytes 8 w)) w) →
      (do match ← levelPart a, ← levelPart b with
        | some a, some b => do levelRow scalars (view a b) (word (← besides 2 a) (← besides 2 b))
        | _, _ => pure none : W K I (Option Nat)) s = some (ok (made, s')) → s.Goes g s' ∧ ∀ r, made = some r → LevelOk g s'.reader K (.obj i) r := by
    intro a b t view word node refs is e'
    step x s1 e1 at e'
    obtain ⟨rfl, k1⟩ := levelPart_is h e1
    step y s2 e2 at e'
    obtain ⟨rfl, k2⟩ := levelPart_is h e2
    split at e'
    · next a' b' =>
      obtain ⟨o, v, io, lo⟩ := k1 _ rfl
      obtain ⟨o', v', io', lo'⟩ := k2 _ rfl
      step w s3 e3 at e'
      obtain ⟨rfl, rfl⟩ := besides_level h e3 lo
      step w' s4 e4 at e'
      obtain ⟨rfl, rfl⟩ := besides_level h e4 lo'
      refine levelRow_goes h node len (Each.cons.mpr ⟨io, Each.cons.mpr ⟨io', .nil⟩⟩) (fun q hq => ?_) (fun w hw q r l row => is row (lo.mono l) (lo'.mono l) hw) e'
      rcases refs _ _ q hq with rfl | rfl
      · exact lo.has
      · exact lo'.has
    · obtain ⟨rfl, rfl⟩ := W.pure_ok.mp e'; exact ⟨.refl h, nofun⟩
  have one : ∀ {a : Child I} {t : Nat} {view : Nat → Level} {word : Nat → Option Nat}, g.node i = ok (.ctor t [a] scalars) → (∀ a, (view a).refers = [(0, a)]) → (∀ {q : Reader} {r n v w : Nat} {o : Obj}, q 2 r = some (.level (view n)) → NameIs K q n o v → word v = some w → LevelIs K q r (.ctor t [o] (bytes 8 w)) w) →
      (do match ← name g rounds a with
        | none => pure none
        | some n => do levelRow scalars (view n) (word (← besides 0 n)) : W K I (Option Nat)) s = some (ok (made, s')) → s.Goes g s' ∧ ∀ r, made = some r → LevelOk g s'.reader K (.obj i) r := by
    intro a t view word node refs is e'
    step x s1 e1 at e'
    obtain ⟨g1, k1⟩ := name_goes typed h e1
    split at e'
    · obtain ⟨rfl, rfl⟩ := W.pure_ok.mp e'; exact ⟨g1, nofun⟩
    · next n' =>
      obtain ⟨o, v, io, no_⟩ := k1 _ rfl
      step w s3 e3 at e'
      obtain ⟨rfl, rfl⟩ := besides_name g1.good e3 no_
      obtain ⟨g2, k⟩ := levelRow_goes g1.good node len (Each.cons.mpr ⟨io, .nil⟩) (fun q hq => by
        rw [show (RawRow.level (view n')).refers = [(0, n')] from refs n'] at hq
        rw [List.mem_singleton.mp hq]; exact no_.has) (fun w hw q r l row => is row (no_.mono l) hw) e'
      exact ⟨g1.trans g2, k⟩
  have tags : (tag = 1 ∧ fields.length = 1) ∨ (tag = 2 ∧ fields.length = 2) ∨ (tag = 3 ∧ fields.length = 2) ∨ (tag = 4 ∧ fields.length = 1) ∨ (tag = 5 ∧ fields.length = 1) := by
    unfold levelFields at count
    split at count <;> simp_all
  rcases tags with ⟨rfl, l⟩ | ⟨rfl, l⟩ | ⟨rfl, l⟩ | ⟨rfl, l⟩ | ⟨rfl, l⟩
  · obtain ⟨a, rfl⟩ := List.length_eq_one_iff.mp l
    simp only [levelOf_] at e
    step x s1 e1 at e
    obtain ⟨rfl, k1⟩ := levelPart_is h e1
    split at e
    · obtain ⟨rfl, rfl⟩ := W.pure_ok.mp e; exact ⟨.refl h, nofun⟩
    · next a' =>
      obtain ⟨o, v, io, lo⟩ := k1 _ rfl
      step w s3 e3 at e
      obtain ⟨rfl, rfl⟩ := besides_level h e3 lo
      exact levelRow_goes h node len (Each.cons.mpr ⟨io, .nil⟩) (by simp only [RawRow.refers, Level.refers, List.mem_cons, List.not_mem_nil, or_false, forall_eq]; exact lo.has) (fun w hw q r l row => .succ row (lo.mono l) hw) e
  · obtain ⟨a, b, rfl⟩ := two_of l
    exact two (view := .max) (word := K.max) node (by simp [Level.refers]) .max e
  · obtain ⟨a, b, rfl⟩ := two_of l
    exact two (view := .imax) (word := K.imax) node (by simp [Level.refers]) .imax e
  · obtain ⟨a, rfl⟩ := List.length_eq_one_iff.mp l
    exact one (view := .param) (word := fun h => some (K.param h)) node (fun _ => rfl) (fun row n hw => by cases hw; exact .param row n) e
  · obtain ⟨a, rfl⟩ := List.length_eq_one_iff.mp l
    exact one (view := .mvar) (word := fun h => some (K.levelMvar h)) node (fun _ => rfl) (fun row n hw => by cases hw; exact .mvar row n) e

/-- An open level: its object, with its fields and its scalars. -/
def OpenLevel (g : Graph I) (x : I × Fields I × Nat) : Prop := g.node x.1 = ok (.ctor x.2.1.1 x.2.1.2.1 x.2.1.2.2) ∧ x.2.1.2.2.length = 8 ∧ levelFields x.2.1.1 = some x.2.1.2.1.length

theorem levelLoop_goes (typed : g.Typed) {most rounds : Nat} {s s' : Room K I} {next : Option I} {open_ : List (I × Fields I × Nat)} {u : Unit} (h : s.Good g) (all : ∀ x ∈ open_, OpenLevel g x) (e : levelLoop g most rounds next open_ s = some (ok (u, s'))) : s.Goes g s' := by
  induction rounds generalizing s next open_ with
  | zero => exact absurd e W.stuck_ok
  | succ rounds ih =>
    unfold levelLoop at e
    dsimp only at e
    step now s1 e1 at e
    -- the one that's asked for is opened, or known, or none
    have k : s.Goes g s1 ∧ ∀ x ∈ now, OpenLevel g x := by
      have none_ : ∀ {i : I} {t t' : Room K I} {r : List (I × Fields I × Nat)}, t.Good g → (do W.change fun s => { s with levels := put s.levels i (some none) }; pure open_ : W K I (List (I × Fields I × Nat))) t = some (ok (r, t')) → t.Goes g t' ∧ ∀ x ∈ r, OpenLevel g x := by
        intro i t t' r ht e2
        step u s2 e3 at e2
        obtain ⟨rfl, rfl⟩ := W.pure_ok.mp e2
        have := W.change_ok.mp e3
        subst this
        exact ⟨note_level ht nofun, all⟩
      cases next with
      | none => obtain ⟨rfl, rfl⟩ := W.pure_ok.mp e1; exact ⟨.refl h, all⟩
      | some i =>
        dsimp only at e1
        step x s2 e2 at e1
        obtain ⟨rfl, rfl⟩ := W.get_ok.mp e2
        cases k : s2.levels i with
        | some _ => simp only [k] at e1; obtain ⟨rfl, rfl⟩ := W.pure_ok.mp e1; exact ⟨.refl h, all⟩
        | none =>
          simp only [k] at e1
          step n s3 e3 at e1
          obtain ⟨node, rfl⟩ := W.lift_ok.mp e3
          cases n with
          | ctor tag fields scalars =>
            dsimp only at e1
            split at e1
            · next c =>
              obtain ⟨rfl, rfl⟩ := W.pure_ok.mp e1
              refine ⟨.refl h, fun x hx => ?_⟩
              rcases List.mem_cons.mp hx with rfl | hx
              · exact ⟨node, c.1, c.2⟩
              · exact all x hx
            · exact none_ h e1
          | _ => exact none_ h e1
    obtain ⟨g1, all1⟩ := k
    cases now with
    | nil => obtain ⟨rfl, rfl⟩ := W.pure_ok.mp e; exact g1
    | cons x rest =>
      obtain ⟨i, its, done_⟩ := x
      dsimp only at e
      have own := all1 _ (List.mem_cons_self ..)
      have others : ∀ x ∈ rest, OpenLevel g x := fun x hx => all1 x (List.mem_cons_of_mem _ hx)
      split at e
      · exact g1.trans (ih g1.good (fun x hx => by
          rcases List.mem_cons.mp hx with rfl | hx
          · exact own
          · exact others x hx) e)
      · step made s2 e2 at e
        step u' s3 e3 at e
        have := W.change_ok.mp e3
        subst this
        obtain ⟨g2, k2⟩ := levelOf_goes typed g1.good own.1 own.2.1 own.2.2 e2
        have g3 := note_level (i := i) g2.good k2
        exact ((g1.trans g2).trans g3).trans (ih g3.good others e)

/-- **`Walk::level`: the object of the row that it says is the one that was asked for.** -/
theorem level_goes (typed : g.Typed) {rounds : Nat} {s s' : Room K I} {c : Child I} {made : Option Nat} (h : s.Good g) (e : level g rounds c s = some (ok (made, s'))) : s.Goes g s' ∧ ∀ r, made = some r → LevelOk g s'.reader K c r := by
  unfold level at e
  cases c with
  | scalar n =>
    obtain ⟨rfl, rfl⟩ := W.pure_ok.mp e
    refine ⟨.refl h, fun r e => ?_⟩
    split at e
    · next z => cases e; subst z; exact ⟨_, _, .scalar 0, .zero h.first.2.2.1⟩
    · cases e
  | obj i =>
    dsimp only at e
    step u s1 e1 at e
    have g1 := levelLoop_goes typed h (by simp) e1
    step x s2 e2 at e
    obtain ⟨rfl, rfl⟩ := W.get_ok.mp e2
    cases k : s2.levels i with
    | none => simp only [k] at e; cases (W.lift_ok.mp e).1
    | some m => simp only [k] at e; obtain ⟨rfl, rfl⟩ := W.pure_ok.mp e; exact ⟨g1, fun r e => g1.good.levels i r (by rw [k, e])⟩

end

end RowsOfAFile

import RowsOfAFile.Rows

/-!
# What always holds while the walk goes on

`Room.Good`: the tables are good ones (`Tables.Good`: each row there once, whatever it refers to there before it); what's noted of an object is right: the object of the row is that one. `Room.Goes`: the rows there were stay, and more come behind them.
-/

namespace RowsOfAFile

open Out

section
variable {K : Beside} {I : Type}

/-- The rows so far, for whoever asks. -/
def Room.reader (s : Room K I) : Reader := fun t r => (s.table t)[r]?

/-! ## An object, and its row -/

variable (g : Graph I) (p : Reader)

def NameOk (K : Beside) (c : Child I) (r : Nat) : Prop := ∃ o h, Is g c o ∧ NameIs K p r o h
def LevelOk (K : Beside) (c : Child I) (r : Nat) : Prop := ∃ o v, Is g c o ∧ LevelIs K p r o v
def LevelsOk (K : Beside) (c : Child I) (r : Nat × K.Levels) : Prop := ∃ o, Is g c o ∧ LevelsIs K p r.1 o r.2
def MDataOk (K : Beside) (c : Child I) (r : Nat) : Prop := ∃ o, Is g c o ∧ MDataIs K p r o
def SynOk (K : Beside) (c : Child I) (r : Nat) : Prop := ∃ o, Is g c o ∧ SynIs K p r o
def ExprOk (K : Beside) (c : Child I) (r : Nat) : Prop := ∃ o v, Is g c o ∧ ExprIs K p r o v
def RefOk (K : Beside) (c : Child I) (r : Ref) : Prop := ∃ o, Is g c o ∧ RefIs K p r o

variable {g p} {q : Reader}
theorem NameOk.mono (le : p.Le q) {c : Child I} {r : Nat} (h : NameOk g p K c r) : NameOk g q K c r := let ⟨o, v, a, b⟩ := h; ⟨o, v, a, b.mono le⟩
theorem LevelOk.mono (le : p.Le q) {c : Child I} {r : Nat} (h : LevelOk g p K c r) : LevelOk g q K c r := let ⟨o, v, a, b⟩ := h; ⟨o, v, a, b.mono le⟩
theorem LevelsOk.mono (le : p.Le q) {c : Child I} {r : Nat × K.Levels} (h : LevelsOk g p K c r) : LevelsOk g q K c r := let ⟨o, a, b⟩ := h; ⟨o, a, b.mono le⟩
theorem MDataOk.mono (le : p.Le q) {c : Child I} {r : Nat} (h : MDataOk g p K c r) : MDataOk g q K c r := let ⟨o, a, b⟩ := h; ⟨o, a, b.mono le⟩
theorem SynOk.mono (le : p.Le q) {c : Child I} {r : Nat} (h : SynOk g p K c r) : SynOk g q K c r := let ⟨o, a, b⟩ := h; ⟨o, a, b.mono le⟩
theorem ExprOk.mono (le : p.Le q) {c : Child I} {r : Nat} (h : ExprOk g p K c r) : ExprOk g q K c r := let ⟨o, v, a, b⟩ := h; ⟨o, v, a, b.mono le⟩
theorem RefOk.mono (le : p.Le q) {c : Child I} {r : Ref} (h : RefOk g p K c r) : RefOk g q K c r := let ⟨o, a, b⟩ := h; ⟨o, a, b.mono le⟩

/-! ## The invariant -/

/-- What's beside the row `r` of the table `t` belongs to it. -/
def Beside.Of (K : Beside) (p : Reader) (t r w : Nat) : Prop := (t = 0 → ∃ o, NameIs K p r o w) ∧ (t = 2 → ∃ o, LevelIs K p r o w) ∧ (t = 4 → ∃ o, ExprIs K p r o w)

theorem Beside.Of.mono (le : p.Le q) {t r w : Nat} (h : K.Of p t r w) : K.Of q t r w :=
  ⟨fun e => let ⟨o, i⟩ := h.1 e; ⟨o, i.mono le⟩, fun e => let ⟨o, i⟩ := h.2.1 e; ⟨o, i.mono le⟩, fun e => let ⟨o, i⟩ := h.2.2 e; ⟨o, i.mono le⟩⟩

/-- What's so of each row besides: its numbers are what Rust's types say; a text is one; and a number of the table of large ones is large, and written in the one way that there is. -/
def RawRow.Sound (K : Beside) (x : RawRow) : Prop := x.Typed ∧ (∀ b, x = .str b → K.isText b = true) ∧ ∀ b, x = .nat b → ∃ n, 2 ^ 64 ≤ n ∧ b = natBytes n

/-- A row that may come into the table `t` behind the others. -/
structure Fresh (s : Room K I) (t : Nat) (x : RawRow) : Prop where
  its : x.table = t
  sound : x.Sound K
  there : ∀ q ∈ x.refers, q.2 < (s.table q.1).length

/-- See above. -/
structure Room.Good (g : Graph I) (s : Room K I) : Prop where
  store : s.table.Good
  sound : ∀ (t r : Nat) (x : RawRow), (s.table t)[r]? = some x → x.Sound K
  /-- The first ones that a store has (`Store::new`): the anonymous name, the empty text, the level zero, the empty list of levels. -/
  first : s.reader 0 0 = some (.name .anonymous) ∧ s.reader 1 0 = some (.str []) ∧ s.reader 2 0 = some (.level .zero) ∧ s.reader 3 0 = some (.levels [])
  noted : ∀ t, t = 0 ∨ t = 2 ∨ t = 4 → (s.data t).length = (s.table t).length
  data : ∀ (t r w : Nat), t = 0 ∨ t = 2 ∨ t = 4 → (s.data t)[r]? = some w → K.Of s.reader t r w
  names : ∀ i r, s.names i = some (some r) → NameOk g s.reader K (.obj i) r
  levels : ∀ i r, s.levels i = some (some r) → LevelOk g s.reader K (.obj i) r
  lists : ∀ i r, s.lists i = some (some r) → LevelsOk g s.reader K (.obj i) r
  mdatas : ∀ i r, s.mdatas i = some (some r) → MDataOk g s.reader K (.obj i) r
  syntaxes : ∀ i r, s.syntaxes i = some r → SynOk g s.reader K (.obj i) r
  exprs : ∀ i r, s.exprs i = some r → ExprOk g s.reader K (.obj i) r
  others : ∀ i r, s.others i = some r → RefOk g s.reader K (.obj i) r

/-- The rows there were stay. -/
def Room.Le (s s' : Room K I) : Prop := s.table.Le s'.table
theorem Room.Le.refl (s : Room K I) : s.Le s := fun _ => List.prefix_rfl
theorem Room.Le.reader {s s' : Room K I} (h : s.Le s') : s.reader.Le s'.reader := fun t r x e => by
  obtain ⟨l, h⟩ := h t
  unfold Room.reader at *
  rw [← h, List.getElem?_append_left (List.getElem?_eq_some_iff.mp e).1]; exact e

/-- From `s` to `s'` all went right. -/
structure Room.Goes (g : Graph I) (s s' : Room K I) : Prop where
  good : s'.Good g
  le : s.Le s'

theorem Room.Goes.refl {s : Room K I} (h : s.Good g) : s.Goes g s := ⟨h, .refl s⟩
theorem Room.Goes.trans {a b c : Room K I} (h : a.Goes g b) (h' : b.Goes g c) : a.Goes g c := ⟨h'.good, fun t => (h.le t).trans (h'.le t)⟩
theorem Room.Goes.reader {a b : Room K I} (h : a.Goes g b) : a.reader.Le b.reader := h.le.reader

/-! ## One step after the other -/

theorem W.bind_ok {α β : Type} {x : W K I α} {f : α → W K I β} {s s' : Room K I} {b : β} : (x >>= f) s = some (ok (b, s')) ↔ ∃ a s1, x s = some (ok (a, s1)) ∧ f a s1 = some (ok (b, s')) := by
  show W.bind x f s = _ ↔ _
  unfold W.bind
  constructor
  · intro h
    split at h
    · cases h
    · next a s1 e => exact ⟨a, s1, e, h⟩
    · cases h
    · cases h
  · rintro ⟨a, s1, e, h⟩; rw [e]; exact h
theorem W.pure_ok {α : Type} {a b : α} {s s' : Room K I} : (pure a : W K I α) s = some (ok (b, s')) ↔ b = a ∧ s' = s := by
  show some (ok (a, s)) = _ ↔ _
  simp [eq_comm]
theorem W.lift_ok {α : Type} {x : Out α} {b : α} {s s' : Room K I} : (W.lift x : W K I α) s = some (ok (b, s')) ↔ x = ok b ∧ s' = s := by
  unfold W.lift
  cases x <;> simp [eq_comm]
theorem W.map_ok {α β : Type} {x : W K I α} {f : α → β} {s s' : Room K I} {b : β} : (f <$> x) s = some (ok (b, s')) ↔ ∃ a, x s = some (ok (a, s')) ∧ b = f a := by
  show (x >>= fun a => pure (f a)) s = _ ↔ _
  rw [W.bind_ok]
  constructor
  · rintro ⟨a, s1, h, h'⟩; obtain ⟨rfl, rfl⟩ := W.pure_ok.mp h'; exact ⟨a, h, rfl⟩
  · rintro ⟨a, h, rfl⟩; exact ⟨a, s', h, W.pure_ok.mpr ⟨rfl, rfl⟩⟩
theorem W.get_ok {s s' r : Room K I} : (W.get : W K I (Room K I)) s = some (ok (r, s')) ↔ r = s ∧ s' = s := by unfold W.get; simp [eq_comm]
theorem W.change_ok {f : Room K I → Room K I} {s s' : Room K I} {u : Unit} : (W.change f : W K I Unit) s = some (ok (u, s')) ↔ s' = f s := by unfold W.change; simp [eq_comm]
theorem W.stuck_ok {α : Type} {s s' : Room K I} {a : α} : ¬ (W.stuck : W K I α) s = some (ok (a, s')) := nofun

/-! ## A row more -/

/-- `s` with the row `x` behind the others of the table `t`, and `d` beside these. -/
def Room.more (s : Room K I) (t : Nat) (x : RawRow) (d : List Nat) : Room K I :=
  { s with table := fun q => if q = t then s.table t ++ [x] else s.table q, data := fun q => if q = t then s.data t ++ d else s.data q }

theorem Room.more_le (s : Room K I) (t : Nat) (x : RawRow) (d : List Nat) : s.Le (s.more t x d) := fun q => by
  unfold Room.more; simp only; split
  · next h => rw [h]; exact List.prefix_append ..
  · exact List.prefix_rfl
theorem Room.more_new (s : Room K I) (t : Nat) (x : RawRow) (d : List Nat) : (s.more t x d).reader t (s.table t).length = some x := by
  unfold Room.reader Room.more; simp
theorem Room.more_is {s : Room K I} {t t' r : Nat} {x y : RawRow} {d : List Nat} (e : ((s.more t x d).table t')[r]? = some y) : (s.table t')[r]? = some y ∨ (t' = t ∧ r = (s.table t).length ∧ y = x) := by
  unfold Room.more at e
  simp only at e
  split at e
  · next h =>
    subst h
    rcases Nat.lt_trichotomy r (s.table t').length with c | c | c
    · rw [List.getElem?_append_left c] at e; exact .inl e
    · rw [c, List.getElem?_concat_length] at e; cases e; exact .inr ⟨rfl, c, rfl⟩
    · rw [List.getElem?_eq_none (by simp; omega)] at e; cases e
  · exact .inl e
theorem Room.Le.length {s s' : Room K I} (h : s.Le s') (t : Nat) : (s.table t).length ≤ (s'.table t).length := (h t).length_le

/-- **With one more row all still holds,** if what it refers to is there, and what's beside it belongs to it. -/
theorem more_goes {s : Room K I} {t : Nat} {x : RawRow} {d : List Nat} (h : s.Good g) (store : (s.more t x d).table.Good) (new : Fresh s t x)
    (its : (t = 0 ∨ t = 2 ∨ t = 4) → ∃ w, d = [w] ∧ K.Of (s.more t x d).reader t (s.table t).length w) : s.Goes g (s.more t x d) := by
  have le := s.more_le t x d
  have r := le.reader
  refine ⟨⟨store, fun t' i y e => ?_, ⟨r _ _ _ h.first.1, r _ _ _ h.first.2.1, r _ _ _ h.first.2.2.1, r _ _ _ h.first.2.2.2⟩, fun t' ht => ?_, fun t' i w ht e => ?_, fun i n e => (h.names i n e).mono r, fun i n e => (h.levels i n e).mono r,
    fun i n e => (h.lists i n e).mono r, fun i n e => (h.mdatas i n e).mono r, fun i n e => (h.syntaxes i n e).mono r, fun i n e => (h.exprs i n e).mono r, fun i n e => (h.others i n e).mono r⟩, le⟩
  · rcases Room.more_is e with e | ⟨rfl, -, rfl⟩
    · exact h.sound _ _ _ e
    · exact new.sound
  · have old := h.noted t' ht
    unfold Room.more
    simp only
    split
    · next c =>
      subst c
      obtain ⟨w, rfl, -⟩ := its ht
      simp [old]
    · exact old
  · have old := h.noted t' ht
    by_cases c : t' = t
    · subst c
      obtain ⟨v, rfl, of⟩ := its ht
      have e' : (s.data t' ++ [v])[i]? = some w := by unfold Room.more at e; simpa using e
      rcases Nat.lt_trichotomy i (s.data t').length with c | c | c
      · rw [List.getElem?_append_left c] at e'; exact (h.data _ _ _ ht e').mono r
      · rw [c, List.getElem?_concat_length] at e'; cases e'
        rw [c, old]; exact of
      · rw [List.getElem?_eq_none (by simp; omega)] at e'; cases e'
    · have e' : (s.data t')[i]? = some w := by unfold Room.more at e; simpa [c] using e
      exact (h.data _ _ _ ht e').mono r

theorem row_is {s s' : Room K I} {t r : Nat} {x : RawRow} (e : row t x s = some (ok (r, s'))) : x.table = t ∧ intern K.full s.table x = ok (r, s'.table) ∧ ((s' = s ∧ (s.table t)[r]? = some x) ∨ (r = (s.table t).length ∧ s' = s.more t x [])) := by
  unfold row at e
  split at e
  · next its =>
    subst its
    have e := Option.some.inj e
    obtain ⟨⟨r', b⟩, e1, e2⟩ := then_ok.mp e
    simp only [Out.ok.injEq, Prod.mk.injEq] at e2
    obtain ⟨rfl, rfl⟩ := e2
    refine ⟨rfl, e1, ?_⟩
    unfold intern at e1
    split at e1
    · next r'' at_ =>
      simp only [Out.ok.injEq, Prod.mk.injEq] at e1
      obtain ⟨rfl, rfl⟩ := e1
      obtain ⟨lt, k, -⟩ := List.idxOf?_eq_some_iff.mp at_
      refine .inl ⟨rfl, ?_⟩
      rw [List.getElem?_eq_getElem lt, k]
    · split at e1
      · cases e1
      · simp only [Out.ok.injEq, Prod.mk.injEq] at e1
        obtain ⟨rfl, rfl⟩ := e1
        refine .inr ⟨rfl, ?_⟩
        unfold Room.more
        congr
        · funext q; split
          · next h => rw [h]
          · rfl
        · funext q; split
          · next h => rw [h, List.append_nil]
          · rfl
  · cases e

/-- **`intern`: the row says what was put in, whether it was there or is new.** -/
theorem row_goes {s s' : Room K I} {t r : Nat} {x : RawRow} (h : s.Good g) (not : ¬ (t = 0 ∨ t = 2 ∨ t = 4)) (new : Fresh s t x) (e : row t x s = some (ok (r, s'))) : s.Goes g s' ∧ s'.reader t r = some x := by
  obtain ⟨its, e1, e2⟩ := row_is e
  obtain ⟨store, -, -⟩ := intern_good h.store new.sound.1 new.there e1
  rcases e2 with ⟨rfl, k⟩ | ⟨rfl, rfl⟩
  · exact ⟨.refl h, k⟩
  · exact ⟨more_goes h store new fun c => absurd c not, s.more_new t x []⟩

/-- The same of a name, a level or an expression, with what Lean keeps beside it. -/
theorem rowWith_goes {s s' : Room K I} {t r w : Nat} {x : RawRow} (h : s.Good g) (is : t = 0 ∨ t = 2 ∨ t = 4) (new : Fresh s t x) (of : ∀ (q : Reader) (r : Nat), s.reader.Le q → q t r = some x → K.Of q t r w) (e : rowWith t x w s = some (ok (r, s'))) :
    s.Goes g s' ∧ s'.reader t r = some x := by
  unfold rowWith at e
  obtain ⟨r', s1, e1, e⟩ := W.bind_ok.mp e
  obtain ⟨u, s2, e2, e⟩ := W.bind_ok.mp e
  obtain ⟨rfl, rfl⟩ := W.pure_ok.mp e
  have e2 := W.change_ok.mp e2
  have len := h.noted t is
  obtain ⟨-, e3, e4⟩ := row_is e1
  obtain ⟨store, -, -⟩ := intern_good h.store new.sound.1 new.there e3
  rcases e4 with ⟨rfl, k⟩ | ⟨rfl, rfl⟩
  · have := (List.getElem?_eq_some_iff.mp k).1
    rw [ite_eq_right (by omega)] at e2
    subst e2
    exact ⟨.refl h, k⟩
  · have d : (s.more t x []).data t = s.data t := by unfold Room.more; simp
    rw [d, ite_eq_left len.symm] at e2
    have e5 : s' = s.more t x [w] := by
      rw [e2]; unfold Room.more
      congr
      funext q; by_cases c : q = t
      · subst c; simp
      · simp [c]
    subst e5
    have new_ := s.more_new t x [w]
    exact ⟨more_goes h store new fun _ => ⟨w, rfl, of _ _ (s.more_le t x [w]).reader new_⟩, new_⟩

theorem Beside.Of.name {p : Reader} {r w : Nat} {o : Obj} (h : NameIs K p r o w) : K.Of p 0 r w := ⟨fun _ => ⟨o, h⟩, by simp, by simp⟩
theorem Beside.Of.level {p : Reader} {r w : Nat} {o : Obj} (h : LevelIs K p r o w) : K.Of p 2 r w := ⟨by simp, fun _ => ⟨o, h⟩, by simp⟩
theorem Beside.Of.expr {p : Reader} {r w : Nat} {o : Obj} (h : ExprIs K p r o w) : K.Of p 4 r w := ⟨by simp, by simp, fun _ => ⟨o, h⟩⟩

/-- Whoever asks for what's beside a row gets that, and changes nothing. -/
theorem besides_is {s s' : Room K I} {t r w : Nat} (h : s.Good g) (is : t = 0 ∨ t = 2 ∨ t = 4) (e : besides t r s = some (ok (w, s'))) : s' = s ∧ K.Of s.reader t r w := by
  unfold besides at e
  obtain ⟨a, s1, e1, e'⟩ := W.bind_ok.mp e
  clear e
  obtain ⟨rfl, rfl⟩ := W.get_ok.mp e1
  cases k : (s1.data t)[r]? with
  | some x => simp only [k] at e'; obtain ⟨rfl, rfl⟩ := W.pure_ok.mp e'; exact ⟨rfl, h.data _ _ _ is k⟩
  | none => simp only [k] at e'; have := (W.lift_ok.mp e').1; cases this
theorem besides_name {s s' : Room K I} {r w h' : Nat} {o : Obj} (h : s.Good g) (e : besides 0 r s = some (ok (w, s'))) (n : NameIs K s.reader r o h') : s' = s ∧ w = h' := by
  obtain ⟨rfl, k⟩ := besides_is h (by simp) e
  obtain ⟨o', k⟩ := k.1 rfl
  exact ⟨rfl, (k.one n).2⟩
theorem besides_level {s s' : Room K I} {r w h' : Nat} {o : Obj} (h : s.Good g) (e : besides 2 r s = some (ok (w, s'))) (n : LevelIs K s.reader r o h') : s' = s ∧ w = h' := by
  obtain ⟨rfl, k⟩ := besides_is h (by simp) e
  obtain ⟨o', k⟩ := k.2.1 rfl
  exact ⟨rfl, (k.one n).2⟩

/-- What's there of the row that a reader has. -/
theorem Room.has {s : Room K I} {t r : Nat} {x : RawRow} (h : s.reader t r = some x) : r < (s.table t).length := (List.getElem?_eq_some_iff.mp h).1

end

end RowsOfAFile

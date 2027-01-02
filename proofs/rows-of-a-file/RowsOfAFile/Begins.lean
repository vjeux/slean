import RowsOfAFile.Found

/-!
# Where a row begins among all rows of its table

`begins`, `text_begins`, `level_list_begins`, `listed_level`, `value_begins` and `value_at` of `read.rs`: of the strings how many bytes, of the lists of levels how many levels, and of the values how many words of 8 bytes the objects of the rows before one have. Where an object lies that's made later goes by these (`proofs/PagesMadeWhenRead.lean`).
-/

namespace RowsOfAFile

open Out

/-- `texts::begins`, `lists::begins` or `Values::begins`, of the row `place` of a piece, once that's worked out. -/
def Opened.within (f : Opened) (j : Junk) (t : Nat) (a : At) : Out Nat := do
  let b ← f.bytes a.piece
  if t = 3 then do
    let w ← listWork b a.rows (← f.its t a.ordinal) (j.words (listSize b a.rows))
    listBegins w a.place
  else if t = 8 then do
    let w ← valueWork b a.rows f.shapes (← of (← f.its t a.ordinal)) (j.words (← valueSize b a.rows))
    valueBegins b f.shapes w a.place
  else do
    let w ← textWork b a.rows (← f.its t a.ordinal) (j.words (a.rows + 2))
    textBegins w a.place

/-- `Form::begins`, of the strings (1), the lists of levels (3) or the values (8). -/
def Opened.beginsAt (f : Opened) (j : Junk) (t id : Nat) : Out Nat :=
  if id = (f.tables t).n then ok ((f.begins t).getLast?.getD 0) else
  if id ≥ (f.tables t).n then no else do
  let a ← rowAt (f.tables t) id
  let before ← idx (f.begins t) a.ordinal
  if a.place = 0 then ok before else do
  let more ← f.within j t a
  ok (before + more)

/-- `Form::listed_level`. -/
def Opened.listedLevel (f : Opened) (j : Junk) (k : Nat) : Out Nat := do
  let p ← partition (fun i => do ok (decide ((← idx (f.begins 3) i) ≤ k))) 0 (f.begins 3).length
  if p = 0 then no else do
  let a ← firstOf (f.tables 3) (p - 1)
  let b ← f.bytes a.piece
  let w ← listWork b a.rows (← f.its 3 a.ordinal) (j.words (listSize b a.rows))
  let all ← listNumbers w a.rows 0 a.rows
  let before ← idx (f.begins 3) (p - 1)
  let i ← sub k before
  of all[i]?

/-- The loop in `Values::holding`, over `n` rows from the `k`-th on, whose shapes' bytes begin at `p`. -/
def holdingLoop (b : Bytes) (shapes : List Shape) (word : Nat) : (n k p : Nat) → Counted → Out (Option (Nat × Nat))
  | 0, _, _, _ => ok none
  | n + 1, k, p, a => do
    let (_, _, _, next) ← a.read b shapes (← byteAt b p)
    if next.objects > word then ok (some (k, a.objects)) else holdingLoop b shapes word n (k + 1) (p + 1) next

/-- `Values::holding`: which of the piece's `rows` rows has the object with the word `word` of them all, and how many words those before it have. -/
def valueHolding (b : Bytes) (shapes : List Shape) (w : Words) (rows word : Nat) : Out (Option (Nat × Nat)) := do
  let n ← partition (fun k => do ok (decide ((← w.get (PARTS + COUNTED * k + 4)) ≤ word))) 0 ((rows + 7) / EVERY)
  let from_ ← sub n 1
  let all ← valuesBefore b shapes w (from_ * EVERY)
  let itsShapes ← w.get 0
  holdingLoop b shapes word (min rows ((from_ + 1) * EVERY) - from_ * EVERY) (from_ * EVERY) (itsShapes + from_ * EVERY) all

/-- `Form::value_at`: which value's object has the word `word` of all values' objects, and how many words those before it have. -/
def Opened.valueAt (f : Opened) (j : Junk) (word : Nat) : Out (Option (Nat × Nat)) :=
  if (f.tables 8).pieces = 0 then ok none else do
  let all ← idx (f.begins 8) (f.tables 8).pieces
  if word ≥ all then ok none else do
  let n ← partition (fun i => do ok (decide ((← idx (f.begins 8) i) ≤ word))) 0 (f.tables 8).pieces
  if n = 0 then no else do
  let a ← firstOf (f.tables 8) (n - 1)
  let b ← f.bytes a.piece
  let w ← valueWork b a.rows f.shapes (← of (← f.its 8 a.ordinal)) (j.words (← valueSize b a.rows))
  let from_ ← idx (f.begins 8) (n - 1)
  let (k, its) ← of (← valueHolding b f.shapes w a.rows (← sub word from_))
  ok (some (a.first + k, from_ + its))

/-- How much a row has. -/
def Row.long : Row → Nat
  | .text b => b.length
  | .list l => l.length
  | .value kind _ scalars refs => objectWords kind refs.length scalars.length
  | _ => 0

/-! ## Places -/

/-- The place of a row is one. -/
theorem AtRight.one {pieces : Nat} {sizes : List Nat} {t : Rows} (h : RowsRight pieces sizes t) {x : Nat} {a b : At} {i k j m : Nat} {r s r' s' : Run} (ha : AtRight t.runs x a i k r s) (hb : AtRight t.runs x b j m r' s') : a = b := by
  have hin := ha.inside
  have hin' := hb.inside
  have ij : i = j := Has.only (row := x) h.right ⟨_, _, ha.run, ha.next, by have := ha.first; omega, by have := ha.rows; omega⟩ ⟨_, _, hb.run, hb.next, by have := hb.first; omega, by have := hb.rows; omega⟩
  subst ij
  have e1 := ha.run; rw [hb.run] at e1; cases e1
  have e2 := ha.next; rw [hb.next] at e2; cases e2
  have f1 := ha.first; have f2 := hb.first; have r1 := ha.rows; have r2 := hb.rows
  have km : k = m := by
    rcases Nat.lt_trichotomy k m with c | c | c
    · have := Nat.mul_le_mul_right (2 ^ r.shift) c
      rw [Nat.succ_eq_add_one, Nat.add_mul, Nat.one_mul] at this; omega
    · exact c
    · have := Nat.mul_le_mul_right (2 ^ r.shift) c
      rw [Nat.succ_eq_add_one, Nat.add_mul, Nat.one_mul] at this; omega
  subst km
  have p1 := ha.piece; have p2 := hb.piece; have o1 := ha.ordinal; have o2 := hb.ordinal; have l1 := ha.place; have l2 := hb.place
  cases a; cases b
  simp only at *
  simp only [At.mk.injEq]
  omega

/-- **What's behind a row:** the next one of its piece, or the first one of the table's next piece, or none. -/
theorem rowAt_next {pieces : Nat} {sizes : List Nat} {t : Rows} (h : RowsRight pieces sizes t) {x : Nat} {a : At} (hx : x < t.n) (ha : rowAt t x = ok a) :
    a.first + a.place = x ∧ a.place < a.rows ∧ a.ordinal < t.pieces ∧ (∀ y, a.first ≤ y → y < a.first + a.rows → rowAt t y = ok { a with place := y - a.first }) ∧
      ((a.first + a.rows = t.n ∧ a.ordinal + 1 = t.pieces) ∨ (a.first + a.rows < t.n ∧ ∃ b, rowAt t (a.first + a.rows) = ok b ∧ b.ordinal = a.ordinal + 1 ∧ b.place = 0 ∧ b.first = a.first + a.rows)) := by
  obtain ⟨a', i, k, r, s, e, ar⟩ := rowAt_is h hx
  rw [ha] at e; cases e
  obtain ⟨c1, c2, c3, c4, c5, c6, -⟩ := ar.fits h
  obtain ⟨b1, b2, b3, b4, b5⟩ := h.right.step i r s ar.run ar.next
  have p := Nat.two_pow_pos r.shift
  have hf := ar.first
  have hr := ar.rows
  have ho := ar.ordinal
  have hin := ar.inside
  have hk := (ceilDiv_lt p).mpr (show k * 2 ^ r.shift < s.row - r.row by omega)
  have il := (List.getElem?_eq_some_iff.mp ar.next).1
  have hl : t.runs[t.runs.length - 1]? = some t.runs[t.runs.length - 1] := List.getElem?_eq_getElem (by omega)
  have up := h.right.up (i := i + 1) (j := t.runs.length - 1) (by omega) ar.next hl
  have hp : t.pieces = t.runs[t.runs.length - 1].before := by unfold Rows.pieces; rw [List.getLast?_eq_getElem?, hl]
  have hn : t.n = t.runs[t.runs.length - 1].row := by
    have := h.n
    rw [ite_eq_right (by omega)] at this
    rw [this]; unfold lastRow
    rw [List.getLast?_eq_getElem?, hl]
  refine ⟨c6, c3, by rw [hp]; omega, fun y y1 y2 => ?_, ?_⟩
  · obtain ⟨b, j, m, r', s', e, br⟩ := rowAt_is h (row := y) (by omega)
    rw [e]
    congr 1
    exact br.one h ⟨ar.run, ar.next, ar.piece, ar.ordinal, ar.first, ar.rows, rfl, y1, y2, hin.2.2⟩
  · by_cases z : a.first + 2 ^ r.shift < s.row
    · -- the run has another piece
      have full : a.rows = 2 ^ r.shift := by omega
      obtain ⟨b, j, m, r', s', e, br⟩ := rowAt_is h (row := a.first + a.rows) (by omega)
      have next : AtRight t.runs (a.first + a.rows) ⟨r.piece + (k + 1), r.before + (k + 1), a.first + a.rows, min (s.row - (a.first + a.rows)) (2 ^ r.shift), 0⟩ i (k + 1) r s :=
        ⟨ar.run, ar.next, rfl, rfl, by simp only [Nat.add_mul, Nat.one_mul]; omega, rfl, by simp, by simp only; omega, by simp only; omega, by simp only; omega⟩
      have := br.one h next
      subst this
      exact .inr ⟨by omega, _, e, by simp only; omega, rfl, rfl⟩
    · have ends : a.first + a.rows = s.row := by omega
      -- it's the run's last one
      have last : ceilDiv (s.row - r.row) (2 ^ r.shift) = k + 1 := by
        have : ¬(k + 1 < ceilDiv (s.row - r.row) (2 ^ r.shift)) := fun c => by
          have := (ceilDiv_lt p).mp c
          rw [Nat.add_mul, Nat.one_mul] at this; omega
        omega
      by_cases w : i + 2 < t.runs.length
      · have hs' : t.runs[i + 1 + 1]? = some t.runs[i + 2] := List.getElem?_eq_getElem w
        obtain ⟨d1, d2, d3, -, -⟩ := h.right.step (i + 1) s _ ar.next hs'
        have up' := (h.right.up (i := i + 2) (j := t.runs.length - 1) (by omega) hs' hl).1
        obtain ⟨b, j, m, r', s', e, br⟩ := rowAt_is h (row := a.first + a.rows) (by omega)
        have next : AtRight t.runs (a.first + a.rows) ⟨s.piece + 0, s.before + 0, a.first + a.rows, min (t.runs[i + 2].row - (a.first + a.rows)) (2 ^ s.shift), 0⟩ (i + 1) 0 s t.runs[i + 2] :=
          ⟨ar.next, hs', rfl, rfl, by simp only [Nat.zero_mul]; omega, rfl, by simp, by simp only; omega, by simp only; have := Nat.two_pow_pos s.shift; omega, by simp only; omega⟩
        have := br.one h next
        subst this
        exact .inr ⟨by omega, _, e, by simp only; omega, rfl, rfl⟩
      · have e : i + 1 = t.runs.length - 1 := by omega
        have : some s = some t.runs[t.runs.length - 1] := by rw [← ar.next, e, hl]
        have := Option.some.inj this
        rw [← this] at hn hp
        exact .inl ⟨by omega, by omega⟩

/-- The pieces of a table lie in the order of its rows. -/
theorem ordinal_up {pieces : Nat} {sizes : List Nat} {t : Rows} (h : RowsRight pieces sizes t) {x y : Nat} {a b : At} (hxy : x ≤ y) (hy : y < t.n) (ha : rowAt t x = ok a) (hb : rowAt t y = ok b) : a.ordinal ≤ b.ordinal ∧ (a.ordinal = b.ordinal → a.first = b.first) := by
  obtain ⟨a', i, k, r, s, e, ar⟩ := rowAt_is h (row := x) (by omega)
  rw [ha] at e; cases e
  obtain ⟨b', j, m, r', s', e, br⟩ := rowAt_is h hy
  rw [hb] at e; cases e
  have hin := ar.inside; have hin' := br.inside
  have f1 := ar.first; have f2 := br.first; have o1 := ar.ordinal; have o2 := br.ordinal; have r1 := ar.rows; have r2 := br.rows
  obtain ⟨b1, b2, b3, b4, b5⟩ := h.right.step i r s ar.run ar.next
  have hk := (ceilDiv_lt (Nat.two_pow_pos r.shift)).mpr (show k * 2 ^ r.shift < s.row - r.row by omega)
  rcases Nat.lt_trichotomy i j with c | c | c
  · have := (h.right.up (i := i + 1) (j := j) (by omega) ar.next br.run).2.2.1
    omega
  · subst c
    have e1 := ar.run; rw [br.run] at e1; cases e1
    have km : k ≤ m := by
      rcases Nat.lt_or_ge m k with c | c
      · have := Nat.mul_le_mul_right (2 ^ r.shift) c
        rw [Nat.succ_eq_add_one, Nat.add_mul, Nat.one_mul] at this; omega
      · exact c
    exact ⟨by omega, fun e => by have : k = m := by omega
                                 subst this; omega⟩
  · have := (h.right.up (i := j + 1) (j := i) (by omega) br.next ar.run).1
    omega

/-! ## Whatever the file is -/

theorem sum_take_next {l : List Nat} {i v : Nat} (h : l[i]? = some v) : (l.take (i + 1)).sum = (l.take i).sum + v := by rw [List.take_add_one, h]; simp

/-- Whoever gets a value's references gets as many as its row says. -/
theorem refsAll_length {b : Bytes} {w : Words} {f : Found} {id : Nat} {l m : List Ref} (h : refsAll b w f id = ok l) (g : earlierAll id l = ok m) : m.length = f.n := by
  have same : m.length = l.length := by
    clear h
    induction l generalizing m with
    | nil => cases g; rfl
    | cons r l ih =>
      rw [earlierAll] at g
      obtain ⟨r', -, g⟩ := then_ok.mp g
      obtain ⟨l', g2, g⟩ := then_ok.mp g
      cases g
      simp [ih g2]
  unfold refsAll at h
  obtain ⟨controls, -, h⟩ := then_ok.mp h
  obtain ⟨width, -, h⟩ := then_ok.mp h
  obtain ⟨cs, h1, h⟩ := then_ok.mp h
  rw [same, refsFrom_length h, (cut_ok h1).2.2]

/-- How many words the objects of a piece's values have, row by row: `S` says it of all before each one. -/
def wordsOfEach (S : Nat → Counted) (rows : Nat) : List Nat := (List.range rows).map fun i => (S (i + 1)).objects - (S i).objects

theorem wordsOfEach_is {S : Nat → Counted} {rows : Nat} (h0 : (S 0).objects = 0) (up : ∀ i, i < rows → (S i).objects ≤ (S (i + 1)).objects) {k : Nat} (hk : k ≤ rows) : ((wordsOfEach S rows).take k).sum = (S k).objects := by
  induction k with
  | zero => simp [h0]
  | succ k ih =>
    have := up k (by omega)
    have hq : (wordsOfEach S rows)[k]? = some ((S (k + 1)).objects - (S k).objects) := by unfold wordsOfEach; rw [List.getElem?_map, List.getElem?_range (by omega)]; rfl
    rw [sum_take_next hq, ih (by omega)]; omega

/-- What comes of a piece of values: an error, or what `Values::work` makes of it. -/
theorem values_worked {f : Opened} {sizes : List Nat} (h : f.Checked sizes) (j : Junk) {x : Nat} {a : At} (hx : x < (f.tables 8).n) (ha : rowAt (f.tables 8) x = ok a) (n : Nat) :
    f.bytes a.piece = no ∨ ∃ b, f.bytes a.piece = ok b ∧ b.length < 2 ^ 32 + 16 ∧ (valueSize b a.rows = no ∨ ∃ size, valueSize b a.rows = ok size ∧ (valueWork b a.rows f.shapes n (j.words size) = no ∨
      ∃ w fars S says cs q controls end_ width, valueWork b a.rows f.shapes n (j.words size) = ok w ∧ (S a.rows).objects = n ∧ ValueWorked b w a.rows f.shapes fars S says cs q controls end_ width)) := by
  obtain ⟨a', i, k, r, s, e, ar⟩ := rowAt_is (h.tables 8 (by decide)).1 hx
  rw [ha] at e; cases e
  obtain ⟨-, -, -, -, -, -, size, a7, -, -⟩ := ar.fits (h.tables 8 (by decide)).1
  obtain ⟨cb, kb⟩ := h.bytes a.piece size a7
  cases hb : f.bytes a.piece with
  | panics => exact absurd hb cb
  | no => exact .inl rfl
  | ok b =>
    have lb := kb b hb
    have sm := h.small size (List.mem_of_getElem? a7)
    refine .inr ⟨b, rfl, by omega, ?_⟩
    have calm : Calm (valueFar b a.rows) := calm_then (farCounts_calm b 8 0) fun _ _ => by simp only; split; exact calm_ok _; exact calm_no
    cases hf : valueFar b a.rows with
    | panics => exact absurd hf calm
    | no => exact .inl (by unfold valueSize; rw [hf]; rfl)
    | ok far =>
      obtain ⟨n', end_, p⟩ := far
      refine .inr ⟨end_ + (b.length + 15) / REFS, by unfold valueSize; rw [hf]; rfl, ?_⟩
      rcases valueWork_is (shapes := f.shapes) (objects := n) (to := j.words (end_ + (b.length + 15) / REFS)) hf rfl (by omega) with ⟨no_, -⟩ | ⟨w, fars, S, says, cs, q, controls, yes, eo, -, worked⟩
      · exact .inl no_
      · exact .inr ⟨w, fars, S, says, cs, q, controls, _, _, yes, eo, worked⟩

/-- What's worked out of a piece of values says how many words each one's object has, `l`: together as many as the front says that the piece has. -/
theorem values_within {f : Opened} {sizes : List Nat} (h : f.Checked sizes) (j : Junk) {x : Nat} {a : At} (hx : x < (f.tables 8).n) (ha : rowAt (f.tables 8) x = ok a) {B C : Nat} (le : B ≤ C) (small : C < 2 ^ 32) (its : f.its 8 a.ordinal = ok (some (C - B))) :
    (∀ y, a.first ≤ y → y < a.first + a.rows → f.within j 8 { a with place := y - a.first } = no ∧ ∀ c, f.ask j c 8 y = no) ∨
      ∃ l : List Nat, l.length = a.rows ∧ B + l.sum = C ∧ ∀ y, a.first ≤ y → y < a.first + a.rows → f.within j 8 { a with place := y - a.first } = ok (l.take (y - a.first)).sum ∧ ∀ c row, f.ask j c 8 y = ok row → l[y - a.first]? = some row.long := by
  obtain ⟨right, top⟩ := h.tables 8 (by decide)
  obtain ⟨c6, c3, ord, same, next⟩ := rowAt_next right hx ha
  have topy : a.first + a.rows ≤ (f.tables 8).n := by rcases next with g | g <;> omega
  have asks : ∀ c y, a.first ≤ y → y < a.first + a.rows → f.ask j c 8 y = (do
      let b ← f.bytes a.piece
      let size ← valueSize b a.rows
      let w ← valueWork b a.rows f.shapes (C - B) (j.words size)
      let r ← valueRow b f.shapes w (y - a.first)
      ok (.value r.shape.kind r.shape.tag r.scalars (← earlierAll y (← refsAll b w r y)))) := fun c y y1 y2 => by
    unfold Opened.ask
    rw [ite_eq_right (by omega), same y y1 y2]
    simp only [ok_then, kindOf, its, of_some]
  have within : ∀ y, f.within j 8 { a with place := y - a.first } = (do
      let b ← f.bytes a.piece
      let size ← valueSize b a.rows
      let w ← valueWork b a.rows f.shapes (C - B) (j.words size)
      valueBegins b f.shapes w (y - a.first)) := fun y => by
    unfold Opened.within
    simp only [Nat.reduceEqDiff, ↓reduceIte, its, ok_then, of_some]
  rcases values_worked h j hx ha (C - B) with hb | ⟨b, hb, b16, hs | ⟨size, hs, no_ | ⟨w, fars, S, says, cs, q, controls, end_, width, yes, eo, worked⟩⟩⟩
  · exact .inl fun y y1 y2 => ⟨by rw [within, hb]; rfl, fun c => by rw [asks c y y1 y2, hb]; rfl⟩
  · exact .inl fun y y1 y2 => ⟨by rw [within, hb]; simp only [ok_then, hs]; rfl, fun c => by rw [asks c y y1 y2, hb]; simp only [ok_then, hs]; rfl⟩
  · exact .inl fun y y1 y2 => ⟨by rw [within, hb]; simp only [ok_then, hs, no_]; rfl, fun c => by rw [asks c y y1 y2, hb]; simp only [ok_then, hs, no_]; rfl⟩
  · have top' : (S a.rows).objects < 2 ^ 32 := by omega
    have s0 : (S 0).objects = 0 := by rw [worked.start]
    have up : ∀ i, i < a.rows → (S i).objects ≤ (S (i + 1)).objects := fun i hi => (worked.runs.up worked.none_yet (Nat.le_succ i) (by rw [worked.count]; omega)).2.2.2.2
    have sums := fun (k : Nat) (hk : k ≤ a.rows) => wordsOfEach_is s0 up hk
    have len : (wordsOfEach S a.rows).length = a.rows := by simp [wordsOfEach]
    refine .inr ⟨wordsOfEach S a.rows, len, ?_, fun y y1 y2 => ⟨?_, fun c row hr => ?_⟩⟩
    · have := sums a.rows (Nat.le_refl _)
      rw [List.take_of_length_le (by omega)] at this
      omega
    · rw [within, hb]
      simp only [ok_then, hs, yes]
      unfold valueBegins
      rw [valuesBefore_is worked b16 top' (by omega)]
      simp only [ok_then]
      rw [sums _ (by omega)]
    · obtain ⟨c', sh, r, sc, h1, h2, h3, h4, -, -, h7, -, -⟩ := worked.row_is (i := y - a.first) (by omega)
      have words := ((Counted.read_ok _ _ _ _).2 _ _ _ _ h2).2.2.2.2
      have ends := worked.ends
      rw [asks c y y1 y2, hb] at hr
      simp only [ok_then, hs, yes, valueRow_is worked b16 top' (show y - a.first < a.rows by omega) h1 h2] at hr
      obtain ⟨refs, g1, hr⟩ := then_ok.mp hr
      obtain ⟨refs', g2, hr⟩ := then_ok.mp hr
      cases hr
      have many := refsAll_length g1 g2
      simp only at many
      have hq : (wordsOfEach S a.rows)[y - a.first]? = some ((S (y - a.first + 1)).objects - (S (y - a.first)).objects) := by unfold wordsOfEach; rw [List.getElem?_map, List.getElem?_range (by omega)]; rfl
      have long : ((b.drop (controls + (S a.rows).refs + (lengthsOf width cs).sum + (S (y - a.first)).scalars)).take sc).length = sc := by
        simp only [List.length_take, List.length_drop]; omega
      -- (all of them are fewer than 2^32: none was cut)
      have most := (worked.runs.up worked.none_yet (i := y - a.first + 1) (j := a.rows) (by omega) (by rw [worked.count]; omega)).2.2.2.2
      rw [hq]
      simp only [Row.long, many, long]
      congr 1; omega

/-- What's worked out of a piece of strings, of lists or of values says how much each row has, `l`: together as much as the front says that the piece has. -/
theorem within_is {f : Opened} {sizes : List Nat} (h : f.Checked sizes) (j : Junk) {t : Nat} (ht : t = 1 ∨ t = 3 ∨ t = 8) {x : Nat} {a : At} (hx : x < (f.tables t).n) (ha : rowAt (f.tables t) x = ok a) :
    ∃ B C, (f.begins t)[a.ordinal]? = some B ∧ (f.begins t)[a.ordinal + 1]? = some C ∧ B ≤ C ∧ f.its t a.ordinal = ok (some (C - B)) ∧
      ((∀ y, a.first ≤ y → y < a.first + a.rows → f.within j t { a with place := y - a.first } = no ∧ ∀ c, f.ask j c t y = no) ∨
        ∃ l : List Nat, l.length = a.rows ∧ B + l.sum = C ∧ ∀ y, a.first ≤ y → y < a.first + a.rows → f.within j t { a with place := y - a.first } = ok (l.take (y - a.first)).sum ∧ ∀ c row, f.ask j c t y = ok row → l[y - a.first]? = some row.long) := by
  have t18 : t < TABLES := by rcases ht with e | e | e <;> subst e <;> decide
  obtain ⟨right, top⟩ := h.tables t t18
  obtain ⟨c6, c3, ord, same, -⟩ := rowAt_next right hx ha
  obtain ⟨a', i, k, r, s, e, ar⟩ := rowAt_is right hx
  rw [ha] at e; cases e
  obtain ⟨-, -, -, c4, -, -, size, a7, -, -⟩ := ar.fits right
  obtain ⟨len, up⟩ := h.begins t ht
  rw [ite_eq_right (by omega)] at len
  have h1 : (f.begins t)[a.ordinal]? = some (f.begins t)[a.ordinal] := List.getElem?_eq_getElem (by omega)
  have h2 : (f.begins t)[a.ordinal + 1]? = some (f.begins t)[a.ordinal + 1] := List.getElem?_eq_getElem (by omega)
  have le := up _ _ _ h1 h2
  have small := h.words t ht _ (List.mem_of_getElem? h2)
  generalize (f.begins t)[a.ordinal] = B at h1 le
  generalize (f.begins t)[a.ordinal + 1] = C at h2 le small
  have its : f.its t a.ordinal = ok (some (C - B)) := by
    unfold Opened.its
    rw [ite_eq_left ht, idx_is h2, idx_is h1]
    simp only [ok_then]
    rw [sub_is le]; rfl
  have topy : a.first + a.rows ≤ (f.tables t).n := by
    rcases (rowAt_next right hx ha).2.2.2.2 with g | g <;> omega
  refine ⟨B, C, h1, h2, le, its, ?_⟩
  by_cases t8 : t = 8
  · subst t8; exact values_within h j hx ha le small its
  have ht : t = 1 ∨ t = 3 := by omega
  obtain ⟨cb, kb⟩ := h.bytes a.piece size a7
  have asks : ∀ c y, a.first ≤ y → y < a.first + a.rows → f.ask j c t y = (do
      let b ← f.bytes a.piece
      match kindOf t with
      | .lists => do
        let w ← listWork b a.rows (some (C - B)) (j.words (listSize b a.rows))
        ok (.list (← listNumbers w a.rows (y - a.first) (y - a.first + 1)))
      | _ => do
        let w ← textWork b a.rows (some (C - B)) (j.words (a.rows + 2))
        ok (.text (← textRow b w (y - a.first)))) := fun c y y1 y2 => by
    unfold Opened.ask
    rw [ite_eq_right (by omega), same y y1 y2]
    simp only [ok_then]
    congr 1; funext b
    rcases ht with e | e <;> subst e <;> simp only [kindOf, its, ok_then]
  cases hb : f.bytes a.piece with
  | panics => exact absurd hb cb
  | no =>
    refine .inl fun y y1 y2 => ⟨?_, fun c => ?_⟩
    · unfold Opened.within; simp only [hb]; rfl
    · rw [asks c y y1 y2, hb]; rfl
  | ok b =>
    have lb := kb b hb
    have sm := h.small size (List.mem_of_getElem? a7)
    rcases ht with e | e <;> subst e
    · -- strings
      rcases textWork_is (b := b) (rows := a.rows) (long := some (C - B)) (to := j.words (a.rows + 2)) (by omega) rfl with ⟨e, -⟩ | ⟨w, l, q, e, -, all, worked⟩
      · refine .inl fun y y1 y2 => ⟨?_, fun c => ?_⟩
        · unfold Opened.within
          simp only [hb, ok_then, its, e]
          rfl
        · rw [asks c y y1 y2, hb]
          simp only [ok_then, kindOf, e]; rfl
      · have all : C - B = l.sum := by simpa using all
        refine .inr ⟨l, worked.count, by omega, fun y y1 y2 => ⟨?_, fun c => ?_⟩⟩
        · unfold Opened.within
          simp only [hb, ok_then, its, e]
          show textBegins w (y - a.first) = _
          unfold textBegins
          rw [Words.get, ite_eq_left (by rw [worked.long]; omega), worked.at_ _ (by omega)]
        · have lt : y - a.first < l.length := by rw [worked.count]; omega
          have hq : l[y - a.first]? = some l[y - a.first] := List.getElem?_eq_getElem lt
          rw [asks c y y1 y2, hb]
          simp only [ok_then, kindOf, e]
          rw [worked.row hq]
          intro row hr
          cases hr
          rw [hq]
          have ends := worked.ends
          have le := sum_take_le l (y - a.first + 1)
          have next : (l.take (y - a.first + 1)).sum = (l.take (y - a.first)).sum + l[y - a.first] := sum_take_next hq
          simp only [Row.long, List.length_take, List.length_drop]
          congr 1; omega
    · -- lists
      rcases listWork_is (b := b) (rows := a.rows) (many := some (C - B)) (to := j.words (listSize b a.rows)) (by omega) rfl with e | ⟨w, l, q, e, -, all, worked⟩
      · refine .inl fun y y1 y2 => ⟨?_, fun c => ?_⟩
        · unfold Opened.within
          simp only [hb, ok_then, its, e]
          rfl
        · rw [asks c y y1 y2, hb]
          simp only [ok_then, kindOf, e]; rfl
      · have all : C - B = l.sum := by simpa using all
        refine .inr ⟨l, worked.count, by omega, fun y y1 y2 => ⟨?_, fun c => ?_⟩⟩
        · unfold Opened.within
          simp only [hb, ok_then, its, e]
          show listBegins w (y - a.first) = _
          unfold listBegins
          rw [Words.get, ite_eq_left (by rw [worked.long]; omega), worked.at_ _ (by omega)]
        · have lt : y - a.first < l.length := by rw [worked.count]; omega
          have hq : l[y - a.first]? = some l[y - a.first] := List.getElem?_eq_getElem lt
          have le := sum_take_le l (y - a.first + 1)
          have next : (l.take (y - a.first + 1)).sum = (l.take (y - a.first)).sum + l[y - a.first] := sum_take_next hq
          rw [asks c y y1 y2, hb]
          simp only [ok_then, kindOf, e]
          unfold listNumbers listBegins
          rw [Words.get, ite_eq_left (by rw [worked.long]; omega), worked.at_ _ (by omega), Words.get, ite_eq_left (by rw [worked.long]; omega), worked.at_ _ (by omega)]
          simp only [ok_then]
          rw [Words.slice, ite_eq_left (by rw [worked.long]; omega)]
          intro row hr
          cases hr
          rw [hq]
          simp only [Row.long, List.length_map, List.length_range']
          congr 1; omega

/-- **Where the rows of a piece begin,** and the one behind them: at the piece's begin, which the front says, and as far behind that as the piece says. Where the piece can't be read only its first row's is known. -/
theorem beginsAt_is {f : Opened} {sizes : List Nat} (h : f.Checked sizes) (j : Junk) {t : Nat} (ht : t = 1 ∨ t = 3 ∨ t = 8) {x : Nat} {a : At} (hx : x < (f.tables t).n) (ha : rowAt (f.tables t) x = ok a) :
    ∃ B C, (f.begins t)[a.ordinal]? = some B ∧ (f.begins t)[a.ordinal + 1]? = some C ∧ B ≤ C ∧ f.beginsAt j t (a.first + a.rows) = ok C ∧
      ((∀ y, a.first ≤ y → y < a.first + a.rows → f.beginsAt j t y = (if y = a.first then ok B else no) ∧ ∀ c, f.ask j c t y = no) ∨
        ∃ l : List Nat, l.length = a.rows ∧ B + l.sum = C ∧ ∀ y, a.first ≤ y → y < a.first + a.rows → f.beginsAt j t y = ok (B + (l.take (y - a.first)).sum) ∧ ∀ c row, f.ask j c t y = ok row → l[y - a.first]? = some row.long) := by
  have t18 : t < TABLES := by rcases ht with e | e | e <;> subst e <;> decide
  obtain ⟨right, top⟩ := h.tables t t18
  obtain ⟨c6, c3, ord, same, next⟩ := rowAt_next right hx ha
  obtain ⟨len, up⟩ := h.begins t ht
  rw [ite_eq_right (by omega)] at len
  obtain ⟨B, C, h1, h2, le, its, w⟩ := within_is h j ht hx ha
  have topy : a.first + a.rows ≤ (f.tables t).n := by rcases next with g | g <;> omega
  refine ⟨B, C, h1, h2, le, ?_, ?_⟩
  · -- the one behind the piece
    unfold Opened.beginsAt
    rcases next with ⟨n1, n2⟩ | ⟨n1, b, n2, n3, n4, -⟩
    · rw [ite_eq_left n1, List.getLast?_eq_getElem?, len, Nat.add_sub_cancel, ← n2, h2]; rfl
    · rw [ite_eq_right (by omega), ite_eq_right (by omega), n2]
      simp only [ok_then]
      rw [n3, idx_is h2]
      simp only [ok_then]
      rw [ite_eq_left n4]
  · have one : ∀ y, a.first ≤ y → y < a.first + a.rows → f.beginsAt j t y = if y = a.first then ok B else (do ok (B + (← f.within j t { a with place := y - a.first }))) := fun y y1 y2 => by
      unfold Opened.beginsAt
      rw [ite_eq_right (by omega), ite_eq_right (by omega), same y y1 y2]
      simp only [ok_then]
      rw [idx_is h1]
      simp only [ok_then]
      by_cases e : y = a.first
      · rw [ite_eq_left (by omega), ite_eq_left e]
      · rw [ite_eq_right (by omega), ite_eq_right e]
    rcases w with w | ⟨l, l1, l2, w⟩
    · refine .inl fun y y1 y2 => ⟨?_, (w y y1 y2).2⟩
      rw [one y y1 y2, (w y y1 y2).1]; rfl
    · refine .inr ⟨l, l1, l2, fun y y1 y2 => ⟨?_, (w y y1 y2).2⟩⟩
      rw [one y y1 y2, (w y y1 y2).1]
      split
      · next e => subst e; simp
      · rfl

/-- **Whatever a file is, asking where a row begins never panics.** -/
theorem beginsAt_calm {f : Opened} {sizes : List Nat} (h : f.Checked sizes) (j : Junk) {t : Nat} (ht : t = 1 ∨ t = 3 ∨ t = 8) (id : Nat) : Calm (f.beginsAt j t id) := by
  have t18 : t < TABLES := by rcases ht with e | e | e <;> subst e <;> decide
  by_cases lt : id < (f.tables t).n
  · obtain ⟨a, i, k, r, s, e, ar⟩ := rowAt_is (h.tables t t18).1 lt
    obtain ⟨c6, c3, -⟩ := rowAt_next (h.tables t t18).1 lt e
    obtain ⟨B, C, -, -, -, -, w | ⟨l, -, -, w⟩⟩ := beginsAt_is h j ht lt e
    · rw [(w id (by omega) (by omega)).1]; split; exact calm_ok _; exact calm_no
    · rw [(w id (by omega) (by omega)).1]; exact calm_ok _
  · unfold Opened.beginsAt
    split
    · exact calm_ok _
    · rw [ite_eq_left (by omega)]; exact calm_no

/-- **Whatever a file is, a row has as much as lies between where it begins and where the next one does.** -/
theorem row_is_between {f : Opened} {sizes : List Nat} (h : f.Checked sizes) {j : Junk} {c : Checks} {t : Nat} (ht : t = 1 ∨ t = 3 ∨ t = 8) {id : Nat} {row : Row} (hr : f.ask j c t id = ok row) : ∃ p, f.beginsAt j t id = ok p ∧ f.beginsAt j t (id + 1) = ok (p + row.long) := by
  have t18 : t < TABLES := by rcases ht with e | e | e <;> subst e <;> decide
  have lt : id < (f.tables t).n := by
    rcases Nat.lt_or_ge id (f.tables t).n with g | g
    · exact g
    · unfold Opened.ask at hr; rw [ite_eq_left g] at hr; cases hr
  obtain ⟨a, i, k, r, s, e, ar⟩ := rowAt_is (h.tables t t18).1 lt
  obtain ⟨c6, c3, -⟩ := rowAt_next (h.tables t t18).1 lt e
  obtain ⟨B, C, -, -, -, behind, w | ⟨l, l1, l2, w⟩⟩ := beginsAt_is h j ht lt e
  · rw [(w id (by omega) (by omega)).2 c] at hr; cases hr
  · obtain ⟨w1, w2⟩ := w id (by omega) (by omega)
    have g2 := w2 c row hr
    have next : (l.take (id - a.first + 1)).sum = (l.take (id - a.first)).sum + row.long := sum_take_next g2
    refine ⟨_, w1, ?_⟩
    by_cases z : id + 1 < a.first + a.rows
    · rw [(w (id + 1) (by omega) z).1, show id + 1 - a.first = id - a.first + 1 by omega, next, Nat.add_assoc]
    · have : l.take (id - a.first + 1) = l := List.take_of_length_le (by omega)
      rw [this] at next
      rw [show id + 1 = a.first + a.rows by omega, behind]
      congr 1; omega

/-- **Whatever a file is, each row begins no earlier than the one before.** -/
theorem begins_go_up {f : Opened} {sizes : List Nat} (h : f.Checked sizes) {j : Junk} {t : Nat} (ht : t = 1 ∨ t = 3 ∨ t = 8) {x y p q : Nat} (hxy : x ≤ y) (hp : f.beginsAt j t x = ok p) (hq : f.beginsAt j t y = ok q) : p ≤ q := by
  have t18 : t < TABLES := by rcases ht with e | e | e <;> subst e <;> decide
  obtain ⟨right, top⟩ := h.tables t t18
  obtain ⟨len, up⟩ := h.begins t ht
  have mono : ∀ (i k B C : Nat), i ≤ k → (f.begins t)[i]? = some B → (f.begins t)[k]? = some C → B ≤ C := by
    intro i k B C hik hi hk
    induction k generalizing C with
    | zero => have : i = 0 := by omega
              subst this; rw [hi] at hk; cases hk; exact Nat.le_refl _
    | succ k ih =>
      by_cases c : i = k + 1
      · subst c; rw [hi] at hk; cases hk; exact Nat.le_refl _
      · have lt : k < (f.begins t).length := by have := (List.getElem?_eq_some_iff.mp hk).1; omega
        have hm : (f.begins t)[k]? = some (f.begins t)[k] := List.getElem?_eq_getElem lt
        have := ih _ (by omega) hm
        have := up k _ _ hm hk
        omega
  -- nobody gets one behind the one after the last
  have inside : ∀ z v, f.beginsAt j t z = ok v → z ≤ (f.tables t).n := fun z v hv => by
    unfold Opened.beginsAt at hv
    split at hv
    · omega
    · split at hv
      · cases hv
      · omega
  have iy := inside y q hq
  by_cases ex : x = y
  · subst ex; rw [hp] at hq; cases hq; exact Nat.le_refl _
  · -- the piece of the first one, and where it ends
    obtain ⟨a, i, k, r, s, e, ar⟩ := rowAt_is right (row := x) (by omega)
    obtain ⟨c6, c3, ord, same, next⟩ := rowAt_next right (by omega) e
    obtain ⟨B, C, h1, h2, le, behind, w⟩ := beginsAt_is h j ht (by omega) e
    have low : p ≤ C := by
      rcases w with w | ⟨l, -, sum, w⟩
      · rw [(w x (by omega) (by omega)).1] at hp
        split at hp
        · cases hp; exact le
        · cases hp
      · rw [(w x (by omega) (by omega)).1] at hp
        cases hp
        have := sum_take_le l (x - a.first); omega
    by_cases iny : y < a.first + a.rows
    · -- both are in it
      rcases w with w | ⟨l, -, -, w⟩
      · rw [(w y (by omega) iny).1, ite_eq_right (by omega)] at hq; cases hq
      · rw [(w x (by omega) (by omega)).1] at hp; cases hp
        rw [(w y (by omega) iny).1] at hq; cases hq
        have := sum_take_mono l (show x - a.first ≤ y - a.first by omega); omega
    · by_cases ey : y = a.first + a.rows
      · subst ey; rw [behind] at hq; cases hq; exact low
      · -- the piece of the second one begins behind it
        rcases next with ⟨n1, -⟩ | ⟨n1, b, n2, n3, n4, n5⟩
        · omega
        · by_cases en : y = (f.tables t).n
          · -- behind all of them
            have h0 : (f.begins t)[(f.tables t).pieces]? = some q := by
              rw [ite_eq_right (by omega)] at len
              have lt : (f.tables t).pieces < (f.begins t).length := by omega
              unfold Opened.beginsAt at hq
              rw [ite_eq_left en, List.getLast?_eq_getElem?, len, Nat.add_sub_cancel, List.getElem?_eq_getElem lt] at hq
              rw [List.getElem?_eq_getElem lt]
              exact congrArg some (Out.ok.inj hq)
            have := mono _ _ _ _ (by omega) h2 h0
            omega
          · obtain ⟨b', i', k', r', s', e', br⟩ := rowAt_is right (row := y) (by omega)
            obtain ⟨d6, d3, -⟩ := rowAt_next right (by omega) e'
            obtain ⟨B', C', h1', -, -, -, w'⟩ := beginsAt_is h j ht (by omega) e'
            have o1 := (ordinal_up right (show a.first + a.rows ≤ y by omega) (by omega) n2 e').1
            have := mono _ _ _ _ (by omega : a.ordinal + 1 ≤ b'.ordinal) h2 h1'
            have : B' ≤ q := by
              rcases w' with w' | ⟨l', -, -, w'⟩
              · rw [(w' y (by omega) (by omega)).1] at hq
                split at hq
                · cases hq; exact Nat.le_refl _
                · cases hq
              · rw [(w' y (by omega) (by omega)).1] at hq
                cases hq; exact Nat.le_add_right _ _
            omega

/-! ## Which value's object has a word -/

theorem holdingLoop_is {b : Bytes} {shapes : List Shape} {S : Nat → Counted} {says : Bytes} {p word : Nat} (h : Runs b shapes S 0 says) (st : Stands b p says) (n k : Nat) (hn : k + n ≤ says.length) (low : (S k).objects ≤ word) (high : word < (S (k + n)).objects) :
    ∃ m, k ≤ m ∧ m < k + n ∧ holdingLoop b shapes word n k (p + k) (S k) = ok (some (m, (S m).objects)) ∧ (S m).objects ≤ word ∧ word < (S (m + 1)).objects := by
  induction n generalizing k with
  | zero => rw [Nat.add_zero] at high; omega
  | succ n ih =>
    obtain ⟨c, sh, r, sc, h1, h2⟩ := h k (by omega)
    rw [Nat.zero_add] at h2
    have h3 : b[p + k]? = some c := by rw [(stands_iff.mp st).2 k (by omega), h1]
    rw [holdingLoop, byteAt_is h3]
    simp only [ok_then]
    rw [h2]
    simp only [ok_then]
    by_cases g : (S (k + 1)).objects > word
    · rw [ite_eq_left g]; exact ⟨k, Nat.le_refl _, by omega, rfl, low, g⟩
    · rw [ite_eq_right g, show p + k + 1 = p + (k + 1) by omega]
      obtain ⟨m, m1, m2, m3, m4, m5⟩ := ih (k + 1) (by omega) (by omega) (by rwa [show k + 1 + n = k + (n + 1) by omega])
      exact ⟨m, by omega, by omega, m3, m4, m5⟩

/-- **`Values::holding` finds the row,** of a piece whose objects have the word. -/
theorem valueHolding_is {b : Bytes} {w : Words} {rows : Nat} {shapes : List Shape} {fars : List (List Nat)} {S : Nat → Counted} {says cs : Bytes} {p0 controls end_ width word : Nat} (h : ValueWorked b w rows shapes fars S says cs p0 controls end_ width)
    (hb : b.length < 2 ^ 32 + 16) (top : (S rows).objects < 2 ^ 32) (hw : word < (S rows).objects) : ∃ k, k < rows ∧ valueHolding b shapes w rows word = ok (some (k, (S k).objects)) ∧ (S k).objects ≤ word ∧ word < (S (k + 1)).objects := by
  have s0 : (S 0).objects = 0 := by rw [h.start]
  have up : ∀ i k, i ≤ k → k ≤ rows → (S i).objects ≤ (S k).objects := fun i k h1 h2 => (h.runs.up h.none_yet h1 (by rw [h.count]; exact h2)).2.2.2.2
  have some_ : 0 < rows := by
    rcases Nat.eq_zero_or_pos rows with e | e
    · subst e; omega
    · exact e
  -- the word that's kept of every eighth row
  have kept : ∀ i, i < (rows + 7) / 8 → w.get (15 + 5 * i + 4) = ok (S (8 * i)).objects := fun i hi => by
    have g := (h.counted (8 * i) (Nat.zero_le _) (by omega) (by omega)).get (j := 4) rfl
    rw [show 8 * i / 8 = i by omega] at g
    rw [g]
    show ok ((S (8 * i)).objects % 2 ^ 32) = _
    rw [Nat.mod_eq_of_lt (by have := up (8 * i) rows (by omega) (Nat.le_refl _); omega)]
  obtain ⟨n, n1, n2⟩ := cut_at (p := fun i => decide ((S (8 * i)).objects ≤ word)) (n := (rows + 7) / 8) fun i k h1 h2 h3 => by
    have := up (8 * i) (8 * k) (by omega) (by omega)
    simp only [decide_eq_true_eq] at h3 ⊢
    omega
  have n0 : 0 < n := by
    have := n2 0 (by omega)
    simp only [Nat.mul_zero, s0, Nat.zero_le, decide_true] at this
    exact of_decide_eq_true this.symm
  have part : partition (fun k => do ok (decide ((← w.get (15 + 5 * k + 4)) ≤ word))) 0 ((rows + 7) / 8) = ok n := by
    refine partition_is (fun i _ hi => ?_) (Nat.zero_le _) n1
    rw [kept i hi]
    simp only [ok_then]
    congr 1
    exact n2 i hi
  have low : (S ((n - 1) * 8)).objects ≤ word := by
    have := n2 (n - 1) (by omega)
    rw [show decide (n - 1 < n) = true from decide_eq_true (by omega)] at this
    rw [Nat.mul_comm]; exact of_decide_eq_true this
  have high : word < (S ((n - 1) * 8 + (min rows ((n - 1 + 1) * 8) - (n - 1) * 8))).objects := by
    by_cases g : n < (rows + 7) / 8
    · have := n2 n g
      rw [show decide (n < n) = false from decide_eq_false (by omega)] at this
      have := of_decide_eq_false this
      rw [show (n - 1) * 8 + (min rows ((n - 1 + 1) * 8) - (n - 1) * 8) = 8 * n by omega]
      omega
    · rw [show (n - 1) * 8 + (min rows ((n - 1 + 1) * 8) - (n - 1) * 8) = rows by omega]
      exact hw
  have count := h.count
  obtain ⟨m, m1, m2, m3, m4, m5⟩ := holdingLoop_is h.runs h.shapes_ (min rows ((n - 1 + 1) * 8) - (n - 1) * 8) ((n - 1) * 8) (by omega) low high
  have h0 : w.get 0 = ok p0 := by have := h.heads.get (j := 0) rfl; rwa [Nat.zero_add] at this
  refine ⟨m, by omega, ?_, m4, m5⟩
  unfold valueHolding
  rw [part]
  simp only [ok_then]
  rw [sub_is (by omega)]
  simp only [ok_then]
  rw [valuesBefore_is h hb top (by omega), h0]
  simp only [ok_then]
  exact m3

/-- **Whatever a file is, asking which value's object has a word never panics,** and where there's an answer it's that: the word is between where the object begins and where the next one does. There's none where all objects end before the word. -/
theorem valueAt_is {f : Opened} {sizes : List Nat} (h : f.Checked sizes) (j : Junk) (word : Nat) : Calm (f.valueAt j word) ∧
    (∀ id p, f.valueAt j word = ok (some (id, p)) → id < (f.tables 8).n ∧ f.beginsAt j 8 id = ok p ∧ p ≤ word ∧ ∃ q, f.beginsAt j 8 (id + 1) = ok q ∧ word < q) ∧
    (f.valueAt j word = ok none → ∃ q, f.beginsAt j 8 (f.tables 8).n = ok q ∧ q ≤ word) := by
  obtain ⟨right, top⟩ := h.tables 8 (by decide)
  obtain ⟨len, rises⟩ := h.begins 8 (.inr (.inr rfl))
  have last : f.beginsAt j 8 (f.tables 8).n = ok ((f.begins 8).getLast?.getD 0) := by unfold Opened.beginsAt; rw [ite_eq_left rfl]
  by_cases z : (f.tables 8).pieces = 0
  · have e : f.valueAt j word = ok none := by unfold Opened.valueAt; rw [ite_eq_left z]
    rw [e]
    refine ⟨calm_ok _, nofun, fun _ => ⟨_, last, ?_⟩⟩
    rw [ite_eq_left z] at len
    rw [List.length_eq_zero_iff.mp len]; exact Nat.zero_le _
  rw [ite_eq_right z] at len
  have hz : (f.begins 8)[(f.tables 8).pieces]? = some (f.begins 8)[(f.tables 8).pieces] := List.getElem?_eq_getElem (by omega)
  have mono : ∀ (i k B C : Nat), i ≤ k → (f.begins 8)[i]? = some B → (f.begins 8)[k]? = some C → B ≤ C := by
    intro i k B C hik hi hk
    induction k generalizing C with
    | zero => have : i = 0 := by omega
              subst this; rw [hi] at hk; cases hk; exact Nat.le_refl _
    | succ k ih =>
      by_cases c : i = k + 1
      · subst c; rw [hi] at hk; cases hk; exact Nat.le_refl _
      · have lt : k < (f.begins 8).length := by have := (List.getElem?_eq_some_iff.mp hk).1; omega
        have hm : (f.begins 8)[k]? = some (f.begins 8)[k] := List.getElem?_eq_getElem lt
        have := ih _ (by omega) hm
        have := rises k _ _ hm hk
        omega
  unfold Opened.valueAt
  rw [ite_eq_right z, idx_is hz]
  simp only [ok_then]
  split
  · next g =>
    refine ⟨calm_ok _, nofun, fun _ => ⟨_, last, ?_⟩⟩
    rw [List.getLast?_eq_getElem?, len, Nat.add_sub_cancel, hz]
    exact g
  next g =>
  -- the piece
  obtain ⟨n, n1, n2⟩ := cut_at (p := fun i => decide ((f.begins 8).getD i 0 ≤ word)) (n := (f.tables 8).pieces) fun i k h1 h2 h3 => by
    have h4 : (f.begins 8)[i]? = some (f.begins 8)[i] := List.getElem?_eq_getElem (by omega)
    have h5 : (f.begins 8)[k]? = some (f.begins 8)[k] := List.getElem?_eq_getElem (by omega)
    have := mono _ _ _ _ h1 h4 h5
    simp only [List.getD_eq_getElem?_getD, h4, h5, Option.getD_some, decide_eq_true_eq] at h3 ⊢
    omega
  have part : partition (fun i => do ok (decide ((← idx (f.begins 8) i) ≤ word))) 0 (f.tables 8).pieces = ok n := by
    refine partition_is (fun i _ hi => ?_) (Nat.zero_le _) n1
    have h4 : (f.begins 8)[i]? = some (f.begins 8)[i] := List.getElem?_eq_getElem (by omega)
    have := n2 i hi
    simp only [List.getD_eq_getElem?_getD, h4, Option.getD_some] at this
    rw [idx_is h4]
    simp only [ok_then, this]
  rw [part]
  simp only [ok_then]
  split
  · exact ⟨calm_no, nofun, nofun⟩
  next n0 =>
  rcases firstOf_is right top (n - 1) with ⟨e, -⟩ | ⟨a, i, k, r, s, e1, e2, ar, e4, e5⟩
  · rw [e]; exact ⟨nofun, nofun, nofun⟩
  rw [e1]
  simp only [ok_then]
  have low : a.first < (f.tables 8).n := by
    have il := (List.getElem?_eq_some_iff.mp ar.next).1
    have hl : (f.tables 8).runs[(f.tables 8).runs.length - 1]? = some (f.tables 8).runs[(f.tables 8).runs.length - 1] := List.getElem?_eq_getElem (by omega)
    have := (right.right.up (i := i + 1) (j := (f.tables 8).runs.length - 1) (by omega) ar.next hl).1
    have hn := right.n
    rw [ite_eq_right (by omega)] at hn
    unfold lastRow at hn
    rw [List.getLast?_eq_getElem?, hl] at hn
    simp only at hn
    have := ar.inside.2.2
    omega
  obtain ⟨c6, c3, ord, same, next⟩ := rowAt_next right low e2
  have topy : a.first + a.rows ≤ (f.tables 8).n := by
    rcases next with ⟨g, -⟩ | ⟨g, -⟩
    · exact Nat.le_of_eq g
    · exact Nat.le_of_lt g
  clear next
  obtain ⟨B, C, h1, h2, le, behind, w⟩ := beginsAt_is h j (.inr (.inr rfl)) low e2
  obtain ⟨B', C', h1', h2', -, its, -⟩ := within_is h j (.inr (.inr rfl)) low e2
  rw [h1] at h1'; cases h1'
  rw [h2] at h2'; cases h2'
  have small := h.words 8 (.inr (.inr rfl)) _ (List.mem_of_getElem? h2)
  have hB : (f.begins 8)[n - 1]? = some B := by rw [← e4]; exact h1
  have lowB : B ≤ word := by
    have := n2 (n - 1) (by omega)
    simp only [List.getD_eq_getElem?_getD, hB, Option.getD_some] at this
    rw [show decide (n - 1 < n) = true from decide_eq_true (by omega)] at this
    exact of_decide_eq_true this
  have highC : word < C := by
    rw [e4, show n - 1 + 1 = n by omega] at h2
    by_cases q : n < (f.tables 8).pieces
    · have := n2 n q
      simp only [List.getD_eq_getElem?_getD, h2, Option.getD_some] at this
      rw [show decide (n < n) = false from decide_eq_false (by omega)] at this
      have := of_decide_eq_false this
      omega
    · have : n = (f.tables 8).pieces := by omega
      subst this
      rw [hz] at h2; cases h2
      omega
  rcases values_worked h j low e2 (C - B) with hb | ⟨b, hb, b16, hs | ⟨size, hs, no_ | ⟨w', fars, S, says, cs, q, controls, end_, width, yes, eo, worked⟩⟩⟩
  · rw [hb]; exact ⟨nofun, nofun, nofun⟩
  · rw [hb]; simp only [ok_then, its, of_some, hs]; exact ⟨nofun, nofun, nofun⟩
  · rw [hb]; simp only [ok_then, its, of_some, hs, no_]; exact ⟨nofun, nofun, nofun⟩
  have top' : (S a.rows).objects < 2 ^ 32 := by omega
  obtain ⟨m, m1, m2, m3, m4⟩ := valueHolding_is worked b16 top' (word := word - B) (by omega)
  rw [hb]
  simp only [ok_then, its, of_some, hs, yes, idx_is hB, sub_is lowB, m2]
  refine ⟨nofun, fun id p hp => ?_, nofun⟩
  cases hp
  -- where the rows of the piece begin
  have begins : ∀ x, x < a.rows → f.beginsAt j 8 (a.first + x) = ok (B + (S x).objects) := fun x hx => by
    unfold Opened.beginsAt
    rw [ite_eq_right (by omega), ite_eq_right (by omega), same (a.first + x) (by omega) (by omega)]
    simp only [ok_then]
    rw [idx_is h1]
    simp only [ok_then, Nat.add_sub_cancel_left]
    by_cases e : x = 0
    · subst e; rw [ite_eq_left rfl, show (S 0).objects = 0 by rw [worked.start]]; rfl
    · rw [ite_eq_right e]
      unfold Opened.within
      simp only [Nat.reduceEqDiff, ↓reduceIte, hb, ok_then, its, of_some, hs, yes]
      unfold valueBegins
      rw [valuesBefore_is worked b16 top' hx]
      simp only [ok_then]
  refine ⟨by omega, begins m m1, by omega, ?_⟩
  by_cases e : m + 1 < a.rows
  · exact ⟨_, begins (m + 1) e, by omega⟩
  · have : m + 1 = a.rows := by omega
    refine ⟨C, ?_, highC⟩
    rw [show a.first + m + 1 = a.first + a.rows by omega]
    exact behind

/-- **Whatever a file is, the levels of its lists are found by their number among all of them:** each level of a list is the one that's as far behind where the list begins. -/
theorem listed_is {f : Opened} {sizes : List Nat} (h : f.Checked sizes) {j : Junk} {c : Checks} {id p : Nat} {l : List Nat} (hr : f.ask j c 3 id = ok (.list l)) (hp : f.beginsAt j 3 id = ok p) {i v : Nat} (hi : l[i]? = some v) : f.listedLevel j (p + i) = ok v := by
  have il := (List.getElem?_eq_some_iff.mp hi).1
  have lt : id < (f.tables 3).n := by
    rcases Nat.lt_or_ge id (f.tables 3).n with g | g
    · exact g
    · unfold Opened.ask at hr; rw [ite_eq_left g] at hr; cases hr
  obtain ⟨right, top⟩ := h.tables 3 (by decide)
  obtain ⟨len, up⟩ := h.begins 3 (.inr (.inl rfl))
  obtain ⟨a, i', k, r, s, e, ar⟩ := rowAt_is right lt
  obtain ⟨c6, c3, ord, same, next⟩ := rowAt_next right lt e
  rw [ite_eq_right (by omega)] at len
  obtain ⟨B, C, h1, h2, le, its, -⟩ := within_is h j (.inr (.inl rfl)) lt e
  obtain ⟨-, -, -, c4, -, -, size, a7, -, -⟩ := ar.fits right
  -- what the row is
  have hb : ∃ b, f.bytes a.piece = ok b := by
    unfold Opened.ask at hr
    rw [ite_eq_right (by omega), e] at hr
    simp only [ok_then] at hr
    obtain ⟨b, hb, -⟩ := then_ok.mp hr
    exact ⟨b, hb⟩
  obtain ⟨b, hb⟩ := hb
  have lb := (h.bytes a.piece size a7).2 b hb
  have sm := h.small size (List.mem_of_getElem? a7)
  unfold Opened.ask at hr
  rw [ite_eq_right (by omega), e] at hr
  simp only [ok_then] at hr
  rw [hb] at hr
  simp only [ok_then, kindOf, its] at hr
  unfold Opened.beginsAt at hp
  rw [ite_eq_right (by omega), ite_eq_right (by omega), e] at hp
  simp only [ok_then] at hp
  rw [idx_is h1] at hp
  simp only [ok_then] at hp
  unfold Opened.within at hp
  simp only [hb, ok_then, its] at hp
  rcases listWork_is (b := b) (rows := a.rows) (many := some (C - B)) (to := j.words (listSize b a.rows)) (by omega) rfl with ew | ⟨w, n, q, ew, -, all, worked⟩
  · rw [ew] at hr; cases hr
  · rw [ew] at hr hp
    simp only [ok_then] at hr hp
    have all : C - B = n.sum := by simpa using all
    have begins : ∀ x, x ≤ a.rows → listBegins w x = ok (n.take x).sum := fun x hx => by
      have := sum_take_le n x
      unfold listBegins
      rw [Words.get, ite_eq_left (by rw [worked.long]; omega), worked.at_ x hx]
    have hp : p = B + (n.take a.place).sum := by
      split at hp
      · next z => rw [z]; cases hp; simp
      · simp only [↓reduceIte, begins a.place (by omega), ok_then] at hp
        exact (Out.ok.inj hp).symm
    have mono := sum_take_mono n (show a.place ≤ a.place + 1 by omega)
    have top' := sum_take_le n (a.place + 1)
    have slices : ∀ x y, x ≤ y → y ≤ a.rows → listNumbers w a.rows x y = ok ((List.range' (a.rows + 1 + (n.take x).sum) ((n.take y).sum - (n.take x).sum)).map w.at_) := fun x y hxy hy => by
      have := sum_take_mono n hxy
      have := sum_take_le n y
      unfold listNumbers
      rw [begins x (by omega), begins y hy]
      simp only [ok_then]
      rw [Words.slice, ite_eq_left (by rw [worked.long]; omega)]
      congr 2; congr 1; omega
    rw [slices _ _ (by omega) (by omega)] at hr
    simp only [ok_then] at hr
    have hr := Out.ok.inj hr
    simp only [Row.list.injEq] at hr
    subst hr
    simp only [List.length_map, List.length_range'] at il
    rw [List.getElem?_map, List.getElem?_range' il] at hi
    simp only [Option.map_some, Option.some.injEq] at hi
    -- the piece that has it
    have mono' : ∀ (x y B C : Nat), x ≤ y → (f.begins 3)[x]? = some B → (f.begins 3)[y]? = some C → B ≤ C := by
      intro x y B C hxy hx hy
      induction y generalizing C with
      | zero => have : x = 0 := by omega
                subst this; rw [hx] at hy; cases hy; exact Nat.le_refl _
      | succ y ih =>
        by_cases c : x = y + 1
        · subst c; rw [hx] at hy; cases hy; exact Nat.le_refl _
        · have lt : y < (f.begins 3).length := by have := (List.getElem?_eq_some_iff.mp hy).1; omega
          have hm : (f.begins 3)[y]? = some (f.begins 3)[y] := List.getElem?_eq_getElem lt
          have := ih _ (by omega) hm
          have := up y _ _ hm hy
          omega
    have part : partition (fun x => do ok (decide ((← idx (f.begins 3) x) ≤ p + i))) 0 (f.begins 3).length = ok (a.ordinal + 1) := by
      refine partition_is (fun x _ hx => ?_) (Nat.zero_le _) (by omega)
      have hq : (f.begins 3)[x]? = some (f.begins 3)[x] := List.getElem?_eq_getElem hx
      rw [idx_is hq]
      simp only [ok_then]
      congr 1
      apply decide_eq_decide.mpr
      constructor
      · intro hle
        rcases Nat.lt_or_ge a.ordinal x with g | g
        · have := mono' _ _ _ _ g h2 hq; omega
        · omega
      · intro hlt
        have := mono' _ _ _ _ (show x ≤ a.ordinal by omega) hq h1; omega
    unfold Opened.listedLevel
    rw [part]
    simp only [ok_then]
    rw [ite_eq_right (by omega), Nat.add_sub_cancel]
    rcases firstOf_is right top a.ordinal with ⟨-, g⟩ | ⟨a', i2, k2, r2, s2, g1, g2, g3, g4, g5⟩
    · omega
    · -- it's the same one
      have low : a'.first < (f.tables 3).n := by
        have il := (List.getElem?_eq_some_iff.mp g3.next).1
        have hl : (f.tables 3).runs[(f.tables 3).runs.length - 1]? = some (f.tables 3).runs[(f.tables 3).runs.length - 1] := List.getElem?_eq_getElem (by omega)
        have := (right.right.up (i := i2 + 1) (j := (f.tables 3).runs.length - 1) (by omega) g3.next hl).1
        have hn := right.n
        rw [ite_eq_right (by omega)] at hn
        unfold lastRow at hn
        rw [List.getLast?_eq_getElem?, hl] at hn
        simp only at hn
        have := g3.inside.2.2
        omega
      have own := same a.first (Nat.le_refl _) (by omega)
      have first : a'.first = a.first := by
        rcases Nat.le_total a'.first a.first with c | c
        · exact (ordinal_up right c (by omega) g2 own).2 (by rw [g4])
        · exact ((ordinal_up right c low own g2).2 (by rw [g4])).symm
      rw [first] at g2
      rw [own] at g2; cases g2
      rw [g1]
      simp only [ok_then]
      rw [hb]
      simp only [ok_then, its]
      rw [ew]
      simp only [ok_then]
      rw [slices 0 a.rows (Nat.zero_le _) (Nat.le_refl _)]
      simp only [ok_then]
      rw [idx_is h1]
      simp only [ok_then]
      rw [sub_is (by omega)]
      simp only [ok_then]
      have next := sum_take_mono n (show a.place + 1 ≤ a.rows by omega)
      have whole : (n.take a.rows).sum = n.sum := by rw [List.take_of_length_le (by rw [worked.count]; exact Nat.le_refl _)]
      have zero : (n.take 0).sum = 0 := by simp
      rw [zero, whole, List.getElem?_map, List.getElem?_range' (by omega)]
      simp only [Option.map_some, of_some]
      rw [← hi]
      congr 2; omega

end RowsOfAFile

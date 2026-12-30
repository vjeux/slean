import RowsOfAFile.Found

/-!
# Where a row begins among all rows of its table

`begins`, `text_begins`, `level_list_begins` and `listed_level` of `read.rs`: of the strings how many bytes, and of the lists of levels how many levels the rows before one have. Where an object lies that's made later goes by these (`proofs/PagesMadeWhenRead.lean`).
-/

namespace RowsOfAFile

open Out

/-- `texts::begins` or `lists::begins`, of the row `place` of a piece, once that's worked out. -/
def Opened.within (f : Opened) (j : Junk) (t : Nat) (a : At) : Out Nat := do
  let b ← f.bytes a.piece
  if t = 3 then do
    let w ← listWork b a.rows (← f.its t a.ordinal) (j.words (listSize b a.rows))
    listBegins w a.place
  else do
    let w ← textWork b a.rows (← f.its t a.ordinal) (j.words (a.rows + 2))
    textBegins w a.place

/-- `Form::begins`, of the strings (1) or the lists of levels (3). -/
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

/-- How much a row has. -/
def Row.long : Row → Nat
  | .text b => b.length
  | .list l => l.length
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

/-- What's worked out of a piece of strings or of lists says how much each row has, `l`: together as much as the front says that the piece has. -/
theorem within_is {f : Opened} {sizes : List Nat} (h : f.Checked sizes) (j : Junk) {t : Nat} (ht : t = 1 ∨ t = 3) {x : Nat} {a : At} (hx : x < (f.tables t).n) (ha : rowAt (f.tables t) x = ok a) :
    ∃ B C, (f.begins t)[a.ordinal]? = some B ∧ (f.begins t)[a.ordinal + 1]? = some C ∧ B ≤ C ∧ f.its t a.ordinal = ok (some (C - B)) ∧
      ((∀ y, a.first ≤ y → y < a.first + a.rows → f.within j t { a with place := y - a.first } = no ∧ ∀ c, f.ask j c t y = no) ∨
        ∃ l : List Nat, l.length = a.rows ∧ B + l.sum = C ∧ ∀ y, a.first ≤ y → y < a.first + a.rows → f.within j t { a with place := y - a.first } = ok (l.take (y - a.first)).sum ∧ ∀ c, ∃ row, f.ask j c t y = ok row ∧ l[y - a.first]? = some row.long) := by
  have t18 : t < TABLES := by rcases ht with e | e <;> subst e <;> decide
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
  generalize (f.begins t)[a.ordinal] = B at h1 le
  generalize (f.begins t)[a.ordinal + 1] = C at h2 le
  have its : f.its t a.ordinal = ok (some (C - B)) := by
    unfold Opened.its
    rw [ite_eq_left ht, idx_is h2, idx_is h1]
    simp only [ok_then]
    rw [sub_is le]; rfl
  have topy : a.first + a.rows ≤ (f.tables t).n := by
    rcases (rowAt_next right hx ha).2.2.2.2 with g | g <;> omega
  refine ⟨B, C, h1, h2, le, its, ?_⟩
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
          refine ⟨_, rfl, ?_⟩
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
          refine ⟨_, rfl, ?_⟩
          rw [hq]
          simp only [Row.long, List.length_map, List.length_range']
          congr 1; omega

/-- **Where the rows of a piece begin,** and the one behind them: at the piece's begin, which the front says, and as far behind that as the piece says. Where the piece can't be read only its first row's is known. -/
theorem beginsAt_is {f : Opened} {sizes : List Nat} (h : f.Checked sizes) (j : Junk) {t : Nat} (ht : t = 1 ∨ t = 3) {x : Nat} {a : At} (hx : x < (f.tables t).n) (ha : rowAt (f.tables t) x = ok a) :
    ∃ B C, (f.begins t)[a.ordinal]? = some B ∧ (f.begins t)[a.ordinal + 1]? = some C ∧ B ≤ C ∧ f.beginsAt j t (a.first + a.rows) = ok C ∧
      ((∀ y, a.first ≤ y → y < a.first + a.rows → f.beginsAt j t y = (if y = a.first then ok B else no) ∧ ∀ c, f.ask j c t y = no) ∨
        ∃ l : List Nat, l.length = a.rows ∧ B + l.sum = C ∧ ∀ y, a.first ≤ y → y < a.first + a.rows → f.beginsAt j t y = ok (B + (l.take (y - a.first)).sum) ∧ ∀ c, ∃ row, f.ask j c t y = ok row ∧ l[y - a.first]? = some row.long) := by
  have t18 : t < TABLES := by rcases ht with e | e <;> subst e <;> decide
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
theorem beginsAt_calm {f : Opened} {sizes : List Nat} (h : f.Checked sizes) (j : Junk) {t : Nat} (ht : t = 1 ∨ t = 3) (id : Nat) : Calm (f.beginsAt j t id) := by
  have t18 : t < TABLES := by rcases ht with e | e <;> subst e <;> decide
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
theorem row_is_between {f : Opened} {sizes : List Nat} (h : f.Checked sizes) {j : Junk} {c : Checks} {t : Nat} (ht : t = 1 ∨ t = 3) {id : Nat} {row : Row} (hr : f.ask j c t id = ok row) : ∃ p, f.beginsAt j t id = ok p ∧ f.beginsAt j t (id + 1) = ok (p + row.long) := by
  have t18 : t < TABLES := by rcases ht with e | e <;> subst e <;> decide
  have lt : id < (f.tables t).n := by
    rcases Nat.lt_or_ge id (f.tables t).n with g | g
    · exact g
    · unfold Opened.ask at hr; rw [ite_eq_left g] at hr; cases hr
  obtain ⟨a, i, k, r, s, e, ar⟩ := rowAt_is (h.tables t t18).1 lt
  obtain ⟨c6, c3, -⟩ := rowAt_next (h.tables t t18).1 lt e
  obtain ⟨B, C, -, -, -, behind, w | ⟨l, l1, l2, w⟩⟩ := beginsAt_is h j ht lt e
  · rw [(w id (by omega) (by omega)).2 c] at hr; cases hr
  · obtain ⟨w1, w2⟩ := w id (by omega) (by omega)
    obtain ⟨row', g1, g2⟩ := w2 c
    rw [hr] at g1; cases g1
    have next : (l.take (id - a.first + 1)).sum = (l.take (id - a.first)).sum + row.long := sum_take_next g2
    refine ⟨_, w1, ?_⟩
    by_cases z : id + 1 < a.first + a.rows
    · rw [(w (id + 1) (by omega) z).1, show id + 1 - a.first = id - a.first + 1 by omega, next, Nat.add_assoc]
    · have : l.take (id - a.first + 1) = l := List.take_of_length_le (by omega)
      rw [this] at next
      rw [show id + 1 = a.first + a.rows by omega, behind]
      congr 1; omega

/-- **Whatever a file is, each row begins no earlier than the one before.** -/
theorem begins_go_up {f : Opened} {sizes : List Nat} (h : f.Checked sizes) {j : Junk} {t : Nat} (ht : t = 1 ∨ t = 3) {x y p q : Nat} (hxy : x ≤ y) (hp : f.beginsAt j t x = ok p) (hq : f.beginsAt j t y = ok q) : p ≤ q := by
  have t18 : t < TABLES := by rcases ht with e | e <;> subst e <;> decide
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

/-- **Whatever a file is, the levels of its lists are found by their number among all of them:** each level of a list is the one that's as far behind where the list begins. -/
theorem listed_is {f : Opened} {sizes : List Nat} (h : f.Checked sizes) {j : Junk} {c : Checks} {id p : Nat} {l : List Nat} (hr : f.ask j c 3 id = ok (.list l)) (hp : f.beginsAt j 3 id = ok p) {i v : Nat} (hi : l[i]? = some v) : f.listedLevel j (p + i) = ok v := by
  have il := (List.getElem?_eq_some_iff.mp hi).1
  have lt : id < (f.tables 3).n := by
    rcases Nat.lt_or_ge id (f.tables 3).n with g | g
    · exact g
    · unfold Opened.ask at hr; rw [ite_eq_left g] at hr; cases hr
  obtain ⟨right, top⟩ := h.tables 3 (by decide)
  obtain ⟨len, up⟩ := h.begins 3 (.inr rfl)
  obtain ⟨a, i', k, r, s, e, ar⟩ := rowAt_is right lt
  obtain ⟨c6, c3, ord, same, next⟩ := rowAt_next right lt e
  rw [ite_eq_right (by omega)] at len
  obtain ⟨B, C, h1, h2, le, its, -⟩ := within_is h j (.inr rfl) lt e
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

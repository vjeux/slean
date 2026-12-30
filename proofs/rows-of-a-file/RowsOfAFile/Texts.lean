import RowsOfAFile.Columns

/-!
# Rows of bytes, and lists of numbers

`bytes_rows` and `lists_rows` of `write.rs`, `texts` and `lists` of `rows.rs`.
-/

namespace RowsOfAFile

open Out

/-! ## As they're written -/

/-- How much of something each row has. -/
def putCounts (l : List Nat) : Bytes := (l.map putNumber).flatten

/-- `bytes_rows`. -/
def putTexts (rows : List Bytes) : Bytes := putCounts (rows.map List.length) ++ rows.flatten

/-- `lists_rows`: the numbers of all lists one after the other, each by how much it's above the one before it. (Of 32 bits each: so `i64::from(v) - last` is the difference that `wrapping_sub` gives.) -/
def putLists (rows : List (List Nat)) : Bytes := putCounts (rows.map List.length) ++ putColumn 0 rows.flatten

/-! ## As they're read -/

/-- So many counts, one after the other. -/
def readCounts (b : Bytes) : (n p : Nat) → Out (List Nat × Nat)
  | 0, p => ok ([], p)
  | n + 1, p => do
    let (k, p) ← readCount b p
    let (l, p) ← readCounts b n p
    ok (k :: l, p)

/-- The loops over the counts in `texts::work` and `lists::work`, `n` rows from the `i`-th on: how many there are before each row is the word `base + i`, and all of them are no more than `most` (`checked_add` for the ones, `all <= b.len()`
for the others). -/
def countLoop (b : Bytes) (base most : Nat) : (n i p all : Nat) → Words → Out (Nat × Nat × Words)
  | 0, _, p, all, w => ok (p, all, w)
  | n + 1, i, p, all, w => do
    let w ← w.set (base + i) all
    let (k, p) ← readCount b p
    if all + k ≤ most then countLoop b base most n (i + 1) p (all + k) w else no

/-- `texts::work`. -/
def textWork (b : Bytes) (rows : Nat) (long : Option Nat) (to : Words) : Out Words := do
  let (p, all, w) ← countLoop b 1 (2 ^ 64 - 1) rows 0 0 0 to
  let w ← w.set 0 p
  let w ← w.set (1 + rows) all
  let _ ← own b p all
  if p + all + SPARE = b.length ∧ long.all (· = all) then ok (w.cut (rows + 2)) else no

/-- `texts::begins`. -/
def textBegins (w : Words) (i : Nat) : Out Nat := w.get (1 + i)

/-- `texts::row`. -/
def textRow (b : Bytes) (w : Words) (i : Nat) : Out Bytes := do
  let from_ ← w.get 0
  slice b (from_ + (← textBegins w i)) (from_ + (← textBegins w (i + 1)))

/-- The loop over the numbers in `lists::work`, whose words begin with the `at_`-th. -/
def numberLoop (b : Bytes) : (n at_ p v : Nat) → Words → Out (Nat × Words)
  | 0, _, p, _, w => ok (p, w)
  | n + 1, at_, p, v, w => do
    let (d, p) ← readNumber b p
    let v := next64Of v d
    if v < 2 ^ 32 then do
      let w ← w.set at_ v
      numberLoop b n (at_ + 1) p v w
    else no

/-- `lists::size`, in words. -/
def listSize (b : Bytes) (rows : Nat) : Nat := rows + 1 + b.length

/-- `lists::work`. -/
def listWork (b : Bytes) (rows : Nat) (many : Option Nat) (to : Words) : Out Words := do
  let (p, all, w) ← countLoop b 0 b.length rows 0 0 0 to
  let w ← w.set rows all
  let (p, w) ← numberLoop b all (rows + 1) p 0 w
  if p + SPARE = b.length ∧ many.all (· = all) then ok (w.cut (rows + 1 + all)) else no

/-- `lists::begins`. -/
def listBegins (w : Words) (i : Nat) : Out Nat := w.get i

/-- `w[x..y]`, words. -/
def Words.slice (w : Words) (x y : Nat) : Out (List Nat) := if x ≤ y ∧ y ≤ w.len then ok ((List.range' x (y - x)).map w.at_) else panics

/-- `lists::numbers`: those of the lists `i` to `j`. -/
def listNumbers (w : Words) (rows i j : Nat) : Out (List Nat) := do w.slice (rows + 1 + (← listBegins w i)) (rows + 1 + (← listBegins w j))

/-! ## The counts -/

theorem readCounts_calm (b : Bytes) (n p : Nat) : Calm (readCounts b n p) := by
  induction n generalizing p with
  | zero => exact calm_ok _
  | succ n ih => exact calm_then (readCount_calm b p) fun _ _ => calm_then (ih _) fun _ _ => calm_ok _

theorem readCounts_length {b : Bytes} {n p q : Nat} {l : List Nat} (h : readCounts b n p = ok (l, q)) : l.length = n := by
  induction n generalizing p l with
  | zero => cases h; rfl
  | succ n ih =>
    obtain ⟨⟨k, p1⟩, _, h⟩ := then_ok.mp h
    obtain ⟨⟨l', p2⟩, h1, h⟩ := then_ok.mp h
    cases h
    simp [ih h1]

theorem readCounts_put {b : Bytes} {l : List Nat} {p : Nat} (st : Stands b p (putCounts l)) (h : ∀ v ∈ l, v ≤ b.length) (hb : b.length < 2 ^ 32 + 16) (hp : p + (putCounts l).length + 8 ≤ b.length) :
    readCounts b l.length p = ok (l, p + (putCounts l).length) := by
  induction l generalizing p with
  | nil => rfl
  | cons v l ih =>
    obtain ⟨h1, h2⟩ := List.forall_mem_cons.mp h
    simp only [putCounts, List.map_cons, List.flatten_cons, List.length_append, List.length_cons] at st hp ⊢
    obtain ⟨st1, st2⟩ := st.split
    rw [readCounts, readCount_put st1 (by omega) h1 (by omega)]
    simp only [ok_then]
    rw [ih st2 h2 (by simp only [putCounts]; omega)]
    simp only [ok_then, putCounts, Nat.add_assoc]

/-- **The loop writes how many there are before each row,** or finds that there are too many, or that a count isn't one. -/
theorem countLoop_is {b : Bytes} {base most n i p all : Nat} {w : Words} (hw : base + i + n ≤ w.len) :
    (countLoop b base most n i p all w = no ∧ ∀ l q, readCounts b n p = ok (l, q) → most < all + l.sum) ∨
    ∃ l q w', readCounts b n p = ok (l, q) ∧ countLoop b base most n i p all w = ok (q, all + l.sum, w') ∧ (n ≠ 0 → all + l.sum ≤ most) ∧ Words.Same w w' (base + i) n ∧ ∀ j, j < n → w'.at_ (base + i + j) = (all + (l.take j).sum) % 2 ^ 32 := by
  induction n generalizing i p all w with
  | zero => exact .inr ⟨[], p, w, rfl, rfl, nofun, ⟨rfl, fun _ _ => rfl⟩, fun j hj => absurd hj (Nat.not_lt_zero _)⟩
  | succ n ih =>
    obtain ⟨w1, e1, a1, s1⟩ := Words.set_is (w := w) (i := base + i) all (by omega)
    rw [countLoop, e1, readCounts]
    simp only [ok_then]
    cases c : readCount b p with
    | no => exact .inl ⟨rfl, nofun⟩
    | panics => exact absurd c (readCount_calm b p)
    | ok r =>
      obtain ⟨k, p1⟩ := r
      simp only [ok_then]
      split
      · next l =>
        rcases ih (i := i + 1) (p := p1) (all := all + k) (w := w1) (by rw [s1.1]; omega) with ⟨e, f⟩ | ⟨l', q, w2, e2, e3, e4, s2, a2⟩
        · refine .inl ⟨e, fun l'' q h => ?_⟩
          obtain ⟨⟨l', q'⟩, h1, h⟩ := then_ok.mp h
          cases h
          have := f _ _ h1
          simp only [List.sum_cons]; omega
        · refine .inr ⟨k :: l', q, w2, by rw [e2]; rfl, by rw [e3]; simp [Nat.add_assoc], fun _ => ?_, ⟨by rw [s2.1, s1.1], fun j hj => ?_⟩, fun j hj => ?_⟩
          · by_cases z : n = 0
            · subst z; cases e2; simpa using l
            · have := e4 z; simp only [List.sum_cons]; omega
          · rw [s2.2 j (by omega), s1.2 j (by omega)]
          · cases j with
            | zero => rw [Nat.add_zero, s2.2 _ (.inl (by omega)), a1]; simp
            | succ j =>
              have := a2 j (by omega)
              rw [show base + (i + 1) + j = base + i + (j + 1) by omega] at this
              rw [this]; simp [Nat.add_assoc]
      · next l =>
        refine .inl ⟨rfl, fun l'' q h => ?_⟩
        obtain ⟨⟨l', q'⟩, h1, h⟩ := then_ok.mp h
        cases h
        simp only [List.sum_cons]; omega

theorem sum_take_mono (l : List Nat) {i j : Nat} (h : i ≤ j) : (l.take i).sum ≤ (l.take j).sum := by
  have : l.take i = (l.take j).take i := by rw [List.take_take, Nat.min_eq_left h]
  rw [this]
  exact sum_take_le _ _

/-! ## Rows of bytes -/

/-- What's worked out of rows of bytes: `l` are their lengths. -/
structure TextWorked (b : Bytes) (w : Words) (rows from_ : Nat) (l : List Nat) : Prop where
  count : l.length = rows
  long : w.len = rows + 2
  begins : w.at_ 0 = from_
  ends : from_ + l.sum + 16 = b.length
  at_ : ∀ i, i ≤ rows → w.at_ (1 + i) = (l.take i).sum

/-- **What `texts::work` comes to,** whatever the bytes are. -/
theorem textWork_is {b : Bytes} {rows : Nat} {long : Option Nat} {to : Words} (hb : b.length < 2 ^ 32 + 16) (hw : to.len = rows + 2) :
    (textWork b rows long to = no ∧ ∀ l q, readCounts b rows 0 = ok (l, q) → q + l.sum + 16 = b.length → long.all (· = l.sum) = false) ∨
    ∃ w l q, textWork b rows long to = ok w ∧ readCounts b rows 0 = ok (l, q) ∧ long.all (· = l.sum) ∧ TextWorked b w rows q l := by
  unfold textWork
  rcases countLoop_is (b := b) (base := 1) (most := 2 ^ 64 - 1) (n := rows) (i := 0) (p := 0) (all := 0) (w := to) (by omega) with ⟨e, f⟩ | ⟨l, q, w1, e1, e2, -, s1, a1⟩
  · rw [e]
    refine .inl ⟨rfl, fun l q h ends => ?_⟩
    have := f _ _ h
    omega
  · rw [e2]
    simp only [ok_then, Nat.zero_add]
    obtain ⟨w2, e3, a3, s3⟩ := Words.set_is (w := w1) (i := 0) q (by rw [s1.1]; omega)
    obtain ⟨w3, e4, a4, s4⟩ := Words.set_is (w := w2) (i := 1 + rows) l.sum (by rw [s3.1, s1.1]; omega)
    rw [e3]
    simp only [ok_then]
    rw [e4]
    simp only [ok_then]
    cases h : own b q l.sum with
    | panics => exact absurd h (own_calm _ _ _)
    | no =>
      refine .inl ⟨rfl, fun l' q' h' ends => ?_⟩
      rw [e1] at h'; cases h'
      unfold own at h
      rw [ite_eq_left (by unfold SPARE; omega)] at h
      cases h
    | ok x =>
      have := (own_ok h).1
      simp only [ok_then]
      by_cases c : q + l.sum + SPARE = b.length ∧ long.all (· = l.sum) = true
      · rw [ite_eq_left c]
        refine .inr ⟨_, l, q, rfl, e1, c.2, readCounts_length e1, by simp only [Words.cut]; rw [s4.1, s3.1, s1.1]; omega, ?_, c.1, fun i hi => ?_⟩
        · show w3.at_ 0 = q
          rw [s4.2 0 (.inl (by omega)), a3, Nat.mod_eq_of_lt (by omega)]
        · show w3.at_ (1 + i) = _
          have le := sum_take_le l i
          by_cases e : i = rows
          · subst e
            rw [a4, ← readCounts_length e1, List.take_length, Nat.mod_eq_of_lt (by omega)]
          · have := a1 i (by omega)
            rw [Nat.add_zero, Nat.zero_add] at this
            rw [s4.2 _ (.inl (by omega)), s3.2 _ (.inr (by omega)), this, Nat.mod_eq_of_lt (by omega)]
      · rw [ite_eq_right c]
        refine .inl ⟨rfl, fun l' q' h' ends => ?_⟩
        rw [e1] at h'; cases h'
        have : ¬(long.all (· = l.sum) = true) := fun g => c ⟨ends, g⟩
        simpa using this

/-- What a row is: so many bytes from where it begins. -/
theorem TextWorked.row {b : Bytes} {w : Words} {rows from_ i n : Nat} {l : List Nat} (h : TextWorked b w rows from_ l) (hi : l[i]? = some n) : textRow b w i = ok ((b.drop (from_ + (l.take i).sum)).take n) := by
  have il : i < l.length := (List.getElem?_eq_some_iff.mp hi).1
  have := h.count
  have := h.long
  have next : (l.take (i + 1)).sum = (l.take i).sum + n := by rw [List.take_add_one, hi]; simp
  have le := sum_take_le l (i + 1)
  have ends := h.ends
  unfold textRow textBegins
  rw [Words.get, ite_eq_left (by omega), h.begins, Words.get, ite_eq_left (by omega), h.at_ i (by omega), Words.get, ite_eq_left (by omega), h.at_ (i + 1) (by omega)]
  simp only [ok_then]
  rw [slice, ite_eq_left (by omega), next, show from_ + ((l.take i).sum + n) - (from_ + (l.take i).sum) = n by omega]

/-- **Whatever the bytes are,** there's no such piece, or each of its rows is some of its bytes; and never a panic. -/
theorem texts_ok {b : Bytes} {rows : Nat} {long : Option Nat} {to : Words} (hb : b.length < 2 ^ 32 + 16) (hw : to.len = rows + 2) :
    Calm (textWork b rows long to) ∧ ∀ w, textWork b rows long to = ok w → ∀ i, i < rows → ∃ x, textRow b w i = ok x := by
  rcases textWork_is (long := long) hb hw with ⟨e, -⟩ | ⟨w, l, q, e, -, -, h⟩
  · rw [e]; exact ⟨nofun, nofun⟩
  · rw [e]
    refine ⟨nofun, fun w' g i hi => ?_⟩
    cases g
    exact ⟨_, h.row (List.getElem?_eq_getElem (by have := h.count; omega))⟩

theorem sum_map_length (l : List Bytes) : (l.map List.length).sum = l.flatten.length := by rw [List.length_flatten]

/-- **Rows of bytes: whoever reads what was written gets the same.** `long` is how many all of them have, where the front says it. -/
theorem texts_are_read {rows : List Bytes} {spare : Bytes} {long : Option Nat} {to : Words} (hs : spare.length = SPARE) (len : (putTexts rows).length < 2 ^ 32) (hl : long.all (· = rows.flatten.length)) (hw : to.len = rows.length + 2) :
    ∃ w, textWork (putTexts rows ++ spare) rows.length long to = ok w ∧ (∀ i r, rows[i]? = some r → textRow (putTexts rows ++ spare) w i = ok r) ∧ ∀ i, i ≤ rows.length → textBegins w i = ok ((rows.take i).flatten.length) := by
  generalize hb : putTexts rows ++ spare = b
  have st : Stands b 0 (putTexts rows) := hb ▸ .whole _ _
  have lb : b.length = (putTexts rows).length + 16 := by rw [← hb]; simp [hs, SPARE]
  have lt : (putTexts rows).length = (putCounts (rows.map List.length)).length + rows.flatten.length := by simp [putTexts]
  unfold putTexts at st
  obtain ⟨st1, st2⟩ := st.split
  rw [Nat.zero_add] at st2
  have rc : readCounts b rows.length 0 = ok (rows.map List.length, (putCounts (rows.map List.length)).length) := by
    have := readCounts_put st1 (fun v hv => by have := mem_le_sum hv; rw [sum_map_length] at this; omega) (by omega) (by omega)
    rwa [List.length_map, Nat.zero_add] at this
  rcases textWork_is (b := b) (rows := rows.length) (long := long) (to := to) (by omega) hw with ⟨-, no⟩ | ⟨w, l, q, e1, e2, -, worked⟩
  · have := no _ _ rc (by rw [sum_map_length]; omega)
    rw [sum_map_length] at this
    rw [this] at hl; cases hl
  · rw [rc] at e2; cases e2
    refine ⟨w, e1, fun i r hr => ?_, fun i hi => ?_⟩
    · rw [worked.row (i := i) (n := r.length) (by simp [hr])]
      have := (st2.piece hr).drop
      exact congrArg ok this
    · unfold textBegins
      rw [Words.get, ite_eq_left (by have := worked.long; omega), worked.at_ i hi, ← List.map_take, sum_map_length]

/-! ## Lists of numbers -/

/-- The words from `at_` on are the numbers that the loop has read; whatever the bytes are, it's no panic. -/
theorem numberLoop_is {b : Bytes} {n at_ p v : Nat} {w : Words} (hw : at_ + n ≤ w.len) : (numberLoop b n at_ p v w = no) ∨ ∃ q w', numberLoop b n at_ p v w = ok (q, w') ∧ Words.Same w w' at_ n ∧ p + n ≤ q := by
  induction n generalizing at_ p v w with
  | zero => exact .inr ⟨p, w, rfl, ⟨rfl, fun _ _ => rfl⟩, Nat.le_refl _⟩
  | succ n ih =>
    rw [numberLoop]
    cases c : readNumber b p with
    | no => exact .inl rfl
    | panics => exact absurd c (readNumber_calm b p)
    | ok r =>
      obtain ⟨d, p1⟩ := r
      have one := (readNumber_ok c).2.1
      simp only [ok_then]
      split
      · obtain ⟨w1, e1, a1, s1⟩ := Words.set_is (w := w) (i := at_) (next64Of v d) (by omega)
        rw [e1]
        simp only [ok_then]
        rcases ih (at_ := at_ + 1) (p := p1) (v := next64Of v d) (w := w1) (by rw [s1.1]; omega) with e | ⟨q, w2, e2, s2, l2⟩
        · exact .inl e
        · exact .inr ⟨q, w2, e2, ⟨by rw [s2.1, s1.1], fun j hj => by rw [s2.2 j (by omega), s1.2 j (by omega)]⟩, by omega⟩
      · exact .inl rfl

theorem numberLoop_put {b : Bytes} {l : List Nat} {at_ p last : Nat} {w : Words} (hw : at_ + l.length ≤ w.len) (h : ∀ v ∈ l, v < 2 ^ 32) (st : Stands b p (putColumn last l)) (hp : p + (putColumn last l).length + 8 ≤ b.length) :
    ∃ w', numberLoop b l.length at_ p last w = ok (p + (putColumn last l).length, w') ∧ w'.Has at_ l ∧ Words.Same w w' at_ l.length := by
  induction l generalizing at_ p last w with
  | nil => exact ⟨w, rfl, ⟨hw, by simp⟩, rfl, fun _ _ => rfl⟩
  | cons v l ih =>
    obtain ⟨h1, h2⟩ := List.forall_mem_cons.mp h
    simp only [List.length_cons, putColumn, List.length_append] at hw st hp ⊢
    obtain ⟨st1, st2⟩ := st.split
    obtain ⟨w1, e1, a1, s1⟩ := Words.set_is (w := w) (i := at_) v (by omega)
    obtain ⟨w2, e2, a2, s2⟩ := ih (at_ := at_ + 1) (last := v) (w := w1) (by rw [s1.1]; omega) h2 st2 (by omega)
    refine ⟨w2, ?_, ⟨by rw [s2.1, s1.1]; exact hw, fun j x hj => ?_⟩, by rw [s2.1, s1.1], fun j hj => by rw [s2.2 j (by omega), s1.2 j (by omega)]⟩
    · rw [numberLoop, readNumber_put st1 (step64_lt _ _) (by omega)]
      simp only [ok_then]
      rw [next_step (by omega), ite_eq_left h1, e1]
      simp only [ok_then]
      rw [e2, Nat.add_assoc]
    · cases j with
      | zero => simp at hj; subst hj; rw [Nat.add_zero, s2.2 at_ (.inl (by omega)), a1, Nat.mod_eq_of_lt h1]
      | succ j =>
        have := a2.2 j x (by simpa using hj)
        rwa [show at_ + 1 + j = at_ + (j + 1) by omega] at this

/-- What's worked out of lists: `l` are their lengths. -/
structure ListWorked (w : Words) (rows : Nat) (l : List Nat) : Prop where
  count : l.length = rows
  long : w.len = rows + 1 + l.sum
  at_ : ∀ i, i ≤ rows → w.at_ i = (l.take i).sum

theorem listWork_is {b : Bytes} {rows : Nat} {many : Option Nat} {to : Words} (hb : b.length < 2 ^ 32 + 16) (hw : to.len = listSize b rows) :
    (listWork b rows many to = no) ∨ ∃ w l q, listWork b rows many to = ok w ∧ readCounts b rows 0 = ok (l, q) ∧ many.all (· = l.sum) ∧ ListWorked w rows l := by
  unfold listSize at hw
  unfold listWork
  rcases countLoop_is (b := b) (base := 0) (most := b.length) (n := rows) (i := 0) (p := 0) (all := 0) (w := to) (by omega) with ⟨e, -⟩ | ⟨l, q, w1, e1, e2, le, s1, a1⟩
  · rw [e]; exact .inl rfl
  · rw [e2]
    simp only [ok_then, Nat.zero_add]
    have few : l.sum ≤ b.length := by
      by_cases z : rows = 0
      · subst z; cases e1; simp
      · simpa using le z
    obtain ⟨w2, e3, a3, s3⟩ := Words.set_is (w := w1) (i := rows) l.sum (by rw [s1.1]; omega)
    rw [e3]
    simp only [ok_then]
    rcases numberLoop_is (b := b) (n := l.sum) (at_ := rows + 1) (p := q) (v := 0) (w := w2) (by rw [s3.1, s1.1]; omega) with e | ⟨q', w3, e4, s4, l4⟩
    · rw [e]; exact .inl rfl
    · rw [e4]
      simp only [ok_then]
      split
      · next c =>
        refine .inr ⟨_, l, q, rfl, e1, c.2, readCounts_length e1, by simp only [Words.cut]; rw [s4.1, s3.1, s1.1]; omega, fun i hi => ?_⟩
        show w3.at_ i = _
        have le := sum_take_le l i
        have ends := c.1
        unfold SPARE at ends
        rw [s4.2 i (.inl (by omega))]
        by_cases e : i = rows
        · subst e
          rw [a3, ← readCounts_length e1, List.take_length, Nat.mod_eq_of_lt (by omega)]
        · have := a1 i (by omega)
          simp only [Nat.zero_add] at this
          rw [s3.2 i (.inl (by omega)), this, Nat.mod_eq_of_lt (by omega)]
      · exact .inl rfl

/-- **Whatever the bytes are,** there's no such piece, or each of its lists is some of its numbers; and never a panic. -/
theorem lists_ok {b : Bytes} {rows : Nat} {many : Option Nat} {to : Words} (hb : b.length < 2 ^ 32 + 16) (hw : to.len = listSize b rows) :
    Calm (listWork b rows many to) ∧ ∀ w, listWork b rows many to = ok w → ∀ i j, i ≤ j → j ≤ rows → ∃ x, listNumbers w rows i j = ok x := by
  rcases listWork_is (many := many) hb hw with e | ⟨w, l, q, e, -, -, h⟩
  · rw [e]; exact ⟨nofun, nofun⟩
  · rw [e]
    refine ⟨nofun, fun w' g i j hij hj => ?_⟩
    cases g
    have := h.long
    have le := sum_take_le l j
    have mono := sum_take_mono l hij
    unfold listNumbers listBegins
    rw [Words.get, ite_eq_left (by omega), h.at_ i (by omega), Words.get, ite_eq_left (by omega), h.at_ j (by omega)]
    simp only [ok_then]
    rw [Words.slice, ite_eq_left (by omega)]
    exact ⟨_, rfl⟩

theorem Words.Has.slice {w : Words} {i a n : Nat} {l : List Nat} (h : w.Has i l) (hn : a + n ≤ l.length) : w.slice (i + a) (i + (a + n)) = ok ((l.drop a).take n) := by
  have := h.1
  rw [Words.slice, ite_eq_left (by omega), show i + (a + n) - (i + a) = n by omega]
  congr 1
  apply List.ext_getElem?
  intro j
  by_cases c : j < n
  · have e : l[a + j]? = some l[a + j] := List.getElem?_eq_getElem (by omega)
    rw [List.getElem?_take_of_lt c, List.getElem?_drop, e, List.getElem?_map, List.getElem?_range' c]
    have := h.2 (a + j) _ e
    simp only [Option.map_some, Nat.one_mul]
    rw [Nat.add_assoc, this]
  · rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by simp; omega)]

theorem flatten_drop_take {α : Type} (rows : List (List α)) (i j : Nat) (h : i ≤ j) :
    (rows.flatten.drop (rows.take i).flatten.length).take ((rows.take j).flatten.length - (rows.take i).flatten.length) = ((rows.drop i).take (j - i)).flatten := by
  have e1 : rows = rows.take i ++ ((rows.drop i).take (j - i) ++ rows.drop j) := by
    have : (rows.drop i).drop (j - i) = rows.drop j := by rw [List.drop_drop]; congr 1; omega
    rw [← this, List.take_append_drop, List.take_append_drop]
  have e2 : rows.take j = rows.take i ++ (rows.drop i).take (j - i) := by rw [← List.take_add]; congr 1; omega
  have e3 : rows.flatten = (rows.take i).flatten ++ (((rows.drop i).take (j - i)).flatten ++ (rows.drop j).flatten) := by
    conv => lhs; rw [e1]
    simp
  rw [e2, e3]
  simp

/-- **Lists: whoever reads what was written gets the same numbers,** of one list or of several that follow each other. -/
theorem lists_are_read {rows : List (List Nat)} {spare : Bytes} {many : Option Nat} {to : Words} (hs : spare.length = SPARE) (h : ∀ r ∈ rows, ∀ v ∈ r, v < 2 ^ 32) (len : (putLists rows).length < 2 ^ 32)
    (hl : many.all (· = rows.flatten.length)) (hw : to.len = listSize (putLists rows ++ spare) rows.length) :
    ∃ w, listWork (putLists rows ++ spare) rows.length many to = ok w ∧ (∀ i j, i ≤ j → j ≤ rows.length → listNumbers w rows.length i j = ok ((rows.drop i).take (j - i)).flatten) ∧
      ∀ i, i ≤ rows.length → listBegins w i = ok ((rows.take i).flatten.length) := by
  generalize hb : putLists rows ++ spare = b at *
  have st : Stands b 0 (putLists rows) := hb ▸ .whole _ _
  have lb : b.length = (putLists rows).length + 16 := by rw [← hb]; simp [hs, SPARE]
  have lt : (putLists rows).length = (putCounts (rows.map List.length)).length + (putColumn 0 rows.flatten).length := by simp [putLists]
  unfold putLists at st
  obtain ⟨st1, st2⟩ := st.split
  rw [Nat.zero_add] at st2
  have sums : (rows.map List.length).sum = rows.flatten.length := by rw [List.length_flatten]
  -- each number has a byte at least
  have more : ∀ (l : List Nat) (last : Nat), l.length ≤ (putColumn last l).length := by
    intro l
    induction l with
    | nil => intro last; simp
    | cons v l ih =>
      intro last
      have := ih v
      have := (putNumber_length (v := step64 v last) (step64_lt _ _)).1
      simp only [putColumn, List.length_append, List.length_cons]; omega
  have few := more rows.flatten 0
  have rc : readCounts b rows.length 0 = ok (rows.map List.length, (putCounts (rows.map List.length)).length) := by
    have := readCounts_put st1 (fun v hv => by have := mem_le_sum hv; omega) (by omega) (by omega)
    rwa [List.length_map, Nat.zero_add] at this
  have hw' := hw
  unfold listSize at hw'
  have flat : ∀ v ∈ rows.flatten, v < 2 ^ 32 := fun v hv => by
    obtain ⟨r, h1, h2⟩ := List.mem_flatten.mp hv
    exact h r h1 v h2
  unfold listWork
  rcases countLoop_is (b := b) (base := 0) (most := b.length) (n := rows.length) (i := 0) (p := 0) (all := 0) (w := to) (by omega) with ⟨-, no⟩ | ⟨l, q, w1, e1, e2, -, s1, a1⟩
  · have := no _ _ rc
    omega
  · rw [rc] at e1; cases e1
    rw [e2]
    simp only [ok_then, Nat.zero_add, sums]
    obtain ⟨w2, e3, a3, s3⟩ := Words.set_is (w := w1) (i := rows.length) rows.flatten.length (by rw [s1.1]; omega)
    rw [e3]
    simp only [ok_then]
    obtain ⟨w3, e4, has, s4⟩ := numberLoop_put (at_ := rows.length + 1) (w := w2) (by rw [s3.1, s1.1]; omega) flat st2 (by omega)
    rw [e4]
    simp only [ok_then]
    rw [ite_eq_left ⟨by unfold SPARE; omega, hl⟩]
    have begins : ∀ i, i ≤ rows.length → listBegins (w3.cut (rows.length + 1 + rows.flatten.length)) i = ok ((rows.take i).flatten.length) := by
      intro i hi
      have e : ((rows.map List.length).take i).sum = (rows.take i).flatten.length := by rw [← List.map_take, List.length_flatten]
      have le := sum_take_le (rows.map List.length) i
      unfold listBegins
      rw [Words.get, ite_eq_left (by simp only [Words.cut]; rw [s4.1, s3.1, s1.1]; omega)]
      show ok (w3.at_ i) = _
      rw [s4.2 i (.inl (by omega))]
      by_cases c : i = rows.length
      · subst c
        rw [a3, List.take_length, Nat.mod_eq_of_lt (by omega)]
      · have := a1 i (by omega)
        simp only [Nat.zero_add] at this
        rw [s3.2 i (.inl (by omega)), this, e, Nat.mod_eq_of_lt (by omega)]
    refine ⟨_, rfl, fun i j hij hj => ?_, begins⟩
    unfold listNumbers
    rw [begins i (by omega), begins j hj]
    simp only [ok_then]
    have len1 : (rows.take i).flatten.length ≤ (rows.take j).flatten.length := by
      have := sum_take_mono (rows.map List.length) hij
      rwa [← List.map_take, ← List.map_take, ← List.length_flatten, ← List.length_flatten] at this
    have len2 : (rows.take j).flatten.length ≤ rows.flatten.length := by
      have := sum_take_le (rows.map List.length) j
      rwa [← List.map_take, ← List.length_flatten, sums] at this
    have := (has.cut (n := rows.length + 1 + rows.flatten.length) (Nat.le_refl _)).slice (a := (rows.take i).flatten.length) (n := (rows.take j).flatten.length - (rows.take i).flatten.length) (by omega)
    rw [show (rows.take i).flatten.length + ((rows.take j).flatten.length - (rows.take i).flatten.length) = (rows.take j).flatten.length by omega] at this
    rw [this, flatten_drop_take rows i j hij]

end RowsOfAFile

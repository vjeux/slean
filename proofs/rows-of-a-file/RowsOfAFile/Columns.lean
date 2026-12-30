import RowsOfAFile.Exprs
import RowsOfAFile.Words

/-!
# Columns

`columns` of `write.rs` and of `rows.rs`.
-/

namespace RowsOfAFile

open Out

/-! ## As they're written -/

/-- `folded(v.wrapping_sub(last) as i64)`, of 64 bits. -/
def step64 (v last : Nat) : Nat := (folded (BitVec.ofNat 64 v - BitVec.ofNat 64 last)).toNat
/-- `v.wrapping_add(unfolded(d) as u64)`. -/
def next64Of (v d : Nat) : Nat := (BitVec.ofNat 64 v + unfolded (BitVec.ofNat 64 d)).toNat

theorem step64_lt (v last : Nat) : step64 v last < 2 ^ 64 := (folded _).isLt
theorem next64Of_lt (v d : Nat) : next64Of v d < 2 ^ 64 := (BitVec.ofNat 64 v + unfolded _).isLt

/-- **The difference gives the number back.** -/
theorem next_step {v last : Nat} (h : v < 2 ^ 64) : next64Of last (step64 v last) = v := by
  unfold next64Of step64
  rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, unfolded_folded, BitVec.add_comm, BitVec.sub_add_cancel, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]

/-- A column's numbers, behind the number `last`. -/
def putColumn : (last : Nat) → List Nat → Bytes
  | _, [] => []
  | last, v :: l => putNumber (step64 v last) ++ putColumn v l

/-- `columns`: each row has `n` numbers. -/
def putColumns (n : Nat) (rows : List (List Nat)) : Bytes := ((List.range n).map fun k => putColumn 0 (rows.map fun r => r.getD k 0)).flatten

/-! ## As they're read -/

/-- `set64(to, i, v)`, among words of 8 bytes. -/
def Words.put (w : Words) (i v : Nat) : Out Words := if i < w.len then ok { w with at_ := fun j => if j = i then v else w.at_ j } else panics

/-- `match EACH`: words of 4 bytes, for which a number has to be one of 32 bits, or of 8. -/
def putWord (each : Nat) (w : Words) (i v : Nat) : Out Words := if each = 4 then (if v < 2 ^ 32 then w.set i v else no) else w.put i v

/-- The inner loop of `columns::work`, `n` rows from the `i`-th on. -/
def columnLoop (b : Bytes) (each columns column : Nat) : (n i p v : Nat) → Words → Out (Nat × Words)
  | 0, _, p, _, w => ok (p, w)
  | n + 1, i, p, v, w => do
    let (d, p) ← readNumber b p
    let v := next64Of v d
    let w ← putWord each w (i * columns + column) v
    columnLoop b each columns column n (i + 1) p v w

/-- The outer one, `n` columns from the `column`-th on. -/
def columnsLoop (b : Bytes) (each rows columns : Nat) : (n column p : Nat) → Words → Out (Nat × Words)
  | 0, _, p, w => ok (p, w)
  | n + 1, column, p, w => do
    let (p, w) ← columnLoop b each columns column rows 0 p 0 w
    columnsLoop b each rows columns n (column + 1) p w

/-- `columns::work`, whose words are of `each` bytes. -/
def columnsWork (b : Bytes) (each rows columns : Nat) (to : Words) : Out Words := do
  let (p, w) ← columnsLoop b each rows columns columns 0 0 to
  if p + SPARE = b.length then ok (w.cut (rows * columns)) else no

theorem putWord_is {each i v : Nat} {w : Words} (h : i < w.len) : (putWord each w i v = no) ∨ ∃ w', putWord each w i v = ok w' ∧ w'.at_ i = v ∧ Words.Same w w' i 1 := by
  unfold putWord
  split
  · split
    · next l =>
      obtain ⟨w', e, a, s⟩ := Words.set_is (w := w) (i := i) v h
      exact .inr ⟨w', e, by rw [a, Nat.mod_eq_of_lt l], s⟩
    · exact .inl rfl
  · refine .inr ⟨{ w with at_ := fun j => if j = i then v else w.at_ j }, by rw [Words.put, ite_eq_left h], ite_eq_left rfl, rfl, fun j hj => ?_⟩
    exact ite_eq_right (by omega)

theorem putWord_yes {each i v : Nat} {w : Words} (h : i < w.len) (l : each = 4 → v < 2 ^ 32) : ∃ w', putWord each w i v = ok w' ∧ w'.at_ i = v ∧ Words.Same w w' i 1 := by
  unfold putWord
  split
  · next e =>
    rw [ite_eq_left (l e)]
    obtain ⟨w', e, a, s⟩ := Words.set_is (w := w) (i := i) v h
    exact ⟨w', e, by rw [a, Nat.mod_eq_of_lt (l (by assumption))], s⟩
  · refine ⟨{ w with at_ := fun j => if j = i then v else w.at_ j }, by rw [Words.put, ite_eq_left h], ite_eq_left rfl, rfl, fun j hj => ?_⟩
    exact ite_eq_right (by omega)

theorem place_in {i rows columns column : Nat} (hi : i < rows) (hc : column < columns) : i * columns + column < rows * columns := by
  have : (i + 1) * columns ≤ rows * columns := Nat.mul_le_mul_right _ hi
  rw [Nat.add_mul] at this
  omega

theorem place_other {i j columns c d : Nat} (hc : c < columns) (hd : d < columns) (h : i * columns + c = j * columns + d) : i = j ∧ c = d := by
  have e1 : (i * columns + c) / columns = i := by rw [Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hc]; omega
  have e2 : (j * columns + d) / columns = j := by rw [Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hd]; omega
  have : i = j := by rw [← e1, h, e2]
  subst this
  exact ⟨rfl, by omega⟩

/-- Whatever the bytes are, there's no panic, and nothing is written but the column's words. -/
theorem columnLoop_ok {b : Bytes} {each rows columns column n i p v : Nat} {w : Words} (hw : rows * columns ≤ w.len) (hc : column < columns) (hn : i + n = rows) :
    Calm (columnLoop b each columns column n i p v w) ∧ ∀ q w', columnLoop b each columns column n i p v w = ok (q, w') → w'.len = w.len := by
  induction n generalizing i p v w with
  | zero => exact ⟨nofun, fun q w' h => by cases h; rfl⟩
  | succ n ih =>
    have at_ := place_in (i := i) (rows := rows) (by omega) hc
    rw [columnLoop]
    refine ⟨calm_then (readNumber_calm b p) fun r _ => ?_, fun q w' h => ?_⟩
    · obtain ⟨d, p⟩ := r
      rcases putWord_is (each := each) (v := next64Of v d) (Nat.lt_of_lt_of_le at_ hw) with e | ⟨w1, e, _, s⟩
      · simp only; rw [e]; exact calm_no
      · simp only; rw [e]; exact (ih (by rw [s.1]; exact hw) (by omega)).1
    · obtain ⟨⟨d, p⟩, _, h⟩ := then_ok.mp h
      rcases putWord_is (each := each) (v := next64Of v d) (Nat.lt_of_lt_of_le at_ hw) with e | ⟨w1, e, _, s⟩
      · simp only at h; rw [e] at h; cases h
      · simp only at h; rw [e] at h
        rw [(ih (by rw [s.1]; exact hw) (by omega)).2 _ _ h, s.1]

theorem columnsWork_ok {b : Bytes} {each rows columns : Nat} {to : Words} (hw : to.len = rows * columns) :
    Calm (columnsWork b each rows columns to) ∧ ∀ w, columnsWork b each rows columns to = ok w → w.len = rows * columns := by
  have key : ∀ n column p w, w.len = rows * columns → column + n = columns → Calm (columnsLoop b each rows columns n column p w) ∧ ∀ q w', columnsLoop b each rows columns n column p w = ok (q, w') → w'.len = rows * columns := by
    intro n
    induction n with
    | zero => intro column p w hw _; exact ⟨nofun, fun q w' h => by cases h; exact hw⟩
    | succ n ih =>
      intro column p w hw hc
      obtain ⟨c1, k1⟩ := columnLoop_ok (b := b) (each := each) (rows := rows) (columns := columns) (column := column) (n := rows) (i := 0) (p := p) (v := 0) (w := w) (by omega) (by omega) (by omega)
      rw [columnsLoop]
      refine ⟨calm_then c1 fun r h => (ih _ _ _ (by rw [k1 r.1 r.2 h]; exact hw) (by omega)).1, fun q w' h => ?_⟩
      obtain ⟨r, h1, h⟩ := then_ok.mp h
      exact (ih _ _ _ (by rw [k1 r.1 r.2 h1]; exact hw) (by omega)).2 _ _ h
  obtain ⟨c, k⟩ := key columns 0 0 to hw (by omega)
  unfold columnsWork
  refine ⟨calm_then c fun r _ => ?_, fun w h => ?_⟩
  · obtain ⟨p, w'⟩ := r
    simp only
    split
    · exact calm_ok _
    · exact calm_no
  obtain ⟨⟨p, w'⟩, h1, h⟩ := then_ok.mp h
  have := k _ _ h1
  simp only at h
  split at h
  · cases h; simp only [Words.cut]; omega
  · cases h

/-- What was written of a column is what's read. -/
theorem columnLoop_put {b : Bytes} {each columns column i p last : Nat} {l : List Nat} {w : Words} (hc : column < columns) (hw : (i + l.length) * columns ≤ w.len) (h : ∀ v ∈ l, v < 2 ^ 64 ∧ (each = 4 → v < 2 ^ 32))
    (st : Stands b p (putColumn last l)) (hp : p + (putColumn last l).length + 8 ≤ b.length) :
    ∃ w', columnLoop b each columns column l.length i p last w = ok (p + (putColumn last l).length, w') ∧ w'.len = w.len ∧ (∀ j v, l[j]? = some v → w'.at_ ((i + j) * columns + column) = v) ∧
      ∀ j d, d < columns → (j < i ∨ d ≠ column) → w'.at_ (j * columns + d) = w.at_ (j * columns + d) := by
  induction l generalizing i p last w with
  | nil => exact ⟨w, rfl, rfl, by simp, fun _ _ _ _ => rfl⟩
  | cons v l ih =>
    obtain ⟨⟨v64, v32⟩, h2⟩ := List.forall_mem_cons.mp h
    simp only [List.length_cons, putColumn, List.length_append] at hw st hp ⊢
    obtain ⟨st1, st2⟩ := st.split
    have at_ : i * columns + column < w.len := Nat.lt_of_lt_of_le (place_in (rows := i + (l.length + 1)) (by omega) hc) hw
    obtain ⟨w1, e1, a1, s1⟩ := putWord_yes (each := each) at_ v32
    obtain ⟨w2, e2, l2, a2, o2⟩ := ih (i := i + 1) (p := p + (putNumber (step64 v last)).length) (last := v) (w := w1) (by rw [s1.1, show i + 1 + l.length = i + (l.length + 1) by omega]; exact hw) h2 st2 (by omega)
    refine ⟨w2, ?_, by rw [l2, s1.1], fun j x hj => ?_, fun j d hd hj => ?_⟩
    · rw [columnLoop, readNumber_put st1 (step64_lt _ _) (by omega)]
      simp only [ok_then]
      rw [next_step v64, e1]
      simp only [ok_then]
      rw [e2, Nat.add_assoc]
    · cases j with
      | zero => simp at hj; subst hj; rw [Nat.add_zero, o2 i column hc (.inl (by omega)), a1]
      | succ j =>
        have := a2 j x (by simpa using hj)
        rwa [show i + 1 + j = i + (j + 1) by omega] at this
    · rw [o2 j d hd (by omega)]
      refine s1.2 _ ?_
      have : j * columns + d ≠ i * columns + column := fun e => by have := place_other hd hc e; omega
      omega

/-- **Columns: whoever reads what was written gets the same numbers.** Where they're words of 4 bytes each has 32 bits. -/
theorem columns_are_read {n each : Nat} {rows : List (List Nat)} {spare : Bytes} {to : Words} (hs : spare.length = SPARE) (h : ∀ r ∈ rows, ∀ v ∈ r, v < 2 ^ 64 ∧ (each = 4 → v < 2 ^ 32)) (hto : to.len = rows.length * n) :
    ∃ w, columnsWork (putColumns n rows ++ spare) each rows.length n to = ok w ∧ ∀ i r k, rows[i]? = some r → k < n → w.get (i * n + k) = ok (r.getD k 0) := by
  generalize hb : putColumns n rows ++ spare = b
  have st : Stands b 0 (putColumns n rows) := hb ▸ .whole _ _
  have lb : b.length = (putColumns n rows).length + 16 := by rw [← hb]; simp [hs, SPARE]
  have key : ∀ m column p w, column + m = n → w.len = rows.length * n → Stands b p (((List.range' column m).map fun k => putColumn 0 (rows.map fun r => r.getD k 0)).flatten) →
      p + (((List.range' column m).map fun k => putColumn 0 (rows.map fun r => r.getD k 0)).flatten).length + 16 ≤ b.length →
      ∃ w', columnsLoop b each rows.length n m column p w = ok (p + (((List.range' column m).map fun k => putColumn 0 (rows.map fun r => r.getD k 0)).flatten).length, w') ∧ w'.len = w.len ∧
        (∀ i r k, rows[i]? = some r → column ≤ k → k < n → w'.at_ (i * n + k) = r.getD k 0) ∧ ∀ i k, k < column → w'.at_ (i * n + k) = w.at_ (i * n + k) := by
    intro m
    induction m with
    | zero => intro column p w hm hw _ _; exact ⟨w, by simp [columnsLoop], rfl, fun i r k _ h1 h2 => by omega, fun _ _ _ => rfl⟩
    | succ m ih =>
      intro column p w hm hw st hp
      simp only [List.range'_succ, List.map_cons, List.flatten_cons, List.length_append] at st hp ⊢
      obtain ⟨st1, st2⟩ := st.split
      obtain ⟨w1, e1, l1, a1, o1⟩ := columnLoop_put (each := each) (i := 0) (w := w) (column := column) (columns := n) (l := rows.map fun r => r.getD column 0) (by omega) (by simp [hw]) (fun v hv => by
        obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hv
        rw [List.getD_eq_getElem?_getD]
        cases g : r[column]? with
        | none => simp
        | some x => exact h r hr x (List.mem_of_getElem? g)) st1 (by omega)
      obtain ⟨w2, e2, l2, a2, o2⟩ := ih (column + 1) _ w1 (by omega) (by omega) st2 (by omega)
      rw [List.length_map] at e1
      refine ⟨w2, ?_, by omega, fun i r k hr h1 h2 => ?_, fun i k hk => ?_⟩
      · rw [columnsLoop, e1]
        simp only [ok_then]
        rw [e2, Nat.add_assoc]
      · by_cases e : k = column
        · subst e
          rw [o2 i k (by omega)]
          have := a1 i (r.getD k 0) (by simp [hr])
          rwa [Nat.zero_add] at this
        · exact a2 i r k hr (by omega) h2
      · rw [o2 i k (by omega), o1 i k (by omega) (.inr (by omega))]
  obtain ⟨w, e1, l1, a1, -⟩ := key n 0 0 to (by omega) hto (by rw [← List.range_eq_range']; exact st) (by rw [← List.range_eq_range']; show 0 + (putColumns n rows).length + 16 ≤ _; omega)
  rw [← List.range_eq_range', show ((List.range n).map fun k => putColumn 0 (rows.map fun r => r.getD k 0)).flatten = putColumns n rows from rfl] at e1
  refine ⟨w.cut (rows.length * n), ?_, fun i r k hr hk => ?_⟩
  · unfold columnsWork
    rw [e1]
    simp only [ok_then]
    rw [ite_eq_left (by unfold SPARE; omega)]
  · have := place_in (List.getElem?_eq_some_iff.mp hr).1 hk
    rw [Words.get, ite_eq_left (by simp only [Words.cut]; omega)]
    exact congrArg ok (a1 i r k hr (Nat.zero_le _) hk)

end RowsOfAFile

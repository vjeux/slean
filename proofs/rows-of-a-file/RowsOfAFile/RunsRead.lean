import RowsOfAFile.Runs

/-!
# A row is found again: whatever the front says
-/

namespace RowsOfAFile

open Out

/-- What `Rows::runs` has checked of the runs of a table, where the file has so many pieces. -/
structure RunsRight (pieces : Nat) (l : List Run) : Prop where
  first : ∀ r s, l[0]? = some r → l[1]? = some s → r.row = 0
  before : ∀ r, l[0]? = some r → r.before = 0
  step : ∀ i r s, l[i]? = some r → l[i + 1]? = some s → r.row < s.row ∧ r.shift < 32 ∧ s.before = r.before + ceilDiv (s.row - r.row) (2 ^ r.shift) ∧ r.piece + ceilDiv (s.row - r.row) (2 ^ r.shift) ≤ pieces ∧ s.before ≤ pieces
  small : ∀ r ∈ l, r.row < 2 ^ 32

theorem runsLoop_ok {pieces : Nat} {rows : List RunRow} (small : ∀ r ∈ rows, RunRow.row r < 2 ^ 32) (isFirst : Bool) (before : Nat) :
    Calm (runsLoop pieces isFirst before rows) ∧ ∀ l, runsLoop pieces isFirst before rows = ok l → l.length = rows.length ∧
      (∀ (i : Nat) (r : RunRow), rows[i]? = some r → ∃ s : Run, l[i]? = some s ∧ s.row = r.row ∧ s.piece = r.piece ∧ s.shift = r.shift) ∧ (∀ r, l[0]? = some r → r.before = before) ∧ (∀ r s, l[0]? = some r → l[1]? = some s → isFirst = true → r.row = 0) ∧
      (∀ i r s, l[i]? = some r → l[i + 1]? = some s → r.row < s.row ∧ r.shift < 32 ∧ s.before = r.before + ceilDiv (s.row - r.row) (2 ^ r.shift) ∧ r.piece + ceilDiv (s.row - r.row) (2 ^ r.shift) ≤ pieces ∧ s.before ≤ pieces) ∧
      ∀ r ∈ l, r.row < 2 ^ 32 := by
  induction rows generalizing isFirst before with
  | nil => exact ⟨nofun, fun l h => by cases h; exact ⟨rfl, by simp, by simp, by simp, by simp, by simp⟩⟩
  | cons r rows ih =>
    cases rows with
    | nil =>
      refine ⟨nofun, fun l h => ?_⟩
      cases h
      refine ⟨rfl, fun i x hi => ?_, by simp, by simp, by simp, by simpa using small⟩
      cases i with
      | zero => simp at hi; subst hi; exact ⟨_, rfl, rfl, rfl, rfl⟩
      | succ i => simp at hi
    | cons next rows =>
      rw [runsLoop]
      split
      · next c =>
        simp only
        split
        · exact ⟨nofun, nofun⟩
        · next c2 =>
          split
          · next c3 =>
            obtain ⟨k1, k2⟩ := ih (fun x hx => small x (List.mem_cons_of_mem _ hx)) false (before + ceilDiv (next.row - r.row) (2 ^ r.shift))
            refine ⟨calm_then k1 fun _ _ => calm_ok _, fun l h => ?_⟩
            obtain ⟨l', h1, h⟩ := then_ok.mp h
            cases h
            obtain ⟨g1, g2, g3, _, g5, g6⟩ := k2 l' h1
            obtain ⟨s0, z1, z2, z3, z4⟩ := g2 0 next rfl
            refine ⟨by simp [g1], fun i x hi => ?_, fun x hx => by simp at hx; rw [← hx], fun x y hx _ hf => ?_, fun i x y hx hy => ?_, fun x hx => ?_⟩
            · cases i with
              | zero => simp at hi; subst hi; exact ⟨_, rfl, rfl, rfl, rfl⟩
              | succ i => exact g2 i x (by simpa using hi)
            · simp at hx; rw [← hx]; exact c.2.2 hf
            · cases i with
              | zero =>
                simp only [List.getElem?_cons_zero, Option.some.injEq, Nat.zero_add, List.getElem?_cons_succ] at hx hy
                subst hx
                rw [z1] at hy; cases hy
                have b0 := g3 s0 z1
                simp only [z2]
                exact ⟨c.1, c.2.1, b0, by omega, by omega⟩
              | succ i => exact g5 i x y (by simpa using hx) (by simpa using hy)
            · rcases List.mem_cons.mp hx with e | hx
              · rw [e]; exact small r List.mem_cons_self
              · exact g6 x hx
          · exact ⟨nofun, nofun⟩
      · exact ⟨nofun, nofun⟩

theorem runsRight {pieces : Nat} {rows : List RunRow} {l : List Run} (small : ∀ r ∈ rows, r.row < 2 ^ 32) (h : runsLoop pieces true 0 rows = ok l) : RunsRight pieces l := by
  obtain ⟨-, -, h3, h4, h5, h6⟩ := (runsLoop_ok small true 0).2 l h
  exact ⟨fun r s hr hs => h4 r s hr hs rfl, h3, h5, h6⟩

/-- The rows only go up. -/
theorem RunsRight.up {pieces : Nat} {l : List Run} (h : RunsRight pieces l) {i j : Nat} {r s : Run} (hij : i ≤ j) (hr : l[i]? = some r) (hs : l[j]? = some s) : r.row ≤ s.row ∧ (i < j → r.row < s.row) ∧ r.before ≤ s.before ∧ (i < j → r.before < s.before) := by
  induction j generalizing s with
  | zero => have : i = 0 := by omega
            subst this; rw [hr] at hs; cases hs; exact ⟨Nat.le_refl _, nofun, Nat.le_refl _, nofun⟩
  | succ j ih =>
    by_cases c : i = j + 1
    · subst c; rw [hr] at hs; cases hs; exact ⟨Nat.le_refl _, fun h => absurd h (Nat.lt_irrefl _), Nat.le_refl _, fun h => absurd h (Nat.lt_irrefl _)⟩
    · have hj : j < l.length := by have := (List.getElem?_eq_some_iff.mp hs).1; omega
      have hq := List.getElem?_eq_getElem hj
      obtain ⟨a1, _, a3, _⟩ := ih (by omega) hq
      obtain ⟨b1, _, b3, _, _⟩ := h.step j _ _ hq hs
      have := ceilDiv_pos (Nat.two_pow_pos l[j].shift) (a := s.row - l[j].row) (by omega)
      exact ⟨by omega, fun _ => by omega, by omega, fun _ => by omega⟩

/-- The run `i` has the row. -/
def Has (l : List Run) (i row : Nat) : Prop := ∃ r s, l[i]? = some r ∧ l[i + 1]? = some s ∧ r.row ≤ row ∧ row < s.row

theorem Has.only {pieces : Nat} {l : List Run} {i j row : Nat} (h : RunsRight pieces l) (a : Has l i row) (b : Has l j row) : i = j := by
  obtain ⟨r, s, a1, a2, a3, a4⟩ := a
  obtain ⟨r', s', b1, b2, b3, b4⟩ := b
  rcases Nat.lt_trichotomy i j with c | c | c
  · have := (h.up (i := i + 1) (j := j) (by omega) a2 b1).1; omega
  · exact c
  · have := (h.up (i := j + 1) (j := i) (by omega) b2 a1).1; omega

/-- Where the rows end. -/
def lastRow (l : List Run) : Nat := match l.getLast? with
  | some r => r.row
  | none => 0

/-- Each row has a run. -/
theorem RunsRight.has {pieces : Nat} {l : List Run} (h : RunsRight pieces l) {row : Nat} (hr : row < lastRow l) (two : 2 ≤ l.length) : ∃ i, Has l i row := by
  have h0 : l[0]? = some l[0] := List.getElem?_eq_getElem (by omega)
  have h1 : l[1]? = some l[1] := List.getElem?_eq_getElem (by omega)
  have z := h.first _ _ h0 h1
  have hl : l[l.length - 1]? = some l[l.length - 1] := List.getElem?_eq_getElem (by omega)
  have hlast : l.getLast? = some l[l.length - 1] := by rw [List.getLast?_eq_getElem?, hl]
  unfold lastRow at hr
  rw [hlast] at hr
  simp only at hr
  -- the first one that begins behind the row
  have key : ∀ k, k < l.length → (∃ i, Has l i row) ∨ ∀ j, j ≤ k → ∀ r, l[j]? = some r → r.row ≤ row := by
    intro k
    induction k with
    | zero =>
      intro hk
      refine .inr fun j hj r hr => ?_
      have : j = 0 := by omega
      subst this
      rw [h0] at hr; cases hr; omega
    | succ k ih =>
      intro hk
      rcases ih (by omega) with g | g
      · exact .inl g
      · have hs : l[k + 1]? = some l[k + 1] := List.getElem?_eq_getElem hk
        have hq : l[k]? = some l[k] := List.getElem?_eq_getElem (by omega)
        by_cases c : row < l[k + 1].row
        · exact .inl ⟨k, l[k], l[k + 1], hq, hs, g k (Nat.le_refl _) _ hq, c⟩
        · refine .inr fun j hj r hr => ?_
          by_cases e : j = k + 1
          · subst e; rw [hs] at hr; cases hr; omega
          · exact g j (by omega) r hr
  rcases key (l.length - 1) (by omega) with g | g
  · exact g
  · have := g _ (Nat.le_refl _) _ hl
    omega

theorem skip_is {pieces : Nat} {l : List Run} (h : RunsRight pieces l) {i row at_ : Nat} (hi : Has l i row) (ha : at_ ≤ i) : skip l row at_ = ok i := by
  induction hn : i - at_ generalizing at_ with
  | zero =>
    have : at_ = i := by omega
    subst this
    obtain ⟨r, s, _, h2, _, h4⟩ := hi
    rw [skip]
    split
    · next e => rw [h2] at e; cases e
    · next x e => rw [h2] at e; cases e; rw [ite_eq_right (by omega)]
  | succ n ih =>
    have hi' := hi
    obtain ⟨r, s, h1, h2, h3, h4⟩ := hi
    have il := (List.getElem?_eq_some_iff.mp h1).1
    have hq : l[at_ + 1]? = some l[at_ + 1] := List.getElem?_eq_getElem (by omega)
    have := (h.up (i := at_ + 1) (j := i) (by omega) hq h1).1
    rw [skip]
    split
    · next e => rw [hq] at e; cases e
    · next x e => rw [hq] at e; cases e; rw [ite_eq_left (by omega)]; exact ih (by omega) (by omega)

/-- **The marks are right:** of every 2^`by`-th row the run that has it. -/
theorem nearLoop_is {pieces : Nat} {l : List Run} (h : RunsRight pieces l) (two : 2 ≤ l.length) {by_ k mark at_ : Nat} (hk : ∀ m, m < k → (mark + m) * 2 ^ by_ < lastRow l) (ha : at_ < l.length) (hat : ∀ r, l[at_]? = some r → r.row ≤ mark * 2 ^ by_) :
    ∃ near, nearLoop l by_ k mark at_ = ok near ∧ near.length = k ∧ ∀ m i, near[m]? = some i → Has l i ((mark + m) * 2 ^ by_) := by
  induction k generalizing mark at_ with
  | zero => exact ⟨[], rfl, rfl, by simp⟩
  | succ k ih =>
    have h0 := hk 0 (by omega)
    rw [Nat.add_zero] at h0
    obtain ⟨i, hi⟩ := h.has h0 two
    have hi' := hi
    obtain ⟨r, s, h1, h2, h3, h4⟩ := hi'
    have il := (List.getElem?_eq_some_iff.mp h1).1
    have le : at_ ≤ i := by
      rcases Nat.lt_or_ge i at_ with c | c
      · have := (h.up (i := i + 1) (j := at_) (by omega) h2 (List.getElem?_eq_getElem ha)).1
        have := hat _ (List.getElem?_eq_getElem ha)
        omega
      · exact c
    obtain ⟨near, e, n1, n2⟩ := ih (mark := mark + 1) (at_ := i) (fun m hm => by have := hk (m + 1) (by omega); rwa [show mark + 1 + m = mark + (m + 1) by omega]) il (fun x hx => by
      rw [h1] at hx; cases hx
      have : mark * 2 ^ by_ ≤ (mark + 1) * 2 ^ by_ := Nat.mul_le_mul_right _ (Nat.le_succ _)
      omega)
    refine ⟨i :: near, by rw [nearLoop, skip_is h hi le]; simp only [ok_then]; rw [e]; rfl, by simp [n1], fun m j hm => ?_⟩
    cases m with
    | zero => simp at hm; subst hm; rwa [Nat.add_zero]
    | succ m =>
      have := n2 m j (by simpa using hm)
      rwa [show mark + 1 + m = mark + (m + 1) by omega] at this

/-- What `Rows::new` has checked of the pieces' lengths: each has a byte at least for each of its rows, and no more than 2^16 where it has more than one. -/
def SizesRight (sizes : List Nat) (l : List Run) : Prop :=
  ∀ i r s, l[i]? = some r → l[i + 1]? = some s → ∀ k, k * 2 ^ r.shift < s.row - r.row → ∃ size, sizes[r.piece + k]? = some size ∧ min (s.row - r.row - k * 2 ^ r.shift) (2 ^ r.shift) ≤ size ∧ (r.shift > 0 → size ≤ 2 ^ 16)

theorem sizesLoop_ok {sizes : List Nat} {r : Run} {rows n k : Nat} (hs : r.piece + k + n ≤ sizes.length) (hn : ∀ j, j < k + n → j * 2 ^ r.shift < rows) :
    Calm (sizesLoop sizes r rows n k) ∧ (sizesLoop sizes r rows n k = ok () → ∀ j, k ≤ j → j < k + n → ∃ size, sizes[r.piece + j]? = some size ∧ min (rows - j * 2 ^ r.shift) (2 ^ r.shift) ≤ size ∧ (r.shift > 0 → size ≤ 2 ^ 16)) := by
  induction n generalizing k with
  | zero => exact ⟨nofun, fun _ j h1 h2 => by omega⟩
  | succ n ih =>
    have hq : sizes[r.piece + k]? = some sizes[r.piece + k] := List.getElem?_eq_getElem (by omega)
    have := hn k (by omega)
    rw [sizesLoop, idx_is hq]
    simp only [ok_then]
    rw [ite_eq_right (by omega)]
    split
    · exact ⟨nofun, nofun⟩
    · next c =>
      obtain ⟨k1, k2⟩ := ih (k := k + 1) (by omega) (fun j hj => hn j (by omega))
      refine ⟨k1, fun h j h1 h2 => ?_⟩
      by_cases e : j = k
      · subst e
        exact ⟨_, hq, by omega, by omega⟩
      · exact k2 h j (by omega) (by omega)

theorem runsSizes_ok {sizes : List Nat} {pieces : Nat} {l : List Run} (hs : sizes.length = pieces)
    (h : ∀ i r s, l[i]? = some r → l[i + 1]? = some s → s.before = r.before + ceilDiv (s.row - r.row) (2 ^ r.shift) ∧ r.piece + ceilDiv (s.row - r.row) (2 ^ r.shift) ≤ pieces) :
    Calm (runsSizes sizes l) ∧ (runsSizes sizes l = ok () → SizesRight sizes l) := by
  induction l with
  | nil => exact ⟨nofun, fun _ i r s hr => by simp at hr⟩
  | cons r l ih =>
    cases l with
    | nil => exact ⟨nofun, fun _ i x y _ hy => by simp at hy⟩
    | cons next l =>
      obtain ⟨b1, b2⟩ := h 0 r next rfl rfl
      have p := Nat.two_pow_pos r.shift
      obtain ⟨c1, k1⟩ := sizesLoop_ok (sizes := sizes) (r := r) (rows := next.row - r.row) (n := next.before - r.before) (k := 0) (by omega) (fun j hj => (ceilDiv_lt p).mp (by omega))
      obtain ⟨c2, k2⟩ := ih fun i x y hx hy => h (i + 1) x y (by simpa using hx) (by simpa using hy)
      rw [runsSizes]
      refine ⟨calm_then c1 fun _ _ => c2, fun e i x y hx hy k hk => ?_⟩
      obtain ⟨u, e1, e2⟩ := then_ok.mp e
      cases i with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq, Nat.zero_add, List.getElem?_cons_succ] at hx hy
        subst hx; subst hy
        exact k1 (by cases u; exact e1) k (Nat.zero_le _) (by have := (ceilDiv_lt p).mpr hk; omega)
      | succ i => exact k2 e2 i x y (by simpa using hx) (by simpa using hy) k hk

/-- A table as `Rows::new` makes it: what `Rows::at` goes by. -/
structure RowsRight (pieces : Nat) (sizes : List Nat) (t : Rows) : Prop where
  right : RunsRight pieces t.runs
  n : t.n = if t.runs.length ≤ 1 then 0 else lastRow t.runs
  marks : t.near.length = ceilDiv t.n (2 ^ t.by_)
  near : ∀ m i, t.near[m]? = some i → Has t.runs i (m * 2 ^ t.by_)
  sizes : SizesRight sizes t.runs

theorem newRows_ok {pieces : Nat} {sizes : List Nat} {l : List Run} (hs : sizes.length = pieces) (h : RunsRight pieces l) : Calm (newRows sizes l) ∧ ∀ t, newRows sizes l = ok t → t.runs = l ∧ RowsRight pieces sizes t := by
  unfold newRows
  cases e : l.getLast? with
  | none =>
    have : l = [] := by simpa using e
    subst this
    refine ⟨nofun, fun t ht => ?_⟩
    cases ht
    exact ⟨rfl, h, rfl, rfl, by simp, fun i r s hr => by simp at hr⟩
  | some last =>
    have ne : 1 ≤ l.length := by cases l with | nil => simp at e | cons => simp
    have hl : lastRow l = last.row := by unfold lastRow; rw [e]
    obtain ⟨c1, k1⟩ := runsSizes_ok hs fun i r s hr hs => ⟨(h.step i r s hr hs).2.2.1, (h.step i r s hr hs).2.2.2.1⟩
    simp only
    have near : ∃ near, nearLoop l (bitsOf (if l.length = 1 then 0 else last.row) - min 12 (bitsOf l.length + 1)) (ceilDiv (if l.length = 1 then 0 else last.row) (2 ^ (bitsOf (if l.length = 1 then 0 else last.row) - min 12 (bitsOf l.length + 1)))) 0 0 = ok near ∧
        near.length = ceilDiv (if l.length = 1 then 0 else last.row) (2 ^ (bitsOf (if l.length = 1 then 0 else last.row) - min 12 (bitsOf l.length + 1))) ∧ ∀ m i, near[m]? = some i → Has l i (m * 2 ^ (bitsOf (if l.length = 1 then 0 else last.row) - min 12 (bitsOf l.length + 1))) := by
      by_cases one : l.length = 1
      · rw [ite_eq_left one]
        refine ⟨[], ?_, by simp [ceilDiv, bitsOf], by simp⟩
        simp [ceilDiv, bitsOf, nearLoop]
      · rw [ite_eq_right one]
        generalize bitsOf last.row - min 12 (bitsOf l.length + 1) = by_
        obtain ⟨near, n1, n2, n3⟩ := nearLoop_is h (by omega) (by_ := by_) (k := ceilDiv last.row (2 ^ by_)) (mark := 0) (at_ := 0) (fun m hm => by rw [Nat.zero_add, hl]; exact (ceilDiv_lt (Nat.two_pow_pos _)).mp hm) (by omega)
          (fun r hr => by rw [h.first r _ hr (List.getElem?_eq_getElem (by omega : 1 < l.length))]; exact Nat.zero_le _)
        exact ⟨near, n1, n2, fun m i hm => by have := n3 m i hm; rwa [Nat.zero_add] at this⟩
    obtain ⟨near, n1, n2, n3⟩ := near
    refine ⟨calm_then c1 fun _ _ => by rw [n1]; nofun, fun t ht => ?_⟩
    obtain ⟨u, e1, ht⟩ := then_ok.mp ht
    rw [n1] at ht
    cases ht
    refine ⟨rfl, h, ?_, n2, n3, k1 (by cases u; exact e1)⟩
    by_cases one : l.length = 1
    · simp only [one, ↓reduceIte, Nat.le_refl]
    · simp only [one, ↓reduceIte]; rw [ite_eq_right (by omega), hl]

theorem someSteps_is {l : List Run} {row i n j : Nat} (hi : Has l i row) (hj : j ≤ i) : ∃ k, someSteps l row n j = ok k ∧ j ≤ k ∧ k ≤ i := by
  induction n generalizing j with
  | zero => exact ⟨j, rfl, Nat.le_refl _, hj⟩
  | succ n ih =>
    have hi' := hi
    obtain ⟨r, s, h1, h2, h3, h4⟩ := hi'
    have il := (List.getElem?_eq_some_iff.mp h2).1
    have hq : l[j + 1]? = some l[j + 1] := List.getElem?_eq_getElem (by omega)
    rw [someSteps, idx_is hq]
    simp only [ok_then]
    split
    · exact ⟨j, rfl, Nat.le_refl _, hj⟩
    · next c =>
      have : j < i := by
        rcases Nat.lt_or_ge j i with g | g
        · exact g
        · have : j = i := by omega
          subst this
          have := Option.some.inj (h2.symm.trans hq)
          rw [← this] at c; omega
      obtain ⟨k, e, k1, k2⟩ := ih (j := j + 1) (by omega)
      exact ⟨k, e, by omega, k2⟩

theorem findIdx_until {α : Type} {l : List α} {p : α → Bool} {k : Nat} (h1 : ∀ j a, j < k → l[j]? = some a → p a = false) (h2 : ∀ a, l[k]? = some a → p a = true) (hk : k ≤ l.length) : l.findIdx p = k := by
  rcases Nat.lt_or_ge k l.length with c | c
  · rw [List.findIdx_eq c]
    exact ⟨h2 _ (List.getElem?_eq_getElem c), fun j hj => h1 j _ hj (List.getElem?_eq_getElem (by omega))⟩
  · have : k = l.length := by omega
    subst this
    rw [List.findIdx_eq_length]
    intro a ha
    obtain ⟨j, hj⟩ := List.getElem?_of_mem ha
    exact h1 j a (List.getElem?_eq_some_iff.mp hj).1 hj

/-- **`Rows::at` finds the run that has the row,** and never panics. -/
theorem runAt_is {pieces : Nat} {sizes : List Nat} {t : Rows} (h : RowsRight pieces sizes t) {row : Nat} (hr : row < t.n) : ∃ i, runAt t row = ok i ∧ Has t.runs i row := by
  have two : 2 ≤ t.runs.length := by
    rcases Nat.lt_or_ge t.runs.length 2 with c | c
    · have := h.n; rw [ite_eq_left (by omega)] at this; omega
    · exact c
  have hn : t.n = lastRow t.runs := by have := h.n; rwa [ite_eq_right (by omega)] at this
  obtain ⟨i, hi⟩ := h.right.has (row := row) (by omega) two
  refine ⟨i, ?_, hi⟩
  have hi' := hi
  obtain ⟨r, s, h1, h2, h3, h4⟩ := hi'
  have il := (List.getElem?_eq_some_iff.mp h2).1
  have p := Nat.two_pow_pos t.by_
  have mark : (row >>> t.by_) * 2 ^ t.by_ ≤ row := by rw [Nat.shiftRight_eq_div_pow]; exact Nat.div_mul_le_self _ _
  have mark2 : row < (row >>> t.by_ + 1) * 2 ^ t.by_ := by rw [Nat.shiftRight_eq_div_pow, Nat.mul_comm]; exact Nat.lt_mul_div_succ _ p
  generalize hm : row >>> t.by_ = m at mark mark2
  have lt : m < t.near.length := by rw [h.marks]; exact (ceilDiv_lt p).mpr (by omega)
  have hq : t.near[m]? = some t.near[m] := List.getElem?_eq_getElem lt
  have hm1 := h.near _ _ hq
  generalize t.near[m] = j at hq hm1
  -- a mark is no later than the row's run, the next one's no earlier
  have before : j ≤ i := by
    obtain ⟨a, b, a1, a2, a3, a4⟩ := hm1
    rcases Nat.lt_or_ge i j with c | c
    · have := (h.right.up (i := i + 1) (j := j) (by omega) h2 a1).1; omega
    · exact c
  have behind : ∀ k, t.near[m + 1]? = some k → i ≤ k := by
    intro k hk
    obtain ⟨a, b, a1, a2, a3, a4⟩ := h.near _ _ hk
    rcases Nat.lt_or_ge k i with c | c
    · have := (h.right.up (i := k + 1) (j := i) (by omega) a2 h1).1; omega
    · exact c
  obtain ⟨k, e, k1, k2⟩ := someSteps_is (n := 4) hi before
  unfold runAt
  rw [hm, idx_is hq]
  simp only [ok_then]
  rw [e]
  simp only [ok_then]
  have hk : t.runs[k + 1]? = some t.runs[k + 1] := List.getElem?_eq_getElem (by omega)
  rw [idx_is hk]
  simp only [ok_then]
  by_cases c : t.runs[k + 1].row ≤ row
  · rw [ite_eq_left c]
    have ki : k < i := by
      rcases Nat.lt_or_ge k i with g | g
      · exact g
      · have : k = i := by omega
        subst this
        have := Option.some.inj (h2.symm.trans hk)
        rw [← this] at c; omega
    -- by halves
    unfold halved
    have ends : ∀ end_, i < end_ → end_ ≤ t.runs.length → ((t.runs.drop k).take (end_ - k)).findIdx (fun r => !decide (r.row ≤ row)) = i - k + 1 := by
      intro end_ e1 e2
      refine findIdx_until (fun j a hj ha => ?_) (fun a ha => ?_) (by simp; omega)
      · rw [List.getElem?_take_of_lt (by omega), List.getElem?_drop] at ha
        have := (h.right.up (i := k + j) (j := i) (by omega) ha h1).1
        simp; omega
      · have hl := (List.getElem?_eq_some_iff.mp ha).1
        simp only [List.length_take, List.length_drop] at hl
        rw [List.getElem?_take_of_lt (by omega), List.getElem?_drop, show k + (i - k + 1) = i + 1 by omega, h2] at ha
        cases ha
        simp; omega
    have both : ∀ end_, i < end_ → end_ ≤ t.runs.length → (if k ≤ end_ ∧ end_ ≤ t.runs.length then (match ((t.runs.drop k).take (end_ - k)).findIdx fun r => !decide (r.row ≤ row) with | 0 => panics | j + 1 => ok (k + j)) else panics) = ok i := by
      intro end_ e1 e2
      rw [ite_eq_left ⟨by omega, e2⟩, ends end_ e1 e2]
      simp only
      congr 1; omega
    cases g : t.near[m + 1]? with
    | none => exact both t.runs.length (by omega) (Nat.le_refl _)
    | some next =>
      have := behind next g
      obtain ⟨a, b, a1, a2, _, _⟩ := h.near _ _ g
      have := (List.getElem?_eq_some_iff.mp a2).1
      exact both (next + 1) (by omega) (by omega)
  · rw [ite_eq_right c]
    have hk0 : t.runs[k]? = some t.runs[k] := List.getElem?_eq_getElem (by omega)
    have := (h.right.up k2 hk0 h1).1
    have same : Has t.runs k row := ⟨_, _, hk0, hk, Nat.le_trans this h3, Nat.lt_of_not_le c⟩
    exact congrArg ok (same.only h.right hi)

/-- Where a row is: the run that has it, and which one of that one's pieces. -/
structure AtRight (l : List Run) (row : Nat) (a : At) (i k : Nat) (r s : Run) : Prop where
  run : l[i]? = some r
  next : l[i + 1]? = some s
  piece : a.piece = r.piece + k
  ordinal : a.ordinal = r.before + k
  first : a.first = r.row + k * 2 ^ r.shift
  rows : a.rows = min (s.row - a.first) (2 ^ r.shift)
  place : a.place = row - a.first
  inside : a.first ≤ row ∧ row < a.first + a.rows ∧ a.first < s.row

/-- **`Rows::at` says where the row is,** and never panics. -/
theorem rowAt_is {pieces : Nat} {sizes : List Nat} {t : Rows} (h : RowsRight pieces sizes t) {row : Nat} (hr : row < t.n) : ∃ a i k r s, rowAt t row = ok a ∧ AtRight t.runs row a i k r s := by
  obtain ⟨i, e, r, s, h1, h2, h3, h4⟩ := runAt_is h hr
  have p := Nat.two_pow_pos r.shift
  have d1 := Nat.div_mul_le_self (row - r.row) (2 ^ r.shift)
  have d2 := Nat.lt_mul_div_succ (row - r.row) p
  rw [Nat.mul_comm, Nat.add_mul] at d2
  refine ⟨_, i, (row - r.row) / 2 ^ r.shift, r, s, by unfold rowAt; rw [e]; simp only [ok_then]; rw [idx_is h1, idx_is h2]; rfl, h1, h2, ?_, ?_, ?_, ?_, rfl, ?_⟩
  · simp only [Nat.shiftRight_eq_div_pow]
  · simp only [Nat.shiftRight_eq_div_pow]
  · simp only [Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq]
  · simp only [Nat.shiftLeft_eq, Nat.one_mul]
  · simp only [Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq, Nat.one_mul]
    omega

/-- What such a place has to be: its piece is one of the file's, one of the table's, has as many rows as it says, and a byte at least for each. -/
theorem AtRight.fits {pieces : Nat} {sizes : List Nat} {t : Rows} (h : RowsRight pieces sizes t) {row : Nat} {a : At} {i k : Nat} {r s : Run} (ha : AtRight t.runs row a i k r s) :
    a.piece < pieces ∧ a.ordinal < pieces ∧ a.place < a.rows ∧ a.first + a.rows ≤ s.row ∧ 0 < a.rows ∧ a.first + a.place = row ∧ ∃ size, sizes[a.piece]? = some size ∧ a.rows ≤ size ∧ (r.shift > 0 → size ≤ 2 ^ 16) := by
  obtain ⟨b1, b2, b3, b4, b5⟩ := h.right.step i r s ha.run ha.next
  have p := Nat.two_pow_pos r.shift
  obtain ⟨c1, c2, c3⟩ := ha.inside
  have hk : k * 2 ^ r.shift < s.row - r.row := by have := ha.first; omega
  have hk' := (ceilDiv_lt p).mpr hk
  obtain ⟨size, d1, d2, d3⟩ := h.sizes i r s ha.run ha.next k hk
  have := ha.piece; have := ha.ordinal; have := ha.first; have := ha.rows; have := ha.place
  refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, size, by rw [ha.piece]; exact d1, by omega, d3⟩

/-- **What's worked out of a piece goes by the piece alone:** two rows of one table with the same piece have the same first row, as many rows, and the same ordinal. (Where each piece is of one run, which `Form::open` checks.) -/
theorem AtRight.same {t : Rows} (one : ∀ i j r s r' s', t.runs[i]? = some r → t.runs[i + 1]? = some s → t.runs[j]? = some r' → t.runs[j + 1]? = some s' →
      ∀ k k', k < ceilDiv (s.row - r.row) (2 ^ r.shift) → k' < ceilDiv (s'.row - r'.row) (2 ^ r'.shift) → r.piece + k = r'.piece + k' → i = j) {x y : Nat} {a b : At} {i k j m : Nat} {r s r' s' : Run} (ha : AtRight t.runs x a i k r s)
    (hb : AtRight t.runs y b j m r' s') (e : a.piece = b.piece) : a.first = b.first ∧ a.rows = b.rows ∧ a.ordinal = b.ordinal := by
  have hk : k < ceilDiv (s.row - r.row) (2 ^ r.shift) := (ceilDiv_lt (Nat.two_pow_pos _)).mpr (by have := ha.first; have := ha.inside; omega)
  have hm : m < ceilDiv (s'.row - r'.row) (2 ^ r'.shift) := (ceilDiv_lt (Nat.two_pow_pos _)).mpr (by have := hb.first; have := hb.inside; omega)
  have ij := one i j r s r' s' ha.run ha.next hb.run hb.next k m hk hm (by rw [← ha.piece, ← hb.piece, e])
  subst ij
  have e1 := ha.run; rw [hb.run] at e1; cases e1
  have e2 := ha.next; rw [hb.next] at e2; cases e2
  have km : k = m := by have := ha.piece; have := hb.piece; omega
  subst km
  have f : a.first = b.first := by rw [ha.first, hb.first]
  exact ⟨f, by rw [ha.rows, hb.rows, f], by rw [ha.ordinal, hb.ordinal]⟩

end RowsOfAFile

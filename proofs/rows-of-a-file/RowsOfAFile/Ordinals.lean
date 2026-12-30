import RowsOfAFile.RunsWritten

/-!
# Each piece is of one run, and which one of its table's it is

The check of all runs in `Form::open`, `Rows::first_of`, and the front's arrays that have an entry for each piece of a table (`Begins`, `Firsts`).
-/

namespace RowsOfAFile

open Out

/-! ## A table's pieces by their ordinals -/

/-- **`Rows::first_of` gives the first row of the table's `ordinal`-th piece,** or nothing where it has no such piece; and never panics. -/
theorem firstOf_is {pieces : Nat} {sizes : List Nat} {t : Rows} (h : RowsRight pieces sizes t) (small : t.n < 2 ^ 32) (ordinal : Nat) :
    (firstOf t ordinal = no ∧ t.pieces ≤ ordinal) ∨ ∃ a i k r s, firstOf t ordinal = ok a ∧ rowAt t a.first = ok a ∧ AtRight t.runs a.first a i k r s ∧ a.ordinal = ordinal ∧ a.place = 0 := by
  unfold firstOf
  cases g : t.runs.findIdx fun r => !decide (r.before ≤ ordinal) with
  | zero =>
    refine .inl ⟨rfl, ?_⟩
    unfold Rows.pieces
    by_cases e : t.runs = []
    · rw [e]; exact Nat.zero_le _
    · have lt : 0 < t.runs.length := by cases h : t.runs with | nil => exact absurd h e | cons => simp
      have h0 : t.runs[0]? = some t.runs[0] := List.getElem?_eq_getElem lt
      have b0 := h.right.before _ h0
      have := List.findIdx_getElem (p := fun r : Run => !decide (r.before ≤ ordinal)) (xs := t.runs) (w := by rw [g]; exact lt)
      simp only [g] at this
      rw [b0] at this; simp at this
  | succ i =>
    simp only
    have il : i < t.runs.length := by have := List.findIdx_le_length (p := fun r : Run => !decide (r.before ≤ ordinal)) (xs := t.runs); omega
    have hr : t.runs[i]? = some t.runs[i] := List.getElem?_eq_getElem il
    have low : t.runs[i].before ≤ ordinal := by
      have := List.not_of_lt_findIdx (p := fun r : Run => !decide (r.before ≤ ordinal)) (xs := t.runs) (i := i) (by omega)
      simpa using this
    rw [idx_is hr]
    simp only [ok_then]
    cases hs : t.runs[i + 1]? with
    | none =>
      refine .inl ⟨rfl, ?_⟩
      have : t.runs.length ≤ i + 1 := List.getElem?_eq_none_iff.mp hs
      unfold Rows.pieces
      rw [List.getLast?_eq_getElem?, show t.runs.length - 1 = i by omega, hr]
      exact low
    | some s =>
      simp only [of_some, ok_then]
      have high : ordinal < s.before := by
        have lt := (List.getElem?_eq_some_iff.mp hs).1
        have := List.findIdx_getElem (p := fun r : Run => !decide (r.before ≤ ordinal)) (xs := t.runs) (w := by omega)
        simp only [g] at this
        have e : t.runs[i + 1] = s := by rw [List.getElem?_eq_getElem lt] at hs; exact Option.some.inj hs
        rw [e] at this
        simpa using this
      obtain ⟨b1, b2, b3, b4, b5⟩ := h.right.step i _ s hr hs
      have p := Nat.two_pow_pos t.runs[i].shift
      have hk := (ceilDiv_lt p).mp (show ordinal - t.runs[i].before < ceilDiv (s.row - t.runs[i].row) (2 ^ t.runs[i].shift) by omega)
      have two : 2 ≤ t.runs.length := by have := (List.getElem?_eq_some_iff.mp hs).1; omega
      have hn : t.n = lastRow t.runs := by have := h.n; rwa [ite_eq_right (by omega)] at this
      have top : s.row ≤ t.n := by
        have hl : t.runs[t.runs.length - 1]? = some t.runs[t.runs.length - 1] := List.getElem?_eq_getElem (by omega)
        have := (h.right.up (i := i + 1) (j := t.runs.length - 1) (by have := (List.getElem?_eq_some_iff.mp hs).1; omega) hs hl).1
        rw [hn]; unfold lastRow
        rw [List.getLast?_eq_getElem?, hl]; exact this
      rw [ite_eq_left (by omega)]
      obtain ⟨a, j, k, r, s', e, ar⟩ := rowAt_is h (row := t.runs[i].row + (ordinal - t.runs[i].before) * 2 ^ t.runs[i].shift) (by omega)
      have hin := ar.inside
      have ij : i = j := Has.only (row := t.runs[i].row + (ordinal - t.runs[i].before) * 2 ^ t.runs[i].shift) h.right ⟨_, _, hr, hs, Nat.le_add_right _ _, by omega⟩
        ⟨_, _, ar.run, ar.next, by have := ar.first; omega, by have := ar.rows; omega⟩
      subst ij
      have e1 := ar.run; rw [hr] at e1; cases e1
      have e2 := ar.next; rw [hs] at e2; cases e2
      -- the same piece of the run
      have hf := ar.first
      have hrows := ar.rows
      have kk : k = ordinal - t.runs[i].before := by
        rcases Nat.lt_trichotomy k (ordinal - t.runs[i].before) with c | c | c
        · have := Nat.mul_le_mul_right (2 ^ t.runs[i].shift) c
          rw [Nat.succ_eq_add_one, Nat.add_mul, Nat.one_mul] at this; omega
        · exact c
        · have := Nat.mul_le_mul_right (2 ^ t.runs[i].shift) c
          rw [Nat.succ_eq_add_one, Nat.add_mul, Nat.one_mul] at this; omega
      subst kk
      refine .inr ⟨a, i, _, _, s, e, by rw [hf]; exact e, by rw [hf]; exact ar, ?_, ?_⟩
      · have := ar.ordinal; omega
      · have := ar.place; omega

/-! ## Each piece is of one run -/

/-- Of each run of a table its first piece, and how many it has: `runs.windows(2)`. -/
def spans : List Run → List (Nat × Nat)
  | r :: s :: l => (r.piece, s.before - r.before) :: spans (s :: l)
  | _ => []

/-- The loop over them in `Form::open`. -/
def oneByOne : (behind : Nat) → List (Nat × Nat) → Out Nat
  | behind, [] => ok behind
  | behind, x :: l => if x.1 ≠ behind then no else oneByOne (behind + x.2) l

/-- The check that each piece is of one run of one table, where the file has so many: `sort_unstable_by_key(|run| run[0].piece)`, and the loop. -/
def eachOnce (pieces : Nat) (tables : List (List Run)) : Out Unit := do
  let behind ← oneByOne 0 ((tables.map spans).flatten.mergeSort fun x y => x.1 ≤ y.1)
  if behind ≠ pieces then no else ok ()

/-- The piece `c` is one of these. -/
def In (c : Nat) (x : Nat × Nat) : Prop := x.1 ≤ c ∧ c < x.1 + x.2

/-- No piece is of both. -/
def Apart (x y : Nat × Nat) : Prop := ∀ c, ¬(In c x ∧ In c y)

theorem mem_spans {l : List Run} {x : Nat × Nat} : x ∈ spans l ↔ ∃ i r s, l[i]? = some r ∧ l[i + 1]? = some s ∧ x = (r.piece, s.before - r.before) := by
  induction l with
  | nil => simp [spans]
  | cons r l ih =>
    cases l with
    | nil => simp [spans]
    | cons s l =>
      simp only [spans, List.mem_cons, ih]
      constructor
      · rintro (e | ⟨i, a, b, h1, h2, h3⟩)
        · exact ⟨0, r, s, rfl, rfl, e⟩
        · exact ⟨i + 1, a, b, by simpa using h1, by simpa using h2, h3⟩
      · rintro ⟨i, a, b, h1, h2, h3⟩
        cases i with
        | zero =>
          simp only [List.getElem?_cons_zero, Option.some.injEq, Nat.zero_add, List.getElem?_cons_succ] at h1 h2
          subst h1; subst h2; exact .inl h3
        | succ i => exact .inr ⟨i, a, b, by simpa using h1, by simpa using h2, h3⟩

theorem oneByOne_calm (behind : Nat) (l : List (Nat × Nat)) : Calm (oneByOne behind l) := by
  induction l generalizing behind with
  | nil => exact calm_ok _
  | cons x l ih => rw [oneByOne]; split; exact calm_no; exact ih _

theorem oneByOne_apart {behind end_ : Nat} {l : List (Nat × Nat)} (h : oneByOne behind l = ok end_) : (∀ x ∈ l, behind ≤ x.1) ∧ l.Pairwise Apart ∧ behind ≤ end_ ∧ ∀ c, behind ≤ c → c < end_ → ∃ x ∈ l, In c x := by
  induction l generalizing behind with
  | nil => cases h; exact ⟨by simp, .nil, Nat.le_refl _, fun c h1 h2 => by omega⟩
  | cons x l ih =>
    rw [oneByOne] at h
    split at h
    · cases h
    · next e =>
      have e : x.1 = behind := by omega
      obtain ⟨h1, h2, h3, h4⟩ := ih h
      refine ⟨fun y hy => ?_, List.pairwise_cons.mpr ⟨fun y hy c hc => ?_, h2⟩, by omega, fun c c1 c2 => ?_⟩
      · rcases List.mem_cons.mp hy with g | g
        · rw [g]; omega
        · have := h1 y g; omega
      · have := h1 y hy
        have := hc.1.2; have := hc.2.1; omega
      · by_cases d : c < behind + x.2
        · exact ⟨x, List.mem_cons_self, by omega, by omega⟩
        · obtain ⟨y, y1, y2⟩ := h4 c (by omega) c2
          exact ⟨y, List.mem_cons_of_mem _ y1, y2⟩

theorem Apart.symm {x y : Nat × Nat} (h : Apart x y) : Apart y x := fun c hc => h c ⟨hc.2, hc.1⟩

/-- **Where the check holds, no piece is of two runs,** of one table or of two, and each is of one. -/
theorem eachOnce_ok {pieces : Nat} {tables : List (List Run)} : Calm (eachOnce pieces tables) ∧ (eachOnce pieces tables = ok () → (tables.map spans).flatten.Pairwise Apart ∧ ∀ c, c < pieces → ∃ x ∈ (tables.map spans).flatten, In c x) := by
  unfold eachOnce
  refine ⟨calm_then (oneByOne_calm _ _) fun _ _ => by split; exact calm_no; exact calm_ok _, fun h => ?_⟩
  obtain ⟨behind, h1, h2⟩ := then_ok.mp h
  split at h2
  · cases h2
  · next e =>
    have e : behind = pieces := by omega
    subst e
    obtain ⟨-, a, -, b⟩ := oneByOne_apart h1
    have perm := List.mergeSort_perm (tables.map spans).flatten fun x y => decide (x.1 ≤ y.1)
    refine ⟨(perm.pairwise_iff fun {x y} h => Apart.symm h).mp a, fun c hc => ?_⟩
    obtain ⟨x, x1, x2⟩ := b c (Nat.zero_le _) hc
    exact ⟨x, perm.mem_iff.mp x1, x2⟩

/-- Pieces that lie apart and leave none out are gone through one by one. -/
theorem oneByOne_all {l : List (Nat × Nat)} {a end_ : Nat} (sorted : l.Pairwise fun x y => x.1 ≤ y.1) (apart : l.Pairwise Apart) (some_ : ∀ x ∈ l, 0 < x.2) (ha : a ≤ end_) (all : ∀ c, (∃ x ∈ l, In c x) ↔ a ≤ c ∧ c < end_) : oneByOne a l = ok end_ := by
  induction l generalizing a with
  | nil =>
    have : a = end_ := by
      rcases Nat.lt_or_ge a end_ with c | c
      · obtain ⟨x, h, _⟩ := (all a).mpr ⟨Nat.le_refl _, c⟩; simp at h
      · omega
    rw [this]; rfl
  | cons x l ih =>
    obtain ⟨s1, s2⟩ := List.pairwise_cons.mp sorted
    obtain ⟨p1, p2⟩ := List.pairwise_cons.mp apart
    obtain ⟨q1, q2⟩ := List.forall_mem_cons.mp some_
    -- the first one begins where the others ended
    have start := (all x.1).mp ⟨x, List.mem_cons_self, Nat.le_refl _, by omega⟩
    have e : x.1 = a := by
      obtain ⟨y, y1, y2, y3⟩ := (all a).mpr ⟨Nat.le_refl _, by omega⟩
      rcases List.mem_cons.mp y1 with g | g
      · rw [g] at y2; omega
      · have := s1 y g; omega
    have fits : a + x.2 ≤ end_ := by
      have := ((all (x.1 + x.2 - 1)).mp ⟨x, List.mem_cons_self, by omega, by omega⟩).2
      omega
    rw [oneByOne, ite_eq_right (by omega)]
    refine ih s2 p2 q2 fits fun c => ⟨fun ⟨y, y1, y2⟩ => ?_, fun ⟨c1, c2⟩ => ?_⟩
    · have g := (all c).mp ⟨y, List.mem_cons_of_mem _ y1, y2⟩
      have := p1 y y1 c
      refine ⟨?_, g.2⟩
      rcases Nat.lt_or_ge c (a + x.2) with d | d
      · exact absurd ⟨⟨by omega, by omega⟩, y2⟩ this
      · exact d
    · obtain ⟨y, y1, y2⟩ := (all c).mpr ⟨by omega, c2⟩
      rcases List.mem_cons.mp y1 with g | g
      · rw [g] at y2; have := y2.2; omega
      · exact ⟨y, g, y2⟩

/-! ## In a file that was written -/

/-- Of the runs of a written table each piece is one of the table's, and each of the table's is one of a run's. -/
theorem spans_written {all : List Piece} {t rows : Nat} {l : List Run} (w : Written all t (runsOf t 0 [] all) rows) (right : RunsRight all.length l) (back : l = [] ∧ runsOf t 0 [] all = [] ∨ ReadBack (runsOf t 0 [] all) rows l) :
    (∀ x ∈ spans l, 0 < x.2) ∧ (spans l).Pairwise Apart ∧ (∀ c, (∃ x ∈ spans l, In c x) ↔ ∃ p, all[c]? = some p ∧ p.table = t) := by
  rcases back with ⟨e1, e2⟩ | back
  · subst e1
    refine ⟨by simp [spans], by simp [spans], fun c => ⟨fun ⟨x, hx, _⟩ => by simp [spans] at hx, fun ⟨p, h1, h2⟩ => ?_⟩⟩
    obtain ⟨i, r, k, h, -⟩ := w.each c p h1 h2
    rw [e2] at h; simp at h
  · -- which pieces a run has
    have its : ∀ i r s, l[i]? = some r → l[i + 1]? = some s → ∀ c, In c (r.piece, s.before - r.before) ↔ ∃ k, k * 2 ^ r.shift < s.row - r.row ∧ c = r.piece + k := by
      intro i r s hr hs c
      obtain ⟨-, -, b, -, -⟩ := right.step i r s hr hs
      have pw := Nat.two_pow_pos r.shift
      constructor
      · rintro ⟨c1, c2⟩
        simp only at c1 c2
        exact ⟨c - r.piece, (ceilDiv_lt pw).mp (by omega), by omega⟩
      · rintro ⟨k, hk, e⟩
        have := (ceilDiv_lt pw).mpr hk
        exact ⟨by simp only; omega, by simp only; omega⟩
    -- they come one behind the other
    have order : ∀ i j r s r', l[i]? = some r → l[i + 1]? = some s → l[j]? = some r' → i < j → j + 1 < l.length → r.piece + (s.before - r.before) ≤ r'.piece := by
      intro i j
      induction j with
      | zero => intro r s r' _ _ _ h; omega
      | succ j ih =>
        intro r s r' hr hs hr' hij hj
        have hq : l[j]? = some l[j] := List.getElem?_eq_getElem (by omega)
        obtain ⟨q, q1, q2, q3, q4, q5⟩ := back.run hq hr'
        have lt : j + 1 < (runsOf t 0 [] all).length := by have := back.len; omega
        have hj' : (runsOf t 0 [] all)[j + 1]? = some (runsOf t 0 [] all)[j + 1] := List.getElem?_eq_getElem lt
        obtain ⟨r'', z1, z2, z3, z4⟩ := back.same (j + 1) _ hj'
        rw [hr'] at z1; cases z1
        have ap := w.apart j q _ q1 hj'
        obtain ⟨-, -, b, -, -⟩ := right.step j _ r' hq hr'
        have : l[j].piece + (r'.before - l[j].before) ≤ r'.piece := by rw [b, q2, z2, q4, q3, z3]; omega
        by_cases c : i = j
        · subst c
          rw [hq] at hr; cases hr
          rw [hr'] at hs; cases hs
          exact this
        · have := ih r s _ hr hs hq (by omega) (by omega)
          omega
    refine ⟨fun x hx => ?_, ?_, fun c => ?_⟩
    · obtain ⟨i, r, s, h1, h2, e⟩ := mem_spans.mp hx
      obtain ⟨b1, -, b, -, -⟩ := right.step i r s h1 h2
      have := ceilDiv_pos (Nat.two_pow_pos r.shift) (a := s.row - r.row) (by omega)
      rw [e]; simp only; omega
    · have at_ : ∀ (m : List Run) (i : Nat) (x : Nat × Nat), (spans m)[i]? = some x → ∃ r s, m[i]? = some r ∧ m[i + 1]? = some s ∧ x = (r.piece, s.before - r.before) := by
        intro m
        induction m with
        | nil => intro i x h; simp [spans] at h
        | cons r m ih =>
          intro i x h
          cases m with
          | nil => simp [spans] at h
          | cons s m =>
            cases i with
            | zero => simp [spans] at h; exact ⟨r, s, rfl, rfl, h.symm⟩
            | succ i =>
              obtain ⟨a, b, h1, h2, h3⟩ := ih i x (by simpa [spans] using h)
              exact ⟨a, b, by simpa using h1, by simpa using h2, h3⟩
      rw [List.pairwise_iff_getElem]
      intro i j hi hj hij
      obtain ⟨r, s, h1, h2, h3⟩ := at_ l i _ (List.getElem?_eq_getElem hi)
      obtain ⟨r', s', g1, g2, g3⟩ := at_ l j _ (List.getElem?_eq_getElem hj)
      have := order i j r s r' h1 h2 g1 hij (List.getElem?_eq_some_iff.mp g2).1
      rw [h3, g3]
      rintro c ⟨⟨_, a2⟩, ⟨b1, _⟩⟩
      simp only at a2 b1
      omega
    · constructor
      · rintro ⟨x, hx, hc⟩
        obtain ⟨i, r, s, h1, h2, e⟩ := mem_spans.mp hx
        rw [e] at hc
        obtain ⟨k, k1, k2⟩ := (its i r s h1 h2 c).mp hc
        obtain ⟨q, q1, q2, q3, q4, q5⟩ := back.run h1 h2
        have := (w.covers i q q1).2.2 k (by rw [← q4, ← q2, ← q5]; exact k1)
        exact ⟨_, by rw [k2, q3]; exact this, rfl⟩
      · rintro ⟨p, h1, h2⟩
        obtain ⟨i, r, k, e1, e2, e3⟩ := w.each c p h1 h2
        obtain ⟨r', z1, z2, z3, z4⟩ := back.same i r e1
        have lt : i + 1 < l.length := by have := back.len; have := (List.getElem?_eq_some_iff.mp e1).1; omega
        have hs : l[i + 1]? = some l[i + 1] := List.getElem?_eq_getElem lt
        exact ⟨_, mem_spans.mpr ⟨i, r', _, z1, hs, rfl⟩, (its i r' _ z1 hs c).mpr ⟨k, by rw [z4, z2, back.behind i _ hs]; exact e2, by rw [z3]; exact e3⟩⟩

/-- **The check holds for a file that was written:** of each table its pieces follow each other, and each piece is of one of these tables. -/
theorem written_once {all : List Piece} {tables : Nat} (rows : Nat → Nat) (runs : Nat → List Run) (h : ∀ t, t < tables → Written all t (runsOf t 0 [] all) (rows t)) (right : ∀ t, t < tables → RunsRight all.length (runs t))
    (back : ∀ t, t < tables → runs t = [] ∧ runsOf t 0 [] all = [] ∨ ReadBack (runsOf t 0 [] all) (rows t) (runs t)) (known : ∀ p ∈ all, p.table < tables) : eachOnce all.length ((List.range tables).map runs) = ok () := by
  have key := fun t ht => spans_written (h t ht) (right t ht) (back t ht)
  have perm := List.mergeSort_perm (((List.range tables).map runs).map spans).flatten fun x y => decide (x.1 ≤ y.1)
  have mem : ∀ x, x ∈ (((List.range tables).map runs).map spans).flatten ↔ ∃ t, t < tables ∧ x ∈ spans (runs t) := by
    intro x
    simp only [List.map_map, List.mem_flatten, List.mem_map, List.mem_range, Function.comp]
    exact ⟨fun ⟨l, ⟨t, h1, h2⟩, h3⟩ => ⟨t, h1, by rw [h2]; exact h3⟩, fun ⟨t, h1, h2⟩ => ⟨_, ⟨t, h1, rfl⟩, h2⟩⟩
  have apart : (((List.range tables).map runs).map spans).flatten.Pairwise Apart := by
    rw [List.pairwise_flatten]
    refine ⟨fun l hl => ?_, ?_⟩
    · simp only [List.map_map, List.mem_map, List.mem_range, Function.comp] at hl
      obtain ⟨t, h1, rfl⟩ := hl
      exact (key t h1).2.1
    · rw [List.map_map, List.pairwise_map]
      refine List.Pairwise.imp_of_mem ?_ (List.nodup_range (n := tables))
      intro t u ht hu ne x hx y hy c hc
      obtain ⟨p, p1, p2⟩ := ((key t (List.mem_range.mp ht)).2.2 c).mp ⟨x, hx, hc.1⟩
      obtain ⟨q, q1, q2⟩ := ((key u (List.mem_range.mp hu)).2.2 c).mp ⟨y, hy, hc.2⟩
      rw [p1] at q1; cases q1
      exact ne (by rw [← p2, ← q2])
  have e := oneByOne_all (l := (((List.range tables).map runs).map spans).flatten.mergeSort fun x y => decide (x.1 ≤ y.1)) (a := 0) (end_ := all.length)
    ((List.pairwise_mergeSort (le := fun x y : Nat × Nat => decide (x.1 ≤ y.1)) (by simp; omega) (by simp; omega) _).imp fun h => by simpa using h)
    ((perm.pairwise_iff fun {x y} h => Apart.symm h).mpr apart)
    (fun x hx => by obtain ⟨t, h1, h2⟩ := (mem x).mp (perm.mem_iff.mp hx); exact (key t h1).1 x h2) (Nat.zero_le _)
    (fun c => ⟨fun ⟨x, hx, hc⟩ => by
      obtain ⟨t, h1, h2⟩ := (mem x).mp (perm.mem_iff.mp hx)
      obtain ⟨p, p1, _⟩ := ((key t h1).2.2 c).mp ⟨x, h2, hc⟩
      exact ⟨Nat.zero_le _, (List.getElem?_eq_some_iff.mp p1).1⟩, fun ⟨_, hc⟩ => by
      have hp : all[c]? = some all[c] := List.getElem?_eq_getElem hc
      have kn := known _ (List.mem_of_getElem? hp)
      obtain ⟨x, h1, h2⟩ := ((key _ kn).2.2 c).mpr ⟨_, hp, rfl⟩
      exact ⟨x, perm.mem_iff.mpr ((mem x).mpr ⟨_, kn, h1⟩), h2⟩⟩)
  unfold eachOnce
  rw [e]
  simp

/-! ## What the front says of each piece of a table -/

/-- `for (i, r) in runs.iter().enumerate()`, and `for from in (r.row..to).step_by(1 << r.shift)`: of each piece of a table its first row, by the runs and the one behind them, which ends where the table ends (`map_or(rows, ..)`). -/
def firstRows : List RunRow → List Nat
  | r :: s :: l => ((List.range (ceilDiv (s.row - r.row) (2 ^ r.shift))).map fun k => r.row + k * 2 ^ r.shift) ++ firstRows (s :: l)
  | _ => []

theorem firstRows_at {pieces : Nat} {rs : List RunRow} {l : List Run} (len : l.length = rs.length) (same : ∀ (i : Nat) (r : RunRow), rs[i]? = some r → ∃ s : Run, l[i]? = some s ∧ s.row = r.row ∧ s.piece = r.piece ∧ s.shift = r.shift)
    (step : ∀ i r s, l[i]? = some r → l[i + 1]? = some s → s.before = r.before + ceilDiv (s.row - r.row) (2 ^ r.shift) ∧ s.before ≤ pieces) {r0 : Run} (h0 : l[0]? = some r0) :
    (∀ i r s k, l[i]? = some r → l[i + 1]? = some s → k < ceilDiv (s.row - r.row) (2 ^ r.shift) → r0.before ≤ r.before ∧ (firstRows rs)[r.before - r0.before + k]? = some (r.row + k * 2 ^ r.shift)) ∧
      ∀ r, l[l.length - 1]? = some r → r0.before ≤ r.before ∧ (firstRows rs).length = r.before - r0.before := by
  induction rs generalizing l r0 with
  | nil => have : l = [] := List.length_eq_zero_iff.mp len
           subst this; simp at h0
  | cons q rs ih =>
    cases rs with
    | nil =>
      have l1 : l.length = 1 := by simpa using len
      refine ⟨fun i r s k _ hs _ => ?_, fun r hr => ?_⟩
      · have := (List.getElem?_eq_some_iff.mp hs).1; omega
      · rw [l1, h0] at hr; cases hr; exact ⟨Nat.le_refl _, by simp [firstRows]⟩
    | cons q' rs =>
      cases l with
      | nil => simp at len
      | cons x l =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at h0; subst h0
        simp only [List.length_cons, Nat.add_right_cancel_iff] at len
        have h1 : l[0]? = some l[0] := List.getElem?_eq_getElem (by omega)
        obtain ⟨b1, _⟩ := step 0 x l[0] rfl (by simp)
        obtain ⟨x', e1, e2, _, e4⟩ := same 0 q rfl
        simp only [List.getElem?_cons_zero, Option.some.injEq] at e1; subst e1
        obtain ⟨y', f1, f2, _, _⟩ := same 1 q' rfl
        have f1' : l[0]? = some y' := by simpa using f1
        rw [h1] at f1'; cases f1'
        obtain ⟨i1, i2⟩ := ih (l := l) (by simpa using len) (fun i r hr => by have := same (i + 1) r (by simpa using hr); simpa using this) (fun i r s hr hs => step (i + 1) r s (by simpa using hr) (by simpa using hs)) h1
        have lenA : ((List.range (ceilDiv (q'.row - q.row) (2 ^ q.shift))).map fun k => q.row + k * 2 ^ q.shift).length = l[0].before - x.before := by
          rw [List.length_map, List.length_range, b1, e2, f2, e4]; omega
        refine ⟨fun i r s k hr hs hk => ?_, fun r hr => ?_⟩
        · cases i with
          | zero =>
            simp only [List.getElem?_cons_zero, Option.some.injEq, Nat.zero_add, List.getElem?_cons_succ] at hr hs
            subst hr
            rw [h1] at hs; cases hs
            refine ⟨Nat.le_refl _, ?_⟩
            have hk' : k < ceilDiv (q'.row - q.row) (2 ^ q.shift) := by rw [← e2, ← f2, ← e4]; exact hk
            rw [firstRows, Nat.sub_self, Nat.zero_add, List.getElem?_append_left (by simpa using hk'), List.getElem?_map, List.getElem?_range hk', e2, e4]
            rfl
          | succ i =>
            obtain ⟨j1, j2⟩ := i1 i r s k (by simpa using hr) (by simpa using hs) hk
            refine ⟨by omega, ?_⟩
            rw [firstRows, List.getElem?_append_right (by omega), lenA, show r.before - x.before + k - (l[0].before - x.before) = r.before - l[0].before + k by omega]
            exact j2
        · have hr' : l[l.length - 1]? = some r := by
            have : (x :: l).length - 1 = l.length - 1 + 1 := by simp; omega
            rw [this] at hr; simpa using hr
          obtain ⟨j1, j2⟩ := i2 r hr'
          refine ⟨by omega, ?_⟩
          rw [firstRows, List.length_append, lenA, j2]; omega

/-- **What the front has for each piece of a table lies where the reader looks for it:** at the piece's ordinal is what goes with its first row, and behind that what goes with the row behind its last one. -/
theorem firstRows_is {all : List Piece} {sizes : List Nat} {rows : Nat} {runs : List RunRow} {T : Rows} (right : RowsRight all.length sizes T) (back : ReadBack runs rows T.runs) (e : RunRow) (he : e.row = rows) {row : Nat} {a : At} {i k : Nat} {r s : Run}
    (ha : AtRight T.runs row a i k r s) : (firstRows (runs ++ [e]))[a.ordinal]? = some a.first ∧ (firstRows (runs ++ [e]) ++ [rows])[a.ordinal + 1]? = some (a.first + a.rows) := by
  have len := back.len
  obtain ⟨x, hx, same⟩ : ∃ x : RunRow, x.row = e.row ∧ ∀ (i : Nat) (r : RunRow), (runs ++ [x])[i]? = some r → ∃ s : Run, T.runs[i]? = some s ∧ s.row = r.row ∧ s.piece = r.piece ∧ s.shift = r.shift := by
    have lt : T.runs.length - 1 < T.runs.length := by omega
    have hl : T.runs[T.runs.length - 1]? = some T.runs[T.runs.length - 1] := List.getElem?_eq_getElem lt
    generalize T.runs[T.runs.length - 1] = z at hl
    refine ⟨⟨e.row, z.piece, z.shift, 0⟩, rfl, fun i r hr => ?_⟩
    rcases getElem?_snoc.mp hr with g | ⟨g, e'⟩
    · exact back.same i r g
    · subst e'
      refine ⟨z, by rw [show i = T.runs.length - 1 by omega]; exact hl, ?_, rfl, rfl⟩
      have ne := back.some_
      have := back.behind (runs.length - 1) z (by rw [← hl]; congr 1; omega)
      unfold rowBehind at this
      rw [List.getElem?_eq_none (by omega)] at this
      rw [this, he]
  -- of the last one only the row matters
  have only : ∀ (rs : List RunRow) (x y : RunRow), x.row = y.row → firstRows (rs ++ [x]) = firstRows (rs ++ [y]) := by
    intro rs x y h
    induction rs with
    | nil => rfl
    | cons r rs ih =>
      cases rs with
      | nil => simp only [List.cons_append, List.nil_append, firstRows, h]
      | cons r' rs => simp only [List.cons_append, firstRows] at ih ⊢; rw [ih]
  have h0 : T.runs[0]? = some T.runs[0] := List.getElem?_eq_getElem (by omega)
  have b0 := right.right.before _ h0
  obtain ⟨f1, f2⟩ := firstRows_at (pieces := all.length) (l := T.runs) (by simp [len]) same (fun i r s hr hs => ⟨(right.right.step i r s hr hs).2.2.1, (right.right.step i r s hr hs).2.2.2.2⟩) h0
  rw [only runs x e hx] at f1 f2
  rw [b0] at f1 f2
  obtain ⟨-, -, b, -, -⟩ := right.right.step i r s ha.run ha.next
  have pw := Nat.two_pow_pos r.shift
  have hf := ha.first
  have hr := ha.rows
  have hin := ha.inside
  have hk := (ceilDiv_lt pw).mpr (show k * 2 ^ r.shift < s.row - r.row by omega)
  have one := (f1 i r s k ha.run ha.next hk).2
  rw [Nat.sub_zero, ← ha.ordinal, ← ha.first] at one
  refine ⟨one, ?_⟩
  by_cases c : k + 1 < ceilDiv (s.row - r.row) (2 ^ r.shift)
  · -- the next one is of the same run
    have two := (f1 i r s (k + 1) ha.run ha.next c).2
    have hc := (ceilDiv_lt pw).mp c
    rw [Nat.add_mul, Nat.one_mul] at hc two
    rw [Nat.sub_zero, ← Nat.add_assoc, ← ha.ordinal] at two
    rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp two).1, two]
    congr 1; omega
  · have last : s.row ≤ r.row + (k + 1) * 2 ^ r.shift := by
      rcases Nat.lt_or_ge ((k + 1) * 2 ^ r.shift) (s.row - r.row) with g | g
      · exact absurd ((ceilDiv_lt pw).mpr g) c
      · omega
    rw [Nat.add_mul, Nat.one_mul] at last
    have e1 : a.first + a.rows = s.row := by omega
    have e2 : a.ordinal + 1 = s.before := by have := ha.ordinal; omega
    rw [e1, e2]
    by_cases d : i + 2 < T.runs.length
    · -- it's the next run's first
      have hu : T.runs[i + 1 + 1]? = some T.runs[i + 2] := List.getElem?_eq_getElem (by omega)
      obtain ⟨u1, _, _, _, _⟩ := right.right.step (i + 1) s _ ha.next hu
      have two := (f1 (i + 1) s _ 0 ha.next hu (ceilDiv_pos (Nat.two_pow_pos _) (by omega))).2
      rw [Nat.sub_zero, Nat.add_zero, Nat.zero_mul, Nat.add_zero] at two
      rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp two).1, two]
    · -- there's none
      have il := (List.getElem?_eq_some_iff.mp ha.next).1
      have il' : i + 1 = T.runs.length - 1 := by omega
      have len2 := (f2 s (by rw [← il']; exact ha.next)).2
      have sr := back.behind i s ha.next
      unfold rowBehind at sr
      rw [List.getElem?_eq_none (by omega)] at sr
      rw [getElem?_snoc]
      exact .inr ⟨by omega, sr.symm⟩

end RowsOfAFile

import RowsOfAFile.RunsRead

/-!
# A row is found again: in a file that was written
-/

namespace RowsOfAFile

open Out

/-- The pieces of the table `t` follow each other from its row `a` to its row `b`, in the file's order, each with no more rows than it may have. What pieces of other tables lie between them doesn't matter. -/
def Follow (t : Nat) : (a : Nat) → List Piece → (b : Nat) → Prop
  | a, [], b => a = b
  | a, p :: ps, b => if p.table = t then p.first = a ∧ p.first < p.last ∧ p.last ≤ p.first + 2 ^ p.shift ∧ p.shift < 32 ∧ Follow t p.last ps b else Follow t a ps b

theorem Follow.append {t a b c : Nat} {ps qs : List Piece} (h : Follow t a ps b) (g : Follow t b qs c) : Follow t a (ps ++ qs) c := by
  induction ps generalizing a with
  | nil => cases h; exact g
  | cons p ps ih =>
    simp only [Follow, List.cons_append] at h ⊢
    split
    · next e => rw [ite_eq_left e] at h; exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, ih h.2.2.2.2⟩
    · next e => rw [ite_eq_right e] at h; exact ih h

theorem Follow.none {t a : Nat} {ps : List Piece} (h : ∀ p ∈ ps, p.table ≠ t) : Follow t a ps a := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    obtain ⟨h1, h2⟩ := List.forall_mem_cons.mp h
    simp only [Follow, h1, ↓reduceIte]
    exact ih h2

/-- **However a stretch of rows is halved, its pieces follow each other.** -/
theorem halves_follow {long : Nat → Nat → Bool} {t g s first last : Nat} (h : first < last) (l : last ≤ first + 2 ^ s) (hs : s < 32) : Follow t first (halves long t g s first last) last ∧ ∀ p ∈ halves long t g s first last, p.table = t := by
  induction s generalizing first last with
  | zero => simp only [halves, Follow, ↓reduceIte, List.mem_singleton, forall_eq, and_true, true_and]; exact ⟨h, by simpa using l, by decide⟩
  | succ s ih =>
    rw [halves]
    split
    · have two : 2 ^ (s + 1) = 2 ^ s + 2 ^ s := by rw [Nat.pow_succ]; omega
      have p := Nat.two_pow_pos s
      obtain ⟨a1, a2⟩ := ih (first := first) (last := min last (first + 2 ^ s)) (by omega) (by omega) (by omega)
      split
      · next c =>
        obtain ⟨b1, b2⟩ := ih (first := first + 2 ^ s) (last := last) c (by omega) (by omega)
        rw [Nat.min_eq_right (by omega)] at a1 a2 ⊢
        exact ⟨a1.append b1, fun p hp => by rcases List.mem_append.mp hp with m | m; exact a2 p m; exact b2 p m⟩
      · rw [Nat.min_eq_left (by omega)] at a1 a2 ⊢
        rw [List.append_nil]; exact ⟨a1, a2⟩
    · simp only [Follow, ↓reduceIte, List.mem_singleton, forall_eq, and_true, true_and]
      exact ⟨h, l, hs⟩

theorem blocks_follow {long : Nat → Nat → Bool} {t g s first last : Nat} (h : first ≤ last) (hs : s < 32) : Follow t first (blocks long t g s first last) last ∧ ∀ p ∈ blocks long t g s first last, p.table = t := by
  induction hn : last - first using Nat.strongRecOn generalizing first with
  | _ n ih =>
    rw [blocks]
    split
    · next c =>
      have p := Nat.two_pow_pos s
      obtain ⟨a1, a2⟩ := halves_follow (long := long) (t := t) (g := g) (s := s) (first := first) (last := min last (first + 2 ^ s)) (by omega) (by omega) hs
      by_cases d : first + 2 ^ s < last
      · obtain ⟨b1, b2⟩ := ih (last - (first + 2 ^ s)) (by omega) (first := first + 2 ^ s) (by omega) rfl
        rw [Nat.min_eq_right (by omega)] at a1 a2 ⊢
        exact ⟨a1.append b1, fun p hp => by rcases List.mem_append.mp hp with m | m; exact a2 p m; exact b2 p m⟩
      · have e : blocks long t g s (first + 2 ^ s) last = [] := by rw [blocks, ite_eq_right d]
        rw [e, List.append_nil]
        rw [Nat.min_eq_left (by omega)] at a1 a2 ⊢
        exact ⟨a1, a2⟩
    · have : first = last := by omega
      subst this
      exact ⟨rfl, by simp⟩

/-- Of each piece that's one of several rows (`shift > 0`) the rows haven't more than 2^16 bytes. -/
theorem halves_short {long : Nat → Nat → Bool} {t g s first last : Nat} : ∀ p ∈ halves long t g s first last, p.shift > 0 → long p.first p.last = false := by
  induction s generalizing first last with
  | zero => simp [halves]
  | succ s ih =>
    rw [halves]
    split
    · intro p hp
      rcases List.mem_append.mp hp with m | m
      · exact ih p m
      · split at m
        · exact ih p m
        · simp at m
    · next c => intro p hp _; simp at hp; subst hp; simpa using c

theorem blocks_short {long : Nat → Nat → Bool} {t g s first last : Nat} : ∀ p ∈ blocks long t g s first last, p.shift > 0 → long p.first p.last = false := by
  induction hn : last - first using Nat.strongRecOn generalizing first with
  | _ n ih =>
    rw [blocks]
    split
    · have := Nat.two_pow_pos s
      intro p hp
      rcases List.mem_append.mp hp with m | m
      · exact halves_short p m
      · exact ih (last - (first + 2 ^ s)) (by omega) rfl p m
    · intro p hp; simp at hp

/-! ## The runs -/

/-- The run `r`, behind which the table goes on with the row `next`, or ends: its `k`-th piece is the file's `r.piece + k`-th. -/
def Covers (all : List Piece) (t : Nat) (r : RunRow) (next : Nat) : Prop :=
  r.row < next ∧ r.shift < 32 ∧ ∀ k, k * 2 ^ r.shift < next - r.row → all[r.piece + k]? = some ⟨t, r.group, r.row + k * 2 ^ r.shift, min next (r.row + (k + 1) * 2 ^ r.shift), r.shift⟩

/-- The row behind the run `i`, where the table ends at `end_`. -/
def rowBehind (runs : List RunRow) (end_ i : Nat) : Nat := match runs[i + 1]? with
  | some s => s.row
  | none => end_

/-- The runs of the table `t`, of whose rows there are `end_` so far, say where its pieces are among all. -/
structure Written (all : List Piece) (t : Nat) (runs : List RunRow) (end_ : Nat) : Prop where
  first : ∀ r, runs[0]? = some r → r.row = 0
  empty : runs = [] → end_ = 0
  covers : ∀ i r, runs[i]? = some r → Covers all t r (rowBehind runs end_ i)
  apart : ∀ i r s, runs[i]? = some r → runs[i + 1]? = some s → r.piece + ceilDiv (s.row - r.row) (2 ^ r.shift) ≤ s.piece
  each : ∀ c p, all[c]? = some p → p.table = t → ∃ i r k, runs[i]? = some r ∧ k * 2 ^ r.shift < rowBehind runs end_ i - r.row ∧ c = r.piece + k

theorem Covers.more {all more : List Piece} {t next : Nat} {r : RunRow} (h : Covers all t r next) : Covers (all ++ more) t r next := by
  refine ⟨h.1, h.2.1, fun k hk => ?_⟩
  have := h.2.2 k hk
  rwa [List.getElem?_append_left (List.getElem?_eq_some_iff.mp this).1]

/-- All of a run's pieces are there. -/
theorem Covers.fits {all : List Piece} {t next : Nat} {r : RunRow} (h : Covers all t r next) : r.piece + ceilDiv (next - r.row) (2 ^ r.shift) ≤ all.length := by
  have p := Nat.two_pow_pos r.shift
  have pos := ceilDiv_pos p (a := next - r.row) (by have := h.1; omega)
  have := h.2.2 (ceilDiv (next - r.row) (2 ^ r.shift) - 1) ((ceilDiv_lt p).mp (by omega))
  have := (List.getElem?_eq_some_iff.mp this).1
  omega

theorem getElem?_snoc {α : Type} {l : List α} {x a : α} {i : Nat} : (l ++ [x])[i]? = some a ↔ l[i]? = some a ∨ (i = l.length ∧ x = a) := by
  by_cases c : i < l.length
  · rw [List.getElem?_append_left c]
    exact ⟨.inl, fun h => by rcases h with h | h; exact h; omega⟩
  · rw [List.getElem?_append_right (by omega)]
    constructor
    · intro h
      cases d : i - l.length with
      | zero => rw [d] at h; simp at h; exact .inr ⟨by omega, h⟩
      | succ n => rw [d] at h; simp at h
    · rintro (h | ⟨h1, h2⟩)
      · have := (List.getElem?_eq_some_iff.mp h).1; omega
      · subst h1; simp [h2]

theorem goesOn_is {count : Nat} {r : RunRow} {p : Piece} : goesOn count r p = true ↔ r.shift = p.shift ∧ r.group = p.group ∧ r.row + (count - r.piece) * 2 ^ p.shift = p.first := by simp [goesOn]

/-- **One piece more of the table:** it goes on with the last run, or begins one. -/
theorem Written.piece {all : List Piece} {runs : List RunRow} {p : Piece} (h : Written all p.table runs p.first) (h1 : p.first < p.last) (h2 : p.last ≤ p.first + 2 ^ p.shift) (h3 : p.shift < 32) :
    Written (all ++ [p]) p.table (addPiece all.length runs p) p.last := by
  have pw := Nat.two_pow_pos p.shift
  have at_ : (all ++ [p])[all.length]? = some p := getElem?_snoc.mpr (.inr ⟨rfl, rfl⟩)
  -- a piece of a new run
  have fresh : Covers (all ++ [p]) p.table (newRun all.length p) p.last := by
    refine ⟨h1, h3, fun k hk => ?_⟩
    have : k = 0 := by
      cases k with
      | zero => rfl
      | succ k =>
        simp only [newRun, Nat.add_mul, Nat.one_mul] at hk; omega
    subst this
    simp only [newRun, Nat.add_zero, Nat.zero_mul, Nat.zero_add, Nat.one_mul]
    rw [at_, Nat.min_eq_left h2]
  have begin_ : ∀ (hl : ∀ r, runs.getLast? = some r → goesOn all.length r p = false), Written (all ++ [p]) p.table (runs ++ [newRun all.length p]) p.last := by
    intro _
    have behind_ : ∀ i r, runs[i]? = some r → rowBehind (runs ++ [newRun all.length p]) p.last i = rowBehind runs p.first i := by
      intro i r hr
      have il := (List.getElem?_eq_some_iff.mp hr).1
      unfold rowBehind
      by_cases c : i + 1 < runs.length
      · rw [List.getElem?_append_left c]
        rw [List.getElem?_eq_getElem c]
      · have e : i + 1 = runs.length := by omega
        rw [e, getElem?_snoc.mpr (.inr ⟨rfl, rfl⟩), List.getElem?_eq_none (Nat.le_refl _)]; rfl
    have own : rowBehind (runs ++ [newRun all.length p]) p.last runs.length = p.last := by unfold rowBehind; rw [List.getElem?_eq_none (by simp)]
    refine ⟨fun r hr => ?_, by simp, fun i r hr => ?_, fun i r s hr hs => ?_, fun c q hc hq => ?_⟩
    · rcases getElem?_snoc.mp hr with g | ⟨g, e⟩
      · exact h.first r g
      · subst e; exact h.empty (List.length_eq_zero_iff.mp g.symm)
    · rcases getElem?_snoc.mp hr with g | ⟨g, e⟩
      · rw [behind_ i r g]; exact (h.covers i r g).more
      · subst e; subst g; rw [own]; exact fresh
    · rcases getElem?_snoc.mp hs with g | ⟨g, e⟩
      · exact h.apart i r s (by have := (List.getElem?_eq_some_iff.mp g).1; rwa [List.getElem?_append_left (by omega)] at hr) g
      · subst e
        have hr' : runs[i]? = some r := by rwa [List.getElem?_append_left (by omega)] at hr
        have := (h.covers i r hr').fits
        unfold rowBehind at this
        rw [List.getElem?_eq_none (by omega)] at this
        exact this
    · rcases getElem?_snoc.mp hc with g | ⟨g, e⟩
      · obtain ⟨i, r, k, e1, e2, e3⟩ := h.each c q g hq
        exact ⟨i, r, k, getElem?_snoc.mpr (.inl e1), by rw [behind_ i r e1]; exact e2, e3⟩
      · refine ⟨runs.length, newRun all.length p, 0, getElem?_snoc.mpr (.inr ⟨rfl, rfl⟩), ?_, by simpa [newRun] using g⟩
        rw [own]; simp only [newRun]; omega
  unfold addPiece
  cases g : runs.getLast? with
  | none => exact begin_ fun r hr => by rw [g] at hr; cases hr
  | some r =>
    simp only
    split
    · next on =>
      obtain ⟨o1, o2, o3⟩ := goesOn_is.mp on
      have ne : 0 < runs.length := by cases runs with | nil => simp at g | cons => simp
      have hr : runs[runs.length - 1]? = some r := by rw [← List.getLast?_eq_getElem?, g]
      have cov := h.covers _ _ hr
      have own : ∀ e, rowBehind runs e (runs.length - 1) = e := fun e => by unfold rowBehind; rw [List.getElem?_eq_none (by omega)]
      rw [own] at cov
      have fits := cov.fits
      have behind_ : ∀ i, i ≠ runs.length - 1 → i < runs.length → rowBehind runs p.last i = rowBehind runs p.first i := by
        intro i h1 h2; unfold rowBehind; rw [List.getElem?_eq_getElem (by omega)]
      -- the piece is the run's next one
      generalize hn : all.length - r.piece = n at o3
      have pos := ceilDiv_pos (Nat.two_pow_pos r.shift) (a := p.first - r.row) (by have := cov.1; omega)
      have cn : r.piece + n = all.length := by omega
      have grown : Covers (all ++ [p]) p.table r p.last := by
        refine ⟨by have := cov.1; omega, cov.2.1, fun k hk => ?_⟩
        rw [o1] at hk ⊢
        by_cases c : k < n
        · have le : (k + 1) * 2 ^ p.shift ≤ n * 2 ^ p.shift := Nat.mul_le_mul_right _ c
          rw [Nat.add_mul, Nat.one_mul] at le
          have := cov.more (more := [p]) |>.2.2 k (by rw [o1]; omega)
          rw [this, o1, Nat.add_mul, Nat.one_mul]
          congr 2; omega
        · have : k = n := by
            rcases Nat.lt_or_ge n k with d | d
            · have le : (n + 1) * 2 ^ p.shift ≤ k * 2 ^ p.shift := Nat.mul_le_mul_right _ d
              rw [Nat.add_mul, Nat.one_mul] at le; omega
            · omega
          subst this
          rw [cn, at_, Nat.add_mul, Nat.one_mul, o2]
          congr 2
          cases p; simp only [Piece.mk.injEq] at *; exact ⟨trivial, trivial, o3.symm, by omega, trivial⟩
      refine ⟨h.first, fun e => by rw [e] at ne; simp at ne, fun i x hx => ?_, h.apart, fun c q hc hq => ?_⟩
      · have il := (List.getElem?_eq_some_iff.mp hx).1
        by_cases d : i = runs.length - 1
        · subst d; rw [hr] at hx; cases hx; rw [own]; exact grown
        · rw [behind_ i d il]; exact (h.covers i x hx).more
      · rcases getElem?_snoc.mp hc with g' | ⟨g', e⟩
        · obtain ⟨i, x, k, e1, e2, e3⟩ := h.each c q g' hq
          refine ⟨i, x, k, e1, ?_, e3⟩
          by_cases d : i = runs.length - 1
          · subst d; rw [own] at e2 ⊢; omega
          · rw [behind_ i d (List.getElem?_eq_some_iff.mp e1).1]; exact e2
        · refine ⟨runs.length - 1, r, n, hr, ?_, by omega⟩
          rw [own, o1]; omega
    · next off => exact begin_ fun x hx => by rw [g] at hx; cases hx; simpa using off

/-- A piece of another table changes nothing. -/
theorem Written.other {all : List Piece} {t e : Nat} {runs : List RunRow} {p : Piece} (h : Written all t runs e) (hp : p.table ≠ t) : Written (all ++ [p]) t runs e := by
  refine ⟨h.first, h.empty, fun i r hr => (h.covers i r hr).more, h.apart, fun c q hc hq => ?_⟩
  rcases getElem?_snoc.mp hc with g | ⟨g, e⟩
  · exact h.each c q g hq
  · subst e; exact absurd hq hp

theorem runsOf_is {t : Nat} {all ps : List Piece} {a b : Nat} {runs : List RunRow} (h : Written all t runs a) (f : Follow t a ps b) : Written (all ++ ps) t (runsOf t all.length runs ps) b := by
  induction ps generalizing all a runs with
  | nil => cases f; simpa [runsOf] using h
  | cons p ps ih =>
    rw [runsOf]
    simp only [Follow] at f
    split
    · next e =>
      rw [ite_eq_left e] at f
      obtain ⟨f1, f2, f3, f4, f5⟩ := f
      subst e; subst f1
      have := ih (h.piece f2 f3 f4) f5
      simpa using this
    · next e =>
      rw [ite_eq_right e] at f
      have := ih (h.other e) f
      simpa using this

/-- What the front says of a table is right, whose pieces follow each other. -/
theorem written {t rows : Nat} {all : List Piece} (h : Follow t 0 all rows) : Written all t (runsOf t 0 [] all) rows := by
  have := runsOf_is (all := []) (runs := []) (t := t) ⟨by simp, fun _ => rfl, by simp, by simp, by simp⟩ h
  simpa using this

/-! ## It passes all checks -/

theorem runsLoop_put {all : List Piece} {t rows : Nat} {runs : List RunRow} {last : RunRow} (few : all.length < 2 ^ 32) (h : Written all t runs rows) (hl : runs.getLast? = some last) :
    ∀ (i : Nat) (rest : List RunRow) (before : Nat), runs.drop i = rest → rest ≠ [] → (∀ r, runs[i]? = some r → before ≤ r.piece) → ∃ l, runsLoop all.length (i = 0) before (rest ++ [endRun rows last]) = ok l := by
  have p := fun r : RunRow => Nat.two_pow_pos r.shift
  -- the run `i` and what's behind it
  have check : ∀ i r, runs[i]? = some r → r.row < rowBehind runs rows i ∧ r.shift < 32 ∧ r.piece + ceilDiv (rowBehind runs rows i - r.row) (2 ^ r.shift) ≤ all.length := fun i r hr => ⟨(h.covers i r hr).1, (h.covers i r hr).2.1, (h.covers i r hr).fits⟩
  intro i rest before e ne hb
  induction rest generalizing i before with
  | nil => exact absurd rfl ne
  | cons r rest ih =>
    have hr : runs[i]? = some r := by have := congrArg (·[0]?) e; simpa using this
    have il := (List.getElem?_eq_some_iff.mp hr).1
    have hb := hb r hr
    obtain ⟨c1, c2, c3⟩ := check i r hr
    have zero : decide (i = 0) = true → r.row = 0 := fun z => by
      have z : i = 0 := by simpa using z
      subst z
      exact h.first r hr
    cases rest with
    | nil =>
      have len : i + 1 = runs.length := by
        have := congrArg List.length e
        simp at this; omega
      have : last = r := by
        have : runs[runs.length - 1]? = some last := by rw [← List.getLast?_eq_getElem?, hl]
        rw [show runs.length - 1 = i by omega, hr] at this
        exact (Option.some.inj this).symm
      subst this
      have b : rowBehind runs rows i = rows := by unfold rowBehind; rw [List.getElem?_eq_none (by omega)]
      rw [b] at c1 c3
      simp only [List.cons_append, List.nil_append, runsLoop, endRun]
      rw [ite_eq_left ⟨c1, c2, zero⟩, ite_eq_right (by simp; omega), ite_eq_left (by omega)]
      exact ⟨_, rfl⟩
    | cons next rest =>
      have e' : runs.drop (i + 1) = next :: rest := by
        have := congrArg (List.drop 1) e
        rwa [List.drop_drop, List.drop_succ_cons, List.drop_zero] at this
      have hs : runs[i + 1]? = some next := by have := congrArg (·[0]?) e'; simpa using this
      have b : rowBehind runs rows i = next.row := by unfold rowBehind; rw [hs]
      rw [b] at c1 c3
      have ap := h.apart i r next hr hs
      obtain ⟨l, el⟩ := ih (i + 1) (before + ceilDiv (next.row - r.row) (2 ^ r.shift)) e' (by simp) (fun x hx => by rw [hs] at hx; cases hx; omega)
      simp only [List.cons_append, runsLoop]
      rw [ite_eq_left ⟨c1, c2, zero⟩, ite_eq_right (by simp; omega), ite_eq_left (by omega)]
      rw [show decide (i + 1 = 0) = false by simp] at el
      simp only [List.cons_append] at el
      rw [el]
      exact ⟨_, rfl⟩

/-- How many bytes each piece has unpacked, as the writer makes them: one for each row at least, and no more than 2^16 for more than one row. -/
def Sized (sizes : List Nat) (all : List Piece) : Prop := sizes.length = all.length ∧ ∀ (c : Nat) (p : Piece) (size : Nat), all[c]? = some p → sizes[c]? = some size → p.last - p.first ≤ size ∧ (p.shift > 0 → size ≤ 2 ^ 16)

/-- What the reader has of the runs `runs` of a table with so many rows: each one's row, piece and shift, and one more, which ends where the table ends. -/
structure ReadBack (runs : List RunRow) (rows : Nat) (l : List Run) : Prop where
  some_ : 0 < runs.length
  len : l.length = runs.length + 1
  same : ∀ (i : Nat) (r : RunRow), runs[i]? = some r → ∃ s : Run, l[i]? = some s ∧ s.row = r.row ∧ s.piece = r.piece ∧ s.shift = r.shift
  behind : ∀ (i : Nat) (s : Run), l[i + 1]? = some s → s.row = rowBehind runs rows i

theorem ReadBack.run {runs : List RunRow} {rows : Nat} {l : List Run} (h : ReadBack runs rows l) {i : Nat} {r s : Run} (hr : l[i]? = some r) (hs : l[i + 1]? = some s) :
    ∃ q : RunRow, runs[i]? = some q ∧ r.row = q.row ∧ r.piece = q.piece ∧ r.shift = q.shift ∧ s.row = rowBehind runs rows i := by
  have il := (List.getElem?_eq_some_iff.mp hs).1
  have := h.len
  have hq : runs[i]? = some runs[i] := List.getElem?_eq_getElem (by omega)
  obtain ⟨r', e1, e2, e3, e4⟩ := h.same i _ hq
  rw [hr] at e1; cases e1
  exact ⟨_, hq, e2, e3, e4, h.behind i s hs⟩

theorem sizes_put {all : List Piece} {sizes : List Nat} {t rows : Nat} {runs : List RunRow} (h : Written all t runs rows) (hs : Sized sizes all) {l : List Run} (back : ReadBack runs rows l) : SizesRight sizes l := by
  intro i r s hr hs' k hk
  obtain ⟨q, hq, e2, e3, e4, sr⟩ := back.run hr hs'
  have cov := (h.covers i _ hq).2.2 k (by rw [← e2, ← e4, ← sr]; exact hk)
  obtain ⟨size, hz⟩ : ∃ size, sizes[r.piece + k]? = some size := ⟨_, List.getElem?_eq_getElem (by rw [hs.1, e3]; exact (List.getElem?_eq_some_iff.mp cov).1)⟩
  obtain ⟨z1, z2⟩ := hs.2 (r.piece + k) _ size (by rw [e3]; exact cov) hz
  refine ⟨size, hz, ?_, fun g => z2 (by rw [← e4]; exact g)⟩
  simp only at z1
  rw [← e2, ← e4, ← sr, Nat.add_mul, Nat.one_mul] at z1
  omega

/-- The front's runs of a table that was written pass the reader's checks, and say to him what they said to the writer. -/
theorem written_runs {all : List Piece} {t rows : Nat} (w : Written all t (runsOf t 0 [] all) rows) (few : all.length < 2 ^ 32) (small : rows < 2 ^ 32) :
    (runsOf t 0 [] all = [] ∧ putRuns t rows all = []) ∨ ∃ l, runsLoop all.length true 0 (putRuns t rows all) = ok l ∧ RunsRight all.length l ∧ ReadBack (runsOf t 0 [] all) rows l := by
  unfold putRuns
  generalize runsOf t 0 [] all = runs at w
  cases hl : runs.getLast? with
  | none => exact .inl ⟨by simpa using hl, rfl⟩
  | some last =>
    have ne : 0 < runs.length := by cases runs with | nil => simp at hl | cons => simp
    obtain ⟨l, el⟩ := runsLoop_put few w hl 0 runs 0 rfl (by intro e; rw [e] at ne; simp at ne) (fun r _ => Nat.zero_le _)
    simp only [decide_true] at el
    have up : ∀ (i : Nat) (r : RunRow), runs[i]? = some r → r.row < rows := by
      intro i r hr
      -- each run's row is below the end
      have il := (List.getElem?_eq_some_iff.mp hr).1
      induction hn : runs.length - 1 - i generalizing i r with
      | zero =>
        have := (w.covers i r hr).1
        unfold rowBehind at this
        rwa [List.getElem?_eq_none (by omega)] at this
      | succ n ih =>
        have hq : runs[i + 1]? = some runs[i + 1] := List.getElem?_eq_getElem (by omega)
        have := (w.covers i r hr).1
        unfold rowBehind at this
        rw [hq] at this
        simp only at this
        have := ih (i + 1) _ hq (by omega) (by omega)
        omega
    have rowsSmall : ∀ r ∈ runs ++ [endRun rows last], RunRow.row r < 2 ^ 32 := by
      intro r hr
      rcases List.mem_append.mp hr with m | m
      · obtain ⟨i, hi⟩ := List.getElem?_of_mem m
        have := up i r hi; omega
      · simp at m; subst m; exact small
    obtain ⟨len, its, -, -, -, -⟩ := (runsLoop_ok rowsSmall true 0).2 l el
    simp only [List.length_append, List.length_singleton] at len
    have its' : ∀ (i : Nat) (r : RunRow), runs[i]? = some r → ∃ s : Run, l[i]? = some s ∧ s.row = r.row ∧ s.piece = r.piece ∧ s.shift = r.shift := fun i r hr =>
      its i r (by rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp hr).1]; exact hr)
    refine .inr ⟨l, el, runsRight rowsSmall el, ne, len, its', fun i s hs' => ?_⟩
    have il := (List.getElem?_eq_some_iff.mp hs').1
    unfold rowBehind
    by_cases c : i + 1 < runs.length
    · obtain ⟨s', e1, e2, -, -⟩ := its' (i + 1) _ (List.getElem?_eq_getElem c)
      rw [hs'] at e1; cases e1
      rw [List.getElem?_eq_getElem c]; exact e2
    · obtain ⟨s', e1, e2, -, -⟩ := its runs.length (endRun rows last) (getElem?_snoc.mpr (.inr ⟨rfl, rfl⟩))
      have : i + 1 = runs.length := by omega
      rw [this, e1] at hs'; cases hs'
      rw [List.getElem?_eq_none (by omega)]; exact e2

/-- A table of whose pieces there are none is empty. -/
def noRows : Rows := ⟨0, [], [], 0⟩

theorem noRows_right (pieces : Nat) (sizes : List Nat) : RowsRight pieces sizes noRows := ⟨⟨by simp [noRows], by simp [noRows], by simp [noRows], by simp [noRows]⟩, rfl, rfl, by simp [noRows], fun i r s hr => by simp [noRows] at hr⟩

/-- **Whoever asks for a row of a table that was written gets the piece that has it,** and its place there. The table's pieces follow each other from its first row to its last, however they're cut, and whatever lies between them. -/
theorem written_are_found {all : List Piece} {sizes : List Nat} {t rows : Nat} (h : Follow t 0 all rows) (few : all.length < 2 ^ 32) (small : rows < 2 ^ 32) (hs : Sized sizes all) :
    ∃ l T, runsLoop all.length true 0 (putRuns t rows all) = ok l ∧ newRows sizes l = ok T ∧ T.runs = l ∧ RowsRight all.length sizes T ∧ T.n = rows ∧ (l = [] ∧ runsOf t 0 [] all = [] ∨ ReadBack (runsOf t 0 [] all) rows l) ∧
      ∀ row, row < rows → ∃ a p i k r s, rowAt T row = ok a ∧ AtRight T.runs row a i k r s ∧ all[a.piece]? = some p ∧ p.table = t ∧ p.first = a.first ∧ p.last = a.first + a.rows ∧ a.first + a.place = row := by
  have w := written h
  rcases written_runs w few small with ⟨e1, e2⟩ | ⟨l, el, right, back⟩
  · have := w.empty e1
    subst this
    exact ⟨[], noRows, by rw [e2]; rfl, rfl, rfl, noRows_right _ _, rfl, .inl ⟨rfl, e1⟩, fun row hr => absurd hr (Nat.not_lt_zero _)⟩
  · generalize runsOf t 0 [] all = runs at w back
    have len := back.len
    have ne := back.some_
    have sized := sizes_put w hs back
    obtain ⟨calm, k⟩ := newRows_ok hs.1 right
    have g : l.getLast? = some l[l.length - 1] := by rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega)]
    -- the check of the lengths holds
    have loop : ∀ (r : Run) (n k rows : Nat), (∀ j, k ≤ j → j < k + n → ∃ size, sizes[r.piece + j]? = some size ∧ min (rows - j * 2 ^ r.shift) (2 ^ r.shift) ≤ size ∧ (r.shift > 0 → size ≤ 2 ^ 16)) → (∀ j, j < k + n → j * 2 ^ r.shift < rows) → sizesLoop sizes r rows n k = ok () := by
      intro r n
      induction n with
      | zero => intro k rows _ _; rfl
      | succ n ih =>
        intro k rows hj hr
        obtain ⟨size, z1, z2, z3⟩ := hj k (Nat.le_refl _) (by omega)
        have := hr k (by omega)
        rw [sizesLoop, idx_is z1]
        simp only [ok_then]
        rw [ite_eq_right (by omega), ite_eq_right (by omega)]
        exact ih (k + 1) rows (fun j h1 h2 => hj j (by omega) (by omega)) (fun j hj => hr j (by omega))
    have loops : ∀ (m : List Run), (∀ i r s, m[i]? = some r → m[i + 1]? = some s → s.before = r.before + ceilDiv (s.row - r.row) (2 ^ r.shift)) → SizesRight sizes m → runsSizes sizes m = ok () := by
      intro m
      induction m with
      | nil => intro _ _; rfl
      | cons r m ih =>
        intro hb hz
        cases m with
        | nil => rfl
        | cons next m =>
          rw [runsSizes]
          have b := hb 0 r next rfl rfl
          have pw := Nat.two_pow_pos r.shift
          rw [loop r (next.before - r.before) 0 (next.row - r.row) (fun j _ hj => hz 0 r next rfl rfl j ((ceilDiv_lt pw).mp (by omega))) (fun j hj => (ceilDiv_lt pw).mp (by omega))]
          exact ih (fun i x y hx hy => hb (i + 1) x y (by simpa using hx) (by simpa using hy)) (fun i x y hx hy => hz (i + 1) x y (by simpa using hx) (by simpa using hy))
    have e := loops l (fun i r s hr hs => (right.step i r s hr hs).2.2.1) sized
    have ok_ : ∃ T, newRows sizes l = ok T := by
      unfold newRows
      rw [g]
      simp only
      rw [e]
      simp only [ok_then]
      rw [ite_eq_right (by omega)]
      obtain ⟨near, n1, -⟩ := nearLoop_is right (by omega) (by_ := bitsOf l[l.length - 1].row - min 12 (bitsOf l.length + 1)) (k := ceilDiv l[l.length - 1].row (2 ^ (bitsOf l[l.length - 1].row - min 12 (bitsOf l.length + 1)))) (mark := 0) (at_ := 0)
        (fun m hm => by unfold lastRow; rw [g, Nat.zero_add]; exact (ceilDiv_lt (Nat.two_pow_pos _)).mp hm) (by omega) (fun r hr => by rw [right.first r _ hr (List.getElem?_eq_getElem (by omega : 1 < l.length))]; exact Nat.zero_le _)
      rw [n1]
      exact ⟨_, rfl⟩
    obtain ⟨T, eT⟩ := ok_
    obtain ⟨t1, t2⟩ := k T eT
    subst t1
    have n : T.n = rows := by
      have := t2.n
      rw [ite_eq_right (by omega)] at this
      rw [this]
      unfold lastRow
      rw [g]
      have := back.behind (runs.length - 1) T.runs[T.runs.length - 1] (by rw [← List.getElem?_eq_getElem (by omega)]; congr 1; omega)
      unfold rowBehind at this
      rwa [List.getElem?_eq_none (by omega)] at this
    refine ⟨T.runs, T, el, eT, rfl, t2, n, .inr back, fun row hr => ?_⟩
    obtain ⟨a, i, k, r, s, e, ar⟩ := rowAt_is t2 (row := row) (by omega)
    obtain ⟨q, hq, e2, e3, e4, sr⟩ := back.run ar.run ar.next
    have hf := ar.first
    have hin := ar.inside
    have cov := (w.covers i _ hq).2.2 k (by rw [← e2, ← e4, ← sr]; omega)
    refine ⟨a, _, i, k, r, s, e, ar, by rw [ar.piece, e3]; exact cov, rfl, ?_, ?_, ?_⟩
    · simp only [← e2, ← e4]; exact hf.symm
    · simp only [← e2, ← e4, ← sr]
      rw [ar.rows, hf, Nat.add_mul, Nat.one_mul]; omega
    · have := ar.place; omega

end RowsOfAFile

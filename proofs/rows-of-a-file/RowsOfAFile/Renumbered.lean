import RowsOfAFile.Order

/-!
# The rows under their new numbers

`Renumbered` (`source.rs`): the file's row `i` is the row that got the number `i`, with the new numbers of what it refers to.
-/

namespace RowsOfAFile

open Out

/-- `Renumbered::new`: `UNASKED` where a row has no number. -/
def Order.at_ (o : Order) (s : Spot) : Nat := (o.new s).getD (2 ^ 32 - 1)

/-- The rows that the writer is given: `Renumbered::{str, name, level, levels, expr, nat, mdata, syntax, value, list}` and `count`. (The writer asks for no row from `count` on.) -/
def Raw.renumbered (p : Raw) (o : Order) : Raw where
  count := fun t => (o.old t).length
  row := fun t i => if i ≥ (o.old t).length then no else do
    let r ← idx (o.old t) i
    ok ((← p.row t r).renumber o.at_)

theorem Order.at_is {o : Order} {s : Spot} {i : Nat} (e : o.new s = some i) : o.at_ s = i := by unfold Order.at_; rw [e]; rfl

/-- **Each number that a row got is that of the same row in the file,** with new numbers in it. -/
theorem renumbered_is {p : Raw} {o : Order} (g : o.Good p) {t r i : Nat} (e : o.new (t, r) = some i) : ∃ x, p.row t r = ok x ∧ i < (o.old t).length ∧ (p.renumbered o).row t i = ok (x.renumber o.at_) := by
  obtain ⟨x, h, -⟩ := g.row t r i e
  have at_ := (g.fit t r i).mp e
  have lt := (List.getElem?_eq_some_iff.mp at_).1
  refine ⟨x, h, lt, ?_⟩
  unfold Raw.renumbered
  simp only
  rw [ite_eq_right (by omega), idx_is at_]
  simp only [ok_then]
  rw [h]; rfl

/-- **Each row of the file is one of those that were there,** with the new numbers of its parts. -/
theorem renumbered_from {p : Raw} {o : Order} (g : o.Good p) {t i : Nat} {y : RawRow} (e : (p.renumbered o).row t i = ok y) : ∃ r x, o.new (t, r) = some i ∧ p.row t r = ok x ∧ y = x.renumber o.at_ := by
  unfold Raw.renumbered at e
  simp only at e
  split at e
  · cases e
  · next lt =>
    have at_ : (o.old t)[i]? = some (o.old t)[i] := List.getElem?_eq_getElem (by omega)
    rw [idx_is at_] at e
    simp only [ok_then] at e
    obtain ⟨x, h, e⟩ := then_ok.mp e
    cases e
    exact ⟨_, x, (g.fit _ _ _).mpr at_, h, rfl⟩

/-- **The file's rows can all be read, each number in them is that of one of them, and what's of a row's own table comes before it.** -/
theorem renumbered_checked {p : Raw} (h : p.Checked) {o : Order} (g : o.Good p) : (p.renumbered o).Checked ∧ ∀ t i, i < (p.renumbered o).count t → ∃ x, (p.renumbered o).row t i = ok x := by
  have all : ∀ t i, i < (p.renumbered o).count t → ∃ x, (p.renumbered o).row t i = ok x := fun t i lt => by
    have at_ : (o.old t)[i]? = some (o.old t)[i] := List.getElem?_eq_getElem lt
    obtain ⟨x, -, -, e⟩ := renumbered_is g ((g.fit _ _ _).mpr at_)
    exact ⟨_, e⟩
  refine ⟨⟨fun t i => ?_, fun t i y e => ?_, fun t i y e s hs => ?_, fun t i y e s hs c => ?_⟩, all⟩
  · rcases Nat.lt_or_ge i ((p.renumbered o).count t) with lt | ge
    · obtain ⟨x, e⟩ := all t i lt; rw [e]; exact calm_ok _
    · have : (o.old t).length ≤ i := ge
      unfold Raw.renumbered; simp only; rw [ite_eq_left this]; exact calm_no
  · obtain ⟨r, x, e1, e2, rfl⟩ := renumbered_from g e
    refine ⟨(renumbered_is g e1).choose_spec.2.1, ?_⟩
    rw [table_renumber]
    exact (h.its _ _ _ e2).2
  · obtain ⟨r, x, e1, e2, rfl⟩ := renumbered_from g e
    rw [refers_renumber] at hs
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hs
    obtain ⟨x', e3, parts⟩ := g.row _ _ _ e1
    rw [e2] at e3; cases e3
    obtain ⟨k, hk, -⟩ := parts q hq
    show o.at_ q < (o.old q.1).length
    rw [Order.at_is hk]
    exact (List.getElem?_eq_some_iff.mp ((g.fit _ _ _).mp hk)).1
  · obtain ⟨r, x, e1, e2, rfl⟩ := renumbered_from g e
    rw [refers_renumber] at hs
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hs
    obtain ⟨x', e3, parts⟩ := g.row _ _ _ e1
    rw [e2] at e3; cases e3
    obtain ⟨k, hk, lt⟩ := parts q hq
    show o.at_ q < i
    rw [Order.at_is hk]
    exact lt c

/-! ## What hangs from a row -/

/-- A row, and the same of each row that it refers to: a term, a name, a value, without any number of a row. -/
inductive Tree where
  | node (bare : RawRow) (parts : List Tree)

/-- What hangs from the row `s`. -/
inductive Hangs (p : Raw) : Spot → Tree → Prop where
  | node {s : Spot} {x : RawRow} {l : List Tree} (row : p.row s.1 s.2 = ok x) (count : l.length = x.refers.length) (each : ∀ (i : Nat) (q : Spot) (t : Tree), x.refers[i]? = some q → l[i]? = some t → Hangs p q t) : Hangs p s (.node x.bare l)

/-- It's one. -/
theorem hangs_only {p : Raw} {s : Spot} {a b : Tree} (h : Hangs p s a) (h' : Hangs p s b) : a = b := by
  induction h generalizing b with
  | @node s x l row count each ih =>
    cases h' with
    | @node _ x' l' row' count' each' =>
      rw [row] at row'; cases row'
      congr 1
      apply List.ext_getElem?
      intro i
      rcases Nat.lt_or_ge i l.length with lt | ge
      · have lt' : i < l'.length := by omega
        have lx : i < x.refers.length := by omega
        have ha := List.getElem?_eq_getElem lt
        have hb := List.getElem?_eq_getElem lt'
        have hq := List.getElem?_eq_getElem lx
        rw [ha, hb, ih i _ _ hq ha (each' i _ _ hq hb)]
      · rw [List.getElem?_eq_none ge, List.getElem?_eq_none (by omega)]

theorem trees_of {p : Raw} (l : List Spot) (h : ∀ q ∈ l, ∃ t, Hangs p q t) : ∃ ts : List Tree, ts.length = l.length ∧ ∀ (i : Nat) (q : Spot) (t : Tree), l[i]? = some q → ts[i]? = some t → Hangs p q t := by
  induction l with
  | nil => exact ⟨[], rfl, by simp⟩
  | cons q l ih =>
    obtain ⟨t, ht⟩ := h q (List.mem_cons_self ..)
    obtain ⟨ts, len, each⟩ := ih fun q hq => h q (List.mem_cons_of_mem _ hq)
    refine ⟨t :: ts, by simp [len], fun i q' t' h1 h2 => ?_⟩
    cases i with
    | zero => simp at h1 h2; subst h1; subst h2; exact ht
    | succ i => exact each i q' t' (by simpa using h1) (by simpa using h2)

/-- Something hangs from each row where all rows can be read. -/
theorem hangs_some {p : Raw} (h : p.Checked) (all : ∀ t i, i < p.count t → ∃ x, p.row t i = ok x) (s : Spot) (there : s.2 < p.count s.1) : ∃ t, Hangs p s t := by
  obtain ⟨x, e⟩ := all s.1 s.2 there
  obtain ⟨-, its⟩ := h.its _ _ x e
  obtain ⟨ts, len, each⟩ := trees_of (p := p) x.refers fun q hq => by
    have low : rankOf q.1 < rankOf s.1 ∨ rankOf q.1 = rankOf s.1 ∧ q.2 < s.2 := by
      rcases refers_down q hq with c | c
      · rw [its] at c; exact .inr ⟨by rw [c], h.before _ _ x e q hq c⟩
      · rw [its] at c; exact .inl c
    exact hangs_some h all q (h.there _ _ x e q hq)
  exact ⟨_, .node e len each⟩
termination_by (rankOf s.1, s.2)
decreasing_by
  rcases low with c | ⟨c, d⟩
  · exact Prod.Lex.left _ _ c
  · rw [c]; exact Prod.Lex.right _ d

/-- **What hangs from a row in the file is what hung from it before:** the same term, the same name, the same value. -/
theorem same_tree {p : Raw} {o : Order} (g : o.Good p) {s : Spot} {i : Nat} (e : o.new s = some i) (t : Tree) : Hangs (p.renumbered o) (s.1, i) t ↔ Hangs p s t := by
  constructor
  · intro h
    generalize hs : ((s.1, i) : Spot) = q at h
    induction h generalizing s i with
    | node row count each ih =>
      subst hs
      obtain ⟨x, e1, -, e2⟩ := renumbered_is g (t := s.1) (r := s.2) e
      rw [e2] at row; cases row
      rw [bare_renumber]
      rw [refers_renumber] at count ih
      refine .node e1 (by simpa using count) fun j q t hq ht => ?_
      obtain ⟨x', e3, parts⟩ := g.row s.1 s.2 i e
      rw [e1] at e3; cases e3
      obtain ⟨k, hk, -⟩ := parts q (List.mem_of_getElem? hq)
      exact ih j (to o.at_ q) t (by rw [List.getElem?_map, hq]; rfl) ht hk (by rw [to, Order.at_is hk])
  · intro h
    induction h generalizing i with
    | @node s x l row count each ih =>
      obtain ⟨x', e1, -, e2⟩ := renumbered_is g (t := s.1) (r := s.2) e
      rw [row] at e1; cases e1
      rw [← bare_renumber o.at_]
      refine .node e2 (by rw [refers_renumber]; simpa using count) fun j q t hq ht => ?_
      rw [refers_renumber, List.getElem?_map] at hq
      obtain ⟨q', hq', rfl⟩ := Option.map_eq_some_iff.mp hq
      obtain ⟨x', e3, parts⟩ := g.row s.1 s.2 i e
      rw [row] at e3; cases e3
      obtain ⟨k, hk, -⟩ := parts q' (List.mem_of_getElem? hq')
      rw [to, Order.at_is hk]
      exact ih j q' t hq' ht hk

end RowsOfAFile

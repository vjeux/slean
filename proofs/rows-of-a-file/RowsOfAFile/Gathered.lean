import RowsOfAFile.Given

/-!
# Where a library's rows come from

`merge.rs` reads the modules' own files one after the other and puts their rows into one table of each kind (`form/gathered.rs`): a row that's there already is the one that's there, and each number in a row is the one that its row got. What's proved here: these tables are such as the order asks for
(`Raw.Checked`), whatever is in the files, and what hangs from a row of a file hangs from the row that it became.
-/

namespace RowsOfAFile

open Out

/-! ## The tables -/

/-- `Gathered`: of each table its rows. -/
abbrev Tables := Nat → List RawRow

/-- `Builder::intern_…`, `Exprs::intern`, `ValueTable::intern`, `ListTable::intern`: the row that has this content, or a new one behind the others. An error where its number would be that of no row (`Most`; a store ends the process some way before that), or where something else has no room there (`Error::Full`; `full` says when, which nothing goes
by). -/
def intern (full : Tables → RawRow → Bool) (a : Tables) (x : RawRow) : Out (Nat × Tables) :=
  match (a x.table).idxOf? x with
  | some r => ok (r, a)
  | none => if NONE ≤ (a x.table).length ∨ full a x = true then no else ok ((a x.table).length, fun t => if t = x.table then a t ++ [x] else a t)

/-- `Map`, `TermMap`: of each table of the file which row each of its rows became, as far as they were added. -/
abbrev Became := Nat → List Nat

/-- Whether the row is there by now: `Known::at` and `Map::{name, expr, value, list, reference}` give an error where it isn't. -/
def Became.has (m : Became) (s : Spot) : Bool := decide (s.2 < (m s.1).length)

/-- Whether all that a row refers to is there: else `name_in`, `level_in`, …, `reference` give an error. -/
def Became.knows (m : Became) (x : RawRow) : Bool := x.refers.all m.has

/-- The number that a row became; 0 stands for one that isn't there, which is asked before. -/
def Became.at_ (m : Became) (s : Spot) : Nat := ((m s.1)[s.2]?).getD 0

/-- One row of a file added: read, its numbers made those of the tables, and put there. -/
def addRow (full : Tables → RawRow → Bool) (p : Raw) (t r : Nat) (s : Became × Tables) : Out (Became × Tables) := do
  let x ← p.row t r
  let _ ← when (s.1.knows x)
  let (n, a) ← intern full s.2 (x.renumber s.1.at_)
  ok (fun u => if u = t then s.1 t ++ [n] else s.1 u, a)

/-- `for r in 0..n`. -/
def addRows (full : Tables → RawRow → Bool) (p : Raw) (t : Nat) : (n : Nat) → Became × Tables → Out (Became × Tables)
  | 0, s => ok s
  | n + 1, s => do addRow full p t n (← addRows full p t n s)

/-- In which order the tables are gone through: `thaw_but_exprs` (strings, names, levels, lists of levels, numbers, syntax, metadata), then the expressions, the values and the lists of names. -/
def ADDED : List Nat := [1, 0, 2, 3, 5, 7, 6, 4, 8, 9]

/-- `Gathered::add`. -/
def addFile (full : Tables → RawRow → Bool) (p : Raw) (a : Tables) : Out (Became × Tables) := ADDED.foldlM (fun s t => addRows full p t (p.count t) s) (fun _ => [], a)

/-- What a store has from the start: the anonymous name, the empty string, the level zero and the empty list of levels. -/
def noTables : Tables := fun t => if t = 0 then [.name .anonymous] else if t = 1 then [.str []] else if t = 2 then [.level .zero] else if t = 3 then [.levels []] else []

/-- `Finished`: an error where there's no such row (`Finished::one`, `Exprs::view`, `at`). -/
def Tables.raw (a : Tables) : Raw := ⟨fun t => (a t).length, fun t r => Out.of (a t)[r]?⟩

theorem Tables.raw_row {a : Tables} {t r : Nat} {x : RawRow} : a.raw.row t r = ok x ↔ (a t)[r]? = some x := by
  unfold Tables.raw
  simp only
  cases (a t)[r]? with
  | none => exact ⟨nofun, nofun⟩
  | some y => exact ⟨fun h => by cases h; rfl, fun h => by cases h; rfl⟩

/-! ## What always holds of them -/

/-- Each row is in its own table, once; whatever it refers to is there, that of its own table before it; and no number is larger than there's room for. -/
structure Tables.Good (a : Tables) : Prop where
  its : ∀ t (r : Nat) x, (a t)[r]? = some x → x.table = t
  once : ∀ t (r r' : Nat) x, (a t)[r]? = some x → (a t)[r']? = some x → r = r'
  parts : ∀ t (r : Nat) x, (a t)[r]? = some x → ∀ s ∈ x.refers, s.2 < (a s.1).length ∧ (s.1 = t → s.2 < r)
  few : ∀ t, (a t).length ≤ NONE
  typed : ∀ t, ∀ x ∈ a t, x.Typed

/-- What was there stays where it was. -/
def Tables.Le (a b : Tables) : Prop := ∀ t, a t <+: b t

theorem Tables.Le.refl (a : Tables) : a.Le a := fun _ => List.prefix_rfl
theorem Tables.Le.trans {a b c : Tables} (h : a.Le b) (h' : b.Le c) : a.Le c := fun t => (h t).trans (h' t)
theorem Tables.Le.at_ {a b : Tables} (h : a.Le b) {t r : Nat} {x : RawRow} (e : (a t)[r]? = some x) : (b t)[r]? = some x := by
  obtain ⟨l, hl⟩ := h t
  rw [← hl, List.getElem?_append_left (List.getElem?_eq_some_iff.mp e).1]; exact e
theorem Tables.Le.long {a b : Tables} (h : a.Le b) (t : Nat) : (a t).length ≤ (b t).length := (h t).length_le

theorem noTables_good : noTables.Good := by
  have one : ∀ t (r : Nat) x, (noTables t)[r]? = some x → r = 0 ∧ x.table = t ∧ x.refers = [] ∧ x.Typed := by
    intro t r x h
    unfold noTables at h
    have single : ∀ {y : RawRow}, ([y] : List RawRow)[r]? = some x → r = 0 ∧ y = x := fun h => by
      cases r with
      | zero => exact ⟨rfl, by simpa using h⟩
      | succ r => simp at h
    split at h
    · next c => obtain ⟨rfl, rfl⟩ := single h; exact ⟨rfl, c.symm, rfl, trivial⟩
    · split at h
      · next c => obtain ⟨rfl, rfl⟩ := single h; exact ⟨rfl, c.symm, rfl, trivial⟩
      · split at h
        · next c => obtain ⟨rfl, rfl⟩ := single h; exact ⟨rfl, c.symm, rfl, trivial⟩
        · split at h
          · next c => obtain ⟨rfl, rfl⟩ := single h; exact ⟨rfl, c.symm, rfl, trivial⟩
          · simp at h
  refine ⟨fun t r x h => (one t r x h).2.1, fun t r r' x h h' => by rw [(one t r x h).1, (one t r' x h').1], fun t r x h s hs => ?_, fun t => ?_, fun t x hx => ?_⟩
  · rw [(one t r x h).2.2.1] at hs; cases hs
  · refine Nat.le_trans (Nat.le_of_not_lt fun c => ?_) (show 1 ≤ NONE by decide)
    have := (one t 1 _ (List.getElem?_eq_getElem c)).1
    omega
  · obtain ⟨r, h⟩ := List.getElem?_of_mem hx
    exact (one t r x h).2.2.2

/-- **Putting a row in:** it's there then, where the function says, and all that's so of the tables stays so. -/
theorem intern_good {full : Tables → RawRow → Bool} {a b : Tables} {x : RawRow} {n : Nat} (g : a.Good) (typed : x.Typed) (there : ∀ s ∈ x.refers, s.2 < (a s.1).length) (e : intern full a x = ok (n, b)) : b.Good ∧ a.Le b ∧ (b x.table)[n]? = some x := by
  unfold intern at e
  split at e
  · next r h =>
    cases e
    refine ⟨g, .refl _, ?_⟩
    have := List.idxOf?_eq_some_iff.mp h
    obtain ⟨lt, h1, -⟩ := this
    rw [List.getElem?_eq_getElem lt]
    simpa using h1
  · next h =>
    split at e
    · cases e
    · next room =>
      simp only [Out.ok.injEq, Prod.mk.injEq] at e
      obtain ⟨rfl, rfl⟩ := e
      have new : x ∉ a x.table := List.idxOf?_eq_none_iff.mp h
      have old : ∀ t (r : Nat) y, ((fun t => if t = x.table then a t ++ [x] else a t) t)[r]? = some y → (a t)[r]? = some y ∨ t = x.table ∧ r = (a t).length ∧ y = x := by
        intro t r y hy
        simp only at hy
        split at hy
        · next c =>
          rcases getElem?_snoc.mp hy with k | ⟨k, k'⟩
          · exact .inl k
          · exact .inr ⟨c, k, k'.symm⟩
        · exact .inl hy
      have le : a.Le fun t => if t = x.table then a t ++ [x] else a t := fun t => by
        simp only
        split
        · exact List.prefix_append _ _
        · exact List.prefix_rfl
      refine ⟨⟨fun t r y hy => ?_, fun t r r' y hy hy' => ?_, fun t r y hy s hs => ?_, fun t => ?_, fun t y hy => ?_⟩, le, by simp⟩
      · rcases old t r y hy with k | ⟨k, -, rfl⟩
        · exact g.its t r y k
        · exact k.symm
      · rcases old t r y hy with k | ⟨k1, k2, k3⟩ <;> rcases old t r' y hy' with k' | ⟨k4, k5, k6⟩
        · exact g.once t r r' y k k'
        · rw [k4, k6] at k; exact absurd (List.mem_of_getElem? k) new
        · rw [k1, k3] at k'; exact absurd (List.mem_of_getElem? k') new
        · omega
      · rcases old t r y hy with k | ⟨rfl, k2, rfl⟩
        · obtain ⟨h1, h2⟩ := g.parts t r y k s hs
          exact ⟨Nat.lt_of_lt_of_le h1 (le.long _), h2⟩
        · refine ⟨Nat.lt_of_lt_of_le (there s hs) (le.long _), fun c => ?_⟩
          have := there s hs
          rw [c] at this; omega
      · show (if t = x.table then a t ++ [x] else a t).length ≤ NONE
        split
        · next c => subst c; rw [List.length_append, List.length_singleton]; omega
        · exact g.few t
      · obtain ⟨r, hr⟩ := List.getElem?_of_mem hy
        rcases old t r y hr with k | ⟨-, -, rfl⟩
        · exact g.typed t y (List.mem_of_getElem? k)
        · exact typed

/-- **The tables are such as the order asks for.** -/
theorem Tables.Good.checked {a : Tables} (g : a.Good) : a.raw.Checked := by
  have its : ∀ t r x, a.raw.row t r = ok x → (a t)[r]? = some x := fun t r x h => Tables.raw_row.mp h
  refine ⟨fun t r => ?_, fun t r x h => ?_, fun t r x h s hs => ?_, fun t r x h s hs c => ?_⟩
  · unfold Tables.raw; simp only
    cases (a t)[r]? with
    | none => exact calm_no
    | some y => exact calm_ok _
  · exact ⟨(List.getElem?_eq_some_iff.mp (its t r x h)).1, g.its t r x (its t r x h)⟩
  · exact (g.parts t r x (its t r x h) s hs).1
  · exact (g.parts t r x (its t r x h) s hs).2 c

/-! ## A file added -/

theorem to_congr {f g : Spot → Nat} {l : List Spot} (h : ∀ s ∈ l, f s = g s) : l.map (to f) = l.map (to g) := List.map_congr_left fun s hs => by rw [to, to, h s hs]

/-- What a row becomes goes by the numbers of what it refers to alone. -/
theorem renumber_congr {f g : Spot → Nat} {x : RawRow} (h : ∀ s ∈ x.refers, f s = g s) : x.renumber f = x.renumber g :=
  RawRow.whole (by rw [bare_renumber, bare_renumber]) (by rw [refers_renumber, refers_renumber, to_congr h])

/-- `m` goes on as `m'`. -/
def Became.Le (m m' : Became) : Prop := ∀ t, m t <+: m' t
theorem Became.Le.refl (m : Became) : m.Le m := fun _ => List.prefix_rfl
theorem Became.Le.trans {a b c : Became} (h : a.Le b) (h' : b.Le c) : a.Le c := fun t => (h t).trans (h' t)
theorem Became.Le.at_ {m m' : Became} (h : m.Le m') {s : Spot} (lt : s.2 < (m s.1).length) : m'.at_ s = m.at_ s := by
  obtain ⟨l, hl⟩ := h s.1
  unfold Became.at_
  rw [← hl, List.getElem?_append_left lt]

/-- What's so of the file `p` once some of its rows are added: each of these is in its table, with the numbers that its parts got before it. -/
structure Added (p : Raw) (a : Tables) (m : Became) (b : Tables) : Prop where
  good : b.Good
  le : a.Le b
  its : ∀ t (r : Nat) n, (m t)[r]? = some n → ∃ x, p.row t r = ok x ∧ (∀ s ∈ x.refers, s.2 < (m s.1).length) ∧ (b t)[n]? = some (x.renumber m.at_)

theorem addRow_ok {full : Tables → RawRow → Bool} {p : Raw} (typed : ∀ t r x, p.row t r = ok x → x.table = t ∧ x.Typed) {a b b' : Tables} {m m' : Became} {t r : Nat} (h : Added p a m b) (len : (m t).length = r) (e : addRow full p t r (m, b) = ok (m', b')) :
    Added p a m' b' ∧ m.Le m' ∧ (m' t).length = r + 1 ∧ ∀ u, u ≠ t → m' u = m u := by
  unfold addRow at e
  obtain ⟨x, e1, e⟩ := then_ok.mp e
  obtain ⟨u, e2, e⟩ := then_ok.mp e
  obtain ⟨⟨n, c⟩, e3, e⟩ := then_ok.mp e
  simp only [Out.ok.injEq, Prod.mk.injEq] at e
  obtain ⟨rfl, rfl⟩ := e
  have knows : ∀ s ∈ x.refers, s.2 < (m s.1).length := by
    have := when_ok.mp e2
    unfold Became.knows Became.has at this
    simpa using this
  have there : ∀ s ∈ (x.renumber m.at_).refers, s.2 < (b s.1).length := by
    intro s hs
    rw [refers_renumber] at hs
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hs
    have lt := knows q hq
    obtain ⟨y, -, -, k⟩ := h.its q.1 q.2 _ (List.getElem?_eq_getElem lt)
    have : m.at_ q = (m q.1)[q.2] := by unfold Became.at_; rw [List.getElem?_eq_getElem lt]; rfl
    show m.at_ q < (b q.1).length
    rw [this]
    exact (List.getElem?_eq_some_iff.mp k).1
  obtain ⟨g, le, at_⟩ := intern_good h.good (typed_renumber (typed t r x e1).2) there e3
  rw [table_renumber, (typed t r x e1).1] at at_
  have grows : m.Le fun v => if v = t then m t ++ [n] else m v := fun v => by
    show m v <+: if v = t then m t ++ [n] else m v
    split
    · next c => subst c; exact List.prefix_append _ _
    · exact List.prefix_rfl
  have same : ∀ y : RawRow, (∀ s ∈ y.refers, s.2 < (m s.1).length) → (∀ s ∈ y.refers, s.2 < ((fun v => if v = t then m t ++ [n] else m v) s.1).length) ∧ y.renumber (Became.at_ fun v => if v = t then m t ++ [n] else m v) = y.renumber m.at_ := fun y hy =>
    ⟨fun s hs => Nat.lt_of_lt_of_le (hy s hs) (grows s.1).length_le, renumber_congr fun s hs => grows.at_ (hy s hs)⟩
  refine ⟨⟨g, h.le.trans le, fun v q k hk => ?_⟩, grows, by simp [len], fun v hv => by simp [hv]⟩
  have old : (m v)[q]? = some k ∨ v = t ∧ q = r ∧ k = n := by
    replace hk : (if v = t then m t ++ [n] else m v)[q]? = some k := hk
    split at hk
    · next c =>
      rcases getElem?_snoc.mp hk with w | ⟨w, w'⟩
      · exact .inl (by rw [c]; exact w)
      · exact .inr ⟨c, by omega, w'.symm⟩
    · exact .inl hk
  rcases old with w | ⟨rfl, rfl, rfl⟩
  · obtain ⟨y, k1, k2, k3⟩ := h.its v q k w
    obtain ⟨s1, s2⟩ := same y k2
    exact ⟨y, k1, s1, by rw [s2]; exact le.at_ k3⟩
  · obtain ⟨s1, s2⟩ := same x knows
    exact ⟨x, e1, s1, by rw [s2]; exact at_⟩

theorem addRows_ok {full : Tables → RawRow → Bool} {p : Raw} (typed : ∀ t r x, p.row t r = ok x → x.table = t ∧ x.Typed) {a b b' : Tables} {m m' : Became} {t n : Nat} (h : Added p a m b) (none_ : m t = []) (e : addRows full p t n (m, b) = ok (m', b')) :
    Added p a m' b' ∧ m.Le m' ∧ (m' t).length = n ∧ ∀ u, u ≠ t → m' u = m u := by
  induction n generalizing m' b' with
  | zero => cases e; exact ⟨h, .refl _, by rw [none_]; rfl, fun _ _ => rfl⟩
  | succ n ih =>
    rw [addRows] at e
    obtain ⟨⟨m1, b1⟩, e1, e2⟩ := then_ok.mp e
    obtain ⟨h1, l1, n1, o1⟩ := ih e1
    obtain ⟨h2, l2, n2, o2⟩ := addRow_ok typed h1 n1 e2
    exact ⟨h2, l1.trans l2, n2, fun u hu => by rw [o2 u hu, o1 u hu]⟩

theorem addTables_ok {full : Tables → RawRow → Bool} {p : Raw} (typed : ∀ t r x, p.row t r = ok x → x.table = t ∧ x.Typed) {l : List Nat} (once : l.Nodup) {a b b' : Tables} {m m' : Became} (h : Added p a m b) (none_ : ∀ t ∈ l, m t = []) (e : l.foldlM (fun s t => addRows full p t (p.count t) s) (m, b) = ok (m', b')) :
    Added p a m' b' ∧ (∀ t ∈ l, (m' t).length = p.count t) ∧ ∀ u, u ∉ l → m' u = m u := by
  induction l generalizing m b with
  | nil => cases e; exact ⟨h, by simp, fun _ _ => rfl⟩
  | cons t l ih =>
    rw [List.foldlM_cons] at e
    obtain ⟨⟨m1, b1⟩, e1, e2⟩ := then_ok.mp e
    obtain ⟨n1, n2⟩ := List.nodup_cons.mp once
    obtain ⟨h1, -, k1, o1⟩ := addRows_ok typed h (none_ t (List.mem_cons_self ..)) e1
    obtain ⟨h2, k2, o2⟩ := ih n2 h1 (fun u hu => by rw [o1 u fun c => n1 (c ▸ hu)]; exact none_ u (List.mem_cons_of_mem _ hu)) e2
    refine ⟨h2, fun u hu => ?_, fun u hu => ?_⟩
    · rcases List.mem_cons.mp hu with rfl | c
      · rw [o2 u n1]; exact k1
      · exact k2 u c
    · rw [o2 u fun c => hu (List.mem_cons_of_mem _ c), o1 u fun c => hu (c ▸ List.mem_cons_self ..)]

/-- **A file is added whole, or not at all:** the tables are still such as the order asks for, what was there is where it was, and each row of the file is there, with the numbers that its parts got. Whatever is in the file: `typed` says that whoever asks for a row of a table gets one of this table, with numbers of the types that Rust has for them. -/
theorem addFile_ok {full : Tables → RawRow → Bool} {p : Raw} (typed : ∀ t r x, p.row t r = ok x → x.table = t ∧ x.Typed) {a b : Tables} {m : Became} (g : a.Good) (e : addFile full p a = ok (m, b)) : Added p a m b ∧ ∀ t, t < 10 → (m t).length = p.count t := by
  obtain ⟨h1, h2, -⟩ := addTables_ok typed (l := ADDED) (by decide) (m := fun _ => []) (b := a) ⟨g, .refl _, fun t r n h => by simp at h⟩ (fun _ _ => rfl) e
  exact ⟨h1, fun t ht => h2 t (by unfold ADDED; simp only [List.mem_cons, List.not_mem_nil, or_false]; omega)⟩

/-- It never panics, where whoever reads the file doesn't. (A store that has no room for another row ends the process with that word: that counts as an error here, like the tables' `Error::Full`.) -/
theorem addFile_calm {full : Tables → RawRow → Bool} {p : Raw} (calm : ∀ t r, Calm (p.row t r)) (a : Tables) : Calm (addFile full p a) := by
  have row : ∀ t r s, Calm (addRow full p t r s) := fun t r s => by
    refine calm_then (calm t r) fun x _ => calm_then (calm_when _) fun _ _ => calm_then ?_ fun y _ => calm_ok _
    unfold intern
    split
    · exact calm_ok _
    · split
      · exact calm_no
      · exact calm_ok _
  have rows : ∀ t n s, Calm (addRows full p t n s) := fun t n s => by
    induction n with
    | zero => exact calm_ok _
    | succ n ih => exact calm_then ih fun s _ => row t n s
  unfold addFile
  generalize ((fun _ => [], a) : Became × Tables) = s
  induction ADDED generalizing s with
  | nil => exact calm_ok _
  | cons t l ih => rw [List.foldlM_cons]; exact calm_then (rows _ _ _) fun s _ => ih s

/-- **What hangs from a row of the file hangs from the row that it became:** the same term, the same name, the same value. -/
theorem same_when_added {p : Raw} {a b c : Tables} {m : Became} (h : Added p a m b) (le : b.Le c) {t r n : Nat} (e : (m t)[r]? = some n) (x : Tree) : Hangs c.raw (t, n) x ↔ Hangs p (t, r) x := by
  constructor
  · intro k
    generalize hs : ((t, n) : Spot) = q at k
    induction k generalizing t r n with
    | node row count each ih =>
      subst hs
      obtain ⟨y, k1, k2, k3⟩ := h.its t r n e
      rw [Tables.raw_row.mpr (le.at_ k3)] at row; cases row
      rw [bare_renumber]
      rw [refers_renumber] at count ih
      refine .node k1 (by simpa using count) fun j q u hq hu => ?_
      have lt := k2 q (List.mem_of_getElem? hq)
      have k := List.getElem?_eq_getElem lt
      exact ih j (to m.at_ q) u (by rw [List.getElem?_map, hq]; rfl) hu k (by rw [to, Became.at_, k]; rfl)
  · intro k
    generalize hs : ((t, r) : Spot) = q at k
    induction k generalizing t r n with
    | node row count each ih =>
      subst hs
      obtain ⟨y, k1, k2, k3⟩ := h.its t r n e
      rw [k1] at row; cases row
      rw [← bare_renumber m.at_]
      refine .node (Tables.raw_row.mpr (le.at_ k3)) (by rw [refers_renumber]; simpa using count) fun j q u hq hu => ?_
      rw [refers_renumber, List.getElem?_map] at hq
      obtain ⟨q', hq', rfl⟩ := Option.map_eq_some_iff.mp hq
      have lt := k2 q' (List.mem_of_getElem? hq')
      have k := List.getElem?_eq_getElem lt
      have at_ : m.at_ q' = (m q'.1)[q'.2] := by unfold Became.at_; rw [k]; rfl
      rw [to, at_]
      exact ih j q' u hq' hu k rfl

/-! ## A library -/

/-- One by one. -/
def Each {α β : Type} (R : α → β → Prop) (l : List α) (l' : List β) : Prop := l'.length = l.length ∧ ∀ (k : Nat) (a : α) (b : β), l[k]? = some a → l'[k]? = some b → R a b

theorem Each.append {α β : Type} {R : α → β → Prop} {a b : List α} {a' b' : List β} (h : Each R a a') (k : Each R b b') : Each R (a ++ b) (a' ++ b') := by
  refine ⟨by simp [h.1, k.1], fun i x y hx hy => ?_⟩
  rcases Nat.lt_or_ge i a.length with c | c
  · rw [List.getElem?_append_left c] at hx
    rw [List.getElem?_append_left (by rw [h.1]; exact c)] at hy
    exact h.2 i x y hx hy
  · rw [List.getElem?_append_right c] at hx
    rw [List.getElem?_append_right (by rw [h.1]; exact c), h.1] at hy
    exact k.2 _ x y hx hy
theorem Each.mapped {α β γ : Type} {R : β → γ → Prop} {l : List α} {g : α → β} {h : α → γ} (k : ∀ x ∈ l, R (g x) (h x)) : Each R (l.map g) (l.map h) := by
  refine ⟨by simp, fun i x y hx hy => ?_⟩
  rw [List.getElem?_map] at hx hy
  obtain ⟨z, hz, rfl⟩ := Option.map_eq_some_iff.mp hx
  rw [hz] at hy; cases hy
  exact k z (List.mem_of_getElem? hz)
theorem Each.mono {α β : Type} {R Q : α → β → Prop} {l : List α} {l' : List β} (h : Each R l l') (m : ∀ a b, R a b → Q a b) : Each Q l l' := ⟨h.1, fun k a b x y => m a b (h.2 k a b x y)⟩
/-- One behind the other. -/
theorem Each.trans {α β γ : Type} {R : α → β → Prop} {Q : β → γ → Prop} {S : α → γ → Prop} {l : List α} {l' : List β} {l'' : List γ} (h : Each R l l') (k : Each Q l' l'') (m : ∀ a b c, R a b → Q b c → S a c) : Each S l l'' := by
  refine ⟨by rw [k.1, h.1], fun i a c ha hc => ?_⟩
  have lt : i < l'.length := by rw [h.1]; exact (List.getElem?_eq_some_iff.mp ha).1
  have hb := List.getElem?_eq_getElem lt
  exact m a _ c (h.2 i a _ ha hb) (k.2 i _ c hb hc)

/-- Two constants say the same: they're of one kind, both have a value or none, and what one names is what the other one names, by `R`. -/
structure Const.Same (R : Spot → Spot → Prop) (c c' : Const) : Prop where
  kind : c'.kind = c.kind
  flags : c'.flags = c.flags
  value : c'.value = NONE ↔ c.value = NONE
  extra : c'.extra = NONE ↔ c.extra = NONE
  names : Each R c.names c'.names

theorem Const.Same.trans {R Q S : Spot → Spot → Prop} {a b c : Const} (h : a.Same R b) (k : b.Same Q c) (m : ∀ x y z, R x y → Q y z → S x z) : a.Same S c :=
  ⟨k.kind.trans h.kind, k.flags.trans h.flags, k.value.trans h.value, k.extra.trans h.extra, h.names.trans k.names m⟩

theorem Const.names_renumber {f : Spot → Nat} {c : Const} (room : ∀ s ∈ c.names, f s ≠ NONE) : (c.renumber f).names = c.names.map (to f) ∧ ((c.renumber f).value = NONE ↔ c.value = NONE) ∧ ((c.renumber f).extra = NONE ↔ c.extra = NONE) := by
  have v : c.value ≠ NONE → f (4, c.value) ≠ NONE := fun h => room _ (by simp [Const.names, h])
  have x : c.extra ≠ NONE → f (8, c.extra) ≠ NONE := fun h => room _ (by simp [Const.names, h])
  unfold Const.renumber Const.names
  by_cases h : c.value = NONE <;> by_cases k : c.extra = NONE <;> simp [h, k, to] <;> simp_all

theorem Const.same_renumber {R : Spot → Spot → Prop} {f : Spot → Nat} {c : Const} (room : ∀ s ∈ c.names, f s ≠ NONE) (h : ∀ s ∈ c.names, R s (to f s)) : c.Same R (c.renumber f) := by
  obtain ⟨h1, h2, h3⟩ := Const.names_renumber room
  refine ⟨rfl, rfl, h2, h3, ?_⟩
  rw [h1]
  have := Each.mapped (R := R) (l := c.names) (g := id) (h := to f) h
  rwa [List.map_id] at this

/-- What a module's own file has, as the merge reads it: its rows; its constants; which rows each of its official files' heads names (`Head.names`), and each of its modules' rows (`Module.names`, but for the package); and the name of each module's package. -/
structure File where
  raw : Raw
  consts : List Const
  heads : List (List Spot)
  modules : List (List Spot)
  packages : List Nat

/-- `Gathered`: the same of all files that were added. -/
structure All where
  tables : Tables
  consts : List Const
  heads : List (List Spot)
  modules : List (List Spot)
  packages : List Nat

/-- `Gathered::below`: nothing yet. -/
def All.none_ : All := ⟨noTables, [], [], [], []⟩

/-- `all.terms.mk_name_str(NameId::ANONYMOUS, of)`: the row of the package's name, if it's given. -/
def ofPackage (full : Tables → RawRow → Bool) (a : Tables) : Option Bytes → Out (Option Nat × Tables)
  | none => ok (none, a)
  | some of => do
    let (s, t) ← intern full a (.str of)
    let (n, t) ← intern full t (.name (.str 0 s))
    ok (some n, t)

/-- `merge::add`: the name of the package, if it's given; the rows; then the constants, the modules and the official files' heads, each with the numbers that its rows got, and an error where one names a row that isn't there. (Only a module may say that it has no imports, `NONE`; its first official file's head says the
same then, `parts_say_all`, and that's an error.) That the constants' and the modules' own places move by as many as there were before isn't here. -/
def addModule (full : Tables → RawRow → Bool) (a : All) (f : File × Option Bytes) : Out All := do
  let (package, t) ← ofPackage full a.tables f.2
  let (m, t) ← addFile full f.1.raw t
  let _ ← when (f.1.consts.all fun c => c.names.all m.has)
  let _ ← when ((f.1.modules ++ f.1.heads).all fun l => l.all m.has)
  let _ ← when (package.isSome || f.1.packages.all fun n => m.has (0, n))
  ok ⟨t, a.consts ++ f.1.consts.map (·.renumber m.at_), a.heads ++ f.1.heads.map (·.map (to m.at_)), a.modules ++ f.1.modules.map (·.map (to m.at_)), a.packages ++ f.1.packages.map fun n => package.getD (m.at_ (0, n))⟩

/-- `merge::below`, as far as the rows go. -/
def merge (full : Tables → RawRow → Bool) (files : List (File × Option Bytes)) : Out All := files.foldlM (addModule full) .none_

/-- The row `s'` of the tables `a` is what the row `s` of the file `p` became: the same hangs from it, however many rows come behind. -/
def Becomes (p : Raw) (a : Tables) (s s' : Spot) : Prop := s'.1 = s.1 ∧ s'.2 < (a s.1).length ∧ ∀ c, a.Le c → ∀ x, Hangs c.raw s' x ↔ Hangs p s x

theorem Becomes.mono {p : Raw} {a b : Tables} (le : a.Le b) {s s' : Spot} (h : Becomes p a s s') : Becomes p b s s' := ⟨h.1, Nat.lt_of_lt_of_le h.2.1 (le.long _), fun c hc => h.2.2 c (le.trans hc)⟩

theorem Added.becomes {p : Raw} {a b : Tables} {m : Became} (h : Added p a m b) {s : Spot} (has : m.has s = true) : Becomes p b s (to m.at_ s) := by
  have lt : s.2 < (m s.1).length := of_decide_eq_true has
  have k := List.getElem?_eq_getElem lt
  have at_ : m.at_ s = (m s.1)[s.2] := by unfold Became.at_; rw [k]; rfl
  obtain ⟨y, -, -, k3⟩ := h.its s.1 s.2 _ k
  refine ⟨rfl, ?_, fun c hc x => ?_⟩
  · show m.at_ s < _
    rw [at_]; exact (List.getElem?_eq_some_iff.mp k3).1
  · rw [to, at_]; exact same_when_added h hc k x

/-- What `files` have, one after the other, each with its file. -/
def eachOf {α : Type} (its : File → List α) (files : List (File × Option Bytes)) : List (Raw × α) := files.flatMap fun f => (its f.1).map fun x => (f.1.raw, x)

theorem eachOf_snoc {α : Type} (its : File → List α) (files : List (File × Option Bytes)) (f : File × Option Bytes) : eachOf its (files ++ [f]) = eachOf its files ++ (its f.1).map fun x => (f.1.raw, x) := by simp [eachOf]

/-- What's so of the rows of the files `files` once they're all in one place. -/
structure Merged (files : List (File × Option Bytes)) (a : All) : Prop where
  good : a.tables.Good
  first : noTables.Le a.tables
  consts : Each (fun x c' => x.2.Same (Becomes x.1 a.tables) c') (eachOf File.consts files) a.consts
  heads : Each (fun x l' => Each (Becomes x.1 a.tables) x.2 l') (eachOf File.heads files) a.heads
  modules : Each (fun x l' => Each (Becomes x.1 a.tables) x.2 l') (eachOf File.modules files) a.modules
  packages : ∀ n ∈ a.packages, n < (a.tables 0).length

/-- What the types of Rust say of a file's rows. -/
def File.Typed (f : File) : Prop := ∀ t r x, f.raw.row t r = ok x → x.table = t ∧ x.Typed

theorem addModule_ok {full : Tables → RawRow → Bool} {files : List (File × Option Bytes)} {a b : All} {f : File × Option Bytes} (h : Merged files a) (typed : f.1.Typed) (e : addModule full a f = ok b) : Merged (files ++ [f]) b := by
  unfold addModule at e
  obtain ⟨⟨package, t⟩, e1, e⟩ := then_ok.mp e
  obtain ⟨⟨m, u⟩, e2, e⟩ := then_ok.mp e
  obtain ⟨_, e3, e⟩ := then_ok.mp e
  obtain ⟨_, e4, e⟩ := then_ok.mp e
  obtain ⟨_, e5, e⟩ := then_ok.mp e
  simp only [Out.ok.injEq] at e
  subst e
  have h3 := when_ok.mp e3
  have h4 := when_ok.mp e4
  have h5 := when_ok.mp e5
  rw [List.all_eq_true] at h3 h4
  have h3 : ∀ c ∈ f.1.consts, ∀ s ∈ c.names, m.has s = true := fun c hc => List.all_eq_true.mp (h3 c hc)
  have h4 : ∀ l ∈ f.1.modules ++ f.1.heads, ∀ s ∈ l, m.has s = true := fun l hl => List.all_eq_true.mp (h4 l hl)
  -- the package's name
  have pk : t.Good ∧ a.tables.Le t ∧ ∀ n, package = some n → n < (t 0).length := by
    unfold ofPackage at e1
    split at e1
    · cases e1; exact ⟨h.good, .refl _, nofun⟩
    · next of _ =>
      obtain ⟨⟨s, t1⟩, k1, e1⟩ := then_ok.mp e1
      obtain ⟨⟨n, t2⟩, k2, e1⟩ := then_ok.mp e1
      cases e1
      obtain ⟨g1, l1, a1⟩ := intern_good h.good (x := .str of) trivial (by simp [RawRow.refers]) k1
      have zero : (0 : Nat) < (t1 0).length := Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le (by decide) (h.first.long 0)) (l1.long 0)
      obtain ⟨g2, l2, a2⟩ := intern_good g1 (x := .name (.str 0 s)) trivial (by
        intro q hq
        simp only [RawRow.refers, Name.refers, List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl
        · exact zero
        · exact (List.getElem?_eq_some_iff.mp a1).1) k2
      exact ⟨g2, l1.trans l2, fun n hn => by cases hn; exact (List.getElem?_eq_some_iff.mp a2).1⟩
  obtain ⟨g1, l1, p1⟩ := pk
  obtain ⟨added, -⟩ := addFile_ok typed g1 e2
  have le : a.tables.Le u := l1.trans added.le
  have room : ∀ s, m.has s = true → m.at_ s ≠ NONE := fun s hs => by
    have k1 := (added.becomes hs).2.1
    have k2 := added.good.few s.1
    have k3 : m.at_ s < (u s.1).length := k1
    omega
  have lists : ∀ {its : File → List (List Spot)} {old : List (List Spot)}, (∀ l ∈ its f.1, l ∈ f.1.modules ++ f.1.heads) → Each (fun x l' => Each (Becomes x.1 a.tables) x.2 l') (eachOf its files) old →
      Each (fun x l' => Each (Becomes x.1 u) x.2 l') (eachOf its (files ++ [f])) (old ++ (its f.1).map (·.map (to m.at_))) := fun mem old => by
    rw [eachOf_snoc]
    refine (old.mono fun x l' k => k.mono fun _ _ => Becomes.mono le).append (Each.mapped fun l hl => ?_)
    have := Each.mapped (R := Becomes f.1.raw u) (l := l) (g := id) (h := to m.at_) fun s hs => added.becomes (h4 l (mem l hl) s hs)
    rwa [List.map_id] at this
  refine ⟨added.good, h.first.trans le, ?_, lists (fun l hl => List.mem_append_right _ hl) h.heads, lists (fun l hl => List.mem_append_left _ hl) h.modules, fun n hn => ?_⟩
  · rw [eachOf_snoc]
    refine (h.consts.mono fun x c' k => ⟨k.kind, k.flags, k.value, k.extra, k.names.mono fun _ _ => Becomes.mono le⟩).append (Each.mapped fun c hc => ?_)
    exact Const.same_renumber (fun s hs => room s (h3 c hc s hs)) fun s hs => added.becomes (h3 c hc s hs)
  · rcases List.mem_append.mp hn with k | k
    · exact Nat.lt_of_lt_of_le (h.packages n k) (le.long 0)
    · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp k
      cases package with
      | some n => exact Nat.lt_of_lt_of_le (p1 n rfl) (added.le.long 0)
      | none =>
        have : m.has (0, q) = true := by
          simp only [Option.isSome_none, Bool.false_or, List.all_eq_true] at h5
          exact h5 q hq
        exact (added.becomes this).2.1

/-- **What was gathered is what the files have:** each constant, each official file and each module, in their order, and from each row that one of these names hangs what hangs from it in its file. -/
theorem merge_ok {full : Tables → RawRow → Bool} {files : List (File × Option Bytes)} (typed : ∀ f ∈ files, f.1.Typed) {a : All} (e : merge full files = ok a) : Merged files a := by
  have go : ∀ (l done_ : List (File × Option Bytes)) (b : All), (∀ f ∈ l, f.1.Typed) → Merged done_ b → l.foldlM (addModule full) b = ok a → Merged (done_ ++ l) a := by
    intro l
    induction l with
    | nil => intro d b _ h e; cases e; rw [List.append_nil]; exact h
    | cons f l ih =>
      intro d b t h e
      rw [List.foldlM_cons] at e
      obtain ⟨c, e1, e2⟩ := then_ok.mp e
      have := ih (d ++ [f]) c (fun x hx => t x (List.mem_cons_of_mem _ hx)) (addModule_ok h (t f (List.mem_cons_self ..)) e1) e2
      rwa [List.append_assoc] at this
  have start : Merged [] .none_ := ⟨noTables_good, .refl _, ⟨rfl, by simp [eachOf]⟩, ⟨rfl, by simp [eachOf]⟩, ⟨rfl, by simp [eachOf]⟩, by simp [All.none_]⟩
  exact go files [] .none_ typed start e

/-! ## A library's file, from the modules' own files to whoever reads it -/

/-- Two rows of the tables aren't one row twice: so what stands at the first place of the names is the anonymous name, and it stands nowhere else. -/
theorem Merged.first_name {files : List (File × Option Bytes)} {a : All} (h : Merged files a) : a.tables.raw.count 0 > 0 ∧ ∀ r, a.tables.raw.row 0 r = ok (.name .anonymous) → r = 0 := by
  have zero : (a.tables 0)[0]? = some (.name .anonymous) := h.first.at_ (t := 0) rfl
  exact ⟨(List.getElem?_eq_some_iff.mp zero).1, fun r hr => h.good.once 0 r 0 _ (Tables.raw_row.mp hr) zero⟩

/-- What `of_library` goes by is what was gathered: each constant is among its constants, each official file's head among its heads, and what a module's row names among what its modules name; and each row that it begins with is there. (Each of these is a number that stands in a row, or one that `of_library` found in one: `Tables.Good.checked`.) -/
structure Lib.Of (l : Lib) (a : All) : Prop where
  consts : ∀ c ∈ a.consts, c ∈ l.consts
  heads : ∀ n ∈ a.heads, ∃ h ∈ l.heads, n = h.names
  modules : ∀ n ∈ a.modules, ∃ m ∈ l.modules, ∀ s ∈ n, s ∈ m.names
  there : ∀ s, .number s ∈ ofLibrary a.tables.raw.count l → s.2 < a.tables.raw.count s.1

/-- **What was gathered can be numbered, and written:** numbering it comes to an end, with an error where some row can't be read, or with a number for each row that somebody names; and what the writer is given then is what it asks for, if there's room for so many rows (which it asks itself). -/
theorem gathered_is_numbered {full : Tables → RawRow → Bool} {files : List (File × Option Bytes)} (typed : ∀ f ∈ files, f.1.Typed) {a : All} (e : merge full files = ok a) {l : Lib} (of : l.Of a) :
    ∃ n x, follow a.tables.raw n .none_ [] (ofLibrary a.tables.raw.count l) = some x ∧ (x = no ∨ ∃ o ends, x = ok (o, ends) ∧ Endings (fun t => (o.old t).length) true ends ∧
      ∀ {s : Content}, s.Has (a.tables.raw.renumbered o) → (o.old 0).length ≤ 2 ^ 31 → (∀ t, t < 10 → (o.old t).length < 2 ^ 32) →
        (∀ (i : Nat) (n : Name), s.names[i]? = some n → n.Fits i) ∧ (∀ (i : Nat) (l : Level), s.levels[i]? = some l → l.Fits i) ∧ (∀ t, t = 3 ∨ t = 9 → ∀ r ∈ s.lists t, ∀ v ∈ r, v < 2 ^ 32) ∧
          (∀ (i : Nat) (e : Expr), s.exprs[i]? = some e → e.Fits i) ∧ (∀ (i : Nat) (v : Value), s.values[i]? = some v → ∀ x ∈ v.refs, x.Fits i) ∧ s.Closed) := by
  have m := merge_ok typed e
  obtain ⟨n0, nameless⟩ := m.first_name
  obtain ⟨n, x, h1, h2⟩ := library_is_numbered m.good.checked n0 of.there
  refine ⟨n, x, h1, h2.imp id ?_⟩
  rintro ⟨o, ends, rfl, g, first, endings, -⟩
  exact ⟨o, ends, rfl, endings, fun has names few => rows_fit m.good.checked (fun t r x h => m.good.typed t x (List.mem_of_getElem? (Tables.raw_row.mp h))) nameless g first few names has⟩

/-- **A library's file says what its modules' own files say.** Of any files (`typed`: whoever asks for a row of a table gets one of this table, with numbers of the types that Rust has for them; nothing else is asked of them): their rows are put together (`merge`), numbered (`follow`), and written with these numbers (`ofRows`; `has`, `consts`: `Renumbered`). Then whoever opens the library
finds each constant of each module, all of them, in the same order: of the same kind, with a value where it had one; and what hangs from its name, its parameters' names, its type, its value and what else it has, is what hangs from these in the module's own file. So it is with what each official file's head names, and each module's row. -/
theorem library_says_the_same {full : Tables → RawRow → Bool} {files : List (File × Option Bytes)} (typed : ∀ f ∈ files, f.1.Typed) {a : All} (e : merge full files = ok a) {l : Lib} (of : l.Of a) {n : Nat} {o : Order} {ends : List Ending} (numbered : follow a.tables.raw n .none_ [] (ofLibrary a.tables.raw.count l) = some (ok (o, ends)))
    {hash : Bytes → Bytes} {w : Given} {s : Content} (has : s.Has (a.tables.raw.renumbered o)) (consts : s.consts = a.consts.map (·.renumber o.at_)) (hashed : ∀ x, (hash x).length = 32) (right : w.Right s) (closed : s.Closed) {file : Bytes} (written : ofRows hash w s = ok file) (behind : Bytes) :
    ∃ k, openFile hash w.number (file ++ behind) = ok k ∧ ∀ (room : Nat → Bytes) (j : Junk),
      let there := fun (p : Raw) (s s' : Spot) => s'.1 = s.1 ∧ ∀ x, Hangs ((k.opened hash (file ++ behind) room).raw j) s' x ↔ Hangs p s x
      (∀ (i : Nat) (p : Raw) (c : Const), (eachOf File.consts files)[i]? = some (p, c) → ∃ c', (k.opened hash (file ++ behind) room).own j 10 i = ok (.const c') ∧ c.Same (there p) c') ∧ s.consts.length = (eachOf File.consts files).length ∧
        Each (fun x l' => Each (there x.1) x.2 l') (eachOf File.heads files) (a.heads.map (·.map (to o.at_))) ∧ Each (fun x l' => Each (there x.1) x.2 l') (eachOf File.modules files) (a.modules.map (·.map (to o.at_))) := by
  have m := merge_ok typed e
  have checked := m.good.checked
  obtain ⟨g1, g2⟩ := ofLibrary_groups a.tables.raw.count l
  obtain ⟨g, all, -⟩ := endings_are checked (isLibrary := true) of.there g1 ⟨_, g2⟩ numbered (count := fun t => (o.old t).length) fun _ _ => rfl
  obtain ⟨b1, b2, b3⟩ := ofLibrary_begins (count := a.tables.raw.count) (l := l)
  obtain ⟨k, k1, k2⟩ := what_hangs_is_read checked (fun t r x h => m.good.typed t x (List.mem_of_getElem? (Tables.raw_row.mp h))) g has hashed right closed written behind
  obtain ⟨k', k3, k4⟩ := each_row_is_read hashed right closed written behind
  rw [k1] at k3; cases k3
  refine ⟨k, k1, fun room j => ?_⟩
  -- a row that has a number is there under it
  have there : ∀ {p : Raw} {s s' s'' : Spot}, Becomes p a.tables s s' → (o.new s').isSome ∧ s'' = to o.at_ s' → s''.1 = s.1 ∧ ∀ x, Hangs ((k.opened hash (file ++ behind) room).raw j) s'' x ↔ Hangs p s x := by
    rintro p s s' _ b ⟨some_, rfl⟩
    obtain ⟨i, hi⟩ := Option.isSome_iff_exists.mp some_
    refine ⟨b.1, fun x => ?_⟩
    rw [to, Order.at_is hi, k2 room j s' i hi x]
    exact b.2.2 _ (.refl _) x
  -- and it's no larger than there's room for
  have low : ∀ s, s.1 < 10 → (o.new s).isSome → o.at_ s ≠ NONE := fun q ht some_ => by
    obtain ⟨i, hi⟩ := Option.isSome_iff_exists.mp some_
    have k5 := (List.getElem?_eq_some_iff.mp ((g.fit _ _ _).mp hi)).1
    have k6 := right.fits.count q.1
    rw [has.count _ ht] at k6
    have k7 : (o.old q.1).length < 2 ^ 32 := k6
    rw [Order.at_is hi]; unfold NONE; omega
  have lists : ∀ {its : File → List (List Spot)} {old : List (List Spot)}, (∀ n ∈ old, ∀ s ∈ n, (o.new s).isSome) → Each (fun x l' => Each (Becomes x.1 a.tables) x.2 l') (eachOf its files) old →
      Each (fun x l' => Each (fun s s' => s'.1 = s.1 ∧ ∀ y, Hangs ((k.opened hash (file ++ behind) room).raw j) s' y ↔ Hangs x.1 s y) x.2 l') (eachOf its files) (old.map (·.map (to o.at_))) := fun some_ old => by
    refine old.trans (Q := fun l' l'' => (∀ s ∈ l', (o.new s).isSome) ∧ l'' = l'.map (to o.at_)) ?_ fun x l' l'' h1 h2 => ?_
    · have := Each.mapped (R := fun (l' l'' : List Spot) => (∀ s ∈ l', (o.new s).isSome) ∧ l'' = l'.map (to o.at_)) (g := id) (h := fun n => n.map (to o.at_)) fun n hn => ⟨some_ n hn, rfl⟩
      rwa [List.map_id] at this
    · obtain ⟨h2, rfl⟩ := h2
      refine h1.trans (Q := fun s' s'' => (o.new s').isSome ∧ s'' = to o.at_ s') ?_ fun _ _ _ => there
      have := Each.mapped (R := fun (s' s'' : Spot) => (o.new s').isSome ∧ s'' = to o.at_ s') (g := id) (h := to o.at_) fun q hq => ⟨h2 q hq, rfl⟩
      rwa [List.map_id] at this
  refine ⟨fun i p c hc => ?_, by rw [consts, List.length_map, m.consts.1], lists (fun n hn q hq => ?_) m.heads, lists (fun n hn q hq => ?_) m.modules⟩
  · have lt : i < a.consts.length := by rw [m.consts.1]; exact (List.getElem?_eq_some_iff.mp hc).1
    have hc' := List.getElem?_eq_getElem lt
    have same := m.consts.2 i _ _ hc hc'
    have numbers : ∀ q ∈ a.consts[i].names, (o.new q).isSome := fun q hq => all q (b1 _ (of.consts _ (List.getElem_mem lt)) q hq)
    have ten : ∀ q ∈ a.consts[i].names, q.1 < 10 := fun q hq => by
      unfold Const.names at hq
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with ((h | h | h) | h) | h
      · subst h; simp
      · subst h; simp
      · subst h; simp
      · split at h <;> simp at h; subst h; simp
      · split at h <;> simp at h; subst h; simp
    refine ⟨a.consts[i].renumber o.at_, ?_, ?_⟩
    · rw [k4 room j 10 i (by decide)]
      have : s.row 10 i = some (.const (a.consts[i].renumber o.at_)) := by
        show s.consts[i]?.map Row.const = _
        rw [consts, List.getElem?_map, hc']; rfl
      rw [this]
    · exact same.trans (Q := fun s' s'' => (o.new s').isSome ∧ s'' = to o.at_ s') (Const.same_renumber (fun q hq => low q (ten q hq) (numbers q hq)) fun q hq => ⟨numbers q hq, rfl⟩) fun _ _ _ => there
  · obtain ⟨h, hh, rfl⟩ := of.heads n hn
    exact all q (b2 h hh q hq)
  · obtain ⟨u, hu, k⟩ := of.modules n hn
    exact all q (b3 u hu q (k q hq))

/-! ## A module's own file -/

/-- Whoever writes a module's own file gives its rows the numbers that they have (`of_module`, `Finished` as a `Source`). -/
def asTheyAre (a : Tables) : Order := ⟨fun s => if s.2 < (a s.1).length then some s.2 else none, fun t => List.range (a t).length⟩

theorem asTheyAre_good {a : Tables} (g : a.Good) : (asTheyAre a).Good a.raw := by
  refine ⟨fun t r i => ?_, fun t r i h => ?_⟩
  · show (if r < (a t).length then some r else none) = some i ↔ (List.range (a t).length)[i]? = some r
    by_cases c : r < (a t).length
    · rw [ite_eq_left c]
      constructor
      · intro h; cases h; exact List.getElem?_eq_some_iff.mpr ⟨by simpa using c, by simp⟩
      · intro h
        obtain ⟨h1, h2⟩ := List.getElem?_eq_some_iff.mp h
        rw [List.getElem_range] at h2; rw [h2]
    · rw [ite_eq_right c]
      constructor
      · intro h; cases h
      · intro h
        obtain ⟨h1, h2⟩ := List.getElem?_eq_some_iff.mp h
        rw [List.getElem_range] at h2; rw [List.length_range] at h1
        omega
  · have h : (if r < (a t).length then some r else none) = some i := h
    split at h
    · next lt =>
      cases h
      have k := List.getElem?_eq_getElem lt
      refine ⟨_, Tables.raw_row.mpr k, fun q hq => ?_⟩
      obtain ⟨h1, h2⟩ := g.parts t r _ k q hq
      exact ⟨q.2, by show (if q.2 < (a q.1).length then some q.2 else none) = _; rw [ite_eq_left h1], h2⟩
    · cases h

/-- **What a module's own file is written of is what its writer asks for,** whoever puts the rows in: each is made once, and behind what it refers to (`intern_good`); where some of its first ones stand at one time (`Gathered::counts`, a group's end), they stand there for good, and refer to nothing behind them. -/
theorem own_rows_fit {a : Tables} (g : a.Good) (first : noTables.Le a) :
    -- each row under its own number
    (∀ t r x, a.raw.row t r = ok x → (a.raw.renumbered (asTheyAre a)).row t r = ok x) ∧
      (∀ {s : Content}, s.Has (a.raw.renumbered (asTheyAre a)) → (a 0).length ≤ 2 ^ 31 → (∀ t, t < 10 → (a t).length < 2 ^ 32) →
        (∀ (i : Nat) (n : Name), s.names[i]? = some n → n.Fits i) ∧ (∀ (i : Nat) (l : Level), s.levels[i]? = some l → l.Fits i) ∧ (∀ t, t = 3 ∨ t = 9 → ∀ r ∈ s.lists t, ∀ v ∈ r, v < 2 ^ 32) ∧
          (∀ (i : Nat) (e : Expr), s.exprs[i]? = some e → e.Fits i) ∧ (∀ (i : Nat) (v : Value), s.values[i]? = some v → ∀ x ∈ v.refs, x.Fits i) ∧ s.Closed) ∧
      -- the first rows, as many as there were at some time
      ∀ {b : Tables}, b.Good → b.Le a → ∀ t (r : Nat) x, a.raw.row t r = ok x → r < (b t).length → ∀ s ∈ x.refers, s.2 < (b s.1).length := by
  have good := asTheyAre_good g
  have new : ∀ s : Spot, s.2 < (a s.1).length → (asTheyAre a).new s = some s.2 := fun s lt => by show (if s.2 < (a s.1).length then some s.2 else none) = _; rw [ite_eq_left lt]
  have len : ∀ t, ((asTheyAre a).old t).length = (a t).length := fun t => List.length_range
  have zero : (a 0)[0]? = some (.name .anonymous) := first.at_ (t := 0) rfl
  have z := (List.getElem?_eq_some_iff.mp zero).1
  refine ⟨fun t r x h => ?_, fun has names few => ?_, fun gb le t r x h lt s hs => ?_⟩
  · have k := Tables.raw_row.mp h
    have lt := (List.getElem?_eq_some_iff.mp k).1
    obtain ⟨y, e1, -, e2⟩ := renumbered_is good (new (t, r) lt)
    rw [h] at e1; cases e1
    rw [e2]
    congr 1
    refine RawRow.whole (bare_renumber _ _) ?_
    rw [refers_renumber]
    conv => rhs; rw [← List.map_id x.refers]
    refine List.map_congr_left fun q hq => ?_
    rw [to, Order.at_is (new q (g.parts t r x k q hq).1)]; rfl
  · exact rows_fit g.checked (fun t r x h => g.typed t x (List.mem_of_getElem? (Tables.raw_row.mp h))) (fun r hr => g.once 0 r 0 _ (Tables.raw_row.mp hr) zero) good (new (0, 0) z) (fun t ht => by rw [len]; exact few t ht) (by rw [len]; exact names) has
  · have k := Tables.raw_row.mp h
    have k' := List.getElem?_eq_getElem lt
    have := le.at_ k'
    rw [this] at k; cases k
    exact (gb.parts t r _ k' s hs).1

end RowsOfAFile

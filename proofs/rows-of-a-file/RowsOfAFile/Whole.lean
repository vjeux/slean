import RowsOfAFile.Groups

/-!
# All of it: what `of_rows` writes, whoever opens it reads

`of_rows` and `Front::bytes` of `write.rs` as a whole, and that each row and each hash is found in what they make.
-/

namespace RowsOfAFile

open Out

/-! ## As it's written -/

/-- `MOST_UNPACKED`. -/
def Content.isLong (s : Content) (t a b : Nat) : Bool := (s.piece t a b).length > 2 ^ 16

/-- What of the front no row needs: the modules by their names' hashes, the names that two modules have, what an importer knows each official file by (24 bytes each); and the makers of the modules, each two texts. -/
structure Rest where
  byName : List (Nat × Nat)
  ofTwo : List Nat
  sums : List Bytes
  makers : List (Bytes × Bytes)

/-- A text of a maker. -/
def putText (b : Bytes) : Bytes := bytes 4 b.length ++ b

/-- The makers' array, with zeros up to a multiple of 4. -/
def putMakers (l : List (Bytes × Bytes)) : Bytes :=
  let b := (l.map fun m => putText m.1 ++ putText m.2).flatten
  b ++ zeros ((4 - b.length % 4) % 4)

/-- `begins`: of each piece how much the rows before it have, and all of them. -/
def beginsOf (s : Content) (t : Nat) (runs : List RunRow) : List Nat := (firstRows runs ++ [s.count t]).map (s.before t)
/-- `firsts`: of each piece its first hash. -/
def firstsOf (s : Content) (t : Nat) (runs : List RunRow) : List Nat := (firstRows runs).map fun r => firstHash ((s.index t).drop r)

/-- What the first loop of `Front::bytes` makes of the table `t`. -/
def arraysOfTable (s : Content) (all : List Piece) (t : Nat) : List Arr :=
  let runs := putRuns t (s.count t) all
  if runs = [] then [] else
    [⟨0, t, runs.length, (runs.map putRunRow).flatten⟩] ++
    (if t = 1 ∨ t = 3 ∨ t = 8 then [⟨2, t, (beginsOf s t runs).length, ((beginsOf s t runs).map (bytes 4)).flatten⟩] else []) ++
    (if t = 12 ∨ t = 13 then [⟨5, t, (firstsOf s t runs).length, ((firstsOf s t runs).map (bytes 4)).flatten⟩] else [])

/-- The arrays that every file has once. -/
def arraysOnce (s : Content) (rows : List PieceRow) (mods : List (List Nat × Bytes)) (x : Rest) : List Arr :=
  [⟨1, 0, rows.length, (rows.map putPieceRow).flatten⟩, ⟨3, 0, mods.length, (mods.map putModule).flatten⟩, ⟨4, 0, x.byName.length, (x.byName.map putPair).flatten⟩, ⟨6, 8, s.shapes.length, (s.shapes.map putShapeRow).flatten⟩, ⟨9, 0, x.makers.length, putMakers x.makers⟩] ++
    (if x.ofTwo = [] then [] else [⟨7, 0, x.ofTwo.length, (x.ofTwo.map (bytes 4)).flatten⟩]) ++ (if x.sums = [] then [] else [⟨10, 0, x.sums.length, x.sums.flatten⟩])

/-- `arrays` in `Front::bytes`, as they're gathered. -/
def arraysOf (s : Content) (all : List Piece) (rows : List PieceRow) (mods : List (List Nat × Bytes)) (x : Rest) : List Arr := ((List.range TABLES).map (arraysOfTable s all)).flatten ++ arraysOnce s rows mods x

/-- `arrays.sort_by_key(|a| (a.0, a.1))`. -/
def isBefore (a b : Arr) : Bool := a.what < b.what ∨ a.what = b.what ∧ a.table ≤ b.table
def inOrder (l : List Arr) : List Arr := l.mergeSort isBefore

/-- `pieces` for each of them. -/
def packAll (hash : Bytes → Bytes) (isLibrary : Bool) : List Bytes → Out (List (PieceRow × Bytes))
  | [] => ok []
  | b :: l => do
    let p ← packPiece hash isLibrary b
    let l ← packAll hash isLibrary l
    ok (p :: l)

/-- What `of_rows` is given beside the rows: which kind of file it is, its flags and slean's number; the first module's levels, the groups, the modules (each its 16 numbers and 32 bytes) and the rest. -/
structure Given where
  isLibrary : Bool
  kind : UInt8
  flags : UInt8
  number : Bytes
  levels : List (Nat × Nat)
  ends : List Ending
  modules : List (List Nat × Bytes)
  rest : Rest

/-- The pieces of all tables, in their order in the file. -/
def Given.pieces (g : Given) (s : Content) : List Piece := piecesOf s.isLong (stretches s.count g.levels g.isLibrary (fun _ => 0) g.ends)
/-- What each one says. -/
def Given.plain (g : Given) (s : Content) : List Bytes := (g.pieces s).map fun p => s.piece p.table p.first p.last
/-- The front, with these pieces. -/
def Given.front (g : Given) (s : Content) (rows : List PieceRow) : List Arr := inOrder (arraysOf s (g.pieces s) rows g.modules g.rest)

/-- **`of_rows`.** (`shape` is asked for each value before anything is written.) -/
def ofRows (hash : Bytes → Bytes) (g : Given) (s : Content) : Out Bytes := do
  let _ ← when (decide (∀ v ∈ s.values, v.Whole))
  let made ← packAll hash g.isLibrary (g.plain s)
  let front := putFront (g.front s (made.map Prod.fst))
  if front.length < 2 ^ 32 then ok (putFile hash g.kind g.flags g.number front (made.map Prod.snd) []) else no

/-! ## The pieces -/

theorem packAll_is {hash : Bytes → Bytes} {isLibrary : Bool} {l : List Bytes} {made : List (PieceRow × Bytes)} (h : packAll hash isLibrary l = ok made) :
    made.length = l.length ∧ ∀ (c : Nat) (b : Bytes) (m : PieceRow × Bytes), l[c]? = some b → made[c]? = some m → Packed hash b m.1 m.2 := by
  induction l generalizing made with
  | nil => cases h; exact ⟨rfl, by simp⟩
  | cons b l ih =>
    rw [packAll] at h
    obtain ⟨p, e1, h⟩ := then_ok.mp h
    obtain ⟨r, e2, h⟩ := then_ok.mp h
    cases h
    obtain ⟨i1, i2⟩ := ih e2
    refine ⟨by simp [i1], fun c x m hx hm => ?_⟩
    cases c with
    | zero => simp at hx hm; subst hx; subst hm; exact packPiece_is e1
    | succ c => exact i2 c x m (by simpa using hx) (by simpa using hm)

theorem packAll_ok {hash : Bytes → Bytes} {isLibrary : Bool} {l : List Bytes} (h : ∀ b ∈ l, b.length < 2 ^ 32) : ∃ made, packAll hash isLibrary l = ok made := by
  induction l with
  | nil => exact ⟨_, rfl⟩
  | cons b l ih =>
    obtain ⟨h1, h2⟩ := List.forall_mem_cons.mp h
    obtain ⟨p, x, e1⟩ := packPiece_ok (hash := hash) (isLibrary := isLibrary) h1
    obtain ⟨r, e2⟩ := ih h2
    rw [packAll, e1]
    simp only [ok_then]
    rw [e2]
    exact ⟨_, rfl⟩

theorem halves_shift {long : Nat → Nat → Bool} {t g s first last : Nat} : ∀ p ∈ halves long t g s first last, p.shift ≤ s ∧ p.group = g := by
  induction s generalizing first last with
  | zero => simp [halves]
  | succ s ih =>
    rw [halves]
    split
    · intro p hp
      rcases List.mem_append.mp hp with m | m
      · have := ih p m; exact ⟨by omega, this.2⟩
      · split at m
        · have := ih p m; exact ⟨by omega, this.2⟩
        · simp at m
    · intro p hp; simp at hp; subst hp; exact ⟨Nat.le_refl _, rfl⟩

theorem blocks_shift {long : Nat → Nat → Bool} {t g s first last : Nat} : ∀ p ∈ blocks long t g s first last, p.shift ≤ s ∧ p.group = g := by
  induction hn : last - first using Nat.strongRecOn generalizing first with
  | _ n ih =>
    rw [blocks]
    split
    · have := Nat.two_pow_pos s
      intro p hp
      rcases List.mem_append.mp hp with m | m
      · exact halves_shift p m
      · exact ih (last - (first + 2 ^ s)) (by omega) rfl p m
    · intro p hp; simp at hp

theorem stretches_are {count : Nat → Nat} {levels : List (Nat × Nat)} {isLibrary : Bool} {last : Nat → Nat} {l : List Ending} : ∀ x ∈ stretches count levels isLibrary last l, x.table < TABLES ∧ x.first < x.last ∧ x.shift ≤ 13 ∧ ∃ g ∈ l, x.group = g.group := by
  induction l generalizing last with
  | nil => simp [stretches]
  | cons g l ih =>
    intro x hx
    rcases List.mem_append.mp hx with m | m
    · obtain ⟨h1, h2, h3, h4⟩ := stretchesIn_tables x m
      refine ⟨?_, h2, h3, g, List.mem_cons_self, h4⟩
      have : ∀ t ∈ IN_A_GROUP, t < TABLES := by decide
      exact this _ h1
    · obtain ⟨h1, h2, h3, g', h4, h5⟩ := ih x m
      exact ⟨h1, h2, h3, g', List.mem_cons_of_mem _ h4, h5⟩

theorem Given.pieces_are {g : Given} {s : Content} : ∀ p ∈ g.pieces s, p.table < TABLES ∧ p.shift ≤ 13 ∧ (p.shift > 0 → (s.piece p.table p.first p.last).length ≤ 2 ^ 16) ∧ ∃ e ∈ g.ends, p.group = e.group := by
  intro p hp
  have st := stretches_are (count := s.count) (levels := g.levels) (isLibrary := g.isLibrary) (last := fun _ => 0) (l := g.ends)
  obtain ⟨x, hx, e, hb⟩ := piecesOf_tables (fun x hx => ⟨(st x hx).2.1, (st x hx).2.2.1⟩) p hp
  obtain ⟨h1, h2, h3, y, h4, h5⟩ := st x hx
  have b := blocks_shift p hb
  refine ⟨by omega, by omega, fun h => ?_, y, h4, by rw [b.2, h5]⟩
  have := blocks_short p hb h
  rw [e]
  simpa [Content.isLong] using this

/-! ## Far references -/

theorem mostFar_le (rows : List RefRow) : mostFar (farOf rows) ≤ rows.length := by
  have each : ∀ k, (farOf rows k).length ≤ rows.length := fun k => by
    unfold farOf
    refine Nat.le_trans (length_done _) ?_
    rw [List.length_map]
    exact List.length_filter_le _ _
  unfold mostFar
  have : ∀ (l : List Nat) (m : Nat), m ≤ rows.length → (∀ x ∈ l, x ≤ rows.length) → l.foldl max m ≤ rows.length := by
    intro l
    induction l with
    | nil => intro m h _; exact h
    | cons a l ih =>
      intro m h g
      obtain ⟨g1, g2⟩ := List.forall_mem_cons.mp g
      exact ih (max m a) (by omega) g2
  refine this _ _ (Nat.zero_le _) fun x hx => ?_
  obtain ⟨k, -, rfl⟩ := List.mem_map.mp hx
  exact each k

theorem refs_le_piece (shapes : List Shape) (from_ : Nat) (vs : List Value) : (refRows from_ vs).length ≤ (putValues shapes from_ vs).length := by
  simp only [putValues, List.length_append, List.length_map]; omega

/-! ## The front's arrays -/

theorem length_put {α : Type} {put : α → Bytes} {n : Nat} {l : List α} (h : ∀ a ∈ l, (put a).length = n) : ((l.map put).flatten).length = n * l.length := by
  induction l with
  | nil => simp
  | cons a l ih =>
    obtain ⟨h1, h2⟩ := List.forall_mem_cons.mp h
    simp only [List.map_cons, List.flatten_cons, List.length_append, h1, ih h2, List.length_cons, Nat.mul_add, Nat.mul_one]
    omega

/-- Of what kind an array of a table is. -/
theorem arraysOfTable_is {s : Content} {all : List Piece} {t : Nat} : ∀ a ∈ arraysOfTable s all t, a.table = t ∧ putRuns t (s.count t) all ≠ [] ∧ (a.what = 0 ∨ a.what = 2 ∧ (t = 1 ∨ t = 3 ∨ t = 8) ∨ a.what = 5 ∧ (t = 12 ∨ t = 13)) ∧
    ∃ each, ENTRIES[a.what]? = some each ∧ 4 ≤ each ∧ a.bytes.length = each * a.count ∧ a.bytes.length % 4 = 0 := by
  intro a ha
  have four : ∀ (l : List Nat), ((l.map (bytes 4)).flatten).length = 4 * l.length := fun l => length_put fun _ _ => by simp
  unfold arraysOfTable at ha
  simp only at ha
  split at ha
  · simp at ha
  · next ne =>
    simp only [List.mem_append] at ha
    rcases ha with (m | m) | m
    · simp only [List.mem_singleton] at m
      subst m
      have := length_put (put := putRunRow) (n := 12) (l := putRuns t (s.count t) all) fun r _ => by simp [putRunRow]
      exact ⟨rfl, ne, .inl rfl, 12, rfl, by decide, this, by simp only [this]; omega⟩
    · split at m
      · next c =>
        simp only [List.mem_singleton] at m
        subst m
        exact ⟨rfl, ne, .inr (.inl ⟨rfl, c⟩), 4, rfl, by decide, four _, by simp only [four]; omega⟩
      · simp at m
    · split at m
      · next c =>
        simp only [List.mem_singleton] at m
        subst m
        exact ⟨rfl, ne, .inr (.inr ⟨rfl, c⟩), 4, rfl, by decide, four _, by simp only [four]; omega⟩
      · simp at m

theorem length_putText (b : Bytes) : (putText b).length = 4 + b.length := by simp [putText]

theorem length_putMakers (l : List (Bytes × Bytes)) : (putMakers l).length % 4 = 0 ∧ 8 * l.length ≤ (putMakers l).length := by
  have key : 8 * l.length ≤ ((l.map fun m => putText m.1 ++ putText m.2).flatten).length := by
    induction l with
    | nil => simp
    | cons m l ih => simp only [List.map_cons, List.flatten_cons, List.length_append, length_putText, List.length_cons]; omega
  simp only [putMakers, List.length_append, length_zeros]
  omega

/-- Of what kind the others are. -/
theorem arraysOnce_are {s : Content} {rows : List PieceRow} {mods : List (List Nat × Bytes)} {x : Rest} (sized : s.Sized mods) (sums : ∀ b ∈ x.sums, b.length = 24) (sum16 : ∀ r ∈ rows, r.sum.length = 16) : ∀ a ∈ arraysOnce s rows mods x,
    a.what < 11 ∧ a.what ≠ 0 ∧ a.what ≠ 2 ∧ a.what ≠ 5 ∧ a.table < 18 ∧ ∃ each, ENTRIES[a.what]? = some each ∧ a.bytes.length % 4 = 0 ∧ 4 * a.count ≤ a.bytes.length ∧ each * a.count ≤ a.bytes.length ∧ (a.what ≠ 9 → a.bytes.length = each * a.count) := by
  intro a ha
  have one : ∀ {what table count each : Nat} {b : Bytes}, what < 11 ∧ what ≠ 0 ∧ what ≠ 2 ∧ what ≠ 5 ∧ table < 18 → ENTRIES[what]? = some each → 4 ≤ each → each % 4 = 0 → b.length = each * count → a = ⟨what, table, count, b⟩ →
      a.what < 11 ∧ a.what ≠ 0 ∧ a.what ≠ 2 ∧ a.what ≠ 5 ∧ a.table < 18 ∧ ∃ each, ENTRIES[a.what]? = some each ∧ a.bytes.length % 4 = 0 ∧ 4 * a.count ≤ a.bytes.length ∧ each * a.count ≤ a.bytes.length ∧ (a.what ≠ 9 → a.bytes.length = each * a.count) := by
    intro what table count each b h1 h2 h3 h4 h5 e
    subst e
    refine ⟨h1.1, h1.2.1, h1.2.2.1, h1.2.2.2.1, h1.2.2.2.2, each, h2, ?_, ?_, by simp only [h5]; exact Nat.le_refl _, fun _ => h5⟩
    · simp only [h5, Nat.mul_mod, h4, Nat.zero_mul, Nat.zero_mod]
    · simp only [h5]; exact Nat.mul_le_mul_right _ h3
  simp only [arraysOnce, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with ((e | e | e | e | e) | m) | m
  · exact one (each := 24) (by decide) rfl (by decide) (by decide) (length_put fun r hr => by simp [putPieceRow, sum16 r hr]) e
  · exact one (each := 96) (by decide) rfl (by decide) (by decide) (length_put fun m hm => length_putModule (sized.modules m hm)) e
  · exact one (each := 8) (by decide) rfl (by decide) (by decide) (length_put fun m _ => by simp [putPair]) e
  · exact one (each := 24) (by decide) rfl (by decide) (by decide) (length_put fun y hy => by simp [putShapeRow, (sized.shapes y hy).2.2.2.2.2.1]) e
  · subst e
    obtain ⟨h1, h2⟩ := length_putMakers x.makers
    exact ⟨show 9 < 11 by decide, show 9 ≠ 0 by decide, show 9 ≠ 2 by decide, show 9 ≠ 5 by decide, show 0 < 18 by decide, 0, rfl, h1, by simp only; omega, by simp only [Nat.zero_mul]; exact Nat.zero_le _, fun h => absurd rfl h⟩
  · split at m
    · simp at m
    · simp only [List.mem_singleton] at m
      exact one (each := 4) (by decide) rfl (by decide) (by decide) (length_put fun _ _ => by simp) m
  · split at m
    · simp at m
    · simp only [List.mem_singleton] at m
      have := length_put (put := id) (n := 24) (l := x.sums) sums
      rw [List.map_id] at this
      exact one (each := 24) (by decide) rfl (by decide) (by decide) this m

/-- No two arrays are of one kind and one table. -/
theorem arrays_apart {s : Content} {all : List Piece} {rows : List PieceRow} {mods : List (List Nat × Bytes)} {x : Rest} (sized : s.Sized mods) (sums : ∀ b ∈ x.sums, b.length = 24) (sum16 : ∀ r ∈ rows, r.sum.length = 16) :
    (arraysOf s all rows mods x).Pairwise fun a b => ¬(a.what = b.what ∧ a.table = b.table) := by
  unfold arraysOf
  refine List.pairwise_append.mpr ⟨List.pairwise_flatten.mpr ⟨fun l hl => ?_, ?_⟩, ?_, fun a ha b hb c => ?_⟩
  · obtain ⟨t, -, rfl⟩ := List.mem_map.mp hl
    unfold arraysOfTable
    simp only
    split
    · exact .nil
    · by_cases c1 : t = 1 ∨ t = 3 ∨ t = 8 <;> by_cases c2 : t = 12 ∨ t = 13 <;> simp [c1, c2]
  · rw [List.pairwise_map]
    refine List.pairwise_lt_range.imp fun {t u} lt a ha b hb c => ?_
    have := (arraysOfTable_is a ha).1
    have := (arraysOfTable_is b hb).1
    omega
  · unfold arraysOnce
    by_cases c1 : x.ofTwo = [] <;> by_cases c2 : x.sums = [] <;> simp [c1, c2]
  · obtain ⟨l, hl, ha⟩ := List.mem_flatten.mp ha
    obtain ⟨t, -, rfl⟩ := List.mem_map.mp hl
    have h1 := (arraysOfTable_is a ha).2.2.1
    have h2 := arraysOnce_are sized sums sum16 b hb
    omega

theorem inOrder_is {l : List Arr} (h : l.Pairwise fun a b => ¬(a.what = b.what ∧ a.table = b.table)) : (inOrder l).Pairwise fun a b => a.what < b.what ∨ a.what = b.what ∧ a.table < b.table := by
  have sorted : (inOrder l).Pairwise fun a b => isBefore a b = true := List.pairwise_mergeSort (fun a b c h1 h2 => by simp only [isBefore, decide_eq_true_eq] at *; omega) (fun a b => by simp only [isBefore, Bool.or_eq_true, decide_eq_true_eq]; omega) l
  have apart : (inOrder l).Pairwise fun a b => ¬(a.what = b.what ∧ a.table = b.table) := ((List.mergeSort_perm l isBefore).pairwise_iff fun h c => h ⟨c.1.symm, c.2.symm⟩).mpr h
  exact (sorted.and apart).imp fun {a b} h => by
    obtain ⟨h1, h2⟩ := h
    simp only [isBefore, decide_eq_true_eq] at h1
    omega

theorem mem_inOrder {l : List Arr} {a : Arr} : a ∈ inOrder l ↔ a ∈ l := List.mem_mergeSort

/-- **The front that's written has all that its reader looks for.** -/
theorem front_is {s : Content} {all : List Piece} {rows : List PieceRow} {mods : List (List Nat × Bytes)} {x : Rest} (sized : s.Sized mods) (sums : ∀ b ∈ x.sums, b.length = 24) (sum16 : ∀ r ∈ rows, r.sum.length = 16)
    (small : (putFront (inOrder (arraysOf s all rows mods x))).length < 2 ^ 32) (pairs : ∀ y ∈ x.byName, y.1 < 2 ^ 32 ∧ y.2 < 2 ^ 32) : FrontOf s all rows mods x.makers.length x.byName (inOrder (arraysOf s all rows mods x)) := by
  have mem : ∀ a, a ∈ inOrder (arraysOf s all rows mods x) ↔ (∃ t, t < TABLES ∧ a ∈ arraysOfTable s all t) ∨ a ∈ arraysOnce s rows mods x := fun a => by
    rw [mem_inOrder, arraysOf, List.mem_append, List.mem_flatten]
    refine or_congr ⟨fun h => ?_, fun h => ?_⟩ Iff.rfl
    · obtain ⟨l, hl, ha⟩ := h
      obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hl
      exact ⟨t, List.mem_range.mp ht, ha⟩
    · obtain ⟨t, ht, ha⟩ := h
      exact ⟨_, List.mem_map.mpr ⟨t, List.mem_range.mpr ht, rfl⟩, ha⟩
  have once : ∀ a, a ∈ arraysOnce s rows mods x → a ∈ inOrder (arraysOf s all rows mods x) := fun a h => (mem a).mpr (.inr h)
  have table : ∀ t, t < TABLES → ∀ a, a ∈ arraysOfTable s all t → a ∈ inOrder (arraysOf s all rows mods x) := fun t ht a h => (mem a).mpr (.inl ⟨t, ht, h⟩)
  have inside : ∀ a, a ∈ inOrder (arraysOf s all rows mods x) → a.bytes.length < 2 ^ 32 := fun a h => by
    have : a.bytes.length ≤ (((inOrder (arraysOf s all rows mods x)).map Arr.bytes).flatten).length := by
      rw [List.length_flatten, List.map_map]
      exact mem_le_sum (List.mem_map.mpr ⟨a, h, rfl⟩)
    rw [length_putFront] at small
    omega
  -- what isn't there: arrays of a table are of that table
  have none_ : ∀ t, t < TABLES → putRuns t (s.count t) all = [] → ∀ w, w = 0 ∨ w = 2 ∨ w = 5 → ∀ a ∈ inOrder (arraysOf s all rows mods x), ¬(a.what = w ∧ a.table = t) := fun t _ e w hw a ha c => by
    rcases (mem a).mp ha with ⟨u, _, m⟩ | m
    · obtain ⟨h1, h2, -⟩ := arraysOfTable_is a m
      have : u = t := by omega
      subst this
      exact h2 e
    · have := arraysOnce_are sized sums sum16 a m
      omega
  refine ⟨⟨inOrder_is (arrays_apart sized sums sum16), fun a ha => ?_, fun a ha each he => ?_, small⟩, once _ ?_, fun t ht => ⟨fun e => none_ t ht e 0 (.inl rfl), fun ne => table t ht _ ?_⟩, fun t ht => ⟨fun e => none_ t (by rcases ht with e | e | e <;> subst e <;> decide) e 2 (.inr (.inl rfl)), fun ne => table t (by rcases ht with e | e | e <;> subst e <;> decide) _ ?_⟩,
    fun t ht => ⟨fun e => none_ t (by rcases ht with e | e <;> subst e <;> decide) e 5 (.inr (.inr rfl)), fun ne => table t (by rcases ht with e | e <;> subst e <;> decide) _ ?_⟩, once _ ?_, once _ ?_, ⟨putMakers x.makers, once _ ?_⟩, once _ ?_, pairs⟩
  · have := inside a ha
    rcases (mem a).mp ha with ⟨t, ht, m⟩ | m
    · obtain ⟨h1, -, h3, each, -, h5, h6, -⟩ := arraysOfTable_is a m
      have := Nat.mul_le_mul_right a.count h5
      unfold TABLES at ht
      omega
    · obtain ⟨h1, -, -, -, h2, each, -, -, h4, -⟩ := arraysOnce_are sized sums sum16 a m
      omega
  · rcases (mem a).mp ha with ⟨t, ht, m⟩ | m
    · obtain ⟨-, -, -, each', h4, -, h6, h7⟩ := arraysOfTable_is a m
      rw [he] at h4; cases h4
      exact ⟨h7, by omega, fun _ => h6⟩
    · obtain ⟨-, -, -, -, -, each', h3, h4, -, h5, h6⟩ := arraysOnce_are sized sums sum16 a m
      rw [he] at h3; cases h3
      exact ⟨h4, h5, h6⟩
  · simp [arraysOnce]
  · unfold arraysOfTable
    simp only [ne, ↓reduceIte, List.mem_append, List.mem_singleton, true_or]
  · unfold arraysOfTable
    simp only [ne, ht, ↓reduceIte, List.mem_append, List.mem_singleton]
    exact .inl (.inr rfl)
  · unfold arraysOfTable
    simp only [ne, ht, ↓reduceIte, List.mem_append, List.mem_singleton]
    exact .inr rfl
  · simp [arraysOnce]
  · simp [arraysOnce]
  · simp [arraysOnce]
  · simp [arraysOnce]

/-! ## The whole -/

/-- Where a file is written each value has parts of the sort that its kind has. -/
theorem ofRows_whole {hash : Bytes → Bytes} {g : Given} {s : Content} {file : Bytes} (h : ofRows hash g s = ok file) : ∀ v ∈ s.values, v.Whole := by
  unfold ofRows at h
  obtain ⟨_, k, -⟩ := then_ok.mp h
  exact of_decide_eq_true (when_ok.mp k)

/-- What `of_rows` is given, with what's in it. `fits` and `sized` say what rows there can be, `refs` that no value has more than 2^28 references; `ends` and `own` are what `order.rs` and a module's row give. -/
structure Given.Right (g : Given) (s : Content) : Prop where
  numbered : g.number.length = 16
  fits : s.Fits g.rest.makers.length
  sized : s.Sized g.modules
  refs : ∀ v ∈ s.values, v.refs.length ≤ 2 ^ 28
  ends : Endings s.count g.isLibrary g.ends
  own : g.isLibrary = false → g.levels.length = 3 ∧ Chain 0 g.levels s.consts.length
  sums : ∀ b ∈ g.rest.sums, b.length = 24
  byName : InOrder g.rest.byName ∧ ∀ x ∈ g.rest.byName, x.1 < 2 ^ 32 ∧ x.2 < 2 ^ 32

/-- **What `of_rows` writes is opened,** and has what it was made of. `hash` is BLAKE3, of which nothing is taken for granted but that it gives 32 bytes; `behind` is what has been written behind the file since, `room` what was in the memory before that a piece is read into. -/
theorem what_is_written_is_opened {hash : Bytes → Bytes} {g : Given} {s : Content} {file : Bytes} (hashed : ∀ x, (hash x).length = 32) (right : g.Right s) (h : ofRows hash g s = ok file) (behind : Bytes) :
    ∃ k, openFile hash g.number (file ++ behind) = ok k ∧ k.byName = g.rest.byName ∧ s.Cut (g.pieces s) ∧ (∀ p ∈ g.pieces s, p.group < 256) ∧ ∀ (room : Nat → Bytes), ∃ behind' : Nat → Bytes, (∀ c, (behind' c).length = SPARE) ∧
      Agree (k.opened hash (file ++ behind) room) (s.opened (g.pieces s) g.rest.makers.length behind') := by
  obtain ⟨numbered, fits, sized, refs, ends, own, sums, byName⟩ := right
  unfold ofRows at h
  obtain ⟨_, -, h⟩ := then_ok.mp h
  obtain ⟨made, h1, h⟩ := then_ok.mp h
  simp only at h
  split at h
  · next small =>
    cases h
    obtain ⟨m1, m2⟩ := packAll_is h1
    have len : (g.plain s).length = (g.pieces s).length := by simp [Given.plain]
    have made_ : PackedAll hash s (g.pieces s) (made.map Prod.fst) (made.map Prod.snd) := by
      refine ⟨by simp; omega, by simp; omega, fun c p r x hp hr hx => ?_⟩
      rw [List.getElem?_map] at hr hx
      obtain ⟨m, hm, rfl⟩ := Option.map_eq_some_iff.mp hr
      rw [hm] at hx
      simp only [Option.map_some, Option.some.injEq] at hx
      subst hx
      exact m2 c _ m (by unfold Given.plain; rw [List.getElem?_map, hp]; rfl) hm
    have packed : ∀ p ∈ g.pieces s, (s.piece p.table p.first p.last).length < 2 ^ 32 := fun p hp => by
      obtain ⟨c, hc⟩ := List.getElem?_of_mem hp
      have lt := (List.getElem?_eq_some_iff.mp hc).1
      have hm : made[c]? = some made[c] := List.getElem?_eq_getElem (by omega)
      exact (m2 c _ _ (by unfold Given.plain; rw [List.getElem?_map, hc]; rfl) hm).short.2
    have sum16 : ∀ r ∈ made.map Prod.fst, r.sum.length = 16 := fun r hr => by
      obtain ⟨c, hc⟩ := List.getElem?_of_mem hr
      rw [List.getElem?_map] at hc
      obtain ⟨m, hm, rfl⟩ := Option.map_eq_some_iff.mp hc
      have lt := (List.getElem?_eq_some_iff.mp hm).1
      rw [(m2 c _ m (List.getElem?_eq_getElem (by omega)) hm).sum]
      simp [hashed]
    have front := front_is (all := g.pieces s) (rows := made.map Prod.fst) (x := g.rest) sized sums sum16 small byName.2
    have cut : s.Cut (g.pieces s) := by
      refine ⟨fun t ht => all_follow ends own ht, fun p hp => (g.pieces_are p hp).1, ?_, fun p hp => ⟨packed p hp, (g.pieces_are p hp).2.2.1⟩, fun p hp => (g.pieces_are p hp).2.1, fun p hp hk => ?_⟩
      · have := front.arrs.what _ front.pieces
        simp only [List.length_map] at this
        omega
      · refine Nat.le_trans (mostFar_le _) ?_
        by_cases z : p.shift > 0
        · have := (g.pieces_are p hp).2.2.1 z
          unfold Content.piece at this
          rw [hk] at this
          have := refs_le_piece s.shapes p.first (between s.values p.first p.last)
          simp only at *
          omega
        · -- one row
          have f := (all_follow (long := s.isLong) ends own (g.pieces_are p hp).1).inside.2 p hp rfl
          have : p.shift = 0 := by omega
          rw [this] at f
          rw [length_refRows]
          have one : (between s.values p.first p.last).length ≤ 1 := by simp [between]; omega
          match hb : between s.values p.first p.last, one with
          | [], _ => simp
          | [v], _ =>
            have := refs v (mem_between (hb ▸ List.mem_cons_self))
            simpa using this
    have group : ∀ p ∈ g.pieces s, p.group < 256 := fun p hp => by
      obtain ⟨-, -, -, e, he, eq⟩ := g.pieces_are p hp
      have := List.mem_map_of_mem (f := Ending.group) he
      rw [ends.groups] at this
      rw [eq]
      split at this <;> simp at this <;> omega
    have whole : putFile hash g.kind g.flags g.number (putFront (g.front s (made.map Prod.fst))) (made.map Prod.snd) [] ++ behind = putFile hash g.kind g.flags g.number (putFront (g.front s (made.map Prod.fst))) (made.map Prod.snd) behind := by
      simp [putFile]
    rw [whole]
    obtain ⟨k, e1, e2, r⟩ := written_file_is_opened hashed numbered fits sized cut group made_ front (behind := behind) (kind := g.kind) (flags := g.flags)
    exact ⟨k, e1, e2, cut, group, r⟩
  · cases h


/-- `ExprChecks`: which numbers a file's own reader knows, for the expression `id`: a part comes before it, and each other table has so many rows. -/
def Opened.checks (f : Opened) (id : Nat) : Checks := ⟨fun x => x < id, fun x => x < (f.tables 0).n, fun x => x < (f.tables 2).n, fun x => x < (f.tables 3).n, fun x => x < (f.tables 5).n, fun x => x < (f.tables 1).n, fun x => x < (f.tables 6).n⟩
/-- What it gives for the row `id` of the table `t`. -/
def Opened.own (f : Opened) (j : Junk) (t id : Nat) : Out Row := f.ask j (f.checks id) t id

/-- The same numbers, of the rows that were written; and that each number in an expression is one of these. -/
def Content.checks (s : Content) (id : Nat) : Checks := ⟨fun x => x < id, fun x => x < s.count 0, fun x => x < s.count 2, fun x => x < s.count 3, fun x => x < s.count 5, fun x => x < s.count 1, fun x => x < s.count 6⟩
def Content.Closed (s : Content) : Prop := ∀ (i : Nat) (e : Expr), s.exprs[i]? = some e → e.Known (s.checks i)

theorem Content.row_none {s : Content} {t id : Nat} (h : s.row t id = none) : s.count t ≤ id := by
  unfold Content.row at h
  unfold Content.count
  split at h <;> simpa using h

/-- **Whoever opens what `of_rows` wrote and asks for a row of any table gets the one that was written, and an error where there's none.** `j` is what was in the memory before that a piece is worked out in. -/
theorem each_row_is_read {hash : Bytes → Bytes} {g : Given} {s : Content} {file : Bytes} (hashed : ∀ x, (hash x).length = 32) (right : g.Right s) (closed : s.Closed) (h : ofRows hash g s = ok file) (behind : Bytes) :
    ∃ k, openFile hash g.number (file ++ behind) = ok k ∧ ∀ (room : Nat → Bytes) (j : Junk) (t id : Nat), t < TABLES → (k.opened hash (file ++ behind) room).own j t id = match s.row t id with
      | some row => ok row
      | none => no := by
  obtain ⟨k, e, -, cut, group, r⟩ := what_is_written_is_opened hashed right h behind
  refine ⟨k, e, fun room j t id ht => ?_⟩
  obtain ⟨behind', b16, agree⟩ := r room
  have n : ∀ t, t < TABLES → ((k.opened hash (file ++ behind) room).tables t).n = s.count t := fun t ht => by
    obtain ⟨x, T, -, -, h3, h4, -⟩ := written_table right.fits cut group g.rest.makers.length behind' ht
    rw [agree.tables t ht, h3, h4]
  have same : (k.opened hash (file ++ behind) room).checks id = s.checks id := by
    unfold Opened.checks Content.checks
    rw [n 0 (by decide), n 1 (by decide), n 2 (by decide), n 3 (by decide), n 5 (by decide), n 6 (by decide)]
  unfold Opened.own
  rw [same]
  cases hr : s.row t id with
  | none =>
    have := s.row_none hr
    unfold Opened.ask
    rw [n t ht, ite_eq_left this]
  | some row =>
    rw [agree.ask j _ ht id]
    refine written_rows_are_read right.fits (ofRows_whole h) cut b16 j _ ht hr fun x hx => ?_
    subst hx
    -- (only the expressions' table has expressions)
    have : kindOf t = .exprs ∧ s.exprs[id]? = some x := by
      unfold Content.row at hr
      split at hr <;> simp_all
    exact closed id x this.2

/-- **Whoever looks for a hash gets each row that has it, its number and its name's,** all of them, in their order, and so does whoever looks for all hashes from one to another. (`finds`, `among`, `foundRows`; the constants' index is the table 12, whose rows say no name, the functions' 13.) -/
theorem each_hash_is_found {hash : Bytes → Bytes} {g : Given} {s : Content} {file : Bytes} (hashed : ∀ x, (hash x).length = 32) (right : g.Right s) (h : ofRows hash g s = ok file) (behind : Bytes) :
    ∃ k, openFile hash g.number (file ++ behind) = ok k ∧ ∀ (room : Nat → Bytes) (j : Junk) (t : Nat) (named : Bool), kindOf t = .index named → 0 < s.count t →
      (∀ half, (k.opened hash (file ++ behind) room).found j t half named = ok (finds (foundRows (s.index t) s.functions named) half)) ∧ ∀ low high, low ≤ high → (k.opened hash (file ++ behind) room).hashed j t low high named = ok (among (foundRows (s.index t) s.functions named) low high) := by
  obtain ⟨k, e, -, cut, group, r⟩ := what_is_written_is_opened hashed right h behind
  refine ⟨k, e, fun room j t named hk h0 => ?_⟩
  obtain ⟨behind', b16, agree⟩ := r room
  exact found_agrees right.fits cut group b16 agree j hk h0

/-- **Whoever asks whose a constant is gets the module that has it, and the level that has it there.** -/
theorem each_constant_has_its_module {hash : Bytes → Bytes} {g : Given} {s : Content} {file : Bytes} (hashed : ∀ x, (hash x).length = 32) (right : g.Right s) (h : ofRows hash g s = ok file) (behind : Bytes) :
    ∃ k, openFile hash g.number (file ++ behind) = ok k ∧ k.modules = s.modules ∧ ∀ id, id < s.consts.length → ∃ m level row x a b c, moduleOf k.modules id = ok (m, level) ∧ s.modules[m]? = some row ∧ row[3]? = some x ∧ row[4]? = some a ∧ row[5]? = some b ∧ row[6]? = some c ∧
      (level = 0 ∧ x ≤ id ∧ id < x + a ∨ level = 1 ∧ x + a ≤ id ∧ id < x + a + b ∨ level = 2 ∧ x + a + b ≤ id ∧ id < x + a + b + c) := by
  obtain ⟨k, e, -, -, -, r⟩ := what_is_written_is_opened hashed right h behind
  obtain ⟨_, -, agree⟩ := r fun _ => []
  have same : k.modules = s.modules := agree.modules
  refine ⟨k, e, same, fun id hi => ?_⟩
  rw [same]
  exact moduleOf_is right.sized.follow hi

/-- And it's written, unless a value has parts that its kind has none of, or a piece would have 2^32 bytes or more, or the front. -/
theorem it_is_written {hash : Bytes → Bytes} {g : Given} {s : Content} (whole : ∀ v ∈ s.values, v.Whole) (pieces : ∀ b ∈ g.plain s, b.length < 2 ^ 32) : ∃ made, packAll hash g.isLibrary (g.plain s) = ok made ∧ ((putFront (g.front s (made.map Prod.fst))).length < 2 ^ 32 → ∃ file, ofRows hash g s = ok file) := by
  obtain ⟨made, e⟩ := packAll_ok (hash := hash) (isLibrary := g.isLibrary) pieces
  refine ⟨made, e, fun small => ?_⟩
  unfold ofRows
  rw [show decide (∀ v ∈ s.values, v.Whole) = true from decide_eq_true whole]
  simp only [when_true, ok_then]
  rw [e]
  simp only [ok_then]
  rw [ite_eq_left small]
  exact ⟨_, rfl⟩

end RowsOfAFile

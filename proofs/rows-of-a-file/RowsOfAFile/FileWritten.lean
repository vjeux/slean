import RowsOfAFile.File

/-!
# A file that was written: each row of each table
-/

namespace RowsOfAFile

open Out

/-! ## What a file can be made of -/

/-- What the rows have to be: a row's parts come before it, and each number has no more bits than there's room for. Of the rows that a file is made of that's so (`rows_fit`); where there are more than there's room for the writer gives an error (`Error::Full`). -/
structure Content.Fits (s : Content) (makers : Nat) : Prop where
  names : ∀ (i : Nat) (n : Name), s.names[i]? = some n → n.Fits i
  levels : ∀ (i : Nat) (l : Level), s.levels[i]? = some l → l.Fits i
  lists : ∀ t, ∀ r ∈ s.lists t, ∀ v ∈ r, v < 2 ^ 32
  exprs : ∀ (i : Nat) (e : Expr), s.exprs[i]? = some e → e.Fits i
  values : ∀ (i : Nat) (v : Value), s.values[i]? = some v → ∀ x ∈ v.refs, x.Fits i
  shapes : ∀ v ∈ s.values, shapeOf v ∈ s.shapes
  words : (s.values.map Value.words).sum < 2 ^ 32
  few : s.shapes.length ≤ 2 ^ 32
  consts : ∀ c ∈ s.consts, c.Fits
  parts : ∀ p ∈ s.parts, p.Fits makers s.modules
  index : ∀ t, ∀ r ∈ s.index t, r.1 < 2 ^ 32 ∧ r.2 < 2 ^ 32
  order : ∀ t, InOrder (s.index t)
  functions : s.functions.length = (s.index 13).length ∧ ∀ v ∈ s.functions, v < 2 ^ 32
  count : ∀ t, s.count t < 2 ^ 32

/-- How its rows are cut: the pieces of each table follow each other; one of several rows (`shift > 0`) has no more than 2^16 bytes, and none 2^32 or more; and none has more than 2^28 far references of one kind. -/
structure Content.Cut (s : Content) (all : List Piece) : Prop where
  follow : ∀ t, t < TABLES → Follow t 0 all (s.count t)
  known : ∀ p ∈ all, p.table < TABLES
  few : all.length < 2 ^ 32
  short : ∀ p ∈ all, (s.piece p.table p.first p.last).length < 2 ^ 32 ∧ (p.shift > 0 → (s.piece p.table p.first p.last).length ≤ 2 ^ 16)
  shift : ∀ p ∈ all, p.shift ≤ 13
  far : ∀ p ∈ all, kindOf p.table = .values → mostFar (farOf (refRows p.first (between s.values p.first p.last))) ≤ 2 ^ 28

/-! ## Each row has a byte at least -/

theorem length_flatten_ge {α : Type} {l : List α} {f : α → Bytes} (h : ∀ a ∈ l, 1 ≤ (f a).length) : l.length ≤ ((l.map f).flatten).length := by
  induction l with
  | nil => simp
  | cons a l ih =>
    obtain ⟨h1, h2⟩ := List.forall_mem_cons.mp h
    have := ih h2
    simp only [List.map_cons, List.flatten_cons, List.length_append, List.length_cons]; omega

theorem putNumber_some (v : Nat) : 1 ≤ (putNumber v).length := by unfold putNumber; split <;> simp

theorem length_putColumn_ge (l : List Nat) (last : Nat) : l.length ≤ (putColumn last l).length := by
  induction l generalizing last with
  | nil => simp
  | cons v l ih =>
    have := ih v
    have := putNumber_some (step64 v last)
    simp only [putColumn, List.length_append, List.length_cons]; omega

theorem length_putColumns_ge {n : Nat} (rows : List (List Nat)) (hn : 0 < n) : rows.length ≤ (putColumns n rows).length := by
  have : (putColumn 0 (rows.map fun r => r.getD 0 0)).length ≤ (putColumns n rows).length := by
    unfold putColumns
    rw [List.length_flatten]
    exact mem_le_sum (List.mem_map.mpr ⟨_, List.mem_map.mpr ⟨0, List.mem_range.mpr hn, rfl⟩, rfl⟩)
  have := length_putColumn_ge (rows.map fun r => r.getD 0 0) 0
  rw [List.length_map] at this
  omega

theorem length_putHashes_ge (l : List (Nat × Nat)) (last : Nat) : l.length ≤ (putHashes last l).length := by
  induction l generalizing last with
  | nil => simp
  | cons r l ih =>
    have := ih r.1
    have := putNumber_some (r.1 - last)
    simp only [putHashes, List.length_append, List.length_cons]; omega

/-- **A piece has a byte at least for each of its rows.** -/
theorem Content.piece_long (s : Content) {t a b : Nat} (h : b ≤ s.count t) : b - a ≤ (s.piece t a b).length := by
  unfold Content.count at h
  unfold Content.piece
  split at h
  · have := length_between (a := a) h
    simp only [putNames, List.length_append, List.length_map, length_nameRows]; omega
  · have := length_between (a := a) h
    have g := length_flatten_ge (l := (between (s.texts t) a b).map List.length) (f := putNumber) fun v _ => putNumber_some v
    simp only [putTexts, putCounts, List.length_append]; rw [List.length_map] at g; omega
  · have := length_between (a := a) h
    have g := length_putColumns_ge (n := 3) ((between s.levels a b).mapIdx fun i l => levelNumbers (a + i) l) (by decide)
    rw [List.length_mapIdx] at g; omega
  · have := length_between (a := a) h
    have g := length_flatten_ge (l := (between (s.lists t) a b).map List.length) (f := putNumber) fun v _ => putNumber_some v
    simp only [putLists, putCounts, List.length_append]; rw [List.length_map] at g; omega
  · have := length_between (a := a) h
    simp only [putExprs, List.length_append, List.length_map, length_exprRows]; omega
  · have := length_between (a := a) h
    simp only [putValues, List.length_append, List.length_map]; omega
  · have := length_between (a := a) h
    have g := length_putColumns_ge (n := 6) ((between s.consts a b).map constNumbers) (by decide)
    rw [List.length_map] at g; omega
  · have := length_between (a := a) h
    have g := length_putColumns_ge (n := 7) ((between s.parts a b).map partNumbers) (by decide)
    rw [List.length_map] at g; omega
  · have := length_between (a := a) h
    have g := length_putHashes_ge (between (s.index t) a b) (firstHash (between (s.index t) a b))
    simp only [putIndex, List.length_append]; omega

theorem Follow.inside {t a b : Nat} {ps : List Piece} (h : Follow t a ps b) : a ≤ b ∧ ∀ p ∈ ps, p.table = t → a ≤ p.first ∧ p.first < p.last ∧ p.last ≤ b ∧ p.last ≤ p.first + 2 ^ p.shift := by
  induction ps generalizing a with
  | nil => cases h; exact ⟨Nat.le_refl _, by simp⟩
  | cons q ps ih =>
    simp only [Follow] at h
    split at h
    · obtain ⟨h1, h2, h3, h4, h5⟩ := h
      obtain ⟨i1, i2⟩ := ih h5
      refine ⟨by omega, fun p hp ht => ?_⟩
      rcases List.mem_cons.mp hp with e | m
      · subst e; exact ⟨by omega, h2, i1, h3⟩
      · obtain ⟨j1, j2, j3, j4⟩ := i2 p m ht
        exact ⟨by omega, j2, j3, j4⟩
    · next ne =>
      obtain ⟨i1, i2⟩ := ih h
      refine ⟨i1, fun p hp ht => ?_⟩
      rcases List.mem_cons.mp hp with e | m
      · subst e; exact absurd ht ne
      · exact i2 p m ht

/-! ## The file as its reader has it -/

/-- How many bytes each piece has, unpacked. -/
def Content.sizes (s : Content) (all : List Piece) : List Nat := all.map fun p => (s.piece p.table p.first p.last).length

/-- How much the rows before the row `r` have: what `Front::bytes` adds up. -/
def Content.before (s : Content) (t r : Nat) : Nat := match kindOf t with
  | .texts => ((s.texts t).take r).flatten.length
  | .lists => ((s.lists t).take r).flatten.length
  | .values => ((s.values.take r).map Value.words).sum
  | _ => 0

/-- The front of a file with these pieces, as its reader has it, and what each piece says: `behind` are the 16 bytes behind each. (That these are what's read of the disk: `Disk.lean`.) -/
def Content.opened (s : Content) (all : List Piece) (makers : Nat) (behind : Nat → Bytes) : Opened where
  tables := fun t => match runsLoop all.length true 0 (putRuns t (s.count t) all) >>= newRows (s.sizes all) with
    | ok T => T
    | _ => noRows
  bytes := fun c => match all[c]? with
    | some p => ok (s.piece p.table p.first p.last ++ behind c)
    | none => panics
  begins := fun t => (firstRows (putRuns t (s.count t) all) ++ [s.count t]).map (s.before t)
  firsts := fun t => (firstRows (putRuns t (s.count t) all)).map fun r => firstHash ((s.index t).drop r)
  shapes := s.shapes
  makers := makers
  modules := s.modules

theorem Content.sized {s : Content} {all : List Piece} (cut : s.Cut all) : Sized (s.sizes all) all := by
  refine ⟨by simp [Content.sizes], fun c p size hp hs => ?_⟩
  simp only [Content.sizes, List.getElem?_map, hp, Option.map_some, Option.some.injEq] at hs
  subst hs
  have mem := List.mem_of_getElem? hp
  obtain ⟨-, i⟩ := (cut.follow p.table (cut.known p mem)).inside
  exact ⟨s.piece_long (i p mem rfl).2.2.1, (cut.short p mem).2⟩

/-- **Where a row is:** in a piece that has the rows from `a.first` on, `a.rows` of them; and what the front says of that piece is what goes with it. -/
theorem Content.found {s : Content} {all : List Piece} {makers m : Nat} {behind : Nat → Bytes} (fits : s.Fits m) (cut : s.Cut all) {t id : Nat} (ht : t < TABLES) (hi : id < s.count t) :
    ((s.opened all makers behind).tables t).n = s.count t ∧ ∃ a, rowAt ((s.opened all makers behind).tables t) id = ok a ∧ (s.opened all makers behind).bytes a.piece = ok (s.piece t a.first (a.first + a.rows) ++ behind a.piece) ∧
      a.first + a.place = id ∧ a.place < a.rows ∧ a.first + a.rows ≤ s.count t ∧ a.rows ≤ 2 ^ 13 ∧ (s.piece t a.first (a.first + a.rows)).length < 2 ^ 32 ∧ (a.rows = 1 ∨ (s.piece t a.first (a.first + a.rows)).length ≤ 2 ^ 16) ∧
      (kindOf t = .values → mostFar (farOf (refRows a.first (between s.values a.first (a.first + a.rows)))) ≤ 2 ^ 28) ∧
      ((s.opened all makers behind).begins t)[a.ordinal]? = some (s.before t a.first) ∧ ((s.opened all makers behind).begins t)[a.ordinal + 1]? = some (s.before t (a.first + a.rows)) ∧
      ((s.opened all makers behind).firsts t)[a.ordinal]? = some (firstHash ((s.index t).drop a.first)) := by
  obtain ⟨l, T, e1, e2, e3, right, n, back, all_⟩ := written_are_found (cut.follow t ht) cut.few (fits.count t) (Content.sized cut)
  have eT : (s.opened all makers behind).tables t = T := by
    show (match runsLoop all.length true 0 (putRuns t (s.count t) all) >>= newRows (s.sizes all) with | ok T => T | _ => noRows) = T
    rw [e1]; simp only [ok_then]; rw [e2]
  rw [eT]
  refine ⟨n, ?_⟩
  obtain ⟨a, p, i, k, r, u, g1, g2, g3, g4, g5, g6, g7⟩ := all_ id hi
  have mem := List.mem_of_getElem? g3
  obtain ⟨-, inside⟩ := (cut.follow t ht).inside
  obtain ⟨i1, i2, i3, i4⟩ := inside p mem g4
  have sh := cut.shift p mem
  have p13 := Nat.pow_le_pow_right (n := 2) (by decide) sh
  have fit := g2.fits right
  have short := cut.short p mem
  rw [g4, g5, g6] at short
  have ne : T.runs ≠ [] := fun e => by have := g2.run; rw [e] at this; simp at this
  have back : ReadBack (runsOf t 0 [] all) (s.count t) T.runs := by
    rcases back with ⟨b, -⟩ | b
    · exact absurd (e3.trans b) ne
    · rw [e3]; exact b
  obtain ⟨last, hl⟩ : ∃ last, (runsOf t 0 [] all).getLast? = some last := by
    cases h : (runsOf t 0 [] all).getLast? with
    | some x => exact ⟨x, rfl⟩
    | none => have : runsOf t 0 [] all = [] := by simpa using h
              have := back.some_; simp_all
  have ep : putRuns t (s.count t) all = runsOf t 0 [] all ++ [endRun (s.count t) last] := by unfold putRuns; rw [hl]
  obtain ⟨f1, f2⟩ := firstRows_is right back (endRun (s.count t) last) rfl g2
  refine ⟨a, g1, ?_, g7, fit.2.2.1, by omega, by omega, short.1, ?_, fun hk => ?_, ?_, ?_, ?_⟩
  · show (match all[a.piece]? with | some p => ok (s.piece p.table p.first p.last ++ behind a.piece) | none => panics) = _
    rw [g3]; simp only; rw [g4, g5, g6]
  · by_cases z : p.shift = 0
    · rw [z] at i4; left; have := fit.2.2.2.2.1; omega
    · exact .inr (short.2 (by omega))
  · have := cut.far p mem (by rw [g4]; exact hk)
    rwa [g5, g6] at this
  · show ((firstRows (putRuns t (s.count t) all) ++ [s.count t]).map (s.before t))[a.ordinal]? = _
    rw [ep, List.getElem?_map, List.getElem?_append_left (List.getElem?_eq_some_iff.mp f1).1, f1]; rfl
  · show ((firstRows (putRuns t (s.count t) all) ++ [s.count t]).map (s.before t))[a.ordinal + 1]? = _
    rw [ep, List.getElem?_map, f2]; rfl
  · show ((firstRows (putRuns t (s.count t) all)).map fun r => firstHash ((s.index t).drop r))[a.ordinal]? = _
    rw [ep, List.getElem?_map, f1]; rfl

theorem before_is {α : Type} (l : List (List α)) (a n : Nat) : (l.take (a + n)).flatten.length - (l.take a).flatten.length = (between l a (a + n)).flatten.length := by
  have : l.take (a + n) = l.take a ++ between l a (a + n) := by rw [between, Nat.add_sub_cancel_left, List.take_add]
  rw [this, List.flatten_append, List.length_append, Nat.add_sub_cancel_left]

theorem firstHash_between {l : List (Nat × Nat)} {a n : Nat} (hn : 0 < n) : firstHash ((l.drop a)) = firstHash (between l a (a + n)) := by
  rw [between, Nat.add_sub_cancel_left]
  cases h : l.drop a with
  | nil => simp
  | cons r m =>
    cases n with
    | zero => omega
    | succ n => rfl

theorem InOrder.between {l : List (Nat × Nat)} (h : InOrder l) (a b : Nat) : InOrder (between l a b) := (List.Pairwise.sublist (List.Sublist.trans (List.take_sublist _ _) (List.drop_sublist _ _)) h)

theorem earlierAll_is {id : Nat} {l : List Ref} (h : ∀ x ∈ l, x.Fits id) : earlierAll id l = ok l := by
  induction l with
  | nil => rfl
  | cons r l ih =>
    obtain ⟨h1, h2⟩ := List.forall_mem_cons.mp h
    have e : earlier id r = ok r := by
      cases r with
      | value c => exact ite_eq_right (by simp only [Ref.Fits] at h1; omega)
      | nat c => exact ite_eq_right (by simp only [Ref.Fits] at h1; omega)
      | _ => rfl
    rw [earlierAll, e]
    simp only [ok_then]
    rw [ih h2]; rfl

/-- **Whoever opens a file that was written and asks for a row of any table gets the row that was written:** near and far numbers, of whatever width, a piece's first row and its last, a piece of one row, a table's last piece. What's in the memory
before that, and behind a piece, doesn't matter. Of an expression each number has to be one that the reader knows (`Expr.Known`), which is so in its own file. -/
theorem written_rows_are_read {s : Content} {all : List Piece} {makers : Nat} {behind : Nat → Bytes} (fits : s.Fits makers) (whole : ∀ v ∈ s.values, v.Whole) (cut : s.Cut all) (room : ∀ c, (behind c).length = SPARE) (j : Junk) (c : Checks) {t id : Nat} {row : Row} (ht : t < TABLES)
    (h : s.row t id = some row) (known : ∀ e, row = .expr e → e.Known c) : (s.opened all makers behind).ask j c t id = ok row := by
  have hi : id < s.count t := by
    unfold Content.row at h
    unfold Content.count
    split at h <;> obtain ⟨x, hx, -⟩ := Option.map_eq_some_iff.mp h <;> exact (List.getElem?_eq_some_iff.mp hx).1
  obtain ⟨n, a, g1, g2, g3, g4, g5, g6, g7, g8, g9, b1, b2, f1⟩ := Content.found (makers := makers) (behind := behind) fits cut ht hi
  have top := fits.count t
  have sp := room a.piece
  unfold Opened.ask
  rw [n, ite_eq_right (by omega), g1]
  simp only [ok_then]
  rw [g2]
  simp only [ok_then]
  -- the piece's rows
  have own : ∀ {α : Type} {l : List α}, s.count t = l.length → (between l a.first (a.first + a.rows)).length = a.rows ∧ (∀ i, i < a.rows → (between l a.first (a.first + a.rows))[i]? = l[a.first + i]?) ∧ (between l a.first (a.first + a.rows))[a.place]? = l[id]? := by
    intro α l hl
    refine ⟨by rw [length_between (by omega)]; omega, fun i hi => between_at (by omega), ?_⟩
    rw [between_at (by omega), g3]
  -- what the front says of how much the piece's rows have
  have its : ∀ {α : Type} {l : List (List α)}, (∀ r, s.before t r = (l.take r).flatten.length) → ∃ x, (s.opened all makers behind).its t a.ordinal = ok x ∧ x.all (· = (between l a.first (a.first + a.rows)).flatten.length) = true := by
    intro α l hl
    unfold Opened.its
    split
    · rw [idx_is b2, idx_is b1]
      simp only [ok_then]
      have le : (l.take a.first).flatten.length ≤ (l.take (a.first + a.rows)).flatten.length := by
        have : l.take (a.first + a.rows) = l.take a.first ++ between l a.first (a.first + a.rows) := by rw [between, Nat.add_sub_cancel_left, List.take_add]
        rw [this]; simp
      rw [hl, hl, sub_is le]
      simp only [ok_then]
      refine ⟨_, rfl, ?_⟩
      rw [before_is]; simp only [Option.all_some, decide_true]
    · exact ⟨none, rfl, rfl⟩
  unfold Content.row at h
  unfold Content.piece at g7 g8 ⊢
  have count : s.count t = match kindOf t with
      | .names => s.names.length
      | .texts => (s.texts t).length
      | .levels => s.levels.length
      | .lists => (s.lists t).length
      | .exprs => s.exprs.length
      | .values => s.values.length
      | .consts => s.consts.length
      | .parts => s.parts.length
      | .index _ => (s.index t).length := rfl
  have before : ∀ r, s.before t r = match kindOf t with
      | .texts => ((s.texts t).take r).flatten.length
      | .lists => ((s.lists t).take r).flatten.length
      | .values => ((s.values.take r).map Value.words).sum
      | _ => 0 := fun _ => rfl
  cases hk : kindOf t with
  | names =>
    simp only [hk] at h g7 g8 count ⊢
    obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨o1, o2, o3⟩ := own count
    obtain ⟨size, e1, k⟩ := names_are_read (from_ := a.first) sp (fun i m hm => fits.names _ _ (by rw [← o2 i (by have := (List.getElem?_eq_some_iff.mp hm).1; omega)]; exact hm)) (by omega) (by omega) g7
    rw [o1] at e1 k
    obtain ⟨w, e2, r⟩ := k (j.bytes size) (by simp)
    obtain ⟨m, m1, m2⟩ := then_ok.mp (r a.place x (by rw [o3]; exact hx))
    rw [g3] at m2
    rw [e1]
    simp only [ok_then]
    rw [e2]
    simp only [ok_then]
    rw [m1]
    simp only [ok_then]
    rw [m2]; rfl
  | texts =>
    simp only [hk] at h g7 g8 count before ⊢
    obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨o1, o2, o3⟩ := own count
    obtain ⟨long, i1, i2⟩ := its before
    obtain ⟨w, e2, r, -⟩ := texts_are_read (rows := between (s.texts t) a.first (a.first + a.rows)) (to := j.words (a.rows + 2)) sp g7 i2 (by rw [o1]; rfl)
    rw [o1] at e2
    rw [i1]
    simp only [ok_then]
    rw [e2]
    simp only [ok_then]
    rw [r a.place x (by rw [o3]; exact hx)]; rfl
  | levels =>
    simp only [hk] at h g7 g8 count ⊢
    obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨o1, o2, o3⟩ := own count
    obtain ⟨w, e2, r⟩ := levels_are_read (from_ := a.first) (ls := between s.levels a.first (a.first + a.rows)) (to := j.words (a.rows * 3)) sp (fun i m hm => fits.levels _ _ (by rw [← o2 i (by have := (List.getElem?_eq_some_iff.mp hm).1; omega)]; exact hm)) (by omega) (by rw [o1]; rfl)
    rw [o1] at e2
    rw [e2]
    simp only [ok_then]
    have := r a.place x (by rw [o3]; exact hx)
    rw [g3] at this
    rw [this]; rfl
  | lists =>
    simp only [hk] at h g7 g8 count before ⊢
    obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨o1, o2, o3⟩ := own count
    obtain ⟨many, i1, i2⟩ := its before
    obtain ⟨w, e2, r, -⟩ := lists_are_read (rows := between (s.lists t) a.first (a.first + a.rows)) (to := j.words (listSize (putLists (between (s.lists t) a.first (a.first + a.rows)) ++ behind a.piece) a.rows)) sp (fun r hr => fits.lists t r (mem_between hr)) g7 i2 (by rw [o1]; rfl)
    rw [o1] at e2 r
    rw [i1]
    simp only [ok_then]
    rw [e2]
    simp only [ok_then]
    rw [r a.place (a.place + 1) (by omega) (by omega)]
    simp only [ok_then]
    have : ((between (s.lists t) a.first (a.first + a.rows)).drop a.place).take (a.place + 1 - a.place) = [x] := by
      rw [Nat.add_sub_cancel_left]
      have ho : (between (s.lists t) a.first (a.first + a.rows))[a.place]? = some x := by rw [o3]; exact hx
      obtain ⟨lt, e⟩ := List.getElem?_eq_some_iff.mp ho
      rw [List.drop_eq_getElem_cons lt, e]; rfl
    rw [this]; simp
  | exprs =>
    simp only [hk] at h g7 g8 count ⊢
    obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨o1, o2, o3⟩ := own count
    obtain ⟨size, e1, k⟩ := exprs_are_read (from_ := a.first) sp (fun i m hm => fits.exprs _ _ (by rw [← o2 i (by have := (List.getElem?_eq_some_iff.mp hm).1; omega)]; exact hm)) (by omega) (by omega) (by rw [o1]; exact g8) g7
    rw [o1] at e1 k
    obtain ⟨w, e2, r⟩ := k (j.bytes size) (by simp)
    have := r a.place x c (by rw [o3]; exact hx) (known x rfl)
    rw [g3] at this
    rw [e1]
    simp only [ok_then]
    rw [e2]
    simp only [ok_then]
    rw [this]; rfl
  | values =>
    simp only [hk] at h g7 g8 count before ⊢
    obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨o1, o2, o3⟩ := own count
    have t8 : t = 8 := by unfold kindOf at hk; split at hk <;> simp_all
    have cut2 : s.values.take (a.first + a.rows) = s.values.take a.first ++ between s.values a.first (a.first + a.rows) := by rw [between, Nat.add_sub_cancel_left, List.take_add]
    have sum2 : ((s.values.take (a.first + a.rows)).map Value.words).sum = ((s.values.take a.first).map Value.words).sum + ((between s.values a.first (a.first + a.rows)).map Value.words).sum := by rw [cut2, List.map_append, List.sum_append]
    have small : ((between s.values a.first (a.first + a.rows)).map Value.words).sum < 2 ^ 32 := by
      have := sum_take_map_le s.values Value.words (a.first + a.rows)
      have := fits.words
      omega
    have i1 : (s.opened all makers behind).its t a.ordinal = ok (some ((between s.values a.first (a.first + a.rows)).map Value.words).sum) := by
      unfold Opened.its
      rw [ite_eq_left (.inr (.inr t8)), idx_is b2, idx_is b1]
      simp only [ok_then]
      rw [before, before, sum2, sub_is (Nat.le_add_right _ _)]
      simp only [ok_then, Nat.add_sub_cancel_left]
    obtain ⟨size, e1, k⟩ := values_are_read (from_ := a.first) (shapes := s.shapes) sp (fun i m hm => ⟨fits.values _ _ (by rw [← o2 i (by have := (List.getElem?_eq_some_iff.mp hm).1; omega)]; exact hm), whole m (mem_between (List.mem_of_getElem? hm))⟩) (fun v hv => fits.shapes v (mem_between hv)) fits.few (by omega) (by omega)
      (g9 hk) g7 small
    rw [o1] at e1 k
    obtain ⟨w, e2, r⟩ := k (j.words size) rfl
    obtain ⟨f, r1, r2, r3, -, r5, -, r7⟩ := r a.place x (by rw [o3]; exact hx)
    rw [g3] at r7
    rw [i1]
    simp only [ok_then, of_some]
    show (do
      let w ← valueWork _ a.rows s.shapes _ (j.words (← valueSize _ a.rows))
      let r ← valueRow _ s.shapes w a.place
      ok (Row.value r.shape.kind r.shape.tag r.scalars (← earlierAll id (← refsAll _ w r id)))) = _
    rw [e1]
    simp only [ok_then]
    rw [e2]
    simp only [ok_then]
    rw [r1]
    simp only [ok_then]
    rw [r7]
    simp only [ok_then]
    rw [earlierAll_is (fits.values id x hx), r2, r3, r5]; rfl
  | consts =>
    simp only [hk] at h g7 g8 count ⊢
    obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨o1, o2, o3⟩ := own count
    obtain ⟨w, e2, r⟩ := constants_are_read (cs := between s.consts a.first (a.first + a.rows)) (to := j.words (a.rows * 6)) sp (fun c hc => fits.consts c (mem_between hc)) (by rw [o1]; rfl)
    rw [o1] at e2
    rw [e2]
    simp only [ok_then]
    rw [r a.place x (by rw [o3]; exact hx)]; rfl
  | parts =>
    simp only [hk] at h g7 g8 count ⊢
    obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨o1, o2, o3⟩ := own count
    obtain ⟨w, e2, r⟩ := parts_are_read (ps := between s.parts a.first (a.first + a.rows)) (makers := makers) (mods := s.modules) (to := j.words (a.rows * 7)) sp (fun p hp => fits.parts p (mem_between hp)) (by rw [o1]; rfl)
    rw [o1] at e2
    show (do
      let w ← columnsWork _ 8 a.rows 7 (j.words (a.rows * 7))
      ok (Row.part (← partAt w a.place makers s.modules))) = _
    rw [e2]
    simp only [ok_then]
    rw [r a.place x (by rw [o3]; exact hx)]; rfl
  | index named =>
    simp only [hk] at h g7 g8 count ⊢
    obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨o1, o2, o3⟩ := own count
    have t13 : named = true → t = 13 := by
      intro e; subst e
      unfold kindOf at hk
      split at hk <;> simp_all
    have names : (if named then between s.functions a.first (a.first + a.rows) else []).length = if named then a.rows else 0 := by
      split
      · next e =>
        have e13 := t13 e
        subst e13
        exact (own (l := s.functions) (by rw [count, fits.functions.1])).1
      · rfl
    obtain ⟨w, e2, r, r'⟩ := index_is_read (rows := between (s.index t) a.first (a.first + a.rows)) (names := if named then between s.functions a.first (a.first + a.rows) else []) (named := named) (to := j.words (indexSize a.rows named)) sp
      (fun r hr => fits.index t r (mem_between hr)) ((fits.order t).between _ _) (by rw [o1, names]) (fun v hv => by
        split at hv
        · exact fits.functions.2 v (mem_between hv)
        · simp at hv) (by rw [o1]; rfl)
    rw [o1] at e2 r'
    rw [idx_is f1]
    simp only [ok_then]
    rw [firstHash_between (n := a.rows) (by omega), e2]
    simp only [ok_then]
    obtain ⟨x1, x2⟩ := r a.place x (by rw [o3]; exact hx)
    rw [x1, x2]
    simp only [ok_then]
    cases named with
    | false => rfl
    | true =>
      have e13 := t13 rfl
      subst e13
      obtain ⟨p1, p2, p3⟩ := own (l := s.functions) (by rw [count, fits.functions.1])
      have lt : id < s.functions.length := by rw [fits.functions.1, ← count]; exact hi
      have hf : s.functions[id]? = some s.functions[id] := List.getElem?_eq_getElem lt
      simp only [↓reduceIte] at r' ⊢
      rw [r' a.place _ (by rw [p3]; exact hf), hf]; rfl

end RowsOfAFile

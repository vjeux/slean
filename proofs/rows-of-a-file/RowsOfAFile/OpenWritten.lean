import RowsOfAFile.Open

/-!
# A file that was written is opened, and says what it was made of
-/

namespace RowsOfAFile

open Out

/-! ## What's written -/

/-- A module's row: its 16 numbers, and two checksums. -/
def putModule (m : List Nat × Bytes) : Bytes := (m.1.map (bytes 4)).flatten ++ m.2

/-- The modules' constants follow each other: the first one's begin with the row `last`, the last one's end with the row before `end_`. -/
def ModulesFollow : (last : Nat) → List (List Nat) → (end_ : Nat) → Prop
  | last, [], end_ => last = end_
  | last, m :: l, end_ => ∃ a b c, m[3]? = some last ∧ m[4]? = some a ∧ m[5]? = some b ∧ m[6]? = some c ∧ ModulesFollow (last + a + b + c) l end_

/-- What of the front goes by: the hashes and the numbers of an index fit, the shapes are ones that `shape` makes, and so on. -/
structure Content.Sized (s : Content) (mods : List (List Nat × Bytes)) : Prop where
  before : ∀ t r, t = 1 ∨ t = 3 ∨ t = 8 → s.before t r < 2 ^ 32
  shapes : ∀ x ∈ s.shapes, x.kind < 256 ∧ x.tag < 256 ∧ x.refs < 2 ^ 16 ∧ x.scalars < 2 ^ 16 ∧ x.how < 256 ∧ x.kinds.length = 16 ∧ ∀ k ∈ x.kinds, k < 256
  modules : ∀ m ∈ mods, m.1.length = 16 ∧ (∀ v ∈ m.1, v < 2 ^ 32) ∧ m.2.length = 32
  same : mods.map Prod.fst = s.modules
  follow : ModulesFollow 0 s.modules s.consts.length

/-- What `Front::bytes` puts into the front, sorted: of each table that has pieces its runs, of the strings, the lists of levels and the values how much the rows before each piece have, of the two indexes each piece's first hash; the pieces, the shapes, the modules and the makers; and what
else there is, that no row needs. -/
structure FrontOf (s : Content) (all : List Piece) (rows : List PieceRow) (mods : List (List Nat × Bytes)) (made : Nat) (names : List (Nat × Nat)) (l : List Arr) : Prop where
  arrs : Arrs l
  pieces : ⟨1, 0, rows.length, (rows.map putPieceRow).flatten⟩ ∈ l
  runs : ∀ t, t < TABLES → (putRuns t (s.count t) all = [] → ∀ a ∈ l, ¬(a.what = 0 ∧ a.table = t)) ∧ (putRuns t (s.count t) all ≠ [] → ⟨0, t, (putRuns t (s.count t) all).length, ((putRuns t (s.count t) all).map putRunRow).flatten⟩ ∈ l)
  begins : ∀ t, t = 1 ∨ t = 3 ∨ t = 8 → (putRuns t (s.count t) all = [] → ∀ a ∈ l, ¬(a.what = 2 ∧ a.table = t)) ∧
    (putRuns t (s.count t) all ≠ [] → ⟨2, t, ((s.opened all made fun _ => []).begins t).length, (((s.opened all made fun _ => []).begins t).map (bytes 4)).flatten⟩ ∈ l)
  firsts : ∀ t, t = 12 ∨ t = 13 → (putRuns t (s.count t) all = [] → ∀ a ∈ l, ¬(a.what = 5 ∧ a.table = t)) ∧
    (putRuns t (s.count t) all ≠ [] → ⟨5, t, ((s.opened all made fun _ => []).firsts t).length, (((s.opened all made fun _ => []).firsts t).map (bytes 4)).flatten⟩ ∈ l)
  shapes : ⟨6, 8, s.shapes.length, (s.shapes.map putShapeRow).flatten⟩ ∈ l
  modules : ⟨3, 0, mods.length, (mods.map putModule).flatten⟩ ∈ l
  makers : ∃ b, ⟨9, 0, made, b⟩ ∈ l
  byName : ⟨4, 0, names.length, (names.map putPair).flatten⟩ ∈ l ∧ ∀ x ∈ names, x.1 < 2 ^ 32 ∧ x.2 < 2 ^ 32

/-- What `pieces` makes of each piece. -/
def PackedAll (hash : Bytes → Bytes) (s : Content) (all : List Piece) (rows : List PieceRow) (packed : List Bytes) : Prop :=
  rows.length = all.length ∧ packed.length = all.length ∧ ∀ (c : Nat) (p : Piece) (r : PieceRow) (x : Bytes), all[c]? = some p → rows[c]? = some r → packed[c]? = some x → Packed hash (s.piece p.table p.first p.last) r x

/-! ## The front's rows -/

theorem moduleRow_is {m : List Nat × Bytes} (h : m.1.length = 16 ∧ (∀ v ∈ m.1, v < 2 ^ 32) ∧ m.2.length = 32) : moduleRow (putModule m) = ok m.1 := by
  have key := rowsOf_is (n := 4) (f := fun x => wordOf 4 x 0) (put := bytes 4) (by decide) (l := m.1) (fun a _ => by simp) (fun a ha => wordRow_is (h.2.1 a ha))
  unfold rowsOf at key
  have len : ((m.1.map (bytes 4)).flatten).length = 64 := by
    have := length_words 4 m.1
    unfold words at this
    rw [this, h.1]
  rw [len] at key
  unfold moduleRow putModule
  rw [← key]
  congr 1
  refine List.map_congr_left fun i hi => ?_
  have hi := List.mem_range.mp hi
  rw [List.drop_append_of_le_length (by omega), List.take_append_of_le_length (by simp only [List.length_drop]; omega)]

theorem length_putModule {m : List Nat × Bytes} (h : m.1.length = 16 ∧ (∀ v ∈ m.1, v < 2 ^ 32) ∧ m.2.length = 32) : (putModule m).length = 96 := by
  have len := length_words 4 m.1
  unfold words at len
  simp only [putModule, List.length_append, len, h.1, h.2.2]

theorem modulesLoop_is {consts last : Nat} {l : List (List Nat)} (h : ModulesFollow last l consts) : modulesLoop consts last l = ok consts ∧ last ≤ consts := by
  induction l generalizing last with
  | nil => simp only [ModulesFollow] at h; subst h; exact ⟨rfl, Nat.le_refl _⟩
  | cons m l ih =>
    obtain ⟨a, b, c, h1, h2, h3, h4, h5⟩ := h
    obtain ⟨e, le⟩ := ih h5
    rw [modulesLoop, idx_is h1, idx_is h2, idx_is h3, idx_is h4]
    simp only [ok_then]
    rw [ite_eq_right (by omega), e]
    exact ⟨rfl, by omega⟩

theorem allTables_is {α : Type} {f : Nat → Out α} {g : Nat → α} (n t : Nat) (h : ∀ i, t ≤ i → i < t + n → f i = ok (g i)) : allTables f n t = ok ((List.range' t n).map g) := by
  induction n generalizing t with
  | zero => rfl
  | succ n ih =>
    rw [allTables, h t (Nat.le_refl _) (by omega)]
    simp only [ok_then]
    rw [ih (t + 1) fun i h1 h2 => h i (by omega) (by omega)]
    simp [List.range'_succ]

/-- The first rows of a table's pieces only go up. -/
theorem firstRows_up (rs : List RunRow) (e : RunRow) (up : ∀ (i : Nat) (r s : RunRow), (rs ++ [e])[i]? = some r → (rs ++ [e])[i + 1]? = some s → r.row < s.row) :
    (firstRows (rs ++ [e]) ++ [e.row]).Pairwise (· ≤ ·) ∧ ∀ r, (rs ++ [e])[0]? = some r → ∀ x ∈ firstRows (rs ++ [e]) ++ [e.row], r.row ≤ x := by
  induction rs with
  | nil => exact ⟨by simp [firstRows], fun r hr x hx => by simp [firstRows] at hr hx; subst hr; rw [hx]; exact Nat.le_refl _⟩
  | cons r rs ih =>
    have up' : ∀ (i : Nat) (x y : RunRow), (rs ++ [e])[i]? = some x → (rs ++ [e])[i + 1]? = some y → x.row < y.row := fun i x y hx hy => up (i + 1) x y (by simpa using hx) (by simpa using hy)
    obtain ⟨i1, i2⟩ := ih up'
    obtain ⟨s, l, hs⟩ : ∃ s l, rs ++ [e] = s :: l := by cases rs with
      | nil => exact ⟨e, [], rfl⟩
      | cons a b => exact ⟨a, b ++ [e], rfl⟩
    have h0 : (rs ++ [e])[0]? = some s := by rw [hs]; rfl
    have lt := up 0 r s rfl (by rw [List.cons_append, List.getElem?_cons_succ]; exact h0)
    have ge := i2 s h0
    have shape : firstRows (r :: rs ++ [e]) = ((List.range (ceilDiv (s.row - r.row) (2 ^ r.shift))).map fun k => r.row + k * 2 ^ r.shift) ++ firstRows (rs ++ [e]) := by rw [List.cons_append, hs, firstRows]
    have run : ∀ x ∈ (List.range (ceilDiv (s.row - r.row) (2 ^ r.shift))).map (fun k => r.row + k * 2 ^ r.shift), r.row ≤ x ∧ x < s.row := by
      intro x hx
      obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hx
      have := (ceilDiv_lt (Nat.two_pow_pos r.shift)).mp (List.mem_range.mp hk)
      omega
    rw [shape, List.append_assoc]
    refine ⟨List.pairwise_append.mpr ⟨?_, i1, fun x hx y hy => ?_⟩, fun q hq x hx => ?_⟩
    · rw [List.pairwise_map]
      refine (List.pairwise_lt_range (n := ceilDiv (s.row - r.row) (2 ^ r.shift))).imp fun {a b} h => ?_
      have := Nat.mul_le_mul_right (2 ^ r.shift) (Nat.le_of_lt h)
      omega
    · have := (run x hx).2; have := ge y hy; omega
    · simp only [List.cons_append, List.getElem?_cons_zero, Option.some.injEq] at hq
      subst hq
      rcases List.mem_append.mp hx with m | m
      · exact (run x m).1
      · have := ge x m; omega

theorem isRising_of {l : List Nat} (h : l.Pairwise (· ≤ ·)) : isRising l = true := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    obtain ⟨h1, h2⟩ := List.pairwise_cons.mp h
    cases l with
    | nil => rfl
    | cons b l => simp only [isRising, Bool.and_eq_true, decide_eq_true_eq]; exact ⟨h1 b List.mem_cons_self, ih h2⟩

theorem Content.before_up (s : Content) (t : Nat) {a b : Nat} (h : a ≤ b) : s.before t a ≤ s.before t b := by
  have key : ∀ {α : Type} (l : List (List α)), (l.take a).flatten.length ≤ (l.take b).flatten.length := by
    intro α l
    have : l.take b = l.take a ++ (l.drop a).take (b - a) := by rw [← List.take_add]; congr 1; omega
    rw [this]; simp
  unfold Content.before
  split
  · exact key _
  · exact key _
  · have : s.values.take b = s.values.take a ++ (s.values.drop a).take (b - a) := by rw [← List.take_add]; congr 1; omega
    rw [this]; simp
  · exact Nat.le_refl _

/-! ## The whole -/

/-- Two files agree on all that's asked for: of an empty table nobody asks what the front says of its pieces. -/
structure Agree (f g : Opened) : Prop where
  tables : ∀ t, t < TABLES → f.tables t = g.tables t
  bytes : f.bytes = g.bytes
  begins : ∀ t, t = 1 ∨ t = 3 ∨ t = 8 → 0 < (g.tables t).n → f.begins t = g.begins t
  firsts : ∀ t, t = 12 ∨ t = 13 → 0 < (g.tables t).n → f.firsts t = g.firsts t
  shapes : f.shapes = g.shapes
  makers : f.makers = g.makers
  modules : f.modules = g.modules

/-- They give the same row, then. -/
theorem Agree.ask {f g : Opened} (h : Agree f g) (j : Junk) (c : Checks) {t : Nat} (ht : t < TABLES) (id : Nat) : f.ask j c t id = g.ask j c t id := by
  by_cases z : id < (g.tables t).n
  · have b : ∀ o, f.its t o = g.its t o := by
      intro o
      unfold Opened.its
      split
      · next e => rw [h.begins t e (by omega)]
      · rfl
    have fi : kindOf t = .index true ∨ kindOf t = .index false → f.firsts t = g.firsts t := by
      intro e
      refine h.firsts t ?_ (by omega)
      unfold kindOf at e
      split at e <;> simp_all
    unfold Opened.ask
    rw [h.tables t ht, h.bytes, h.shapes, h.makers, h.modules]
    split
    · rfl
    · congr 1; funext a; congr 1; funext b'
      cases hk : kindOf t with
      | texts => simp only [b]
      | lists => simp only [b]
      | values => simp only [b]
      | index named => cases named <;> simp only [fi (by simp [hk])]
      | _ => rfl
  · unfold Opened.ask
    rw [h.tables t ht, ite_eq_left (by omega), ite_eq_left (by omega)]

/-- What's known of each table of a file that was written, together. -/
theorem written_table {s : Content} {all : List Piece} {m : Nat} (fits : s.Fits m) (cut : s.Cut all) (group : ∀ p ∈ all, p.group < 256) (makers : Nat) (behind : Nat → Bytes) {t : Nat} (ht : t < TABLES) :
    ∃ l T, runsLoop all.length true 0 (putRuns t (s.count t) all) = ok l ∧ newRows (s.sizes all) l = ok T ∧ (s.opened all makers behind).tables t = T ∧ T.n = s.count t ∧ RunsRight all.length l ∧ (l = [] ∧ runsOf t 0 [] all = [] ∨ ReadBack (runsOf t 0 [] all) (s.count t) l) ∧
      (∀ r ∈ putRuns t (s.count t) all, r.row < 2 ^ 32 ∧ r.piece < 2 ^ 32 ∧ r.shift < 256 ∧ r.group < 256) ∧ (putRuns t (s.count t) all = [] → T.n = 0 ∧ T.pieces = 0) ∧
      (putRuns t (s.count t) all ≠ [] → T.pieces ≠ 0 ∧ (firstRows (putRuns t (s.count t) all)).length = T.pieces ∧ (firstRows (putRuns t (s.count t) all) ++ [s.count t]).Pairwise (· ≤ ·)) := by
  have few := cut.few
  have small := fits.count t
  have w := written (cut.follow t ht)
  obtain ⟨l, T, e1, e2, e3, right, n, back, -⟩ := written_are_found (cut.follow t ht) few small (Content.sized cut)
  have eT : (s.opened all makers behind).tables t = T := by
    show (match runsLoop all.length true 0 (putRuns t (s.count t) all) >>= newRows (s.sizes all) with | ok T => T | _ => noRows) = T
    rw [e1]; simp only [ok_then]; rw [e2]
  have right' : RunsRight all.length l := e3 ▸ right.right
  refine ⟨l, T, e1, e2, eT, n, right', back, ?_⟩
  rcases back with ⟨b1, b2⟩ | back
  · have p0 : putRuns t (s.count t) all = [] := by unfold putRuns; rw [b2]; rfl
    rw [p0]
    refine ⟨by simp, fun _ => ⟨?_, ?_⟩, fun h => absurd rfl h⟩
    · rw [n]; exact w.empty b2
    · unfold Rows.pieces; rw [e3, b1]; rfl
  · have ne := back.some_
    obtain ⟨last, hl⟩ : ∃ last, (runsOf t 0 [] all).getLast? = some last := by
      cases h : (runsOf t 0 [] all).getLast? with
      | some x => exact ⟨x, rfl⟩
      | none => have : runsOf t 0 [] all = [] := by simpa using h
                rw [this] at ne; simp at ne
    have ep : putRuns t (s.count t) all = runsOf t 0 [] all ++ [endRun (s.count t) last] := by unfold putRuns; rw [hl]
    have hlast : (runsOf t 0 [] all)[(runsOf t 0 [] all).length - 1]? = some last := by rw [← List.getLast?_eq_getElem?, hl]
    have len := back.len
    rw [ep]
    generalize runsOf t 0 [] all = runs at *
    -- the runs' rows go up to the table's end
    have up : ∀ (i : Nat) (r u : RunRow), (runs ++ [endRun (s.count t) last])[i]? = some r → (runs ++ [endRun (s.count t) last])[i + 1]? = some u → r.row < u.row := by
      intro i r u hr hu
      have il : i < runs.length := by have := (List.getElem?_eq_some_iff.mp hu).1; simp at this; omega
      rw [List.getElem?_append_left il] at hr
      have := (w.covers i r hr).1
      unfold rowBehind at this
      rcases getElem?_snoc.mp hu with g | ⟨g, e⟩
      · rw [g] at this; exact this
      · rw [List.getElem?_eq_none (by omega)] at this
        subst e; exact this
    refine ⟨fun r hr => ?_, fun h => by simp at h, fun _ => ⟨?_, ?_, ?_⟩⟩
    · rcases List.mem_append.mp hr with g | g
      · obtain ⟨i, hi⟩ := List.getElem?_of_mem g
        have c := w.covers i r hi
        have f := c.fits
        have first := c.2.2 0 (by have := c.1; omega)
        have := ceilDiv_pos (Nat.two_pow_pos r.shift) (a := rowBehind runs (s.count t) i - r.row) (by have := c.1; omega)
        obtain ⟨r', k1, k2, -, -⟩ := back.same i r hi
        have := right'.small r' (List.mem_of_getElem? k1)
        have := group _ (List.mem_of_getElem? first)
        exact ⟨by omega, by omega, by have := c.2.1; omega, this⟩
      · simp only [List.mem_singleton] at g
        subst g
        have c := w.covers _ _ hlast
        have f := c.fits
        unfold rowBehind at f
        rw [List.getElem?_eq_none (by omega)] at f
        simp only [endRun] at f ⊢
        omega
    all_goals
      have h0 : l[0]? = some l[0] := List.getElem?_eq_getElem (by omega)
      have hz : l[l.length - 1]? = some l[l.length - 1] := List.getElem?_eq_getElem (by omega)
      have pieces : T.pieces = l[l.length - 1].before := by unfold Rows.pieces; rw [e3, List.getLast?_eq_getElem?, hz]
    · rw [pieces]
      have := (right'.up (i := 0) (j := l.length - 1) (Nat.zero_le _) h0 hz).2.2.2 (by omega)
      omega
    · obtain ⟨x, hx, same⟩ : ∃ x : RunRow, x.row = s.count t ∧ ∀ (i : Nat) (r : RunRow), (runs ++ [x])[i]? = some r → ∃ s : Run, l[i]? = some s ∧ s.row = r.row ∧ s.piece = r.piece ∧ s.shift = r.shift := by
        generalize l[l.length - 1] = z at hz
        refine ⟨⟨s.count t, z.piece, z.shift, 0⟩, rfl, fun i r hr => ?_⟩
        rcases getElem?_snoc.mp hr with g | ⟨g, e'⟩
        · exact back.same i r g
        · subst e'
          refine ⟨z, by rw [show i = l.length - 1 by omega]; exact hz, ?_, rfl, rfl⟩
          have := back.behind (runs.length - 1) z (by rw [← hz]; congr 1; omega)
          unfold rowBehind at this
          rw [List.getElem?_eq_none (by omega)] at this
          exact this
      have only : ∀ (rs : List RunRow) (x y : RunRow), x.row = y.row → firstRows (rs ++ [x]) = firstRows (rs ++ [y]) := by
        intro rs x y h
        induction rs with
        | nil => rfl
        | cons r rs ih =>
          cases rs with
          | nil => simp only [List.cons_append, List.nil_append, firstRows, h]
          | cons r' rs => simp only [List.cons_append, firstRows] at ih ⊢; rw [ih]
      have b0 := right'.before _ h0
      obtain ⟨-, f2⟩ := firstRows_at (pieces := all.length) (l := l) (by simp [len]) same (fun i r s hr hs => ⟨(right'.step i r s hr hs).2.2.1, (right'.step i r s hr hs).2.2.2.2⟩) h0
      have := (f2 _ hz).2
      rw [only runs x (endRun (s.count t) last) hx, b0, Nat.sub_zero] at this
      rw [this, pieces]
    · exact (firstRows_up runs (endRun (s.count t) last) up).1

/-- An array that was put into the front is found there, and its rows are read as they were. -/
theorem array_rows {α : Type} {l : List Arr} (h : Arrs l) {slots : Slots} (hs : frontNew (putFront l) = ok slots) {what table n count : Nat} {f : Bytes → Out α} {put : α → Bytes} {x : List α} (hw : what < 11) (nine : what ≠ 9) (hn : 0 < n) (len : ∀ a ∈ x, (put a).length = n)
    (back : ∀ a ∈ x, f (put a) = ok a) (there : (x = [] ∧ ∀ a ∈ l, ¬(a.what = what ∧ a.table = table)) ∨ ⟨what, table, count, (x.map put).flatten⟩ ∈ l) : (slots.array (putFront l) what table >>= rowsOf n f) = ok x := by
  rcases there with ⟨e, none_⟩ | mem
  · subst e
    rw [array_none h hs hw none_]
    simp [rowsOf, mapAll]
  · rw [array_is h hs mem nine]
    exact rowsOf_is hn len back

/-- **The front of a file that was written is taken,** and what's known then is what it was made of. -/
theorem openFront_is {s : Content} {all : List Piece} {rows : List PieceRow} {packed : List Bytes} {mods : List (List Nat × Bytes)} {makers : Nat} {names : List (Nat × Nat)} {l : List Arr} {hash : Bytes → Bytes} {file : Bytes} (hashed : ∀ x, (hash x).length = 32)
    (fits : s.Fits makers) (sized : s.Sized mods) (cut : s.Cut all) (group : ∀ p ∈ all, p.group < 256) (made : PackedAll hash s all rows packed) (front : FrontOf s all rows mods makers names l) (long : 64 + (putFront l).length + packed.flatten.length ≤ file.length) :
    ∃ k, openFront file (putFront l) = ok k ∧ k.rows = rows ∧ (∃ end_, beginsLoop 0 (64 + (putFront l).length) rows = ok (k.begins, end_)) ∧ (∀ t, t < TABLES → k.tables.getD t noRows = (s.opened all makers fun _ => []).tables t) ∧ k.shapes = s.shapes ∧ k.makers = makers ∧ k.modules = s.modules ∧ k.byName = names ∧
      (∀ t, t = 1 ∨ t = 3 ∨ t = 8 → 0 < s.count t → (if t = 1 then k.textBegins else if t = 3 then k.levelBegins else k.valueBegins) = (s.opened all makers fun _ => []).begins t) ∧
      ∀ t, t = 12 ∨ t = 13 → 0 < s.count t → (if t = 12 then k.constFirsts else k.codeFirsts) = (s.opened all makers fun _ => []).firsts t := by
  obtain ⟨m1, m2, m3⟩ := made
  obtain ⟨slots, hs, k1, -⟩ := frontNew_is front.arrs
  have row : ∀ (c : Nat) (r : PieceRow), rows[c]? = some r → ∃ p x, all[c]? = some p ∧ packed[c]? = some x ∧ Packed hash (s.piece p.table p.first p.last) r x := by
    intro c r hr
    have lt := (List.getElem?_eq_some_iff.mp hr).1
    exact ⟨_, _, List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega), m3 c _ r _ (List.getElem?_eq_getElem (by omega)) hr (List.getElem?_eq_getElem (by omega))⟩
  have rowOf : ∀ r ∈ rows, ∃ b x, Packed hash b r x := fun r hr => by
    obtain ⟨c, hc⟩ := List.getElem?_of_mem hr
    obtain ⟨p, x, -, -, h⟩ := row c r hc
    exact ⟨_, x, h⟩
  have sum16 : ∀ r ∈ rows, r.sum.length = 16 := fun r hr => by
    obtain ⟨b, x, h⟩ := rowOf r hr
    rw [h.sum]; simp [hashed]
  have right : ∀ r ∈ rows, r.length ≤ r.unpacked ∧ r.unpacked / 255 ≤ r.length := fun r hr => by
    obtain ⟨b, x, h⟩ := rowOf r hr
    have := h.length; have := h.unpacked; have := h.short; have := h.long
    omega
  -- the pieces
  have e1 : (slots.array (putFront l) 1 0 >>= rowsOf 24 pieceRow) = ok rows := array_rows front.arrs hs (count := rows.length) (put := putPieceRow) (by decide) (by decide) (by decide) (fun r hr => by simp [putPieceRow, sum16 r hr])
    (fun r hr => by
      obtain ⟨b, x, h⟩ := rowOf r hr
      have := h.length; have := h.unpacked; have := h.short
      exact pieceRow_is ⟨by omega, by omega, sum16 r hr⟩) (.inr front.pieces)
  obtain ⟨begins, e2, -⟩ := beginsLoop_is (i := 0) (at_ := 64 + (putFront l).length) right
  have total : (rows.map PieceRow.length).sum = packed.flatten.length := by
    rw [List.length_flatten]
    congr 1
    apply List.ext_getElem?
    intro c
    rw [List.getElem?_map, List.getElem?_map]
    cases hr : rows[c]? with
    | none =>
      have : rows.length ≤ c := List.getElem?_eq_none_iff.mp hr
      rw [List.getElem?_eq_none (by omega)]; rfl
    | some r =>
      obtain ⟨p, x, -, hx, h⟩ := row c r hr
      rw [hx]
      simp only [Option.map_some, h.length]
  -- the tables' runs
  have tab := fun t (ht : t < TABLES) => written_table fits cut group makers (fun _ => []) ht
  let runs : Nat → List Run := fun t => match runsLoop all.length true 0 (putRuns t (s.count t) all) with
    | ok l => l
    | _ => []
  have runsIs : ∀ t, t < TABLES → runsLoop all.length true 0 (putRuns t (s.count t) all) = ok (runs t) := fun t ht => by
    obtain ⟨x, T, h, -⟩ := tab t ht
    show _ = ok (match runsLoop all.length true 0 (putRuns t (s.count t) all) with | ok l => l | _ => [])
    rw [h]
  have e3 : allTables (fun t => slots.array (putFront l) 0 t >>= rowsOf 12 runRow >>= runsLoop rows.length true 0) TABLES 0 = ok ((List.range' 0 TABLES).map runs) := allTables_is _ _ fun t _ ht => by
    have ht : t < TABLES := by omega
    obtain ⟨x, T, -, -, -, -, -, -, small, -⟩ := tab t ht
    have : (slots.array (putFront l) 0 t >>= rowsOf 12 runRow) = ok (putRuns t (s.count t) all) := array_rows front.arrs hs (count := (putRuns t (s.count t) all).length) (put := putRunRow) (by decide) (by decide) (by decide) (fun r _ => by simp [putRunRow]) (fun r hr => runRow_is (small r hr)) (by
      by_cases z : putRuns t (s.count t) all = []
      · exact .inl ⟨z, (front.runs t ht).1 z⟩
      · exact .inr ((front.runs t ht).2 z))
    show (slots.array (putFront l) 0 t >>= rowsOf 12 runRow >>= runsLoop rows.length true 0) = _
    rw [this, m1]
    exact runsIs t ht
  have e4 : eachOnce rows.length ((List.range' 0 TABLES).map runs) = ok () := by
    rw [m1, ← List.range_eq_range']
    refine written_once (s.count) runs (fun t ht => written (cut.follow t ht)) (fun t ht => ?_) (fun t ht => ?_) cut.known
    · obtain ⟨x, T, h, -, -, -, r, -⟩ := tab t ht
      rw [runsIs t ht] at h; cases h; exact r
    · obtain ⟨x, T, h, -, -, -, -, b, -⟩ := tab t ht
      rw [runsIs t ht] at h; cases h; exact b
  have sizes : rows.map PieceRow.unpacked = s.sizes all := by
    apply List.ext_getElem?
    intro c
    unfold Content.sizes
    rw [List.getElem?_map, List.getElem?_map]
    cases hr : rows[c]? with
    | none =>
      have : rows.length ≤ c := List.getElem?_eq_none_iff.mp hr
      rw [List.getElem?_eq_none (by omega)]; rfl
    | some r =>
      obtain ⟨p, x, hp, -, h⟩ := row c r hr
      rw [hp]
      simp only [Option.map_some, h.unpacked]
  have e5 : allTables (fun t => idx ((List.range' 0 TABLES).map runs) t >>= newRows (rows.map PieceRow.unpacked)) TABLES 0 = ok ((List.range' 0 TABLES).map fun t => (s.opened all makers fun _ => []).tables t) := allTables_is _ _ fun t _ ht => by
    have ht : t < TABLES := by omega
    obtain ⟨x, T, h, h2, h3, -⟩ := tab t ht
    have : ((List.range' 0 TABLES).map runs)[t]? = some (runs t) := by rw [List.getElem?_map, List.getElem?_range' (by omega)]; simp
    show (idx ((List.range' 0 TABLES).map runs) t >>= newRows (rows.map PieceRow.unpacked)) = _
    rw [idx_is this, sizes, h3]
    rw [runsIs t ht] at h; cases h
    exact h2
  have at_ : ∀ t, t < TABLES → ((List.range' 0 TABLES).map fun t => (s.opened all makers fun _ => []).tables t).getD t noRows = (s.opened all makers fun _ => []).tables t := fun t ht => by
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range' (by omega)]; simp
  -- what else the front has
  have e6 : (slots.array (putFront l) 6 8 >>= rowsOf 24 shapeRow) = ok s.shapes := array_rows front.arrs hs (count := s.shapes.length) (put := putShapeRow) (by decide) (by decide) (by decide) (fun x hx => by simp [putShapeRow, (sized.shapes x hx).2.2.2.2.2.1]) (fun x hx => shapeRow_is (sized.shapes x hx))
    (.inr front.shapes)
  let begins' : Nat → List Nat := fun t => if putRuns t (s.count t) all = [] then [] else (s.opened all makers fun _ => []).begins t
  let firsts' : Nat → List Nat := fun t => if putRuns t (s.count t) all = [] then [] else (s.opened all makers fun _ => []).firsts t
  have e7 : ∀ t, t = 1 ∨ t = 3 ∨ t = 8 → (slots.array (putFront l) 2 t >>= rowsOf 4 wordRow) = ok (begins' t) := fun t ht => by
    by_cases z : putRuns t (s.count t) all = []
    · have : begins' t = [] := ite_eq_left z
      rw [this]
      exact array_rows front.arrs hs (count := 0) (put := bytes 4) (by decide) (by decide) (by decide) (by simp) (by simp) (.inl ⟨rfl, (front.begins t ht).1 z⟩)
    · have : begins' t = (s.opened all makers fun _ => []).begins t := ite_eq_right z
      rw [this]
      refine array_rows front.arrs hs (count := ((s.opened all makers fun _ => []).begins t).length) (put := bytes 4) (by decide) (by decide) (by decide) (fun x _ => by simp) (fun x hx => wordRow_is ?_) (.inr ((front.begins t ht).2 z))
      obtain ⟨r, -, rfl⟩ := List.mem_map.mp hx
      exact sized.before t r ht
  have e8 : ∀ t, t = 12 ∨ t = 13 → (slots.array (putFront l) 5 t >>= rowsOf 4 wordRow) = ok (firsts' t) := fun t ht => by
    by_cases z : putRuns t (s.count t) all = []
    · have : firsts' t = [] := ite_eq_left z
      rw [this]
      exact array_rows front.arrs hs (count := 0) (put := bytes 4) (by decide) (by decide) (by decide) (by simp) (by simp) (.inl ⟨rfl, (front.firsts t ht).1 z⟩)
    · have : firsts' t = (s.opened all makers fun _ => []).firsts t := ite_eq_right z
      rw [this]
      refine array_rows front.arrs hs (count := ((s.opened all makers fun _ => []).firsts t).length) (put := bytes 4) (by decide) (by decide) (by decide) (fun x _ => by simp) (fun x hx => wordRow_is ?_) (.inr ((front.firsts t ht).2 z))
      obtain ⟨r, -, rfl⟩ := List.mem_map.mp hx
      cases g : (s.index t).drop r with
      | nil => decide
      | cons y ys => exact (fits.index t y (List.mem_of_mem_drop (g ▸ List.mem_cons_self))).1
  have b7 : ∀ t, t = 1 ∨ t = 3 ∨ t = 8 → beginsRight ((s.opened all makers fun _ => []).tables t).pieces (begins' t) = true := fun t ht => by
    obtain ⟨x, T, -, -, h3, -, -, -, -, none_, some_⟩ := tab t (by rcases ht with e | e | e <;> subst e <;> decide)
    rw [h3]
    by_cases z : putRuns t (s.count t) all = []
    · have : begins' t = [] := ite_eq_left z
      rw [this, (none_ z).2]; rfl
    · obtain ⟨p1, p2, p3⟩ := some_ z
      have : begins' t = (firstRows (putRuns t (s.count t) all) ++ [s.count t]).map (s.before t) := ite_eq_right z
      rw [this]
      unfold beginsRight
      rw [ite_eq_right p1, List.length_map, List.length_append, p2]
      simp only [List.length_singleton, decide_true, Bool.true_and]
      refine isRising_of ?_
      rw [List.pairwise_map]
      exact p3.imp fun h => s.before_up t h
  have b8 : ∀ t, t = 12 ∨ t = 13 → (firsts' t).length = ((s.opened all makers fun _ => []).tables t).pieces := fun t ht => by
    obtain ⟨x, T, -, -, h3, -, -, -, -, none_, some_⟩ := tab t (by rcases ht with e | e <;> subst e <;> decide)
    rw [h3]
    by_cases z : putRuns t (s.count t) all = []
    · have : firsts' t = [] := ite_eq_left z
      rw [this, (none_ z).2]; rfl
    · obtain ⟨p1, p2, p3⟩ := some_ z
      have : firsts' t = (firstRows (putRuns t (s.count t) all)).map fun r => firstHash ((s.index t).drop r) := ite_eq_right z
      rw [this, List.length_map, p2]
  have e9 : (slots.array (putFront l) 3 0 >>= rowsOf 96 moduleRow) = ok (mods.map Prod.fst) := by
    have e := array_is front.arrs hs front.modules (show (3 : Nat) ≠ 9 by decide)
    simp only at e
    rw [e]
    exact rowsOf_map (by decide) (fun m hm => length_putModule (sized.modules m hm)) (fun m hm => moduleRow_is (sized.modules m hm))
  have e10 : (slots.array (putFront l) 4 0 >>= rowsOf 8 pairRow) = ok names := by
    have e := array_is front.arrs hs front.byName.1 (show (4 : Nat) ≠ 9 by decide)
    simp only at e
    rw [e]
    exact rowsOf_is (by decide) (fun x _ => by simp [putPair]) (fun x hx => pairRow_is (front.byName.2 x hx))
  have consts : ((s.opened all makers fun _ => []).tables 10).n = s.consts.length := by
    obtain ⟨x, T, -, -, h3, h4, -⟩ := tab 10 (by decide)
    rw [h3, h4]; rfl
  have made : (slots 9 0).2 = makers := by
    obtain ⟨b, hb⟩ := front.makers
    obtain ⟨i, hi⟩ := List.getElem?_of_mem hb
    have := (k1 i _ hi).1
    simp only at this
    rw [this]
  -- together
  unfold openFront
  rw [hs]
  simp only [ok_then]
  rw [e1]
  simp only [ok_then]
  rw [e2]
  simp only [ok_then]
  rw [ite_eq_right (by rw [total]; omega), e3]
  simp only [ok_then]
  rw [e4]
  simp only [ok_then]
  rw [e5]
  simp only [ok_then]
  rw [e6]
  simp only [ok_then]
  rw [e7 1 (.inl rfl)]
  simp only [ok_then]
  rw [e7 3 (.inr (.inl rfl))]
  simp only [ok_then]
  rw [e7 8 (.inr (.inr rfl))]
  simp only [ok_then]
  rw [at_ 1 (by decide), at_ 3 (by decide), at_ 8 (by decide), b7 1 (.inl rfl), b7 3 (.inr (.inl rfl)), b7 8 (.inr (.inr rfl))]
  simp only [Bool.and_true, when_true, ok_then]
  rw [e8 12 (.inl rfl)]
  simp only [ok_then]
  rw [e8 13 (.inr rfl)]
  simp only [ok_then]
  rw [at_ 12 (by decide), at_ 13 (by decide), b8 12 (.inl rfl), b8 13 (.inr rfl)]
  simp only [and_self, decide_true, when_true, ok_then]
  rw [e9]
  simp only [ok_then]
  rw [at_ 10 (by decide), consts, sized.same, (modulesLoop_is sized.follow).1]
  simp only [ok_then, decide_true, when_true, made]
  have some_ : ∀ t, t < TABLES → 0 < s.count t → putRuns t (s.count t) all ≠ [] := fun t ht h0 z => by
    obtain ⟨x, T, -, -, -, h4, -, -, -, none_, -⟩ := tab t ht
    have := (none_ z).1
    omega
  refine ⟨_, rfl, rfl, ⟨_, rfl⟩, at_, rfl, rfl, rfl, by simp only [e10], fun t ht h0 => ?_, fun t ht h0 => ?_⟩
  · rcases ht with e | e | e <;> subst e
    · exact ite_eq_right (some_ 1 (by decide) h0)
    · exact ite_eq_right (some_ 3 (by decide) h0)
    · exact ite_eq_right (some_ 8 (by decide) h0)
  · rcases ht with e | e <;> subst e
    · exact ite_eq_right (some_ 12 (by decide) h0)
    · exact ite_eq_right (some_ 13 (by decide) h0)

/-- **A file that was written is opened, and has what it was made of.** -/
theorem written_file_is_opened {s : Content} {all : List Piece} {rows : List PieceRow} {packed : List Bytes} {mods : List (List Nat × Bytes)} {makers : Nat} {names : List (Nat × Nat)} {l : List Arr} {hash : Bytes → Bytes} {number behind : Bytes} {kind flags : UInt8}
    (hashed : ∀ x, (hash x).length = 32) (numbered : number.length = 16) (fits : s.Fits makers) (sized : s.Sized mods) (cut : s.Cut all) (group : ∀ p ∈ all, p.group < 256) (made : PackedAll hash s all rows packed) (front : FrontOf s all rows mods makers names l) :
    ∃ k, openFile hash number (putFile hash kind flags number (putFront l) packed behind) = ok k ∧ k.byName = names ∧ ∀ (room : Nat → Bytes), ∃ behind' : Nat → Bytes, (∀ c, (behind' c).length = SPARE) ∧
      Agree (k.opened hash (putFile hash kind flags number (putFront l) packed behind) room) (s.opened all makers behind') := by
  -- where everything stands in the file
  have small := front.arrs.small
  generalize hh : putHead kind flags number (putFront l) = head
  have lh : head.length = 32 := by rw [← hh]; simp [putHead, MAGIC, numbered]
  have ld := hashed (head ++ putFront l)
  have hF : putFile hash kind flags number (putFront l) packed behind = head ++ hash (head ++ putFront l) ++ putFront l ++ packed.flatten ++ behind := by unfold putFile; rw [hh]
  generalize putFile hash kind flags number (putFront l) packed behind = file at hF ⊢
  have st : Stands file 0 (head ++ hash (head ++ putFront l) ++ putFront l ++ packed.flatten) := hF ▸ .whole _ _
  obtain ⟨st, st4⟩ := st.split
  obtain ⟨st, st3⟩ := st.split
  simp only [Nat.zero_add, List.length_append, lh, ld] at st3 st4
  have lf := st4.fits
  have g1 : get file 0 64 = ok (head ++ hash (head ++ putFront l)) := by have := st.get; rwa [List.length_append, lh, ld] at this
  have g3 : get file 64 (putFront l).length = ok (putFront l) := st3.get
  obtain ⟨k, e, k1, ⟨end_, k2⟩, k3, k4, k5, k8, k9, k6, k7⟩ := openFront_is hashed fits sized cut group made front (file := file) (by omega)
  refine ⟨k, ?_, k9, fun room => ?_⟩
  · have t8 : (head ++ hash (head ++ putFront l)).take 8 = MAGIC := by
      rw [← hh, putHead]; simp only [List.append_assoc]
      exact List.take_left' rfl
    have t16 : ((head ++ hash (head ++ putFront l)).drop 16).take 16 = number := by
      have : Stands (head ++ hash (head ++ putFront l)) 16 number := ⟨MAGIC ++ [kind, flags, 0, 0] ++ bytes 4 (putFront l).length, hash (head ++ putFront l), by rw [← hh, putHead], by simp [MAGIC]⟩
      have := this.drop
      rwa [numbered] at this
    have t12 : wordOf 4 (head ++ hash (head ++ putFront l)) 3 = ok (putFront l).length := Stands.wordOf ⟨MAGIC ++ [kind, flags, 0, 0], number ++ hash (head ++ putFront l), by rw [← hh, putHead]; simp only [List.append_assoc], by simp [MAGIC]⟩ (by simpa using small)
    unfold openFile
    rw [g1]
    simp only [ok_then]
    rw [ite_eq_right (by simp [t8]), ite_eq_right (by simp [t16]), t12]
    simp only [ok_then]
    rw [ite_eq_right (by omega), g3]
    simp only [ok_then]
    rw [List.take_left' lh, List.drop_left' lh, ite_eq_right (by simp)]
    exact e
  · -- what each piece says
    obtain ⟨m1, m2, m3⟩ := made
    have right := beginsLoop_right k2
    have bytes_ : ∀ c, c < all.length → ∃ p b, all[c]? = some p ∧ (k.opened hash file room).bytes c = ok (s.piece p.table p.first p.last ++ b) ∧ b.length = 16 := by
      intro c hc
      have hp : all[c]? = some all[c] := List.getElem?_eq_getElem hc
      have hr : rows[c]? = some rows[c] := List.getElem?_eq_getElem (by omega)
      have hx : packed[c]? = some packed[c] := List.getElem?_eq_getElem (by omega)
      have pk := m3 c _ _ _ hp hr hx
      have before : lengthBefore rows c = ((packed.map List.length).take c).sum := by
        unfold lengthBefore
        rw [List.map_take]
        congr 2
        apply List.ext_getElem?
        intro i
        rw [List.getElem?_map, List.getElem?_map]
        by_cases d : i < all.length
        · have h1 : all[i]? = some all[i] := List.getElem?_eq_getElem d
          have h2 : rows[i]? = some rows[i] := List.getElem?_eq_getElem (by omega)
          have h3 : packed[i]? = some packed[i] := List.getElem?_eq_getElem (by omega)
          rw [h2, h3]
          simp only [Option.map_some, (m3 i _ _ _ h1 h2 h3).length]
        · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]; rfl
      have here := st4.piece hx
      rw [← before] at here
      obtain ⟨b, e1, e2⟩ := pieceOf_is (to := (List.range (roomFor rows[c]).2).map fun i => (room c).getD i 0) pk here (by simp)
      refine ⟨_, b, hp, ?_, e2⟩
      show (do
        let p ← idx k.rows c
        let from_ ← beginOf k.begins k.rows c
        pieceOf hash file p from_ ((List.range (roomFor p).2).map fun i => (room c).getD i 0)) = _
      rw [k1, idx_is hr, beginOf_is right k2 (by omega)]
      exact e1
    let behind' : Nat → Bytes := fun c => match all[c]?, (k.opened hash file room).bytes c with
      | some p, ok b => b.drop (s.piece p.table p.first p.last).length
      | _, _ => zeros 16
    have b16 : ∀ c, (behind' c).length = SPARE := by
      intro c
      by_cases hc : c < all.length
      · obtain ⟨p, b, h1, h2, h3⟩ := bytes_ c hc
        show (match all[c]?, (k.opened hash file room).bytes c with | some p, ok b => b.drop (s.piece p.table p.first p.last).length | _, _ => zeros 16).length = _
        rw [h1, h2]
        simp only [List.drop_left]; exact h3
      · show (match all[c]?, (k.opened hash file room).bytes c with | some p, ok b => b.drop (s.piece p.table p.first p.last).length | _, _ => zeros 16).length = _
        rw [List.getElem?_eq_none (by omega)]
        simp [zeros, SPARE]
    have n : ∀ t, t < TABLES → ((s.opened all makers behind').tables t).n = s.count t := by
      intro t ht
      obtain ⟨x, T, -, -, h3, h4, -⟩ := written_table fits cut group makers behind' ht
      rw [h3, h4]
    refine ⟨behind', b16, fun t ht => k3 t ht, ?_, fun t h h0 => k6 t h (by rw [n t (by rcases h with e | e | e <;> subst e <;> decide)] at h0; exact h0), fun t h h0 => k7 t h (by rw [n t (by rcases h with e | e <;> subst e <;> decide)] at h0; exact h0), k4, k5, k8⟩
    funext c
    by_cases hc : c < all.length
    · obtain ⟨p, b, h1, h2, h3⟩ := bytes_ c hc
      have hb : behind' c = b := by
        show (match all[c]?, (k.opened hash file room).bytes c with | some p, ok b => b.drop (s.piece p.table p.first p.last).length | _, _ => zeros 16) = _
        rw [h1, h2]; simp
      rw [h2]
      show _ = (match all[c]? with | some p => ok (s.piece p.table p.first p.last ++ behind' c) | none => panics)
      rw [h1, hb]
    · show (do
        let p ← idx k.rows c
        let from_ ← beginOf k.begins k.rows c
        pieceOf hash file p from_ ((List.range (roomFor p).2).map fun i => (room c).getD i 0)) = (match all[c]? with | some p => ok (s.piece p.table p.first p.last ++ behind' c) | none => panics)
      rw [List.getElem?_eq_none (by omega), k1, idx, List.getElem?_eq_none (by omega)]; rfl

end RowsOfAFile
